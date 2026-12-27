import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460936) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 123156845821996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130856783528134) (lf 1071964473856475204) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 7969885260326791331908) (lf 17114718439) (lf 17114718439))) (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (node (lf 90673421238059478307651596) (lf 14362001484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804116164807) (lf 7969876220142187741192) (lf 135804116164807) (lf 135804116164807)) (lf 1711438234930348092)) (node (node (lf 26939175854093) (lf 9371909843336049639448) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 1130512367516958732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523604055) (lf 134150351650836) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 87421443301511) (lf 86866519457822) (lf 87421443301511) (lf 87421443301511)) (node (lf 17181425852) (lf 16845832248) (lf 17181425852) (lf 17181425852)) (node (lf 7986798663) (lf 130855037943876) (lf 7986798663) (lf 7986798663)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 1080980466318344259) (lf 1409359877) (lf 1409359877)) (node (lf 125356406538372) (lf 116559910174766) (lf 125356406538372) (lf 125356406538372)) (node (lf 1513271052548505616) (lf 1153059506604736582) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 70926084186161) (lf 8707836089169320017990) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 139652339056726) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332377) (lf 9445705818034183798792) (lf 53332287332377) (lf 53332287332377)) (lf 8658083953)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455200006170) (lf 85221681004558) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 118757322850326) (lf 141302345474265) (lf 141302345474265)) (lf 3473723)) (node (node (lf 48929945346057) (lf 131951999451166) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115941660810297348) (lf 91269867372582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 129757942218856) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359103))) (node (node (node (lf 1006706695) (lf 83572547584016) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632852) (lf 1130537662727225452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662547)) (node (node (lf 86321394720901) (lf 711652309108768792) (lf 86321394720901) (lf 86321394720901)) (node (lf 91882494582086001678942224) (lf 828747552714588168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1810643) (lf 135249326424076) (lf 1810643) (lf 1810643)) (lf 3416479)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150015983770) (lf 137998641790996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 9076843001849941131286) (lf 1876163) (lf 1876163)) (lf 3211601)) (node (node (lf 119309428007061) (lf 1080956277062467624) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964805) (lf 138001057775664) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 7231952430489609371686) (lf 15906726091) (lf 15906726091)) (lf 783709901133471768))) (node (node (node (lf 13355835527) (lf 6420223621556246741008) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 16107044918) (lf 12416524425) (lf 12416524425)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975260759)) (node (node (lf 87420906365067) (lf 98966247473176) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154611) (lf 698136016963354636) (lf 16443154611) (lf 16443154611)) (node (lf 6510321741) (lf 101164599672846) (lf 6510321741) (lf 6510321741)) (lf 3375389)) (node (node (lf 117110136348821) (lf 6641611579735509680158) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309023) (lf 1130511268676403222) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 15838576688) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 954857684640120876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5973286921) (lf 140747891277872) (lf 5973286921) (lf 5973286921)) (node (lf 1080994218402152620) (lf 972886377069330480) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 963857187447791646)))) (node (node (node (node (lf 1106053) (lf 589859) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 95662343897134) (lf 352291) (lf 352291)) (node (lf 130856783495310) (lf 1107993268392067099) (lf 130856783495310) (lf 130856783495310)) (node (lf 1974385) (lf 9445624786226239815748) (lf 1974385) (lf 1974385))) (node (node (lf 92919001325701) (lf 79169938063376) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 16107044940) (lf 12684992653) (lf 12684992653)) (node (lf 9076798002144061571222) (lf 9002893888271801679880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 70927023792239)) (node (node (lf 3288473615) (lf 139648178307096) (lf 3288473615) (lf 3288473615)) (node (lf 31339772813337) (lf 1130531059214909452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 1098959680723877908) (lf 1843423) (lf 1843423)) (lf 3457327)) (node (node (lf 118208171532423) (lf 954849988058906654) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 13288824902) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 118760544075846) (lf 16577798375) (lf 16577798375)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 9371954891426951331886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16309199059) (lf 1130534362850115672) (lf 16309199059) (lf 16309199059)) (node (lf 7584161841) (lf 8707908146763358076998) (lf 7584161841) (lf 7584161841))) (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 698134917183275016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709622509781) (lf 9445840926023005159432) (lf 123709622509781) (lf 123709622509781)) (lf 141304358904033)) (node (node (lf 12013723795) (lf 810733699934355484) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 1130512367651176462) (lf 1548443) (lf 1548443)) (node (lf 140752589668572) (lf 747680004737122326) (lf 140752589668572) (lf 140752589668572)) (lf 3178821)) (node (node (lf 48932092846101) (lf 9371729708147047514152) (lf 48932092846101) (lf 48932092846101)) (node (lf 116561454579844) (lf 891803996086911014) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960348811304) (lf 140753058660456) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506559))) (node (node (node (lf 1543626759) (lf 702640710331105296) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 589878) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 78074452492296) (lf 117112149942421) (lf 117112149942421)) (lf 9224480056519836713138)) (node (node (lf 6346382602072256233604) (lf 8855193843688383250456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 891797947497889800) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 1152998479011119116) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 117108257235091) (lf 123155772080156) (lf 117108257235091) (lf 117108257235091)) (node (lf 499765) (lf 972862741596012564) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 3473749)) (node (node (lf 972878684850667668) (lf 8855446054063609479208) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7047028807) (lf 138001997414448) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 7969876236634862157862) (lf 1941613) (lf 1941613)) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 774698305845559312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 622664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106488855) (lf 135249057988616) (lf 48934106488855) (lf 48934106488855)) (lf 140204310421719)) (node (node (lf 9731956871) (lf 10200989720) (lf 9731956871) (lf 9731956871)) (node (lf 16443187381) (lf 698140415009931276) (lf 16443187381) (lf 16443187381)) (node (lf 761941) (lf 9076545759876487626766) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 7822230220957885309074) (lf 8855220868584682405918) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523341855) (lf 1130531059885998102) (lf 8523341855) (lf 8523341855)) (node (lf 1941733) (lf 17180917808) (lf 1941733) (lf 1941733)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 11543314476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663115) (lf 1044936279022436408) (lf 1663115) (lf 1663115)) (node (lf 131957302001836) (lf 1108004263508508720) (lf 131957302001836) (lf 131957302001836)) (lf 107213658587176)))) (node (node (node (node (lf 1138823) (lf 116553870311491) (lf 1138823) (lf 1138823)) (node (lf 15369347241) (lf 1144009971319881774) (lf 15369347241) (lf 15369347241)) (node (lf 5167980561) (lf 1044943975603830854) (lf 5167980561) (lf 5167980561)) (node (lf 7584211049) (lf 9002983993249698086980) (lf 7584211049) (lf 7584211049))) (node (node (lf 756683911430455428) (lf 1143993478645612560) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189316623) (lf 9371909876321398472788) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 3288473609) (lf 711654508132024348) (lf 3288473609) (lf 3288473609)) (node (lf 12416622745) (lf 1098963530625744908) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 8560181044298291658772) (lf 17114587351) (lf 17114587351)) (lf 3359031)) (node (node (lf 963853893275631750) (lf 8855392005370522796062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630403) (lf 15570526312) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 135253218738246) (lf 16040911047) (lf 16040911047)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 1144013269854765108) (lf 96218610196615) (lf 96218610196615)) (node (lf 16309182611) (lf 1130533264412213352) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 9076843038133824847960) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 42334217707533) (lf 702645109854011416) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 1130484879457419272) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866687700) (lf 9395634188) (lf 123159866687700) (lf 123159866687700)) (lf 141304291786976)) (node (node (lf 1220629) (lf 1144000075715231772) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 1130534357884059662) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 1107967979624464406) (lf 876645) (lf 876645)) (lf 3342661)) (node (node (lf 10330573028832560971784) (lf 11274731560) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12027736550504451858498) (lf 1130531060959739942) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131957033582820) (lf 135255903092846) (lf 131957033582820) (lf 131957033582820)) (lf 79169669586960))) (node (node (node (lf 4764917767) (lf 9371648630159615164432) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 1144030862041055286) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311307415701) (lf 8559955857719852957704) (lf 119311307415701) (lf 119311307415701)) (lf 134706483601589)) (node (node (lf 774704907278172292) (lf 774702702415675416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 1130531058946473992) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 8560172032700990390284) (lf 1728715) (lf 1728715)) (lf 3178765)) (node (node (lf 86321931657349) (lf 92369580261406) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548469) (lf 1130534358286712852) (lf 1548469) (lf 1548469)) (node (lf 7315726437) (lf 134151559610406) (lf 7315726437) (lf 7315726437)) (lf 3539287)) (node (node (lf 253979) (lf 9372026945722454507560) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 129752774836272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194605) (lf 8707908129171172032550) (lf 7584194605) (lf 7584194605)) (lf 85766739353628))) (node (node (node (lf 40134926082057) (lf 9371720687753653223440) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234443) (lf 14362001480) (lf 11611234443) (lf 11611234443)) (node (lf 103366625961301253300994070) (lf 9445480638052814864392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139654554599638)) (node (node (lf 10671480971) (lf 1080947480969445400) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 747682759690207244) (lf 31339772698647) (lf 31339772698647)) (node (lf 761885) (lf 675621311187435540) (lf 761885) (lf 761885)) (lf 3440927)) (node (node (lf 1237015) (lf 7896017198347805163550) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 1130537656955863062) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455)) (lf 3342691)) (node (node (lf 1302559) (lf 1080958476085723180) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 891820488761327684) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 1153049056546455600) (lf 69826438291503) (lf 69826438291503)) (lf 107214061240366)))) (node (node (node (node (lf 1597579) (lf 622659) (lf 1597579) (lf 1597579)) (node (lf 15369412781) (lf 954858784151928878) (lf 15369412781) (lf 15369412781)) (node (lf 7584096329) (lf 1071965573368102982) (lf 7584096329) (lf 7584096329)) (node (lf 70926084186217) (lf 9076843027138708570180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1138699) (lf 1143993478645645328) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 139652204838996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348809) (lf 9445624753240890982408) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099733975230)) (node (node (lf 79724123619464) (lf 86871887822876) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 698140415144149006) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 9076897043945958047764) (lf 17114587295) (lf 17114587295)) (lf 3178809)) (node (node (lf 13745439023113) (lf 117658348077086) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 16846274670) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 130856380121176) (lf 15503777959) (lf 15503777959)) (lf 3441021))) (node (node (node (lf 1220741) (lf 5756068777307456864272) (lf 1220741) (lf 1220741)) (node (lf 126455112851590) (lf 1080962874132234292) (lf 126455112851590) (lf 126455112851590)) (node (lf 48933972254741) (lf 1130538761970434152) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 9445795942803289505896) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 81000834017446539126980612) (lf 9371648634557661675544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 747682759421771784) (lf 26941055115281) (lf 26941055115281)) (node (lf 123159866671256) (lf 127552744914956) (lf 123159866671256) (lf 123159866671256)) (lf 3219847)) (node (node (lf 46731190542357) (lf 963856087936237596) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056371) (lf 10403086356) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 8707754997987748134934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 119307280507017) (lf 1080956277062434856) (lf 119307280507017) (lf 119307280507017)) (node (lf 15503909063) (lf 1130534359494672422) (lf 15503909063) (lf 15503909063)) (node (lf 131957033582760) (lf 828753594659766310) (lf 131957033582760) (lf 131957033582760)) (lf 1080943082922860560))) (node (node (node (lf 11208302727) (lf 7822131135164449013776) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 1144031961552699446) (lf 15637749927) (lf 15637749927)) (node (lf 9003002018649834406084) (lf 101164197019656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416484532)) (node (node (lf 25840603750411) (lf 783709903146827800) (lf 25840603750411) (lf 25840603750411)) (node (lf 11363716799950764785684) (lf 1098963530357309448) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1663131) (lf 6789077437138304417806) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 117108257235077) (lf 7822194193255813709854) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058205) (lf 85222217875478) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 13153894448) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 1269899) (lf 810742496027377708) (lf 1269899) (lf 1269899)) (node (lf 57730333745221) (lf 134150821412912) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016382146554406048989228) (lf 891820483057057840) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 86866250981406))) (node (node (node (lf 79791760605869319544422404) (lf 7822203192758487072784) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 17046683720) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 1044909887320358920) (lf 122610110881991) (lf 122610110881991)) (lf 2089211)) (node (node (lf 11745353871) (lf 9371900836136794882072) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 828747552983023628) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160135106716) (lf 108861583835156) (lf 123160135106716) (lf 123160135106716)) (lf 3211559)) (node (node (lf 30238650327059) (lf 1008893184392478750) (lf 30238650327059) (lf 30238650327059)) (node (lf 17248526521) (lf 16845684774) (lf 17248526521) (lf 17248526521)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3309929)) (node (node (lf 10551960982613777399822) (lf 9371900847131911159852) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16040681615) (lf 1044942876092203076) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 9002893914660080746552) (lf 17114734831) (lf 17114734831)) (lf 5100863523))))) (node (node (node (node (node (lf 90117) (lf 117660831105096) (lf 90117) (lf 90117)) (node (lf 999903581552459918) (lf 131952938975276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 122059348295822) (lf 1130534361507938372) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 8707755023276515573828) (lf 16040911023) (lf 16040911023))) (node (node (lf 92919001325703) (lf 954842291477331984) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856059404) (lf 1080987063388209228) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116066455) (lf 8560172030501967134728) (lf 135804116066455) (lf 135804116066455)) (lf 1711438234393477180)) (node (node (lf 1140973581) (lf 8855446045267516456984) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 972862741059141644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054815) (lf 135249863294996) (lf 6376054815) (lf 6376054815)) (lf 3375405)) (node (node (lf 118208171548823) (lf 954849988058873886) (lf 118208171548823) (lf 118208171548823)) (node (lf 17181425848) (lf 13153894427) (lf 17181425848) (lf 17181425848)) (node (lf 7986798631) (lf 134153572876356) (lf 7986798631) (lf 7986798631)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571140) (lf 117659421818926) (lf 125356406571140) (lf 125356406571140)) (node (lf 12396716473472743178256) (lf 1044953871208480856) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7584194609) (lf 8781623065464292442182) (lf 7584194609) (lf 7584194609))) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 131956428636256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972287513) (lf 9003056017858387312648) (lf 48933972287513) (lf 48933972287513)) (lf 8658083937)) (node (node (lf 10134659219) (lf 9371720694350722990108) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 1130504671069667342) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942040) (lf 127553416003606) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522875)) (node (node (lf 48932092846103) (lf 139648580960286) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115943859833552900) (lf 137999849750566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 130857453863016) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 5829873768000938803216) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128487) (lf 131953475846196) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307530437) (lf 1130537662861443182) (lf 119311307530437) (lf 119311307530437)) (lf 16577880275)) (node (node (lf 95117487743109) (lf 7895918115857467949080) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914795094032) (lf 1130504670667014152) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810635) (lf 1062926485121531916) (lf 1810635) (lf 1810635)) (lf 3449251)) (node (node (lf 83418980840614172431630340) (lf 8855401011470265925660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 882790749048438804) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 9445777883324803252246) (lf 1925351) (lf 1925351)) (lf 3244369)) (node (node (lf 119309428007049) (lf 11274911784) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729259987013) (lf 107762541953072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 7305739406784581795878) (lf 15906726059) (lf 15906726059)) (lf 83567716098072))) (node (node (node (lf 11208417415) (lf 756683907067609104) (lf 11208417415) (lf 11208417415)) (node (lf 15637881001) (lf 17046683702) (lf 15637881001) (lf 15637881001)) (node (lf 9003002018649834291348) (lf 129751499767816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826975260727)) (node (node (lf 96216999387275) (lf 9371756720948718764056) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685090997) (lf 1130481581190922252) (lf 12685090997) (lf 12685090997)) (node (lf 794717) (lf 130851414065166) (lf 794717) (lf 794717)) (lf 3391773)) (node (node (lf 117110136283269) (lf 783713201681711134) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 1130512368188047382) (lf 8523341879) (lf 8523341879)) (node (lf 1908965) (lf 15972810800) (lf 1908965) (lf 1908965)) (lf 3408225)) (node (node (lf 85837127663780156267462668) (lf 11543167020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028745) (lf 1130511270958104632) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218402152620) (lf 1044943972181000240) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080950779504255006)))) (node (node (node (node (lf 1138821) (lf 589891) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 963865983540707374) (lf 417827) (lf 417827)) (node (lf 1071978770662473870) (lf 1130538759554515012) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 8560262135479863541828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92919001391241) (lf 954842291477479440) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218125) (lf 1144046255204073548) (lf 15906218125) (lf 15906218125)) (node (lf 9076770979996205891734) (lf 9076680864566774104072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093889002893308837950)) (node (node (lf 26939175837705) (lf 6346391615862070296604) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772715033) (lf 1062934733606715404) (lf 31339772715033) (lf 31339772715033)) (node (lf 17114603743) (lf 7305793440084505690132) (lf 17114603743) (lf 17114603743)) (lf 3178801)) (node (node (lf 711652314142883974) (lf 963857187447865374) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 614467) (lf 16845946950) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1144031961552699459) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 131953073193006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14295916691) (lf 1130537661385048152) (lf 14295916691) (lf 14295916691)) (node (lf 8657969201) (lf 9076843028238220197958) (lf 8657969201) (lf 8657969201))) (node (node (lf 24740957888523) (lf 6420169582758764707864) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664227982) (lf 1130480481410842632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441764505) (lf 78074720927756) (lf 119311441764505) (lf 119311441764505)) (lf 17249067249)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 1044920335231418382) (lf 2056381) (lf 2056381)) (node (lf 140752589668568) (lf 828744798566744086) (lf 140752589668568) (lf 140752589668568)) (lf 3195205)) (node (node (lf 48932092846089) (lf 98967321215016) (lf 48932092846089) (lf 48932092846089)) (node (lf 125357547602052) (lf 1130512369261789222) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960214593576) (lf 134156257230956) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 7822122127965194256400) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 117653516156982) (lf 31339370061833) (lf 31339370061833)) (node (lf 134705007239381) (lf 81372987424776) (lf 134705007239381) (lf 134705007239381)) (lf 2007157)) (node (node (lf 702640716170477700) (lf 92369177608216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308920467) (lf 1130512367248523272) (lf 16308920467) (lf 16308920467)) (node (lf 1827019) (lf 7231952416195958210572) (lf 1827019) (lf 1827019)) (lf 3227913)) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 1044920335634071572) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 118758396592166) (lf 1925315) (lf 1925315)) (lf 3539285)) (node (node (lf 972878684850667656) (lf 123156577386536) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4899528713) (lf 138003205521456) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 8560172046994641551398) (lf 7315742797) (lf 7315742797)) (lf 10201096216))) (node (node (node (lf 1122313) (lf 7822194185559232315408) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 139646433067080) (lf 1400875) (lf 1400875)) (node (lf 65426915254295) (lf 140746616209416) (lf 65426915254295) (lf 65426915254295)) (lf 140204310323415)) (node (node (lf 96217938927759) (lf 1143997876691976216) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 1130485979237498892) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 9076626824669780443150) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 95668115193886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564847) (lf 1130533258909286422) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 990895282651873428) (lf 954857684640301100) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7315497029) (lf 1130531062167699512) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 1062977062656868400) (lf 1957999) (lf 1957999)) (lf 878297596391964716)))) (node (node (node (node (lf 1204359) (lf 117653516156995) (lf 1204359) (lf 1204359)) (node (lf 12148088965) (lf 95662612480046) (lf 12148088965) (lf 12148088965)) (node (lf 7584096333) (lf 1130531063107223622) (lf 7584096333) (lf 7584096333)) (node (lf 62129856913457) (lf 9445705851019532632132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 756688309476966532) (lf 954842291477512208) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060967) (lf 8855446078252865290324) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332287348821) (lf 8707754990291166740488) (lf 53332287348821) (lf 53332287348821)) (lf 141304358887647)) (node (node (lf 79724190736521) (lf 7895918118056491204636) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973658265) (lf 1130537656284774412) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038111) (lf 9445624759837960749076) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 963857191877664902) (lf 116558836432926) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1663171) (lf 16846225512) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 140750776959046) (lf 16040911015) (lf 16040911015)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 16107044931) (lf 10000375941) (lf 10000375941)) (node (lf 95668787273862) (lf 98961147363380) (lf 95668787273862) (lf 95668787273862)) (node (lf 8929188018558074372242) (lf 1071984265065775208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 9445777919608686968920) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740957888517) (lf 8264843990133075312664) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189333009) (lf 1130485978969063432) (lf 26941189333009) (lf 26941189333009)) (node (lf 1008925627905638552) (lf 101164465455116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162371)) (node (node (lf 29139004465171) (lf 85767007830044) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056383) (lf 1098963530759962638) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 8707745990788493377558) (lf 876647) (lf 876647)) (lf 3162439)) (node (node (lf 84122774184073) (lf 92364077596712) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736542807803314182) (lf 1062940781927301158) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 140753461313646) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 107212047974416))) (node (node (node (lf 4765048839) (lf 6346391609265000529936) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 1008923970718318646) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134704738771093) (lf 82472499068936) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 774704907479523460) (lf 8855211858086892765208) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363464596172608782356) (lf 1062934733338279944) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 2056403) (lf 8560181039900245147660) (lf 2056403) (lf 2056403)) (lf 3195149)) (node (node (lf 99516339658901) (lf 9371702681051725103134) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548461) (lf 1130538756333289492) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 135251071254566) (lf 7852597349) (lf 7852597349)) (lf 3178841)) (node (node (lf 1286299) (lf 139649252048936) (lf 1286299) (lf 1286299)) (node (lf 5973286981) (lf 138004547862576) (lf 5973286981) (lf 5973286981)) (node (lf 62129722466349) (lf 9003056034351061729318) (lf 62129722466349) (lf 62129722466349)) (lf 85767007789084))) (node (node (node (lf 79790579942186610048679940) (lf 783705503623921680) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 1080987063388209224) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151126) (lf 882780298319101960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805928259798)) (node (node (lf 11745222795) (lf 10201169944) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 1130494775330652172) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 8559964871516177481748) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 30238650343447) (lf 8855247890182446678046) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 1107970730551590934) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 129754720993336) (lf 7449944167) (lf 7449944167)) (lf 3178857)) (node (node (lf 10551816850382935736334) (lf 11543347244) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 100344827939107644646129676) (lf 1130512371275055172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 1153051255569743920) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 107214061273134)))) (node (node (node (node (lf 873778601320824964) (lf 1597516) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 98967590600836) (lf 1080959575597350958) (lf 98967590600836) (lf 98967590600836)) (node (lf 6510157841) (lf 1130534361642156102) (lf 6510157841) (lf 6510157841)) (node (lf 7584194665) (lf 9445777908613570691140) (lf 7584194665) (lf 7584194665))) (node (node (lf 1006739467) (lf 116557896908816) (lf 1006739467) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 123159664394326) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53332287348761) (lf 8560262102494514708488) (lf 53332287348761) (lf 53332287348761)) (lf 9445881521099197104318)) (node (node (lf 9731948684) (lf 92369446043676) (lf 9731948684) (lf 9731948684)) (node (lf 516147) (lf 1130485979371716622) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 10066722838) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 31337759301653) (lf 9371909846634584522782) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943860034904130) (lf 16846323828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 134154915053656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 6198790635077291409424) (lf 13221666949) (lf 13221666949)) (node (lf 126455515504774) (lf 12080218164) (lf 126455515504774) (lf 126455515504774)) (node (lf 64327403610133) (lf 1153059508886437992) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 9445831971600308535400) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321394720907) (lf 6346391613663047041048) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695672361) (lf 1130494775062216712) (lf 62125695672361) (lf 62125695672361)) (node (lf 778323) (lf 129751768203276) (lf 778323) (lf 778323)) (lf 3227907)) (node (node (lf 46732801155093) (lf 10469605404) (lf 46732801155093) (lf 46732801155093)) (node (lf 1400987) (lf 747682760227078164) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 8560262110191096102934) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 119309428007063) (lf 11274879016) (lf 119309428007063) (lf 119309428007063)) (node (lf 14430036103) (lf 1098969578946330662) (lf 14430036103) (lf 14430036103)) (node (lf 131957033566376) (lf 882796790993518630) (lf 131957033566376) (lf 131957033566376)) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 8855148803294062952464) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 1080987063388209206) (lf 101716168335497) (lf 101716168335497)) (node (lf 8117540287063797563540) (lf 107761266884616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 25840603750407) (lf 8855220865286147522584) (lf 25840603750407) (lf 25840603750407)) (node (lf 11363716799950966136852) (lf 1130537656016338952) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956932425629850) (lf 9076473702282449567758) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277077)) (node (node (lf 117110136316053) (lf 8855211861385427648542) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 137998776008726) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 13288128560) (lf 7852564549) (lf 7852564549)) (lf 3490139)) (node (node (lf 1286173) (lf 8855247897879028072492) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 138005084799024) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873069) (lf 972885277557686320) (lf 132507057873069) (lf 132507057873069)) (lf 86866519416862))) (node (node (node (lf 79791760605869320014209030) (lf 7895990169053459496976) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 14227767372) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804250415303) (lf 1071931485487235080) (lf 135804250415303) (lf 135804250415303)) (lf 2056435)) (node (node (lf 6420178585566483398790) (lf 8265105198911463276568) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 882790748511567884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 118757188632596) (lf 6510338135) (lf 6510338135)) (lf 3227943)) (node (node (lf 47832447049751) (lf 1080950779504148510) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752224440) (lf 1269808) (lf 12752224440) (lf 12752224440)) (node (lf 7986864231) (lf 118760409858116) (lf 7986864231) (lf 7986864231)) (lf 3342697)) (node (node (lf 86441664369572064459407374) (lf 8855401020266358947884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14966907023) (lf 1130531062973005892) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735727) (lf 9076689898154307928120) (lf 140203907735727) (lf 140203907735727)) (lf 5100863555))))) (node (node (node (node (node (lf 90119) (lf 131948912115779) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 9372026947921477763116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130855441318030) (lf 1098986071620747332) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718383) (lf 8781541999571487998020) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122371432581) (lf 1080943082922754064) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234445) (lf 15033172044) (lf 11611234445) (lf 11611234445)) (node (lf 9076798002144061571270) (lf 8707745983091911983112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711431637323710524)) (node (node (lf 26939175854089) (lf 123155503644696) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1130522263121756172) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 140747421515796) (lf 8523603999) (lf 8523603999)) (lf 3457325)) (node (node (lf 118207768879239) (lf 10603790366) (lf 118207768879239) (lf 118207768879239)) (node (lf 17181409464) (lf 13154607172) (lf 17181409464) (lf 17181409464)) (node (lf 6912794663) (lf 135253084520516) (lf 6912794663) (lf 6912794663)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1144030862041055299) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855446057362144362542) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1130531064315183192) (lf 5839167571) (lf 5839167571)) (node (lf 8657969257) (lf 9002983994349209714758) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624270987) (lf 139647641436176) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 139653010145376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287234073) (lf 9076842994153359736840) (lf 53332287234073) (lf 53332287234073)) (lf 70927023743073)) (node (node (lf 12013707411) (lf 783712100693688348) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 882790748645785614) (lf 1548467) (lf 1548467)) (node (lf 123709958095064) (lf 135249997512726) (lf 123709958095064) (lf 123709958095064)) (lf 3350935)) (node (node (lf 31337759285257) (lf 8264925063722461151272) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377182341) (lf 882796796832153638) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807456308923179341512744) (lf 134155988795496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408255))) (node (node (node (lf 2617319431) (lf 6198808649475800924176) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 139650057355316) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704738771155) (lf 1130538762373087342) (lf 134704738771155) (lf 134704738771155)) (lf 16577880243)) (node (node (lf 95118293082253) (lf 8264852997332330070040) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 882790748243132424) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 1098955282677366796) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074925) (lf 891797948303196180) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 11140464678) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 828746454143238280) (lf 116559507521576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 40136939708425) (lf 138001863180336) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 9002839861568947552294) (lf 16040943787) (lf 16040943787)) (lf 83567984533528))) (node (node (node (lf 13355901063) (lf 8855193839290336739344) (lf 13355901063) (lf 13355901063)) (node (lf 15637749897) (lf 116553870311496) (lf 15637749897) (lf 15637749897)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (lf 69826975162423)) (node (node (lf 9731956875) (lf 83567984427032) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 698139315498287116) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510321693) (lf 135249460641806) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 6641530511650192507012) (lf 7822203200455068467230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243487) (lf 1130522263792844822) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 16375513136) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 103914386137229) (lf 1144008871808253996) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745161) (lf 1130512370469748792) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957302050988) (lf 1071965570347876400) (lf 131957302050988) (lf 131957302050988)) (lf 10603749406)))) (node (node (node (node (lf 1204357) (lf 1597512) (lf 1204357) (lf 1204357)) (node (lf 12148121769) (lf 1080959575597170734) (lf 12148121769) (lf 12148121769)) (node (lf 6510190665) (lf 972886381565771846) (lf 6510190665) (lf 6510190665)) (node (lf 7584211053) (lf 8707836088069808390212) (lf 7584211053) (lf 7584211053))) (node (node (lf 6198790635083801870468) (lf 1080943082922901520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674252) (lf 17046683724) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061472918) (lf 9445615746041636225032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093889002892771967038)) (node (node (lf 1140957193) (lf 6641539521041959993372) (lf 1140957193) (lf 1140957193)) (node (lf 11511025036863824265240) (lf 1071941932861472780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321375) (lf 8560172037099036901396) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 7895918115861830975622) (lf 1080950779504328734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 680003) (lf 14496784472) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 139649654702126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309215443) (lf 1130538760896692312) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9445840960107865620550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 6641530511643681980440) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365801) (lf 1130481580922486792) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509721) (lf 81373255860236) (lf 123709622509721) (lf 123709622509721)) (lf 17249067233)) (node (node (lf 14161436819) (lf 1008892084880850972) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 1130531059349127182) (lf 1564851) (lf 1564851)) (node (lf 140752589652184) (lf 972859988790083606) (lf 140752589652184) (lf 140752589652184)) (lf 3227973)) (node (node (lf 10330573028832560988180) (lf 92363809013800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026937276495052932) (lf 1130522264866586662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 135255768875116) (lf 132506789404841) (lf 132506789404841)) (lf 702640711203520528))) (node (node (node (lf 4764852231) (lf 8855139796094808195088) (lf 4764852231) (lf 4764852231)) (node (lf 57728186064937) (lf 622646) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510599237781) (lf 7231790284410349322248) (lf 121510599237781) (lf 121510599237781)) (lf 7852433461)) (node (node (lf 774698310208405636) (lf 9371702677753190219800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133052988022930) (lf 1130522262853320712) (lf 133052988022930) (lf 133052988022930)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)) (lf 3293449)) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (node (lf 499757) (lf 1130531059751780372) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 127554489745446) (lf 1990851) (lf 1990851)) (lf 3408215)) (node (node (lf 972878684850651272) (lf 9371954888128416448552) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57730333745223) (lf 127553751547952) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 9076689888258703278118) (lf 7315742765) (lf 7315742765)) (lf 711654507528044572))) (node (node (node (lf 40133852274697) (lf 8855211853688846254096) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 963886874261880904) (lf 3154485291) (lf 3154485291)) (node (lf 65426780905495) (lf 6789149491433807593480) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280365782)) (node (node (lf 10671497359) (lf 10201137176) (lf 10671497359) (lf 10671497359)) (node (lf 16443154581) (lf 10403020812) (lf 16443154581) (lf 16443154581)) (node (lf 761933) (lf 82473304375316) (lf 761933) (lf 761933)) (lf 3359007)) (node (node (lf 7822230220957683957892) (lf 9371729702649489375262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564831) (lf 1130534358420930582) (lf 1564831) (lf 1564831)) (node (lf 2007269) (lf 108863999754296) (lf 2007269) (lf 2007269)) (lf 3228003)) (node (node (lf 990895282651873420) (lf 963864884029259820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5167947789) (lf 1130534360702631992) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574767) (lf 1071984262045827120) (lf 69826572574767) (lf 69826572574767)) (lf 107213927055404)))) (node (node (node (node (lf 1597575) (lf 131948912148547) (lf 1597575) (lf 1597575)) (node (lf 15369412777) (lf 1008901980485648430) (lf 15369412777) (lf 15369412777)) (node (lf 6510190609) (lf 1062958374113345606) (lf 6510190609) (lf 6510190609)) (node (lf 70926084202545) (lf 8707908145663846449220) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 756688309946753158) (lf 1080943082922934288) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603593) (lf 8781541966586139164680) (lf 48934106603593) (lf 48934106603593)) (lf 9445881521099734106334)) (node (node (lf 79724123619464) (lf 8264852999531353325596) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416524441) (lf 1107970729880502284) (lf 12416524441) (lf 12416524441)) (node (lf 2089183) (lf 9003056024455457079316) (lf 2089183) (lf 2089183)) (lf 3424567)) (node (node (lf 963857191810515078) (lf 8265105202209998159902) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1728707) (lf 15838961772) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 127557845188696) (lf 16577781959) (lf 16577781959)) (lf 3391869))) (node (node (node (lf 1155205) (lf 17046683715) (lf 1155205) (lf 1155205)) (node (lf 126455515512999) (lf 12080185396) (lf 126455515512999) (lf 126455515512999)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 9076897081329353392216) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 42333143932933) (lf 8855139800492854706200) (lf 42333143932933) (lf 42333143932933)) (node (lf 62125695688745) (lf 10402988040) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311374647448) (lf 107761535320076) (lf 119311374647448) (lf 119311374647448)) (lf 3187075)) (node (node (lf 46731190509587) (lf 10469572636) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466539) (lf 1107970730014720014) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 9076680872263355498518) (lf 843843) (lf 843843)) (lf 3211591)) (node (node (lf 101715094462613) (lf 954855485617012776) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821732469624815622) (lf 1130533259983028262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 135256305746036) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 79169938022416))) (node (node (node (lf 9597689991) (lf 6420178585559972954128) (lf 9597689991) (lf 9597689991)) (node (lf 12416524455) (lf 1080981565829988406) (lf 12416524455) (lf 12416524455)) (node (lf 121510330671253) (lf 91268592222216) (lf 121510330671253) (lf 121510330671253)) (lf 134706416615636)) (node (node (lf 1171471) (lf 94568200896536) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 1130533257969762312) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728667) (lf 5534689832924518449166) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 117108525703317) (lf 774706000950558750) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548445) (lf 10403102742) (lf 1548445) (lf 1548445)) (node (lf 7047258181) (lf 140748629475366) (lf 7047258181) (lf 7047258181)) (lf 3211609)) (node (node (lf 1302683) (lf 783720897994670124) (lf 1302683) (lf 1302683)) (node (lf 7047028805) (lf 130852286480432) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 882806686598234160) (lf 7315693645) (lf 7315693645)) (lf 963856087936163868))) (node (node (node (lf 79791760533807327459983364) (lf 783705504831881232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 15033172040) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038389123694614) (lf 891787497708060680) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139654554501334)) (node (node (lf 10671480967) (lf 1143997876692156440) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 85221546786828) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 101165002326036) (lf 15101304989) (lf 15101304989)) (lf 3522847)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 1130538756467507222) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 130854232637496) (lf 7986815079) (lf 7986815079)) (lf 3211625)) (node (node (lf 10551960965571011592206) (lf 1144008871808434220) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16040681671) (lf 972885282054144068) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 1153052355081388080) (lf 16175194347) (lf 16175194347)) (lf 116553870237750)))) (node (node (node (node (lf 1089541) (lf 139646433067075) (lf 1089541) (lf 1089541)) (node (lf 125356406571176) (lf 11677564974) (lf 125356406571176) (lf 125356406571176)) (node (lf 7583899665) (lf 1130537660177088582) (lf 7583899665) (lf 7583899665)) (node (lf 62129722695729) (lf 8781713136357328388164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 9371900831738748370960) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 131955757547606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106505241) (lf 8707836055084459556872) (lf 48934106505241) (lf 48934106505241)) (lf 9408965512754617893054)) (node (node (lf 9731948680) (lf 774704902915325980) (lf 9731948680) (lf 9731948680)) (node (lf 516139) (lf 10403037198) (lf 516139) (lf 516139)) (node (lf 12987084341976450695256) (lf 101165136543766) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391803)) (node (node (lf 48929945346069) (lf 8855446048566051340318) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926090784102505085681668) (lf 16510050422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 135254426697816) (lf 1908841) (lf 1908841)) (lf 3506557))) (node (node (node (lf 1613957) (lf 6346364587667236257808) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 1071986464089030764) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 95117487743115) (lf 6420178589958019465240) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 85221278351368) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765570287955020955674) (lf 130851279847436) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260675)) (node (node (lf 29139004465157) (lf 1144000075715411996) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056363) (lf 1130494775867523092) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 8707836062781040951318) (lf 1925349) (lf 1925349)) (lf 3457357)) (node (node (lf 101715094446217) (lf 954855485617045544) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575395639430) (lf 1130537658029604902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1107976775717486630) (lf 7449976939) (lf 7449976939)) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160359) (lf 15033172022) (lf 128105521160359) (lf 128105521160359)) (node (lf 9003002018649834406036) (lf 108860778528776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705476960436)) (node (node (lf 81604190059559036492267526) (lf 95667712540696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416622771) (lf 1107970729612066824) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 91268994875406) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 1130504671606538262) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 14496235568) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 10478020865789331144716) (lf 98967589650476) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259970569) (lf 135250333057072) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1044942872669356080) (lf 132507057823917) (lf 132507057823917)) (lf 107212987531294))) (node (node (node (lf 79791760605869320014209028) (lf 95667175669776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416781) (lf 1144030862041055308) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311441649815) (lf 7231952413996934955016) (lf 119311441649815) (lf 119311441649815)) (lf 2056427)) (node (node (lf 1187857) (lf 8855401009271242670104) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1130511268005314572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 127553281785876) (lf 8523620447) (lf 8523620447)) (lf 3309863)) (node (node (lf 87421443301523) (lf 10603642910) (lf 87421443301523) (lf 87421443301523)) (node (lf 140750240579768) (lf 2056240) (lf 140750240579768) (lf 140750240579768)) (node (lf 7449927751) (lf 127556503011396) (lf 7449927751) (lf 7449927751)) (lf 3195245)) (node (node (lf 855771350710796430) (lf 117659287601196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16040648847) (lf 1062957274601717828) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 8707908139066776682552) (lf 16175194287) (lf 16175194287)) (lf 13086851144))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 139649520484396) (lf 319523) (lf 319523)) (node (lf 130856783528078) (lf 1130537660042870852) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 9002902928456405270596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 92918464454789) (lf 9664118800) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218155) (lf 1144037459110920268) (lf 15906218155) (lf 15906218155)) (node (lf 8191327264458147414166) (lf 8781532959386884407304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 1140973577) (lf 131951596797976) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813353) (lf 1044920335097200652) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321431) (lf 9002758786880050085908) (lf 15101321431) (lf 15101321431)) (lf 3359023)) (node (node (lf 118208171532435) (lf 1144001175227007006) (lf 118208171532435) (lf 118208171532435)) (node (lf 565315) (lf 16845930564) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 140750642741316) (lf 16040927463) (lf 16040927463)) (lf 3195253))) (node (node (node (lf 4630618117) (lf 1080981565829988419) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 123156980039726) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430150867) (lf 1130533263338471512) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 9445705852119044259910) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7453250302387237781643) (lf 5829873772398985314328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 139654083887216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691760790363645214744) (lf 9445777875628221857800) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 8657969249)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 1130511268139532302) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 140747555733526) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 48929945329673) (lf 95668786282536) (lf 48929945329673) (lf 48929945329673)) (node (lf 125358554259650) (lf 1130511269750145062) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282128667113555558440) (lf 135255500439656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3441023))) (node (node (node (lf 4764803079) (lf 6641530507245635469328) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 5100863542) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311307530389) (lf 76974940848136) (lf 119311307530389) (lf 119311307530389)) (lf 16309182643)) (node (node (lf 95118293049477) (lf 86871619387416) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 1130511267736879112) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 1107962482066325516) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 99516071190675) (lf 8855446047466539712540) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074909) (lf 1130512368053829652) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 101166210285606) (lf 1892547) (lf 1892547)) (lf 3424597)) (node (node (lf 972861642219094152) (lf 117659019165736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5973286983) (lf 108862053597232) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 9076626837863919976486) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954846689523949592))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 131948912148552) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426915254343) (lf 134149546344456) (lf 65426915254343) (lf 65426915254343)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 1008889885857595416) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622741) (lf 1130484879725854732) (lf 12416622741) (lf 12416622741)) (node (lf 6241820749) (lf 6789149494732342476814) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 7822122132367603810436) (lf 8264925058224903012382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341871) (lf 1044920335768289302) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 16509747248) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 846763051944411276) (lf 94563100852268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925323) (lf 1130522266074546232) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 1044953867785797680) (lf 130307833233580) (lf 130307833233580)) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 139646433034307) (lf 1597573) (lf 1597573)) (node (lf 11611218053) (lf 11677384750) (lf 11611218053) (lf 11611218053)) (node (lf 7583932489) (lf 1130522267014070342) (lf 7583932489) (lf 7583932489)) (node (lf 62129856946225) (lf 8781623064364780814404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 684626317392527492) (lf 9664266256) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 7969885227341442498568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884494345342271550)) (node (node (lf 3288473613) (lf 711654507863588892) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 1130534357749841932) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 9002893894868871446548) (lf 1827031) (lf 1827031)) (lf 3424565)) (node (node (lf 963857191877664914) (lf 10603823134) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 16846094424) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 134153707094086) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 1122437) (lf 15033172035) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 12080037940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 1062977065811017832) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 9003056061838852423768) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42333143965709) (lf 702645108377616408) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 698139315229851656) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709622493337) (lf 91268860657676) (lf 123709622493337) (lf 123709622493337)) (lf 17248952545)) (node (node (lf 7748434236364146507923) (lf 10469425180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 1130533258372415502) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1098960780235505686) (lf 843877) (lf 843877)) (lf 3260741)) (node (node (lf 10330573028832560988168) (lf 1080956277062287400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630279) (lf 1044926383417786406) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 140753327095916) (lf 132506789388457) (lf 132506789388457)) (lf 79168461365264))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128457) (lf 14227767350) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704738771141) (lf 7305577260705321746440) (lf 134704738771141) (lf 134704738771141)) (lf 13724904574675183108148)) (node (node (lf 774704907479523466) (lf 6420241640352802766872) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 1044920334828765192) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 7305793435686459179020) (lf 1826971) (lf 1826971)) (lf 3326217)) (node (node (lf 117110136283283) (lf 8264898036627138740254) (lf 117110136283283) (lf 117110136283283)) (node (lf 499741) (lf 1130533258775068692) (lf 499741) (lf 499741)) (node (lf 1089999768121016514) (lf 130853024677926) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3424599)) (node (node (lf 237595) (lf 131952670539816) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 138004279394352) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 8560262118987189125158) (lf 7584194637) (lf 7584194637)) (lf 878297595318222876))) (node (node (node (lf 40134926016521) (lf 94567664025616) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745468587) (lf 14227767368) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038939215151174) (lf 7231871349203642138632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139654554599654)) (node (node (lf 11745239183) (lf 963853888912982040) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 16845471756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241755165) (lf 6124994653782087483412) (lf 6241755165) (lf 6241755165)) (lf 3408159)) (node (node (lf 7822230220957885309060) (lf 810734799177547806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2089151) (lf 1098963531296833558) (lf 2089151) (lf 2089151)) (node (lf 1876165) (lf 118759604551736) (lf 1876165) (lf 1876165)) (lf 3260771)) (node (node (lf 8117414155484147122316) (lf 1008900880974053420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7315496973) (lf 1130538758749208632) (lf 7315496973) (lf 7315496973)) (node (lf 69826438324271) (lf 1099005860212703280) (lf 69826438324271) (lf 69826438324271)) (lf 1080958476085649452)))) (node (node (node (node (lf 1204363) (lf 622627) (lf 1204363) (lf 1204363)) (node (lf 12148121733) (lf 11677532206) (lf 12148121733) (lf 12148121733)) (node (lf 7583932433) (lf 1130533262130511942) (lf 7583932433) (lf 7583932433)) (node (lf 7584210993) (lf 8781695121958818873412) (lf 7584210993) (lf 7584210993))) (node (node (lf 756688309946753156) (lf 9664299024) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026049777679) (lf 131955623329876) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603545) (lf 9002902895471056437256) (lf 48934106603545) (lf 48934106603545)) (lf 9445881521099734106302)) (node (node (lf 79724123619464) (lf 8855148809891132719132) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716906541208) (lf 1130538755796418572) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826975) (lf 9445777882225291624468) (lf 1826975) (lf 1826975)) (lf 3506487)) (node (node (lf 1253401) (lf 8855401012569777553438) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 16846258284) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 129756868477016) (lf 16577781927) (lf 16577781927)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487942) (lf 954862082686812212) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327403610181) (lf 1130537662458789992) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 8781713156148537688168) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688721) (lf 16845438984) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159866687640) (lf 118756651761676) (lf 123159866687640) (lf 123159866687640)) (lf 3195139)) (node (node (lf 29139004497941) (lf 954848888547278876) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466523) (lf 1130538755930636302) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 8560181045397803286550) (lf 843811) (lf 843811)) (lf 3227975)) (node (node (lf 101715094462601) (lf 1008898681950765096) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736550504384708614) (lf 1071947981182058534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542568) (lf 140753863966836) (lf 128108541542568) (lf 128108541542568)) (lf 107212048007184))) (node (node (node (lf 10134560903) (lf 711647911062257680) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 14362001462) (lf 11342766217) (lf 11342766217)) (node (lf 134704470204565) (lf 9127198728) (lf 134704470204565) (lf 134704470204565)) (lf 134706416615604)) (node (node (lf 25840603766799) (lf 9371720692151699734552) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 1130534357481406472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056395) (lf 6124994650483552600078) (lf 2056395) (lf 2056395)) (lf 3211535)) (node (node (lf 99516071190661) (lf 774706002426953758) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058221) (lf 16845553686) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 12348489776) (lf 7852630117) (lf 7852630117)) (lf 3359067)) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 4899512329) (lf 138004682096688) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 1107986671322202160) (lf 7315497005) (lf 7315497005)) (lf 10469531676))) (node (node (node (lf 79791760605864921497911300) (lf 783705505100316688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438154) (lf 16107044936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311441748167) (lf 972852292208689160) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365782)) (node (node (lf 11745222791) (lf 116558433779736) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 137998104920076) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832803997) (lf 107762072190996) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 47832447000599) (lf 86866519310366) (lf 47832447000599) (lf 47832447000599)) (node (lf 17248542905) (lf 11141341222) (lf 17248542905) (lf 17248542905)) (node (lf 7047274567) (lf 135252279214136) (lf 7047274567) (lf 7047274567)) (lf 3228009)) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13624729743) (lf 1130522266879852612) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 8707746009480191049784) (lf 16175194343) (lf 16175194343)) (lf 548918)))) (node (node (node (node (lf 872488965) (lf 963886881576763476) (lf 872488965) (lf 872488965)) (node (lf 125355869667460) (lf 8855392014166615818286) (lf 125355869667460) (lf 125355869667460)) (node (lf 7584096273) (lf 1130538759688732742) (lf 7584096273) (lf 7584096273)) (node (lf 8657969261) (lf 8560262136579375169606) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476770955) (lf 117657408552976) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 9372026971011221946454) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332425) (lf 8781623031379431981064) (lf 53332287332425) (lf 53332287332425)) (lf 2105473)) (node (node (lf 9731932296) (lf 8264916049926136627228) (lf 9731932296) (lf 9731932296)) (node (lf 417835) (lf 747682759824424974) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 108861718052886) (lf 141302345490649) (lf 141302345490649)) (lf 3440955)) (node (node (lf 31337759301641) (lf 123155906297886) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 16846340214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 140751984918616) (lf 62129453998121) (lf 62129453998121)) (lf 3539325))) (node (node (node (lf 1105927) (lf 8855121781696298680336) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 117659824472116) (lf 31339370061863) (lf 31339370061863)) (node (lf 102762089264516544363790356) (lf 1130534364192292972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 95118293049483) (lf 711652307632373784) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695639569) (lf 137997836484616) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827037) (lf 134149814779916) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 46731190509573) (lf 8855392004271011168284) (lf 46731190509573) (lf 46731190509573)) (node (lf 2056347) (lf 85222083657748) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 8781623039076013375510) (lf 1990885) (lf 1990885)) (lf 3178833)) (node (node (lf 119307280490633) (lf 1008898681950797864) (lf 119307280490633) (lf 119307280490633)) (node (lf 4899528773) (lf 101165472088112) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 1153012772662280230) (lf 16040960235) (lf 16040960235)) (lf 774702701744513048))) (node (node (node (lf 11208351879) (lf 9371657637358869921808) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 1144037459110920246) (lf 128104447402121) (lf 128104447402121)) (node (lf 9002984002601856041108) (lf 118756383326216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 9961448974183116652550) (lf 9371729699350954491928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 1130538755527983112) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321749) (lf 9529851918) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 117108525670533) (lf 9371720695450234617886) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309039) (lf 882790749182656534) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 15570108464) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 10478164998020038606868) (lf 94563100704812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7047159881) (lf 138005219033136) (lf 7047159881) (lf 7047159881)) (node (lf 131957302051044) (lf 1071964470836232240) (lf 131957302051044) (lf 131957302051044)) (lf 954849988058832926))) (node (node (node (lf 84122371432583) (lf 8855247882485865283600) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865974057410602) (lf 1080981565829988428) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 135804250415255) (lf 7305793433487435923464) (lf 135804250415255) (lf 135804250415255)) (lf 8658002029)) (node (node (lf 9346855575561) (lf 117657945423896) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 891797947766325260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 129752305074196) (lf 6510338079) (lf 6510338079)) (lf 3326247)) (node (node (lf 118207768879251) (lf 1144001175226859550) (lf 118207768879251) (lf 118207768879251)) (node (lf 140750240579768) (lf 12349300792) (lf 140750240579768) (lf 140750240579768)) (node (lf 7449927719) (lf 129755526299716) (lf 7449927719) (lf 7449927719)) (lf 3244399)) (node (node (lf 999886538786652302) (lf 8855446056262632734764) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16040845455) (lf 1130533261996294212) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 9003056044246666379320) (lf 16040943791) (lf 16040943791)) (lf 116553870278723))))))
set_option maxRecDepth 524288 in
private def p24474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f411687838be61bfc39287829ec315847b04f8d8d523e2e28585289ec311447b0471b8f461c6c1904f8986de1aac1c04f5d840e09047ae4f878a12148a7c2c63f0cd93e0e168843d02853d6629783b28ea70bc47af473386de3902253c7330f1e1d4c25344638366024a22fc45f0982118a395c0531eb10eb61c783ac8e1713dc0f445838e561e4402985828def08b4161870b0ded3e062c280531dc13dfe178822e9ee70e3c7b94f7d88fe063a172c2e51ef70b7c1a04f598b023d6403ec20700f93de617581689eef11943384f398b160e4479c4f7587120be47a38f5f1eb33d6439c4f73806e0eaa759c3910b123aca7b8c57d07651dae3c8876b0a713dbe2c585610b6d3c1e22b82eb0cb5160e39a8efe80fb160c783407b80f6000403e4f6d836a3ab27b0c38f1ec13dae2c28ee89ed303bc08e4f678dc61bba7b2c3fd02393bd677a872a9ec707940b64f6180760eb27afc2070b0a08ba75cc58d1d713bee103819f05e23bec03d4f5d852208b22c0c3890b02119c1da4f3586ea1464100430d85e20b441868f349eb73a2439a4ee19dc21bfa7acc75f0df93d5e2d38edb0ee53d56149822c9ea7152432a4f51870e156c21b83a09dc31c9439d83b2891b0e44770448b891613242464f4f884e12227a6c63f0ad6153a7a5c4390741113e2b5844f1dc539461c78e509e930be479a4f478b0211b41da46cd8ebe1b327a2c1b900ae024a7a1c59500b60ef27a0c02b022619d279fc55f0b6d3cd61038f349e7b0dbc7334f3b8322063c00680ed011d1b663c586d89e7311f41de4f37801a00240c54f358af2013c1174f3384ce0252798c1d109fa0da43458e4303ed3a4e27985070a493a1e0338e869adf1424294465d86e63a4a0c9c19319ea069c6b74193834a06ac67d418f8326004c0c74659806a086a2f4c64d1281179632e853f0cb114f62f4853d0bc93cbe27680b11d8e175c1408f2d8f361c163c28704814b102420080a501f53cae2bb85a69e5315bc11144498892136a793c09d01913c9631f856b0cad3c8e078801a9e4314ec78fc53d0c0d3c7626684028ef71c943bd46b58d6a1dca78dc09d01f519d604e80cc8ce319c42a286748f2b0c843ca87929cc7075473184da9e3305347874f178b2e08ea74ac36b1d2914b625f852c8f571424292852d89861002295c52d097e14aa391c7ab06421c9c3914f1585fe3c4e3d387158f1a1c52788c58f0d2219ba787c4f71c7d080e1b8820283db074c0f64f0d813a032a785c1d903a6032a214c4290c911e1e3c887869e1309c400d4ee9808e3ba2783c2f3045d3c161b5837a9e0703a408e4f018d8e1ad635a873307653bfe2c283b387120eca3c4c38900a60ed23c0c7810f113bf62c9854e9df708bc77cce4f0d8d3bde28484029deb1e443644ef38eee1c363c5870c9de31694777c22d1ddb393c3b9470b8f1e1c2a775c10f197d3ba61c483b300ee1ccc3c786c69dcf0f8c1e48aca9dcb09bc15147478f1a1d1a771c38f1dc300c41d64edf8a9e19ec32184da9dbb161c2d947958f461c6a360c7950d821d8c28e439f870e0e7a1d8c38907613b6e3c787329db3015c0474ed780aa016c2014ed58b0e16c2767c67b1d9d3b4e1c3855507aa0e7a768c5090a493b3e32084da8e3315541ec85a6861b0c3437b878f0e313b3613780a301f53b2e08781091955034e28c83750d35033e067800b01a53b260e8836102e607da763c34d0bae1a0a100c1d504013b1628586790d5a3b0e1b7869a88e711cc36186f0870b2a8c0b7c6a1154905a60b4800d02dd0e0e017856d05d209841104097870a0c8c1c14095812e002404a46b980760ea235bc0070d721ada760c68d1d7f1e843b046df8f1a1b7a75ec3730d393aee2b083a69d73097411c4eb78c2615cc2d44eb588a612ca759c47b07793ac62c682389d5f07ac49d80b112413ab609181908d3b19e434e4eab871e00f400d4ea98ace0e9a753c56f007a0eaa053c1d9014d3a961688a3c9d33083c00d46ed9d321bb2751c5eb05513a8633c823b0b26165c34e4e9f8b2e08e2094c12903153a76091818a9d3703e41544e998f461d820afc15f029a006a0acc14902b2006a74bc0f91d2b09bc154415589ee0552101c51703aa03e41014e938cf21454302869a9d23166411d4e8f86aa0e02746c909062a274a741c1d31d051cbe39786db8f021b6a745c63f0ca93a263c8872a9d0f166411c4e858dc61d8a3a7ce470ec51b0e361874e9d070d540f64e8186a639923aac4a70e561e443aa4e7f8e1e1e3437246978cf21a5a73ec72b0f221dd273dc70f0f1a1e6273cc26f054939de2c485b09ceb157c32b85450b6116ee29d866e8b7316e429d85ba9ce71b143ce4e71815217247324e6f8b1e19ba72ec34b1cb939b63d087929cd70d4c1bd4e69862a0dea733c3110dd13996137828c8dc71e5c3714e6382560802730c393072a136a72fc5d10501397627885d10d05396e1378357068139660e784f103bd395e1ac81531c7d39561138d449ca713c43404e518ad60eb2727c78f0ded1c263c287088e0f1e8c3834e4d8246006a725c1d504053926213845c9c8f1e5c3ca4e458f461bb2721c7a90de71da437947a18f461e82720c30f0dd30d441bd46c58d8a1ba20f5c1eb13e602bc43741eb815a02dc44b415583a605540f54e3f83a607aa71ec3e70801) (q (ReplayFast.packedGroup 6 0x11ba83cc037075141de2b783a6a0eb01dc822c6cd208917162e2827681ff007c02080fea0e70954743477b8ef601da23cc47908ee136a838c285068141be22886b888af00ec22b4eb184b23ac27cbc3f71f2d3d562bf8f54a0db098c2b1906b85ce0882834c55f0b61419e2be801f021a3ba2832c57f008a041c14b80771df208b2831c5630b6d41860318eb0a0bf166411b505d80b2024a82dc62907921692368c6b30da202e276cc1b91db1416601782651e89415e23283b6a0ab013c1788fae9de715b411042c185823bcc2d4505386ae3992828c563209f162c2db504d82fe04ba825c057036e024a824c0591d61411e2b1821ea08b1de42d4504389921492820c267012540fe02985851ea940f621c83a0a077400c2d2503980960a442bc86f69fd7161c7f550378ade088281ac35306f640ce197828ca06315bc10f502f88aa11a4253502d80ae06dc046502b805e086a814c05b01213bb62bc8eec9fb73f6c74850278af209241165025808a09247d550238d620ddc34e46ff8b0a014c14986fea01700a48054fa18aaa3e847ba42a18542164c11d4eef85423bba7edc0f9031d3e667ed8f74889b11347cc445580a21152810c02707da3d6280fc2830e0a1c7280ec51d0e3e1d8a7acc4210e821cfc7448edb1eb1406e24d889ea033132426884069ee3133c26c84029eb73d6c7b850178a86177a80ac5c5013e09da2d5cf7507da16aa809c36f07014046483849b1539403e22c816a8f470db43d1500d89e63b427efc5871fbd3b4e1f58ed28b5716ac210500b88720e72804c4131145401e2a8861b0b413dfe0278f7ea00b13cc22d4eed9fae18a477650038ee6400676d8efe9eaf15dc1d985551ead3ffe28c8e4a9ffb00ac08d4ffb829e04ba7bac0271ee93fe62ad83a09fef0a4411646bb8d76037a7fac4cb0a513fce2c485b69fe30d5471f4fef880e3fb605080ca9fd718c42d84f858b123e12728c43d14c91aee36c86ba8b571d0c39645a98b5614bc2d4445788ae39427f4c53b07553f9e02d87909fcb00c47ec4fe392fa0c1c4ba4fe18a2e07fa7accf59073d3f7e2ae862d0b693f7600681909fb739f47ea4eed9dda3f527ecc56107553f5e02582910af208b27eac5550b493f2e2c883bc9eeb0fb476946ff8dfe3bfa7aec56707553d3626484d108053d2e05d801a9e8f3bfc2c282910dfd3cee35780969e5f14347254efb89ea07a237fc73b0dfe08b2778ced10a123f1a777c593046d397e2798d6e8db7145c1ba8e4a800f1b6c00347a38a2e392a3cbc59907791e462c583bc8f1f018c7e5478d80ba3cea3c5c2451df51e162bc8ef08ee315e4777476f869a3cba3b6c34d1cbd1da60228f5c8ecf0e3c7a6475f80a63dd23aec3891e8d1d4e029875283bf073c0ef41f383a207ca0fcc1d103f107860e781e083c7073c0f141dd839e07721cdc38707350e761c3839c87470e1c1d141fb83a207ea0fbc1d103ed07d60e881f48453081c11443b587120ed2116c207045908ae103822a876f0e241db472787b23d2a37ac7270de91bae39386ea8e431da439047258ed21d9a35fc7250d7d1b3e39286ce8e731d7c39c473d8f0a1cf2387c78d0e1d1c063c687008e3f1e5c38f46bd8f2e1af23abc7a30ead1c463d187108e871e2c3a146d38f221b4a359c78f0d6514e63b885388eb71dbc29c47598eda14e225ec75d09791d5e3ab84bc8e431d6c25e471f8eb212f2190c71f06411c7639083208d7b1c7419040078d7a001a35dc6bb000d1ace35980068d7f1afc003470b83a61c2a7b8c04d1ee13f4e2548e929e67070c7994f5f80a63d7a7a1c3911e8510a633d84289dff014c77f46b9871e1ae27e8c36b1cd53b0e33c8ec29d530e3c7544ebb871e3aea097c1d7025d192633d86488d2b19e434a46998cf21a6234dc6790d35079e0e981e683d3074c0f441ef83a607ba1d4c38f0751171e33e85c6877b0e441de4433872a10ca0ffc1d503fd08160ea820483fb07540fe4e53869e394a1d5c38f07550e9e1c783a69f9f018c74f4ebd8a2a3af27cac5951f293ae60318eb881a719e40694e9180ce3a42753c38f1d4d3f361a883169f97063c07582329f6f05f400d4fb587b23eda117c579040e3ed41174fc987d2136a7e3c4c3080d14c62f985310b453d2e0148f4a8193005c0644ef184863bc27e2c0ef02353f0e1c8847b1e853f0625f84c308053efe2b38f729f7b01642c982389f77016412d8e9e8dff1c9437f4f7f848e3dfa777c243040e3adc1498eee9de3081c14986131de13ee677685a49dc315dc77046b58aee1ad27dbc0290e3239f47a5430d848e0c327daceed0b4d3ece268848e9f4f165c11a47458f2e1d127a5c3870aaa3d2a22ac3891f4d112622a844887430e1c1d04fb18aa6169a7d7c207045d3dfe10385791efd3c062bb8f0081ff03fc03b4fad8aee0eca7d5c021034e01e27d4c0f300353e9e23483b49eab081c7aa4fa58aaa15cc30985a49f47042c03b4f078c7e15ac7834fa19cfa3caa7cfc5bf0bbd1dee367877b0b493e763bd86ce9d7b181475e4f91837a3e427cdcef900e53ce60328f389f33111c26d4f9787f6136a7cac39100ca120c1de477d893e23da204c7910ef9101620284cb08111b563c786d48eff1e2c3bf4f7d83763df27c7c58500a6081c1498f8e8def081c37b4f93837e3e4601680929f1f) (ReplayFast.packedGroup 6 0x10d456c82eb007205b20d5c55503ae074c1268ac90b4e3ed43ba87791d121b340d58aa9155e009c1d08f51086a2b6401c82ed02d92b261268ac9185f1dd483e4ac98aee09340eb81d91d121c9c31485a90ef21b340d58ac9155e00e41c8801a835706ac849418d83ae075423e818c982b15d42d34bfd808e01145e38e8717412f4611e825120d62efa5d9c245035601e2344c68914d52c9626c84cf0b0e162c2004abd8a86179a3f9c62d0b610ede7af86fd0e720eda3e7cb7b0f9e2e52039c043033201ca3e7c32906760a343e78abd156a2c940188b8504fa1fca5d2cb8907862e42592c02f15512af655e8aec9617011c30e8551049e0f442bb877a95a70f8c1fe8c10957b042c13e806b06520cec14683ef023e21a23f9c3f113e51fc627f914e8fdb3e7403b47eb8b1a08da3e7c32906760a340eb833103b21fac755916f157a006c1c887ed0f9e09f48b18b0d15f62bfc5789161054a0a4c583826515520f143f847cf87220cec0e98331161630f45fe8c1515a60a945d982930fe602dc3e74ad38afa009c11e825704b22b4c617810b078a011c03b86131f3a3f523f6cb9506520cec14687ed22ea075c0ec8b0b00360e3c8b247eb8fd62af657a8bd106520cec14681d703b23aac8b7801b17860e441f88bc70ffa0f0c1e28bcd04ca2af23f5c32906760a340eb833103b245a48b59173054645dc755916f00360e443f58af115c22bec57f804b1e8e0f0c1e28b0704ca2aa23f5c27d0fd61fb41f88ba505222c928bbd16922ed45be0eb81d922dd45ce8b5832906760a348b95177847a45dc5788243208e2c1a8b9d17322ef09f48bac3ef0fd945ce1fe8aff03ae0764755801b15f645948b8c3bf0ff945be10f916d8a82006a3f6c1d703b21fb400d516b83ae076400d832906760a348b48b0b17660e4460a8585071e2ff40138541043e08f48b58c2f04ca2b4c08583c51dd145ae11e8bb3072230540298585071e2ff41e1855522d61ce41d9516b8b0a1de482d516983ae076400d838f072215048b18b0b17fa3054013821f047a095c12c8ad3185e042c1ee91678aee3ba28b2c3ef07d62bea8b1c54107220e3c8b1827d07de1fb28b1c1d703a62bec57f8559043e08f412a825704b22be45548b0700460f74023861d0aee16943ba87791d121b341d08079086a065c0d2816715c945865868b0b0aa22bd40eb81d915e23aac00d8afb07222bfc02983c30f091fae0eb81d90fd6006a8afc17503e9129e23384a70b01457605b81e0a2b7127c447418989ca431a0c3c1870312006a8acc48b091e109c25c515785da0c7a8aac27505514536272914c83ff144c0c181fea2a7144c0c18200a2a313948a68e850a39132e26884cb0911453e0fc86ed8dda14727d9c50f1f66102a8a6c34b015a07828a5c0e9077610128a4c53b0a86179c31a51478152035408d51458102047216dce7b05b5450e045811ea2830184247431f8ada088a16cc31f05b10aae30282a785560cbc153512386b2448a89fc0ef0bfa0aa289ec6a9227717ec1b9869aa27313d472b51378d5e14aa3b7c26d055e1dba89ac64d05ad44ce217812ea2630dac734512f86a20c441bf512d80be08ca895ce87080911062208798a25317b4346c3690a0a1a32893c70f05a944961f480a6a247054c0f350db8262436a886c36b1ccd42de1a590b70c9a1bac3cf910ca24313b4341511f89ea3b42118c231062d446e27a911aa11b018c74e46458c8a423288ec3512181446e3568f8a9d47035475147038e361c0c13f511980c608ca88bcdf30ad2087288ac4f51add42b627990ac9e1f0d54787511384da1e6c382827ea22302a4887c26d05620a02886c5d709da1a12763c4ed1d8d442e32690f2a213141c29444418e8e110287cc3e921f117762ee85db0a9d441e1a4864d0d0144161ad80c503ce05140a8807f01163c2487250fb818643ea881c26f220303bc3028373055143fe34f852aa1fb17b434650fb817a006a87cc0e5014d43de2b383aca1eb1aa429550f38692431434050f18e2a1bc2877c56b075543b62c98234a1d717ec1b982a521d3017c15450e786b613d485250e5818a079c146815121c715a411050e1862a020c0e550df86a6430286ec427090d436e32582ee85fb089c17e50d98a0e12b429350d7895a3b4286ac13105dd434e27990d1895e3b42384c4f50e1142a613090a88e3b0bac2f247098d5e35ba14cc2c5044e1c743848298a1670dc485950cf86d21a2c866ce4303f1432e05485c9051943263338a9ca18f04dc0ef50c59cf60b5a861c36f0d5a0e020b0c1611c7d43061b58380a17f0dac1544445888a136a85ec4f51fe142ee333868aa1730b1438d50ad8a0e42b285bc34509ce02dc85ac14103c542ce0758f2ea16313cc29350af862a025a856c4a90a4d42ae2c68234a15300bc04950a78ada0872852c0c503d91b7637186dca147114c2f250a18072086a84fc5630439427627a8e82a13713d40f650998ac6425e017821ea12b010408280729c9b01747265093822201ea848c1231d55423e2c2822ca11b049416642a180be0a82845c10d00f5422601a811e9ff310f47fc4eef80be3bba843c5790b4d1c662bc8718a07b00841ed903ca10b00d410f506d807241b2841c00904413d8e0198f62a103018c11c507f807215b41768220a0fb18a42d4507b8e9a))) (q (ReplayFast.packedGroup 6 0x19c11e87cf03560e7400e8ac900be06ac26c84cf081616fc3e7823d066e1354564859315524204562824f18222cac5b38389008e04142b4839d003a2c1c00a8009003e026c77e822105ce0ba45a5864902423e9c14780df0dae1b6435b87370a6e14d47538bf8958b1f3c11e8afb16b22f1c5e68bfd0aee0ecc2b4839d0e7600740808af50d9e002400f807517a2066459f4aa9955209441278bbe95532aa45e64a658aba16da1cec03507391f3e11e87ce8ff343a474f465b8a8a19520d5c1ab1569129e0d9808c873b15a4145821e835706ac5bb8059047a1fe400e41ab83562dfc11f8b7a835708f426784d51776065c0de81c3036e300432d8e9f035612241ce879714ca2d545c48b8d16722e145ce8051094d0e760e184cf036e135474f848909b23f9c1ce465b977606dc0e1823d099e135432d8acf0aba2b147f3465b8cb62b3a602c1130039300611e805500b2016c56784cf09b230023fcc28b0ff130067ef840a97772eec5fac009005600725f8c55d209d2fa60eb81d922d92eee11e809309b2133c76b4ba589b2133c76b801c96e73bd47d54b6f803e03fc04d80dd0d8d2d7e1208291033e0bc484a8ef904512d260e981d90d6700d40654535878a0eca0bcc0d50805037610386d51c9e08b411480dd0a6a05e43594b458a0a07e2569c3cb15a52d0e2a882490b492cee55c85a0964b13c41a78682963b05ec3338b7295f72f341e88bc695bb019c82f41eb83d6213a567cb7b1722090c5bb4ac995922e841278bae959309041248bcc828713642678406800f001c0a14101803a2dec576810102162c7402a8ab494cb2b2453283c307b23032564cbf117f20f345fa4a6594ca3042560cba5170929961e08c229467075c0ec8391005e006a4f3c39108011fe6017916e800b0fb400247cf8aba2c942db46d396560a445d741ab83ae07641c78031003500760ec81d7003a00bc00d81ab15da07640eb802f00363aac5c283ed22e106ae1c88b88815709047b5401d8f9e2dec00e81ab015615743fc82ec817318b42ef4005877e009c21090210e82001436980b8926715743fcc62d1da9196e11e84d9099e0e767ef8400826b16342d940ab83ae074c0ec81d5160e2b3c608801f02220f2c1c480470cb6279c7558bf912661fe43fe80ab003600e45a581350d9201d40cb819914c904d674486b7026a0e724f3cb07159e3044088865b008e0f2c00f81d703a607647558bf91266279c3fe801b0072085c5a58a33026e050403a8ef50739196e0eb81d907da2b020d5c01d172206ac56487cf0aba06ac2cc865b06520cc41be4ad981de218a564c25d1d0d2b167f984888cb718cc2d845b580ee3be47aa41ab8722196c2c584d90676133c19881d903aa16d415281ab080d178e0228f9b1ea916d63e7855d03ae07642df862d0bc63a642da465b803a2dec0eb81d9160e2b3c5d78ac1158a30cc02282410216007c1f683d700ee1b243638e891c9e0e7c29787690cb52b1602282410216007c0eb81d91eaa1bf4366807707ae2b067558bf890c304544304aaf83ae074c01c82e703820592554c24b17d1299679b8b66916b007c0118afa894f10e425347ed8afa3ba2398c5430b61196e1fe8b2a8b5700e48ab401d803a075c0ec8eab07c60f5456241ab823e03ea00ecb7b156a06ac3e781110b562c0c314801c8b572dec55a85ab0c521cc22d5c7cf0ad21fb47cf81d903ae3aac5bd87ed035618a42d58bf507da299a2d5cb7b156a044431481d903ae0e4400d80391d561fb412787cf03a616ac5a18c01158215cc2d28553180a29943648e89155222d432d811f10c9196e2b48213041e178c2a485430cb6232625583bc916b232447888b5041e02dc4694aa9832e06645574a65803e422c0398197031a2d7a3f6cb7b156a06ac3e786090fda2994398c01f0222093c0eb81d91d561cc48b38bf08e63075c0e981d91eea0fb47cc87310ffa26cc49985770d9e006c109908b007228cc09b8b4494cb2ad43e78b7b03561fb412781d703a6131c26a81d907222aa4755801b17ea00e47ba83ed08b62d24398893314ca04e4367908a95531f3c5bd8ab503561fb4554860902220e4412781d703b23aac00d80390b5630045a18eb71583007c3ba87791d121b348458073032e2abe0c68aae95731dd47448f7495531824088824f208a2aa2557c1d703b23aac7ba8b5e9553007c84580ff00ee065c021818d07fa2c623f6c1110c122c0c00ec24f0fda0e440eb81d90ad23aac00d8afb003a00e45728aa9212601cc0cb818d15d12aa636486cd1d121de47fc8fa51faa2c4458685750af216fc58a8af10c7e3bf23f6c1d703b22bfc2bb80471d562bec01187ed1fa90bb626c84cf08010bae0298784835706ac5c281d703b23aaa0d5cb7b05da093c0d586cd0ef241f20d5c2ed049e06ac1758e89185d0bae12780230aaa1c9c1d08f51086a2dfc175810b211601dc0cb8aa9008a074c5dd8f7916752aa6175825515510bae0e98ae516220bac0b48197036a01e40218ae89553074c0ea810b211601dc0cb81a1008e2aa4846816905d62dba554ce8716890bb60d5855515522b0401382ed047a090c55c8ac90e4e3d44557907f15b12b2674f8add0aea3a243ba86290b410bb617685750af22b7455c82551d3d0bb6013855503ae074c2d38fb50eea2abc74483a11ea2) (q (ReplayFast.packedGroup 6 0x3d1e2878f4697870d943508bc29f6f140c1b487cf02f63ca27dacfb5048e09146304fb59a9a094462a460b9b2e36643058d949f670c2c4824c6d844e0c2c6364f23869e3c8a7d4c2a91f7a0a8a5e1c5ed1786390c34647318aba1cc42ef4fa18a022c4274dc3711d353e6e0b982fe894729d42518a949ed743b47b54f998a0a3b227b8c4ed07de1a0a031cfa721da3a44119912d00c63eca7a6cf4d090d3dae748912d080923ee28c837511f53a6e2fe8e9a9eaf3ba47254f47980a121a34dc5f90d353cbe0dd82009e53390c0fb40d38bf6034a751c68d1d462d12793ce73066d30463028c109e47391c371835709e2218419b8683066a432a785c67d04e60d025e1c50517853c1e0c08fb69dfb01540484eed8ba209b413f4ee981ea3c8a34dc5150d353b5e0e681c900ae024276aca7508222a12765c36503f103de07b8fa89cb7075c1638e5a9d7f12440e54eb78426006a5c6c0d706ca2e32670cce1225a351a750c7050dcd3a6610b8f0c9d2f3c6c004867484ef38f420280f104ed30f632a82ee9867052c0ae801a985f061c10048fb9d42017c7ff48c591f605ec4624c23828e006a473c8e714a605d44bc4c198592192260ac2ef0072087a4f7c5d113dd30461b98e968b8f0f9c2e34c0d858e006a602c4d108012f8671f8be103d9300601a904697fb00d47934bf980be3a7a5fac05f04712f8601980cc97bb0d645ecc1ed1c7e00cc33a4bd59d9632c40818cde97a304346584bc785920d025e1c0d703f107ce0bd81f2977f14fc29d867293cf0e4c4f34bbb802e06425dbc5150d292ece2e78dae975f1a7c32e4ba9814609da5d2c2dd06812e8628c83750d39057e27b815e973b04c4325845e971b140c0fc4b8982e607ca0b0c35902c12e160bd850303ed2dfe2e7912096ef17d42fb854e96df0d6471f4b678a1e101a5afc73722092d661df90208bc709042f14b4b808a2d7a5a1c57916852cfe0228bb2966b0f247d04b33848640e2595c57720b52c8612c9060963f0f547cc4b1987aa3bb258ac3c31ead2c461b390fc961b154c60a4b0781ce4512581c50322bd2bfe28290ce95f70d1c8634719848e1c621f2c3e520490c360258ff68337066c1864af9869624ca45ac50511691f3e1b187ce866f0d3c19b4af580a6423a0c6c06503192bc6274910695db00a47fc4ae986b642920b0c4f702c12b961218fd68ebb01443ae4ae186da3cba569c35502a9081628b8204860315a41804ac9807a40c2562c26521311e5e0338796955f00f47944a3386d239143d08a3295530db48a94a338a0a22d40fb865f02e21222499c4ef22b9149e28684af0a4d057e71f81ed013a057a45ac3690d1521861a784f10dc6391c0ef90db1ca51fce2748139069e077a3e7c50121751e2e2828e450f4207dc17a868a863713bc18d420586e203e4102475f8b2a12041de4737818a448a36cc4fb09ca147236bcb051606136a239c47303ed1b4e1ac8154800f026c01280068d6f140c0ba81f68d2314342dac6af0a51164e28b853781da392a29ac51d1d7e1a2a26cc5f901a50cde27881e0863702bc0f0430386e617ec34b4301806a0a2c11142ed86060c6c18042eb808a409a117c057024606cc0c8422d82ea05dc4be40ab83ae076405541ab88f619c20a1cfb904590416178822e820315541ec878481bb0154602403f807e037402d8a3281bb00fc5fa8ba51e1613642678113080500fe55a8b95007e24cc176839101ba075c0ec810100c2006a080cb95007e162c2ae87f3028503fe00a854e81bb002401a801c815700d400d4073808a1e1201fc03f006a2e540e981d90516034201fc105003a01cc06e805f015603fc01f8af11752419c5db403f820a007406e805f015601cc07f81ab00ba00fc0808579066e22d400f802115ea2bfc5748535161a2b94175878b0aa62be47838b10866f15e400e803f0202041403b86c71c9e409c19b82931dd22f1a19bc1050af204047748c188357007401f8101179a2c1c5d78c33003e16d2055c01d01ba017c039810115a606ac5e68c11160e2ebc00f80aa8357041406e81ab15a62e542df8101066e15dc77488b50ace177a19bc10500e6007401f8101178e18a419b4535960e2ba45788b1507a21d7a0d5c1ab003e2bb20d5c1050202007401f807301ba017c304833703562f341e580ab175d0cde6088aff003e0f8c83a41ab8aee0f4408081051dd104662aa839e81ff0f2c1f18c1081bb3dc4039c06b003a019c08c826900c2019401f8101035603fc03983e3165501ce08283e3160e2d9c5d786d3003e026c1f080dd18461b1c5578073169503fe030806500ce00fc08280ff160e2d9c5958baf0da62dba07fc06109b2133c2038b950b7e15a400a85910a9e01840328067007e041431480ff163e2c645708579003e01dc36386cd1c9e1de47a485a5166a154c31f8b3281ff019c08280ff0d8e393c7eb8b7681ff03fc57641ab86620074030833b00ce0a8c0328105172a2e845908bcd15ea2d642bc801f07c6419407f8bd50d921b1c36685bf0b223a2472787791eea3d245e18bdd0ece2f642a985a50c121894303869117c1046600e810100d604140d58119179906ae00e806100ce0404035810503561b4c08cc3e300c2046443141ab86620074030833b00ce0a8c080806b10c104165ca823d0f9e06ac564839d003a) (ReplayFast.packedGroup 6 0x7340e2847d0961468e14a82911a9d46868ad889aa33f151429d8654a33b231c2508992a33726642498992a22f105442e4b0b803e042c58549d59d8e2572467c9d5094a233a871c3650fe1404e8ad886a9eaf031408f41ef83de006c260812e9cb3396478f440b89a2102a78fc8ff093223b2761c28503cd30f684a8c3c9cb3126c2508a8e9777225c763886e944b106c4ffc41514d126760088bba819b0d640c880cd0296079a496c4f715d1192626086488e27004c004816c8d7f022c08e45d381da1b6a1c2c0b70ba61afa14cca41070a0dbc747838506de3a841c2865d144e1c4c55189cb056a1c4c1c285151d8617ac8cd8537122a272c4cf836514020d2414c491f851a00e4871438594820e145524903862e025a1c2caa30e26240c1c2809721be289c52e82c5060a17b415a822705fa2a6c0318d44870b240c5518713070a247c500429984da0a6452e491f857627bc88b49038e26272a459cedd0b0e3c7a389c9ff06de3a3c520919b0a6e42bc4ff851506de1a6432e899f0cbe240c48a901306a6289c1b2899d116624b448f8a83058a3d5c389499d94ba46745004903928e26744818a2506ca296c54187130dc639628cec2b104da0d1c0e8835f058a174438149ff93fe29028c3cb111cda2dfa4ffcaa5012e466c551918706aa0e04860832f070a27fc51380c50bda0a346d985bf0422177a8c3c537062a29741c2899f0a0a46745888949144e0d24278890506d6436c8c3519d8f521bcc7cc89048a6f145c1b68536a3373b5445051999cda1a0a8c3c6e115f542861628f569df3196485081e691cf0d5480948c5918a239a1f2c361230d0bae1758ef907c9195e2b68656a32f13dc0f64f139e26153a4cad16920e923164ca88c4818f031c8cac15103cd464e017808ca2d3005c00980fa9e2703fc00c80fa8c070d848b442fd86c6199c3018f1305f942d61a384eb216924560e781d1122946460bd813ca1e30b14183850506ce199c0bd82fd21e207ea617c513185d2d9e1969084853b0d4c1b5829c8997132c5b3518f8c9a2a528c6c3630c05341609c8d04a317143c5194069877601a2862c3eb14cd1a168628684a0b73ba482d801aa31310bc097833909b53b7e2ca8edea30f1bc438a8a829f370d841b48a5e9eaf09b41a286bc95070b141848f9a8d0b0d2434242d786120b5a4ffc53d1b5e27be4ff85cf13dd27fe54189fe9cc7398c7ab51858bf22e828c1c5bf230315a42ef517f86de3a828bec30905fd42e61af90b89cff39fc57d516b869e45aa89ac34722da39fc89a4647864a0a32166c647085e0b3216ac2c505a93f1e25f8fc68c8719c43218486886310c4324517b9966043c6ab515da2ba29728bcc017001a032a751ce450f423a8a879c64d09d204ec8794e59868e396448146038a02180a8bbc34916fd449e8b68e7315e13d8e01580ca8c0f14ec3034e6986da39a272cc1371cb13c561b68ea186a60e020d6c17503590c86893832095ff035457f49338b16153a064c03301923d8a35fd10f1d4224ca2e2c6ab0cb90a7e14f85c4827b0d8c3338f150f9d04ce099813d0d7d0c762b4831ca2eb39948b9c03522e3158c110431d805e088214ec26f1ce21e943778ea285370a7418e829aa26b050489a516f8b1a2fd28b6c34709d605040ef510b89e205048854e71869e13c43718e471ce13a8e1b48ea2a2d70c6c7398b7e970b0d845c24e71866e39c434150378dc6077a01ec03d206d0b4e372870f05a545a60bd850305fe43c40fb516784d61c6a8b2c36b06f9458e1469161806a3bca8afca5d154a45763338a9a9fbb041c62b40cda2ae3f7406651578022002406651458a0a0da40fb478b86d21e2a5a2c369168944ae01790e8a243054c84291228947128c482510786a23c12541c5d715053d362878f4ca06303e4818499582ee05cc4ca5105a2560a9a2a1c5490a8619ca0c5c42f031543f6288869c85f743c417d50cd8d1a0da428290cca1d3425410f468f9e5a0a0a301c6670d1d17fe2ff86030a9d17862a185e0a1b71e8486d85eb0d19436e1b081d11c8a1e845a282f701aa1c6c13582a885ef0d8c28288b505ee07da5e3c67b178d40e681c82a8a19f130c1f48be0a197015404745c581461712863c63f0b76195285dc42f09b53d5e28b8e611ead429637886df03593b3e17790951d9e1952842d095210942663c98682a12b15b417750938a7a3582847c3e9019942367968684892f391458144738a06125c239508b8ad23052140cea1050141d602e818a8d370dbc34d506786de1aac89746e986da1ba2832c5950cdd3ed61b68e6699c33ed46b88ce104923162830c4d3098a116a34dc6ab0d353f5e7da8c591a8e09246b846dd8b0e3f5a0d8c6dd036141162759044a0bf3c6c0048f0ca0b706047f050458272077a81cc60304720a8a143c35705ba0a1a7d9cfb314b90c6e1a7831aa06317f41534c6f847e31ba673c34f1cb1335e67382f519ad409e0a981c48b8f17742e3854ea04b1a7c04b4473884a11ca794c3690a0a3ca43465021898a2dba3fcc6050ff23af2143c28706813ffe100805d1c9505761ab815d018e079a7fcc7930f421f3a14bcd4519be0a5c6b14ff780560232561c251158609345684251957e2f041288bce9faf162434e4ecd9d9a3c6c1464fd58a1e10027dec227061636e27dcc02b011d)))) (q (q (ReplayFast.packedGroup 6 0x18c431786ab03160e5474c9034872b062c1ff83fd07f20c441ca905f17a21edc8f043958a3615320c5c35701aa1a7c271818b041a3bbc1bd836d072a3f5c8d988928317074c1bb818a8a9b075412884f9065e0cf410b8e6284a30d5c74c828c81eb194c3288f12819b033405185fd0c620d441bd82a106da09a47eb8e9717a2219a066c6f7019a028c14f85fd0d561a7c1a8837701aa3a5c5e8884b03a62f740f384c51ef5033607a80f103aa028c14f83ff07fa18c431786ab06a20c441bb8201178e39bc28d80cd019e2f4417184b91116196a066cbe1019a130425c848481e7153412840a381e6210c7e880a2858f3ac431a40a39086028c16380f310ea18cc106816120be44b45e891b090eb210c05182c701e621d243dc4e3142e438c4c2487582c2417c81a4857899a135c200484381461bde0b08a6a8dd3143c4f342c781e61ba20a7c00d058e053c87440f98b6e3fcc2c5915881e703e4051851b02c20c441878377235603cc25b850f10ea027482f80cb1cf23cdc5fc8e8722b103ce05180f90d560c3c07991ab092218d40b0869f0c1203542718abd019e2fd45e8885710de210c05b8cb1188e32f465c8caf049e15cc14980450ded03ce18883510146146c07c81610c6629ac8d580f31d9a018429684b7084e21ea535c0cf10eb2f448e747b7a39a223a225c42b1ff50ae6215819481f30c4407c427798ae357c1248d4481f303e428b80a30a36279c13b8377061e080489682b9089618cc25b847d08fe166c2ee82c985924712225c44b057346ac051418786ae03c40ea821705ba0ba40c38ee91e1619c48e942778a2e03e40ea851b06ee080415c84b708fa09dc20084d705c5112e28b83770402028c31a8f390a5a1004268887a857303e4187912d0c12112c3198d4b239246cc15c91cd10de0ab443a444b81f20c3c89680a302c203d407886090c6a033c5e887b70896352a3dbc51713ce109c7b78401090a47047f947b38f6e10343d9454d9586092c1278bea872b0d5c1888fd1206a3b3482f805d204d0a1e1ca854d0a8e19bc242418b86ae0b741738b6f03ce131483840a394d6028c02e8061031612447a38f1f0622072a0c5ca6b09c61aac34f80d51125028e051851b050e3f441b58e7906220c3c74384b903163c7c8f048cf986638fa143c0a306ae146c766820d1e3618cc8968bd1003a46844338fd706220ddc14384b9159a233c5e54a6b81f20db47338e41225a29ac28d84b90c12352a449c89310ae103444746b3944a473a079c0f30d66414a582c3950a9a151c337848e94d7289444548919132103444841ef86b230cc60681ee847709a431a8abd0475214e0238b148ceb10bc82640a38a361aac1a880a3160a39a406a869f0cea2c2c5e8884b89c6212c42188571302214c5fe887093032be4375879f1d8d215e42b8bfd1131210e4288bfd1085224e20d841513022ff4535484b9776404c8ad879d1096224c3628af897fb0da43f84b0b8622395c0a991a50a592c1605183110ac921de602848e8cb72f2c6078b05159a309c5858c248147028c720867506d6196c02f823b0b5a452232dc51b09722f4444588768147028c32d835106f60cb41b6836b203645a48ea456586a2159232dc0a306b215961bd832d0cb618d484585651ea6179a32dc5630b6e196c60a40a3861e028a0c5c50f00be2fe40318485091603e40c548cf8482093c6e740a3a3be143c28d84b90c12028c467840109a212140678bf917a2352c445d15b239a222a467c0a30c123a1c28d84b91a9646845fe8bd085730acc15c88ce8147477c28783510146433c20040a386ee028c33ac0350ce9352e6ae8c5f1b32352c0888045052609042bf86f6a3bf3c7c8ef91e18a3612e46ae8c5f1b1204441e5888ea3bf3c7c28d84b900c21e443cb83bd0a8a14ec32a8d5d18be36646a58d9b1b2a01141f185530f0947762b083aca3b70dac74849a99352438c4a951d98fe21f9a8ebcaa109262a6229ac4fd0a6946c67eb886697a346c45e851d582ce43a28e9c4310a9d0b7e1ac8c0d18660bba051c35903a601841c881e703da0b7c2628341014630ca24bc4ff0fe214741b483610ec2296424b88eaa3a305c477e487b85ce21ea75bcffb1d6d473e447840d112d47362528840a39700d4068487b9d4e21ea7fdc2c71ff5425e2b49096a09b0b1c8264abd8a762af27b7c58b1ede16dc329845f02c6470a376c4ff0dda07d243dc2e908c121ce4398b8510f546ae17391aaa39335746af8c571a8a09248d951c78212337a8e2c65108513c7e78f849b094a29c28e1c14f0035470626184d10ca6158422c501b8016002407d444ba0362102222c44b088946fe0e681cb028e065234ec3230d3946f624f840d14f546ee49a91b9881a24ea611c033184546de2b485e69aeb00b461180929a8f351c62c8d751ad6008c2f151b59ac235641f5898e821b04340818107188d3f7602d8cab805e0242086ccab021a312266fcfdd19bd3bf627f86ed03ed24464ae8efd016202b44884efd90ae02dc4214ba5805e3bf2171c2e3174904160278104a367232c25289baa363043c0888c4697a32f4462b4433877a151421951ad858e46b2240c4811f2d46be25084a514dd46b60a3812e90ef357465b8d991a96043c1498875081a21da8d5cea705d2117a8d4c35903a6469e6068340a34b) (q (ReplayFast.packedGroup 6 0x2b0e2ab843707d60e6a519c29107fa2cb24d4cbb105e60cf41998591135128261c88bb117d619f419e84d70cf60cfc2668333098a15bc76f854f1872164417989a9854a30d41498a0892ff15dc2bc8baa92db15542a98c068287012c1218291028515ae2b5872282cf059c897816c912b17442eb889492c715541e18f2a92a70d540f343b3877e0fac2ac83b300020e7a0a1c5790285233e286836d04012236174916088c7015c0168462803f007c1208fa29113011412080768f1316143c4487b84ca0e72425c419081e26fa421c05b0125207e1aa91969007200c446840d1129200e20d841514cd200620c841f11111fae1b68c2e8fcf05cc1b08efc8e4713cc2548e488ddb339c7b381f68dd32bec7b386b68d2f0c447338653812e0dbc358465186e61a5a320c5ad0c691106578864d0881171e1a381de8a63017c3f541fb86d207ea293c235046614ec84144cf84862c620f9c36103e5125e279852683130d1c0c44431859610c21fdc33b007e1724194828c850f0ad4889423b86b643920c3c3bf1eb103e62b985308147061c07c80a3061e0ddc08f811d1eae03bc11d901503a60b9c81082e28477047c7ab839d180218d20c3c0f901460d441878377023e0474074823b030e0a1c07c863107f50a1e051811d01de44b408f80f9050e125c8d943fb8ac6133c2db858b10ad061e05180f9023e08ec271830f023a03bc89680d506ee14dc14386ab0d3e061c1fd88c7092e18c42e3887a899f0b741428341099e279c05545c780e2315c6328c55081a0a4c4b14497959e09dc14282e3156e093c5c943fb8fe20d941b08369142108ee051811d01ca472c08f40f981f2028c11d86310bee17f414386ab1e0614dc10682371fae46cc10682371fae138c34f811d01aa061a11dc0a301f23d5c07c820d0476028c143880301f20864074881f07f612442db8f1f0a8e162c2c4850f1e8e43ec095848487f703e411d86330146200c27180e901de1fac06a8537050e1aac34f82190b6e061c43d83fb0dda125c0b8884a87f72464463807107f625fc636896c87f713f428e88430ec508ee051880301de035429b80f9050e1aac34f820d09c644b47eb823a81f303e431883fb04d20a84401456589fa3b0428e43ff88fa171a1fdc0f90bfa18c414380a30d561a7c29b811d01aa3bbc67084e3047746cc0c3416382c6034207cc0f90c66028c40180e501d203bc11d811e862732041ea8c9a8477472c11d81610ac90b7e46a849b13f903e605186350626162c40183fb07220394074853706a203e414386ab0d3e18241de811f06f6476c2b191cb006a058416f864b0caa19042718d4b233a10a451991bd0f26084c4f44313814614b440180e501d2035429b835101f20a1c355869f103e0dec1ae803523962dbc0b0814b1d3a138c00d8f4710021f9a109c34d0d01058e00b816681f3146c0518287100603e40b18633042a09a407280e901de3a4425c84b70a1e109c55e821282c703e42e4803f0146200c07280e9050e146c1a8816307ee0fec25c835106f60c4c199844c86270d4408f8b6706f5061e39189a912a20da48a741638972058c37484b682c714b40a784b70a1e109c71e85e70036194c0b1818681f3028c31a880301ca03a4143851b01f216b42d784b9096e143c21389e704263ce475b421393ce14b471e854f0ca2061c10991c281f318d440182870a360c4c1fd8f39096e158c07c431386a2028c31a880301ca03a407682870d56146c296881f06f60cb42b18c15210a00d475a8e9d0a1e2c1446780d0858f0d2c0f042878622028c163831310060ff41ff80e501d203b4355881f039a46fc1438c22903f047c051472389fa13fc4a9444584da1c8a189c2c70c62200c2228313054209a2222c31110060b1c1ff83f901460394074862f0a36207c1ab87371cce40d419683310666111427c8e6118463b3a222c33306620cb40ad8444903f200c05180e506a2399c08f832d2242472a401c11d0145200640f880309262002535c0110012034240fc499093e207a449c95d15f2246243bca490cce29c233ac1470ce91f9e439914f0fcd212e287858b0b1221da163c0a3062214dc08f811d013a03a416381cd237e1ba461142c78a360b1c0b08b0a858f12441a880a3023e0c441bd832d006a0474074835d013a14dc07e869f09c60344163884a9117222c6e0824118f9222e1258c6e90eb31cc6dd82451ba9212e01a80d5013a065c8ec8c23212a30f41d68545051608345fa884a858f028c08f811d013a0d44188837b065a00d406884e3092203a406a835d0a6e065c07e869f02b642541d5828b041a0b1c425487389fa13fc27d899a90971fc44a891b51a8e092c11f8c5481af035c87148438dc60cdc0548357051a0cd44304445888a0bba37bc87310a9196e06b8eca8147028c13991ce8c87133426b84068beb18c420244c98a1e121a205c4c90815171e03283bc8a9b16642a744299212129453c43959f9e1212139ccdf238e0444624418b8a9e09cc2e341879d4e118207ac53b077903361a581de81471aac05185fd07fa17dc2fa83ff019a062c0c3862f02c20d5c766805d01ea035434f825109c60cd410c8f130852190c2488892830f03341ab836d06f6028c1ff836d04021aac066862f031605842fb82510432061c1428bd10f65062e06680a30bfa) (ReplayFast.packedGroup 6 0x41920d5c67900a60f342c087891eee2b7a0cdc3f1009e046403e823d0af22afc19f87731c9e2b94556819b1db61dd43c381ab15be3d24559822b1596014c82b8acb00ba06ec2298adb0c7a154c19584c50cf23db45588e3f1dce1e243338909129a04dc09c864e845711f41fe8abf067a0ccc33c82a515ae0a4c51686671445066e1158f5f0526066c56541ab8cf619e40d58e6f159640fc56b433f8232013c03e8abf07e215e411e86290b46154c2298ada82330fc419f811907a201147704119867e393c3b986fd0d9a1be474483f10af201f411e867b02320ffc58284830aa62f6c1f1907c8233114c08c448387c616943148b18823325b41f185790b4a04643148bc4823315e42d280450046046420b8076867f0fc41f1807d0cf60ffc1f8833f090615bc022823d07e20cfc5be87731eaa2b946018b2707fa40045f9456f87e20cfc5be84830ef21b3401181111111120e4b6823d210d114e33d83fe867f2df402283f10af201f4131823d1eaa114c3148111067e0ba41738c4316a2154c01084558b4a3e74444433f808a3d545728b310ade0e3c2bc8faf0cfa135c19f84cd098a19e422a8c451dbe306c2bf801f00f62c3c1808c3f16861dcc76d878902ee2db402e84828aff1b1c76d8f770f1111560228f5515ca2cc4582867b0cbe3d242cd8b6d00c2120c587801f0d9a1de4586845489070114180809d187e3aac5a181230ef22d44366802100ed114e1f88ae5160a08f42bc80451f5e01f433d858f09063c0400f857f0b4e114c58686430cee0c0432b8b128cef19ec32b8c408c8715bc33e82e9041a179c62045a787e208f403e80450d6a120a2bfc045003e2cdc58b8629022201dc03d8021032e2d4c17383011b5a2d0c3b98edb0f1211940bb8b7500ba3ab2241cb050b1e1644572867b1652307c7a4811116c6120c3668779161a0ffc60e448380ba011400f80771602008404e9091168d115632b8c4288a718745a143ff85d2195a1f8c07d04c62e4a1dac6ff186908a633e867b072224ca0cdc3fd15ad03e61f8839e80fb0cac199837a809f08f433d867904ae0984027807d01f208a4832819b099a19e4269830d890e19c20cdcfc3061a41dc227845107922f945d5819b16c50c3618683c316c22e9c5f182f1178a2e9c19e867b066619e473782a5076a300a186c97f17ca2f245d58b6317e63dfc2aa8e4f0ee6168c33d86270c2630847888c1a845301f4027830d0451066e60e819b168d0c3612b826101f21334269805b061a12247e5833d06660a9426684d309122e3c5be8b81173e2d5c5bc8b9905e611ac1498a0a861b03e403e804f04c2095c11e8b7d17022e7c5ab8b7907aa18a42ba8f7f170e393c22787731736154c2d140f980ae0c3407c847d0e323f2c32140f9809e01f407c83df07aa2fda07cc25704c20c347ca807d047a2c142b8859107fe2eb45e58be7185a30a41798613052608ac37d8e4f0efe1dcc07c43ff809e0f7c03e43b58526283a186c04f00fa08a611483c907aa2fca114c02f0ade0eaa10ac56d0ca901f61328b92809f098412b8265047a114c727821517d62ec45e7804f16d208a4609807d1f8630e44d483fe84530854132845304ae40045d8407d842a099411e84531c9e09845f5825717622f3c0278b690cf619e41148b2d00960c3403e8571090630e2114c26504ae098410a8bcf14120e4411e84531c9e2fac5d8867d067a135c19f84cd066613141fe82a5186a15fc149822b04520bcc76f8c38845330d45fd8c25179e131426985690ada30c461b8459086e183c31a8a1e809f013c3a982f11eaa304c1148a33186908562298edb1c9e098412b823d0b4e41f43ba8e89042a1e342bc8ae5076a19dc02790551eaa2c8c5f68be708aa0ff45f246778cf6133433c84d316ba2c6c5b2872b16ea1d9c5b1848700a619dc7aa858f16d91d9e33e84d7067e133426283910b2a3b7c58285690ada2d845b58ac316e11cae5b282f30e562c2a1dacae50af20ed45ae8b1b0ece2dd41798f5f161708ac5b1829307fa2db23b3cfc31dfe2d8a1dac57920aa3d245f78fc31dfe2f9210ac23d04ae098422985a720fa1dd474483b50ae215e410a897e876b08f412b826108a6169c727867b0cf21d9c3c68ae516822c2c76d823d1c9e3d5433d8679076a19dc2c78eff18350ed623283b517152d0611e84531c9e3d541308b4116462fb41fe900117c92d0611e84531c9e3d5476d807d166e31141fe8eff183d1e3612b8b78842b095c1c8802f0cfa19ec26284d3160a153c5d3856d042a2ef45768b3d045e06cc091847d201d1d9e33d86790ece1e34585c5950907120c33b478d84ae2e2c0298b788ecf095c1308a4916f22e041798b9e8b4f2e8c5e085a717be0bcc524471988fa06e43c645a79c9e2f042d387751d123b6c33e84d7067e1334262871917963bfc5e483910b2a3b7c58285690ada2f145e98ac317b51c6676d8fc31dfe2f222d3cf7f16b619e42d38bdf0e322f2c23f867088a7098412b8265047a1ca43b98b0b179e2e8c5e085791f622f6c2b685a717be1c645e5844f178a3a2c2aa84350742114c0148b408e3315e47d88bdb0cfa1c645e285a90ece163c3088bd68b4f15e47d88bdb0b52169c2aa8bc5160a113c5e5872b163318445e4859117ad2c2e3b98265047a41f45c94b058cfa19ec1c7856f0a9d))) (q (q (ReplayFast.packedGroup 6 0x9e45d38243021e0a4c16040018ae61844177804f0aaa03cc2d087751d123dd403e872700020ffc83f81a280fb013c26b84cd098a134c03e400185de15cc30885550b421dd47448f75009e3d440008b97073a15a40d58af702022bca079c02f05de013c7e180f31e8a3a1c1f68b57148e2de417c8b9e81e7013c5cb839d15dd0236033839105de013c33e833d0cf60ccc6188bfb073a15a458481ab0a9e2f3c1f68bb10b2230d415282931425019e046806717262e1c0278e8707d6186c01785c907220bbc027867d0cf6131426980f30b22153c2b68103177a061c0cd8bac830f2ef402d84c509a63e4c59e84611ca1040e02d85790206090c1238bdb1782061c5e582158386024a0c3c2151585040e1f589b281e72ee45eb863504862702033c08d05de013c5688ad7158e186c1f58067200e1ddc3a180f315762afc26783fd155903ce7778abf155a0424210406795a215e42ba8abb15be019c74f408d811a2afc0468ac707d618342f585c9009e0cf419981030c6a286c4e082a520e603ca046c60d0bd61724177804f005e061c1808635218a154402d860d0bd60e4419e832b0666131413e808d05522c9c56e8143174d0236089809d1e1a023400d81451c7d09f62e4833d06560a3457e83ef04fa27c210ace8904290c0630685eb0b920bbc5e28635218908563ba9006830f18342e48bfb07d6061a0cdc459086e29ea0c3c5eb05de18d4533417980ae129a081c28f05262b7455d40ff80062e2a05ccef51111014633e91b6800b173c2e889f28007066c002804f0cfa19ec1f880030ac6161c07f854f001e411c110804d067a0cac146805107d6206a028c00f098a2f4c1808eef176a090456a81131fee395c786404d8cfa02e2001c19b009e000c1f583ed009a30c41ce8b08809b0fc40cd800307da0ce2001c2ef000609440268c31179e188c533404d800609441f8819b075e0bbc02782151dde05e47ba87290e5a3b6c3a1833f1dfe108430d8bb480070fc4027805100060e74584810302f22b8a001c0510c120fc40cd800505de013c1cd8c31179e2c240018b2d1dde2ec41208ad102262e92001c559009a042421081870e821cfc00184091d123b6c36a83b301be14cc15685d887370fc40288339875e135c266840302f300140278eef02f200d41cd8ba3049e0ce455d439b806a0014027824904862afc19cc055022602420bccaf704862bca081c3af09ae13340bc40518c120fc40cd83af05de013c26b84cd0206014419c8c31176215642c180f88673066c17783b08207066c3048103004e0fc4177804f0ad218bc1d88bcf1876043c19c8b2d1dde2ec219cc19b000a0bbc02784c50cf2134c120823f15a22fac1c18339073630dc2308b4d073e10f43968a7d0e861a8c21143b18aee155459d433f821e2df2081c04d02062d62128c67d2301066e1d7867d03362fec2b18251089e2ffa128c3f1060217240cd8bfb0ac6013c33e833d0cf60cac2c3854f001e087c146804f03362fec2b1867b0cfa161c2a7800f0442087c7778ba701fe001419e84c5178a090456381132326395c1284301875e085626b8f1c833700141778577042a2c9c0cd87390ef22f14177824d049e18a45f18ac7070625b42d042158aee0014177804f178a093412782430c522f8c5638ba7005e01541c18e9f12da302c2d087731db60ec43ae846508ce2d845fb81b90f1e40b20cdc04d1f5900160028b8680a33bbc2014005809e0cfc002830100a101f6613839d0dad01460288131000a4184177804f136a10e421e8c2a800b0144177804f000a066c03e821507fe10f44da4215809e0fb44de843d18820fc47ef8c3680fb0144002819b05de2cd44b1807d07fd066e33d8214800b014409882ef098a134c2308453099a19ec26b867d009e0bbc1d7856d0336013c33c80050907271c1dac9d30cce26c20cdc4a90fd226cc4db854f082626e42fb8400800b15b4177804f0cfa120c1ce85df0bce182413c819b162e2f7c0878004833719ec33c8f85033619b45e78bb10b1e0ed2241c67918623e146d64453886a00a42aa83a11d121dd44b143ff809e31041ce8b12873715542ad8c36867f0fac4e140f9804e03e2028c33f075e19f41cd83eb00a2158c1ff844f8bbe18b442b43ff8ac60bbc027867d0cf62f4c3f4854f0b1a161c5da86ff187d01461f683eb00a2114c5848853155501460278463089e2bac02883fe88a7013c227c39d172d0ffe58a8b0887e30ebc42b433f867e0e6e02789c2867f013c1f583ed03472d3c1ce8ae6808f068c8174021808e00840d28078860315b41804339807241aa180c04f0cf641fc830865485df0bbc753830117162adc1e28b8685df0bbc02a84cd0602135c20142ef809e00bc049832b06720e6c19f82ef00790e6e1808b87077e2e2a19fc3011d4e0cfc1e983bf181d0cfe5f983c717ed0c061808ea7170d0bbe2278f9303860bba180c3d5172608a62b1822880fb39f4576404f809e095403e420780463b4a0d5c67d0cf60e442a6419b8cf619e42cb866c809f013c5bc41198602047a027c04f07e215e408c807d067e1dcc76d877508a62b6c2a9819b159a06ac56583df15b608ac56f863d07222b3474482070cfa19ec1ff8b050a9e2b1c2b48387086e2b543b585cb07350ffe55f833d066616441528ad70526285a115c67b0cf2) (ReplayFast.packedGroup 6 0x17fe04e8033001d1776725832303d9012e0258f54820f33940838c688bb3137c28e400799ce001c19b400f801e39322e5c00f0fd5062e007818a83df003c0f745c3801e469a2dfc00f2351169e0078c228b47003c6ba45a1801e30ca2cdc00f20b516660078f068b1f003c2ff4583801e2dda07bc00f01ed16060078ee882bf003c0af457f801e17720acc00f02b1153e00790fa8a9b003c5af454b801e3c222a3c00f0a9d006e007801a8a832dcc81e401589c613f400a444189d21102084c0310751037e08480de899b39b445a430d8f3a1b140c4422b899a19e4269822b0619116e2f28f2508b5144e28989d90b9e276a289c5d70ba228e222cd12713050ede12d82a280a7161402983b6873714ec3364393884e12a422c439186de43f21c7c00f01823d2a19ecd1d18b2066467a40ab801e02ac00e427784ee0cf463082411a990cf6127824318a90ce6289839e8603142c34a427d898a1334294401981aa006212fc36b1cf100668d18296801f003c00c883083470d2c82240fb86d21ada00cc57f067100563608682801f0e6c0d18831001e13d40e980150002398200ac1a30a1220c2007c33d034620c4357827d001e0054145863a802b068c418833d0d5e025c2a3854104c616da007c01500320cf40d188310d5e437c750836d04be03ec04b838f001e047c130821484fb152c2a0800f003203442f3827d067a068c41886af071e025c31d8f330a9909f619e81a310621abc2a38541023e025c180863a84bf0e441c98ef68347160413e857f034617ac2c787fd0fba097c1b484910b05163e206880c8b07138c2b245818f66105420d87fc873f03ac1cf457f8d46068e19e81a3106d15f68cc868c8aeb0fb41f58cba867b0cf42ba83390c3e15de3158d60867b151c2a088070b620cf22bac54b0a82177a2b8c3150a49154601f855116f515be1a990c28aa318745c8454d97a21ef2299c6b121810e161a583848a4b0d541bd44d781d61b6a229c35b08a5129e4018413100111561b286e883470e441c985150345114e0628e64889f0e6467b443d861e025a211c2f91bf510861e28c6088130c4404b440386ce15921f8c36f225d0ec63b18e4715e1043e0878de08747141c243438f84be2032195c36b1dc90c0613385b684bf097c1e98391071e097c1e38d7884bf0c041c783f1047a10241d8825f080610846e4832b084618241d886310c660e8c7c78e0c88470fc4180838f08120ec4133809688430efc20443b38bf219ba195c3b3065636521d9c409071e0eca204c3911b110fc61c883f11b11100e1df8dda87e3151c2a085b707e10ffe1a98f8887e30e3c1d843b3878635ea1d8c3c9077e382a1d1c3bf1c1d0c061808391071e0e8c64083bf191d0e8e1c8838f07960f5c700439f86e2392a1cdc50913cd0cfe28f852109b50ce640685470a820cf42db880d067a0ce41c8832b0c1218c4319833f07ae0efc1328c5c867f08f419e8391071e35e46ac8d811afe0f2c2be85bd18b6097c6a4805305261e0c7aa433d87220e3c19e8d79079235f219ec3bf07aa362a19cc391071e361c1df8d928657151c2a085b086030f841c8838f07a60f1c63f41ab8356339a177c20904161af2161c13119cd09f61c883930a2e09f2160c6e50e8e10fa13ec0ed080509461a8838084930fbc6bf4229869e1b8c72382079ee20cda0d5ce731649068e2fc840083373c9c5924187911621d20a1c43d0745043e6f4846d1a59040e2df85c30551040602c8f908083010408383e300ed007e022801f1dea03ca07fc355218103e61a685d109c61a0a079c55901f102e605c8d1f08d6364205cc46908ce3492046c08d19ee10dc680408d887610e46c1407d88b643bc22e40738b3e2682033c4f30a49013e2df86070bbd01364e58aa30b3e29d2001c293143d000675380ff0002013c7434001800603fc114800105de013430d855100ce2f145d38143008a2c9c3c283fd1805019e00182ef000203fc114804d0c36081c744877516862de2026cbfb179e2ec4011855907d6044405c839e800703fc114800105de01345ff8c31004615540018bb517a601461248579022218a422a4003809a03fc0288c3f00022ffc011822918620bbc0278add1dde0a3c0018bd3165e0444314804100ee1b2c38682c280a3013407f822918620004027833d066617ac3088051176a2b740018bd30c6a0aa408880ef10c901460268bff01fe08a4618855500020bbc022878517a5013602680ff04520e4400082ef009e19ec1ce856904a201442ee81ab0b22019c1f68b09161e2bdc579855500e5019e07f8569035608a400082ef17f601f45e28ba7008a1dc2026c2ef009e26cc001c00301fe08a40008bcf17a609242b481ab1745000e07f82290722000433d824f048230c45d8825100a216642ee4001800600042b1822917e6013460b83eb10ae19f433d85871036153a026c00304522fcc2b182ef009e19f433d8679073a09440268b010c66306c1f68c211036153c2c48689183d00060018b8b009e019c046800115aa2b1c1ce856904a2040455581ab157e18242b980f315750006000807d172e04061c8804f0cfa19ec1ce856904a206ac2a786090ae216445878bd7177203ce1218b1e80fb0e4433e867b17fe300c2b485910a9d0006177804f0c2200045ff839d0ad2014457e81ab178a)) (q (ReplayFast.packedGroup 6 0x5940b580bf232d023612b878e80f7183430d8dec80f3079c0f48323097e080203bc4f51f1901d627984b480cb1aac26c40598aea32d2028c5750491012e21384a9091100e6564803908bd011e22483a517d101166b48c6b04823552021ce870729010601782688047154c08240218092026c35d401f803e369c7538d8507aa00846348023003e093c6d34023803e369c01187e90b51008e0218d911d4e36140108c690046007c6d385550ef21b340228cc1008233941fe8db11ace014403d8d52808b007c6d38ea715723612021cea71b0a0084634801f10a6369a010c045137608f402180211aa6016400f8da71d4e00bc6b3824d042a35dc6ce83832096040405c845f011a122c53640458042095c6a940438042354c12b80211d0e354a013c02d08c6006c09384888043007c6d380210486359a010cd670042364400f8da71d4e36142aa85728043359c00f8da70af23a9c6c2804519ca0ff40108db10086184c01340459d4e361400f84cf1b4d00860108dad1ace007c6d385791d4e36141fe8db10c263e943b98e4f0096009e58f8cc0804300bc00f8da70af23a9c6c28555004216943ba87731d12393c0798cc1004e364402182611ace35dc5728f7f19ca349408985ff1db2340c3938d9c8087007c6d38ea71b0a3f740898d67099e3392013cea71b0a007c6d385790aaa40ec010c01f0c36369a00fc021008a007c6348ea71b0a158c01790511b22009c6ce80471a06010c0e18383012616dc6da80550b0e2bb46728f5b1b61010e00f8c69004e367482c8d250042010c6a98d7705e22922023c01f18d2009c6ce90591a4a008402280431aa641b46bb82f1135a08fc6b34027803e31a402290511b222b1401080431aa63a9c6c2849100ca340c836907f008e36d4232848b0ab610dc3c48057024605e439a854f1d12009a032c01f18d201148288d910042010c6a98ea71b0a3bfc39a8e8920160fac1f68dad10f63302013c0271981011e6bb80431aa6007c634804520a236442c280211d4e361483f8db5086e011c1178d2480430084022c01f04ca31a2010cea71b0a158c82783bf1b21007e7538d8507ae010c6a98075004235dc7538d850086354c00f80791a06098c03280450a82156403b4079804241b46bb40779fbe36b2032c0431aa6019403ac2411acd01966d8801f004235dc0218d53008a41b46818fab0d8e393c125401f80ca34940108d770086354c0228ea71b0a008c83682631a0606646b3824100f21b243638e891c9e2bb41d08db51b6222347ef8cc1003e36b2032c0211aee010c6a980650ac6098c6b383a11b62161c2db40659b3a3ce46c880431f02354a010c0431aa601147538d850046091403a80210dfa1b3439c8b3f00f236740cf8d251e720442010c0431aa63a9c6c280230a6233940108d251696359a010c0431aa601141228ea71b0a008c298806b0042364408380770d8e1b546728f3900ca367404c8d030a8214bc3b48d668133010c6a980390246006c04c8d670522037a298c0211b22010c6a983fd1b62092e1d08d668043010c6a98245008a3a9c6c280230ea62bd4692828f04961cec367802100f201dc681819701fa00e409185310b022652298c06b020d092e02187b282233bfc6c840759d4e0f5c6c2404384b2010a010c3c50041010e021805f1d61010e8248075008635dc6348d67049614c43ee811d10762c840e2407598d204446b34043a09231a475c8d2500863a9c6c283d70fba14c468180290b1a01d43648e8915da3cfc6da47dda09231a42988d03034a06646bb8eb91a4914c68368ea71b0a35dc8248c690a62041c1eb87dd023a218a298d04918d235dc2988d670fba3a9c6c283d702222b623f4c6291acd1f761258d668f7b00ec7ec424f849e359a10ac23d049a08523d9ceff1aa5085610a8d768f2b00dc7ec477b8aba179a2b9d003165501ee309857302220f8c3f6877b0b4a364402187791a4a1b342ff807b1a06065c0d38fdb08fa3672025c23d04ae0a2c6b38d531e82012c67242e985d23bca0c8c00d001206423c7c02f20b91e360eb854f07f507962e7819a81930794064423b8e6e08ea0a1c02902851e0e1588782874301141d04179805a05e23c3c35322c90e4e27983928203096c08041fb8a0a07ea07cc6a701f11e161b987f88317160c0c54783869a3bb2171c00105c51dde1b08a828ee30dcc1a0413d858a04f23b5cb45052a1a3214bc2b51ca90a4e16291908033006414b8ce3052633723b3c1b7038612223aec5ed1e511d0e35187ce8e8312b4749473f89e60eac1c9472d815242d2395c50b22791ca616290f28c8712842ec46078e52190c3038d2a8c870be43218db88e53375c3218d308e331a84588470d84da1e5237fc51d1d0a0b1a087c0b9021d1bee6838d0904863452374c6670dd11be637c83cb07ae342a37ccc4f077e3132374c2c522f91b9605880af12451b5e44a88690b9e21b2065c0110012032a365c15b0e451ad60ba849b1df90dc60768fe083fb0dc407581fc8d2b0dac72046898936147233dc35509ea426c33d8e3e82bf392c7ff815e8d0713ec2ec46698cd619a42a3467d89361b6233dc8cf0bfe2b8233bc4fd09be1a8c3608af08cdb142c356836f0d31195685281f688e705d4239464385ea0bc46de46079a620bcc69443a184823d52013c0270741) (ReplayFast.packedGroup 6 0x19dc4c343bb9e3601741dd44d38ad20a32166c4d3059a0d02079c96101e622f216bc2c5026e0b5a390c5fd22091c7e20a88f28deb291437a8a988dfb158c2d846f5a2da2532210c3f508f10f461e886f50786108237acd8b07ba31721e8cd791afa0f4462d46d5864640ca368c1d721751b3e33c826f0ee11b361ad8e3e8d930b2c89946138c26264a363c89b0c9a2202361cf97099103ce09d80f2814f130c05344cb8972132a35dcf97091d102e20584c88be706142f946a5882a2a32327c4df09c22622321c18521c10eee1dd848a8c2719344ba45f382fe006a2dac6a7114516a635389a08b4b1a8c45245858d46268a1cac64d11ed07fe184872881e3454c19681ff030603c42cd8395226516062508a908af31a9455044639cb22a6a099c13308c515d618a8f3a8ae72a7c8648a54892f09bc24b429b844e0a6a2acc057032915564c089fa8aa70d4c7344541913e14e6540841114e114c62578066818f0d6c063452f9e5a1db2275ce6d15e10a46355829089cf28fc3268a8e897b1aac89d44bb89fe266224bc6050f0a097a246c74f1d8d11ee7b3914c88eb3b1c4fe443f8bfa10fc31c446f8c7a17cc3bf846e8893155c082c64f0f021122010c1050041001e082800682670414099446f820a1d62231c1050a711126082875a887f1e1c74a825f04ba45ba21bc36102e604e437643f38d462a821f2c6a30d4e2a7a1d0c1311e1d0e3672c84b31ab90e2e4fe838993022a021c3c6a715390bde1f28ec8849f012406c86e31c8e093a148c3731d41093e082834f09e2339c0f08b7f02420094368424d86d2074472287a105ee1c6a01cc21b214e00e210ac6af01fd081e1c79194820b093408285d3042905e63708793040d04163f28105069e04140bc84e509fe0e2c1c681cf049e1c843ce8b25020a05e427284ff07160e340e784bd0dd607841f78818849b093441a42858922132a126c17909fa093c08284e5071a0e2c0e787210f3a0934375834f066e3dc440c424f849e05e43538832849f05e4351869b10690936082817909ca073c1c6838b09fa12f2124c427231507a62168c18820b041441781e90fad09161dd84c883d307a4122824915a6208a124c1e9093e202a122c7cb094a202a0f4c1e902f2138c35184fd070e0e341c5901d1d4e2e0a121c17103f507a641a817903d213fc27181d1071a0e2c80e86a70d3620ca0f4c1e90fca174c3dd422f86de1aac74741e983d205e210ac1790f7607a620a881882bf0d541b6815e81eb016c07a848c82f30414417416b844e0bb2082c16b09d20414357880b1066103c40c4105901635bc295849103d2085427a81790a561244117881d0cda1a6c32f8449020a1ed428183f2845f085427a81790a5612442078411106a19b41b7869b0cbe1ee42c987e30a06041210ac2151056204c207869b104d07a60b58435042a10da0bcc1cf0fa6104423a416b82d6208c41a86ad09e63e2a082c38d071204120b5c2151052090c117817903d2208c569880b08c61f940b587ca848705e43eb422f82f209220f4c2150a0214143ea867b0fc105e612181790d0e208c11784f3095e3e1c0e7838d07161a7c35784f1069e07a2121c179042a233c0b8882310521fdc24b8501048a1a7c36187a70f9d05e60e78215101620a43e5846f0a0205e43f288cf02e213c41484215842a14dc142421587420854256843f049a0e8412784ef042a12b425487c70fbe11ec412850506d2090c0b987f4887f0e8412784ef039e0854254838d071610fc3ef847b104a14143ab86e119cd11ee10a84a9095a1f1c1c4866d08fe11ec3fa81731a3d10fe1d0824f09de08542568491070e0e3421f874b0dd61f2c3f983a087e714dc3ed424f87420854254881109d60e1c248838d095a093c3e243a187422062142c2850f750e86142850707e61eb41d084f50b6a1ee21f9c2150952124428387d709ea42747f890e70a5202a4098869f0d5e0fcc3ff840f10410fce1c3838d0716139c21f87490e8e1cf43cc83f30b9e3b1c3f7428581fa0a1422487fb07422012224c411083a2052142c21509521124256849109761f0c14287090fa112ee10a84a9089212b424884110f8a0a1438487d2889311244084215a23e43fc40c852f0a563f4c35786ad0976103c29b87d1039e1ffc40787d9069e141410a452f90320e842978411226e2012297c819074244dc3dc422f845e1f9226cc6ad0a5512ee29586af106511d60e781d10f5a14dc3e64291871a0e24148404b8a0e012a238c46b116911be4148463893a1f2a082c10520f5112620887fe886f208c41485010d0e0e1c1c68389071619c43fb866708de1d343a2871f087e073c60481310fae41e477d42c18d0e0b021d2c3a9074e002407a43a1881e105c3d84395828a166a160c6710cce007a148c1050e9a11c2142c4f1070e0e34127c13905821fca126c1390f95092e3578ea0849319ec3eb4245871a0e243338474848707441c6838b097a1bd40fb422f8a0a20d210ac38d071613a40f4c7570f2620cc5bf8818833f173c59241798a0605ae0b587510dea03ea0b5c38d071205d42384111850a0b8a083ce450f421daa082c38b071a1c7a079c4a115e211043ce84bb0e4a190a06fca71093e2a3a05fc0610f2101664f589d9224e2472028c05100b102e68c78a408137451c5a240998036))))) (q (q (q (ReplayFast.packedGroup 6 0x138408280fb0a6e249c4a281ef123103ee082853709c221cc07d820485ef29643f3899a840b08144d140fb85ee19f43b08e450f421d0c07d897c85ef295c4cc8ec91c8a05e2102ca2d154207be1b286b48347391c07c4105820a04043c74105820223cc082878903dd04160f78203020a28940808896820b13f408281ef06d6040428d8e8f0d3e1fcc27184a1131e14742058760820b040408281ef05ee2a32082c1ef0346041410285fd1d3640c431c83271d724592082c6a30209068e0f7810103460ce4109ca25112d068e34f810583de0404271836b131e1e9c3cf8429059e27cc1a68817127629340d190db02e61e4c7988b250426199433185570b9a04123d3c29d12751e7e37182848f130bdc0808a8c8853138c49d8afb147504060f782030202231c08084290f0d1bae37184a4885310a417b81ee885310a4080876c885310a40808786894b235457c88b688531acc0f7810109fe129421487631c8e3b1c46b835308a639c445c44a5894a1dac46a46cf8d461f82335c5d712b5040608086b28c5f10344c244cb81c6039c00d440b8f4222d432f868d0bd639148a28171168a035426542a991261bac3cf89d4841f046c08e83e90f110496015809282030aa408081ef06d61494747851b0d621fcc092830f01de3af430282ab0cd63a1c84084b9081504960f782a90202146c1b58e8f0d62149418b80ef04aa0aaa081c06b023902661b58e8f0d620d540e9826f018a1e9c36787d10206254c092820f01ce0262080c1ef06d60aa429280ef0bfa3f1c08e82a702023fc2229c26f0f4e1f441b585251d1e114c12a862f04bd1fd61aa881f1e320e3a3d3c0c50f4d1fce1b585250fdf0d540b0881f1e320c5c583838e8e4303bc39047eb8ec239147648a608f871d843b18e450dc63b243e1442989c210a428e4179869e05e23c2c17306c21e123f4c7610ec639143718ec915f628c225ec41314050bde28884bc855307bc1b582a90d3e1a8c86083510fd21f842d485110d32197c17b47e98d3e437c3f442a983de1fac1b580ef1d7a181415582a9064e3c147dd811c8fdb02a43d347eb83de146c3f586b121be14f46d785cf0bae280a3f5c1ef0ed61fa61b580ef0bfa45543eec11b023a1e2601580d08ed70dac137913e8dcf08bc4d085cf12fa25d41a481ff16fe264c3cd892d103e1c14888895c8ad30ad47de42ed91d20b1447041ef8ad207bc176869b0ead15a60f7876b05db07bc2b482ed0b4b1a6c37342ed83de0bb42b484150d3616d22b4c789151a07bc17684150b490bb60f782ed0ad21b9e3538a888ad30bb43c4856885032be405b828085070d342eb8af9016e1b9c382828285db07bc3ee82ed0fcb14dc2d447e38d4e280a176c1ef0f121f743f085110d3e0dbc34c865f0eb60bdc1a884ff0d3e1a9c5308ec902e61bc41be8715060a0c3c1768227139d0bde27f86a714c20bdc52147e18d4e2a9a3efc69b0ed91f760f7869b0fad1f6e18282ec8faf10343ac47d186aa031448f895286170c2c0b547b7855a39521b3c36721411ed605880af12411e2635181ee8ad31a6c54641ef8d6607bc4798537131e138c3da87e7149907be2b484a70ad207bc34d86e883df15a40f78415069a175c3db80148ad31e2420687d703de14dc252c4e1069a3b1c2eb8e47002a0a1425241ef8d66104c2b48a2b0ad21f442b4853712d614dc20684e106d20a14114892703de27a22b4c5690f1107be062892d03dd15a62b487d9881a27a22b4c569081a1f5e34d8a788b971a6c4a64569881a13841b387d7018a24b44a9811b023e00b40f780e10b9507be3be8953023e00b408d805501aa1a1c3f880e50ad2003c0f747d78fae14dc252840d126a138411482848faf13f420684e10a3a1d8c11489348fab3b1c4eb47d39d8e257a3dccec712b51de627084ff03e21de476487b9033e24923e8c69b14591f3649887e7117112964c284a5118d1f2e1a7834912191f1e39986b08f8b29ac08a47c392622be44f247bb909a2be443646e58dca214405b88708f7325a43f38a0c8efb46bc3be47b5894a29a23d9c6a1230d1ba635288908d07075c8c44207801a081a014c0291f050b5e1a382d6887f1abc21f42c189261a0a123c4650581008e12380228ab70d8c37441438ab6050a3d8c26520a11eb618785e48f4f3f44137836b07f60b8a374c1770dd1005635180148f1f29a420c8a888f13104c2068a768f0f104c483428589fe1e943778763116a1a348a28b450a3a197c2f5817101aa0a123c2c1370dd91e0609080208efb1df4476477f8bae36ba3bcc8ab033e236a3bac11b023e03a404945dd8b9e2812053ce4b065e029c2ee44858b1612123b9d19304ed1dc641f88850fce216a201c5ed08051db635189088ed71a8c51647698d46274a216c42d091516be2d785468eb71a9c4834747862a1d1a3acc6a314f112862508a7a8eaf1a9c51547538d4e2a5a3a8c6a7139d1d3e18a82688e9b05640e6474b857e0acc515454b866a04bc2a54749856e273a2ddc53f0b751d1e1889172885b10b4337474592d61f9c508473d9d221cf42c582688e7b1bf4134473b84d21ce62b18fea8e6b45cc14641a98772161c7ea41938326312c62c81a918bd1ca629d9016859b1354166410386d609bc1a98e8109a6040c2ef467797aa032c7dc40f381e625922b4c96f1306) (q (ReplayFast.packedGroup 6 0x1bcc04d8336840b439c458856f11ea42cc14e88c0809f241c0278204845b14dc45342058a6e231a027c04f0d3e081487380fd045a22dc12ec5050b9e0d3c0cf819b0f661e4c3ce80b50f8239143629145168a1e04673422d809e1a7c10285cf21ce15bc45c88df033e066c1b287930f3a02a472286c519ce046c06a81f90a0624047e988f90282238c10688eb119a44b414b4205a1ce15bc85988c712120a7445b404f8ade437c48380970b9e013c35088df1d1a23ac11e82b5044e3dac6a2404f9ad236bc02786171b65001e0908006840345143c08b448133026407585a502ef03ac0bb81fd8d36129a0bbc53709c6041404c8a81093629343f3898e82eb05dc0ba897683df07bc494813b126d07be09b8139146d03ae27180ea835b1c442ad41918f4206b20b5c247149903ae0c8809901d605aa0f0c275003503ae07587610f422a340d6c7cf1499064604c86a3151905ae08280991501058e01981628133040c0c88099082a14dc2da41038322040c0b580990b520264082838702ea126c27f835506de1a7c28a865d0d321d5c1bf865f06ca0c14239865507421d4a0b5c103032205ac0828099070e1a7c3f185a9082619743ab83650d6e1bbc3718af9129505ae1a9810501320e1c1b7869f09c216a40ba841306fa0c140d686ef0de21c540f0830f0ea2298428a865d0d3228ac32f816a83c31b8c4a58afb148506b634f86b706ca19743ab41918d36040a0afc6a31299040e3eb809881e71bcc3d4918c81d713ec34440e186be0bfa04cc4150206026407980eb02be126c082851b01c21a6c0b0853d0966365c29b86d681c303ac0af849b09f60414070869b09c214743b186e308261eea070c51903aa0d441b7867909ae1b6c79a8fff01c206442e18ba9053e07f20afc1050a6e227a079c09901e6057c270849b09f614743b18e471d8e12f20afc69b01d503ce081809901d6138408280f302c2266472c84ff035903ce34d80f28207026408180eb020a146c0f085190d36057c29e8e590966365c2e986d683c303ac18c835501d61384082851b045e14f40f084fb093614743b18e4703de3c1430280ef054e08c418b87f504ba12cc30587eb0f7107be117841309c213ec24d851d0ec6391c3dc81ef0fa9078608280eb097608bc11684e1035b0e2c28e41038132138408280eb0d3603cc24d84fb0a3a1d8c72386e30206104c4a5410395f6144c59240f38826040a04cc09906ae03ac33c810506de03cc0d681e10a321b6c0ae8f351ffe26740078ec30b7d0786270889f093613ec28e87611c8a078437b9107061e125a0f0c1ef10b906b61b78357018a149417381e681e703ac08280f3035a304408280eb01e61a6c0d684e1113e126c27d851d0ec6391c47d820d03c107f62a18ba083c3078428c836f035e3ffc3b941e190ca067c42241af8dba158c2d941ad89c2227c24d83ff03f903ce29b80eb220603cc270849b09f614743b18e47035a0c3448c819f134106b61ff80ea81e714dc07581050d3606bc4cc409981d6146c07981ad03c20264608849b09c217140fec4130ee102661ff809883c306b407581e109c213ec24d851d0ec6391c371829103f9078607584d707fe138424d81e10fce104c53041ad81d604141cf40f381d6041410282f70632138424d84fb0a3a1d9436f835306de149410080c515d20c140f384f7026206b437380f2840b041407582f7071a08120fec1fd10fe067c423438d820a03ac17b83ff061a14dc0f0c4e1093613ec28e87631c8e1b8c1c681e0861b138424d84fb0a3a1d8c72387611c8a07bc3bc42f78a36227c1868ae909ee0bda186c3ff035e14dc4cb891312e20c341c641af89fe06ba1cfd103113d0c6634d900885ef118c25985e509ce366a102c4e109f6126c28e87631c8e1b8c0fe8847033e1a6c43f41fd8312213a0f0c91715f625ca075c0eb03c2105445241e181d6105408285410936150427084fd0a3a1d843d087cf110d03ae07581e103fa14dc08283550a3614cc10241ad893606b2102c4e1040908061b680c515d2254c25f85251ffe3db410041fd81d614dc082841309c229841b181fd0936199c29a41fd89c2265c80887e683c314dc075810503fa0bdc43989a309c2126c28e87630dc61ad40f787cd0f861fa418c87450fda078217bc413153d07f6082887301d60bdc0fe438d8f962dfa17bc4e10852126c28e87610f421f3c209897a83fb07f4116c413202106be0d78ec91c8a104c0bc894283fb266427087e7035f104c52a41038aaa250a07dc5f70c7103ae08280fb045a040c075839f03fa12fc7f88e8302460e3c02b811c82070dac292830508a6138443982f7093614743b087630eca391472386df071a1f4c0ba8b03035e0354081438d89c2123217bc873071a1d8c723845308e908b607d81050a6e138428d82f7093608b410284e110e6126c28e87631c8e123621489d4845b24b4259818f045a348217bc87309c20bdc1c5838d89c23c7c28e438b8ec6391c23a42f790e6146c4968463071a14743b082f71446041c4cc40fb81f604141c58537129a21cc270876b128a126c214851d091a242a1c5c53701f60414439838b0cfa12843b18e470ed61f0c3e944a18cfa1d8c3718af90ec21e8427084290f9e1dac4aa438b820a1dac1c5442986d21ad217bc58105ed102e3e7897c81f7) (ReplayFast.packedGroup 6 0xe261ee8d7a86bb1194338801f05070a0c4844359894a23ca0f0c1e12071077e1a584e503bd0aa62168486849b0264126876d0d361d6a109c2130a3909360c080630132093446388e91f6e2422126c69b0132018c23280490302138c463836511d205ec77e8213a022104c4794107932203e44ac41038ec6391c4d080f912b904062fc840480c7040403183510302041c3598103062212c41ff84e310e60fcc1bd832d06ba26644a288610dde1d8c0fb81f90a3a05c406a84910396046c0e4807f017a169a083c10100c6040c2a084090d3e27f423183891289040e031809911fd04060c080630a36040434b810314fe0d6434f917f0af1040e08188fe820301240c080630202041c109841313f609b44c08943224602a415441078206104c47e41018092018c080810704271a7c1f883e4820f29fc4f684bf014602a489189388203018c1c38358814739743cd87050f05018e1098101009206041c780a30d66102403181010622102434f906701760934503892102f2041c6ab878b13c5093613684a713023b1c1a68793049a24ba253c9810b950aa6763834d0bae1a3a051c4d702020c4488b84090552018e33a80a3010a01fc04580628553040405d82a888eb391c1424213820a11d40828311094e0d441c7821320ce02ec733832d09c624ec546886105090e3e0828f3d0a36145a05dc67502a6448c05d80c1071e17cc03f81c48a5f1a8c53145198d462a620abc08502ad145e358840889ef17fc0e544d78d36161225fc26d056214bc07c435982ee23ba031c06306b112f62068a78897729ec24f8a68800f0d3c27f87f11dfa1474742800689631cdc35944a78302263a250ca99093e29e224ec17711f901de2e8834d00ed126e8cf9068892f2a5c24f8a76891b05dc47f44639cce0cb4188809706a2118c89044758d3e1022024ca17081a2872003c049000e077a22eca230ce2007c5168667141d060629b81808853199c5174181885206044404429830211721bac6a3148906060c0806506ea399a032c1810ba6060404c8841013201942144473855e0adc50141819f6a06021b8c49312810c8e3338886830314dc0c0420781d61db20c0c0eb02fb1c7c42040a781da145c2c98371064605f40c0838f040e029c2cd44638116028a107c5eb041e101a22ec415147510a620f841511e10f9e4fb849f13d10cde44e87cf110509ee0e88361170a1bbc37186bd04f60cda1d0c4ab0e990e7e2fd8638871b0d5477c438b8d5617ec32883731f120c9c8758e9f054909fe846827e86ff1ac414c42db95e219340a082da85f70b141138b8502f60bea189c31306fb0f4c1ef83e11905068667d8ced0342312a14ac29515350d66105801a863b03bc2c782a68637162c202431989620722034c18b0b061902031c67500c601fc2a74063817a19d42f9806300d2153a186c08b06390bfe0e2808b22550bf6255824885ef0d9c3d242e19452297c11389cc853f2a94338915d003d0a5624e8a7485230a540428290822b0454105829781d2006a14ac59306e20cbc0be81810b32153c87c429186e203b40be81810a9e0452138c26b0549055e03f801a80d303a40344147828e055c00d41e98cd207a2105c27121f10826104820b0e350a0e33388e885030d241a788ac83e7390c0f9425d8a9e02d6017811e80ef17b42be404f858a43c414a82fc8017013c482800b087e23cc03b8709016908566b786490b0508163578f14816b1abc05a82051e2a231a102c505116e2374420831b1ece196a05ac69b121101de3578f15118e1abc79d8ea11ade02d406180a90e1201dc72f835d0a0a097421e88b7066e1b8472281f901aa04744218fc0816b047c08d8055215101de2b78908801723cc46a8905009e002c03b80b50406231a05ac00b042a1abc45b8af90dc239145a280d50a1217f420386390c6e0f9c3bd4077920a013c05a800b91e6002c38488d5108222dc46e834b0bae09b4157828080171abc79d800b00ee3f341c0836d118d01de03b800b0d5e081479d830f0d5e0a0a102c4f50cf614a445f8507048e230a005c077040a1c241b48505001603540fc86eb0ddd002e08d87dd023a29ac0058092840b3cec357830f0e120a0a03bc07705221a6c10242918d3622e203bc07712110a0e72f825d8bca05a445b88e1072a34040a088f6845b18dc31c8bf10a59081646b88df04da0a0a100c4f308b903ce0798b8483db3aa475d863a816b1cac48440b186b22dbc0a5838f03d902be30b8da2813f0b848b1409b9aba357c1ec8d58809f2414479804f0a7a02c4483869f009e14f42e7809b015e13d484e83550cf62f84054809f040a02d410042058d3e1ab4484836b04023b1c3c98ea3118d080620b883c815f173c05740b5869a3b1c3cd8705221e237204dc69f0d5a026c484867b0b9e235476387930f42231c6b086170d19026e102809b11520d3476387930f4202d44559129045902d61b590b3114e436c457409b8b9e067c4c0819b016a1e4c3ce8e450d8a339c100809b0a6e22ea100c7bf01fa0a3c85982011175081646b8981117102c6483825d0b9e15da057c0cf1976081405880af115109765d9877f11a5081641c80b71079013e4798907009e105c420409ba2d60972027c56f21ce013c47888f511621a8410288d9013614dc460409b8d4244a43d287a90dc6))) (q (q (ReplayFast.packedGroup 6 0xd145278ec70bae0b143c9857d1c8a1c6c2f5826b04da28841b59131217e0a9406a80e70486081a083c0210926127c26f80f9019a08bc03c80070942261451a819101bd033601080cd0922001c08383150116450c35f84f70399041e0f58a6e81f3008424b8413097503360668021093e449c49a40cd8042001c51e849f14690086010869b000e00841b780cd0ae20e32066c079020e0c5404580f9069a138c09081a31282293c10983610199068e578879d0d8a45b41b84121934210640fe40f989c601e400380f8820f001c03c81fb09c6041c27f81a309c60482083c34d09c6268448c8107132625442e881410f32193415d870f05b209fa0fdc4e301f303e44ba40cd8262129a010c02103f609141a2823903a20d54161836905aa293453d82c515e21e4c38d80cd22621c8216ac5d700290b0e25e8a8c848b001c51d840d146908e603c862f131d084e27f83dd0a3907ee16f84ff0426022c18a84e3047207ec28e912707e21d8c0b886e3058607120fdc2df0472084c27186bf01aa0d142f486810f321c3c3c98e45125e09144a681fb05ea0b5211cc23905bf084c03c800712ea01e448c899305832bc43ce86c50e5a450a122c5e9129a1334340421380f2084c12284e3058213fc0e881210a3a449c3b18a4f14420d9c54c42c186d60d1427f81210a3a449c3b08a4f21b62a62090c3450bd224bc48d81211cf61a02122c079042608e6003892b016e28ea010c0070a36008435890af07190086003851b0d6208e412285e501fa36dc01085e8848b138c07c42398a361ac485780790427001c48c8975069625447f182db132502de27f84e1016e1bfa0d1c51d224e1d8c0d18a9681f313fc52186c101f107f622c890e804313fc271851d0ec61b8c37a916d00422a5a0f5caaf2056427c1be4121868a04820efc7d913e5065624c8a6e82d705ac54640b381663b1a0c8c47515e1048618382d4820f001c07c8681020e19344b940b38bae1e4c0ad8014804313fc272851d08061d8472291450ec61b8c272834b03be0b1c05981211c8a07441b482090041060e0c2824483031b840adce450f4211c48a2414f800e2772081d09f07a101e603c853703f9029e75781ea80f314dc0a780a715a601e2053c537014e040c0c08415048e277a081c871082a27d2053c0a70206056c8a6841503221b82081c6a50a6e2292053c94d02061e9472380a6830314dc437415b8a6e22940c08537109e221c0e785370f9e1e941b38143840621f2078c6e51131033650e826d13e5029e49d8ec7124101e603c80a703f901e605380791136033453d876f13ed033603c8203014e226c20a8a1880f3029c066814302b615040c180f102a200d403c415b8302056c20a8af103221e4a0adc88709d61f3a0a1c6e9014f029c066c537019a050c44d841f05bd050e55481810a6e15041d882c0819b2aa40ad81430a6e03340ca85410426091c4f04213a29a1b843d087cf149d065654889f909f6475c8a840cd840606040ad81cf028614dc43c889f019a21aa0adc941028714dc0a1818122da1b8c3b182c1029f2aa42a041439552137c29b894d09fa0d6428e87610f421504081c7cf125d0126024894c819b227444182f7066d0126333892e800f03340248007059e06041ae82cf000e12fa024c6d300c9001e167821300920d9403280cd02b6018c232818106a20c44003849109c6040c25381c9011601fc0a781948207033416780650426018c0248ad30962040c497884f1f6e107c2e5894a820711ec177400789c601941888351019a084c024836502b63bf40b8800705fe035e196837a800f0b3c1098063009201940668ad3086a065c1b28efd02f6035c08187af000d033616782130302018c27d80cd0c9e11948cd851d0ec21e84032840b1e7a268a066c2cf0426018c0a182cf00ca138c109804906ca033403184650a363bf40b8817b0632054c497410386ca3bf406b817b1091033616780650426018c2328181019a466c36c87610f4213ec205840913461aac08140cd859e084c031814304720b3c109804906ca1394031846500ca146c36c8efd0ec605c437180cd02620c6211cc2cf042601241b284e500c6119411c8efd02f6278a18cc311063111ee23d8b8c897f06044ae44b190de10544f944a7839a071424891d088df17744fa43f189fe14743b08e451dfa45141b08a508207138c081851c86e3252c209893a86bb24644c0898e804345140108b4486b30dc44a24239847227f2177c981112d0b7e34d8a968473124c4fb4213a21a0192103ce8707e208e20a1c499092629ba014c12102861cbc014406580ca0b3c12686b32206081c1ae810511fe081e253817680cb0b3c12682130b8a081c10982cf049a171408282ef0132019416f88f31302058445b4065820a019443982ef09c614743b186e302c202641ac42ef84260b3c12685c504260264167824d051e019430481051cb2138c463887303a21474484876306d2391c2b285350af623541a680150d020bbc2e6855708dd129e34f82cf223a093224ec36906c223aa109c0990eb6138c032849d04261d8c72387611c8a129c5c288e51d8e2342253c8c11d8e22ea24ec099020a23bc209849c842713ec0828212890f0d7447f44638d4e252a216c6a714c10fc62cb848a87cb3ea408e43dda06e1d8a1c7c3cb1c3d) (ReplayFast.packedGroup 6 0x2e2026c00700990b6e00388c485b3001c48a42d5800e3e6a169c00713dd0b460038fb2858f001c52942c3800e259a156c00710590a7e0038a848533001c54d4297800e25e2142c00712090a0e00389a48503001c4a7427f800e273213dc007137d093600389c8848b001c4db4243800e251a11dc007152508e60038a5a845f001c5514229800e2a1a10ec00714e5084e0038a14841716ec73b41fd9236273c4e1916b10cd07ee85e86b080eb142c29580750a5107d604e81131ec5011e8c18e64802300441f4804683d7016c1de41e9800e252206cc0fd01b107861fb847883bf02140c4c54f023d06066338da51b360bac6a8417d86260df41c483d71c1505e60038a7482a3001c1bf409b8c661cd2011cd571a8a346c6af809b0046359206cc0d909ea036c86b854081b7036c06c8355217a05140a8909d226213d40bc8bd922ae0dac0f0417981b6036485e8fd10382447a0bbc007053d057e00389ca82b7001c52e4133800e2802082c007133d036e06c913901b6220408287091485041620b8a3a81f33fe434040eb800e290206dc0db0cf6036206dc0eb0e12036a075c0db000e0d542328f89053d037e003915e81b7036c06c8a2b15a6288488d90bd026228b435084250882125450b40db81b2036c4d0834901be14043d9898e81bf446c4d140db81b6036406f80e19512104453b40dfa236037c5e1911b15a62a6206fc50301be105c54640db81b2036c42a885b15a6446c42c885f0a02037e38c86a109d5036e43e80d92236140c1a488a3114a1ecc44b40d9816e034e0038ed4819b001c51340bd800e2a5205bc0071141018e0038298802b2a94003c063017a018c00a817d00c6001c35940b3a1721e4a024c0491289019619188a480c71acc34f806500c6033406980cd0d9e02cc34f836f1d1e42bc06680b70eb6118c288842d03121a6416283090dc2197c38887770b520ce479a875702e20382066c69b0d3e03348578065020a0fca066c0b300ca1a7c031869b06e9018e88e806281674094167831701660c14167869f0d9e10b41b782c522fe3a3c23180b7226a1d4c2558038816f01941c340b3819a0414066869b0d3e14bc1628769060a0b3c27180b302be0d1c7539135016e146409884ab0072117c86f856d0cae0e0c29385450b6e09da059c69f059e02ca066c0650d360fca05bc2d30b8d01e61a480cc80cb01943678baf00f203ac03280b70eb6118c3ab80d309ca11543f240d38d4e290a066c2ad019901e635380650d9e019429b8a2b0d3e0dbc89790af00ca290c3a885a900f210b2066c26d06be0b1418387030cfe0c8203cc30701b1019606d869f21be01e405b869f00ca057c3b6852f012e42bc204830506ea0b1489a8519019a1d62032c0b701b6119434f839f01a60c0c32f85890ce618fc06f818f116e231c46a806509f623a41a382c506c205ec30186ed04f60b4469740dfa15e0e2a06dc69f01be01e406d40df881203aa06dc7df0d361a7c04b8305215e11941ba852f0ed214dc2c2845d01b30d9417d40b7816e1b3c34f88e6816f1a7c11780df012e1db41888315016705dc1c6406580ca238200ac0bd000e23cc00380bd0f0e1a6c0038181002a0dac05981df000e146c35880ff016d02ce0038065017a238400a8007017a077c06c845311e6242446a83490165036600a836b03be001c05bc0bd016e23cc484826f1d4605e445b4015800e019405e88e103d2077c0038065017a03e446e88f312121f2445b828102f239143d0815b168a1a3445a80150426036c06c85f10bde19842ea813283d3001c05e828303be127407581d1020a07a4496890911ba235417688b5069211120f4c2830ce2146c2f28e5909660e5471a40b7817a23cc48488b711aa02dc2524181820a123205bc181016d077e00381df000e02f408285d3090d077e05e88c6834707240e5807f02b1065672386e3069e2c940f185c9015240d2003c1a303d206541ff80068347065400383ff03bd06560d1819483d329dc2098a688347068c0efc40d0f1d068e0d181958a6e29e40ca84e5130a29247db8a71050a08a453441a38322001c14881df03d207ac2068a3b034629320f5c97512fa091c03141df83be07a62068a8c83bf06541a38007052213940ef840d149a449c53d8fb715020bf425586e10f26171c3408ea71739077e206898e83473edc0314195800e031c8dd41918bfa03bc35f910482ef42bc747832f0475045604c8296818f03141ad81e7028a031c2a6811482df17cc24440778d4201da0a7c34705b5027e19a809e82431a9c0b741078a7e07a2081c77d094503e6271800a81d70b3c1264063859e018a06fc19701d502f60cb8176813302f41054079832e0262013c50f0d7500867c98026800f077c003802113fe223a010c021000e260420d8896804300845698935000e0084569841b109d001e03c84ff01f2139400383150116450c06f86be800f03e4003898114d1001e0108007019903e60108ad3126a008456991b881bf02a406a82c70dc21b8c722876303ea14740b88ebe819b2abc10d821d205600e408180090a76232203cc02115a601e41ae407380e62612010c02113ee008406684ff029e2bc43ce872507ce1762066c07912ba0086359810701f2033411783550042124403c8007147a065425d84a101be13844c9836903a2)) (q (ReplayFast.packedGroup 6 0x4b479d81ed037619c4517842902f634d20cec69b02eb290c51a840f1475059651d85371102104451a412d9486193454b4129819a0abc09940e785f23362026ce7f05ad011e0bf86af06d60d4c1378fd102ca013412a8047054901367e88165062a002c06190e7002e1a540b4826f06a605fc859836b0002098412a82a505460fe402680e709960d04094812d067e06720b2c26f02e9005e1b5801704de3f44000900d095e059418b8e5b042e132c1f24165802e3f44137836b049d04d609a825e802f0594869836b002e0c9c3f7837a82cb090c00b40e384ce16e2027c1d5034e077c647401789e6434407190bd009e005c11d404f9fa6038c1b5817f0d5e05d434a824f2166063c005853d02ca013c19e8513061229842e78a4c82cb2c1c04384cb00360a8c08d80a10f2e3bda0b0caa7219229820aac0872111038e7e284f306d600cc0aa87f501a2005c07190390d2a43440b2415586d6039c53582a302c20d542928155046105fe04b836b070205fc193831502e905fe1b5817f06d60e041938097049f03bc1db8f6882eb0dac07783e4822f045c0ba8a4a849b05a422690b0848b14fc1cd424384ea08ee07787dc84733b1c14f4237827228f210ec9c50c9a26aa011c3690045086e1a4834d13b9084e8bb8af114f5053e10d8659016903c613c814f01e108262c5914880771cfc1c9803b0e45067e5218137033d07e62d685ae83ef14b46b7409f81a6027a0a5c4390529031e09d80c680471a841a7814b004507ce2f691291e52433412787a48047141401141e79a86329c0cc8d1683bf07541e48c9a83ab069c1ef83c71921069e1f183e1071d0636260904282bb119c2348d4080bf063402f414b8a0a1eca08acc4d07aa314204cc15d06ae03140f3814b022a02620d2cdf707da33320d0c4790865045e0ba81731315026608b835701322ba40f385a100b63f020cec1a1033a06640d38d20833b317c0ce8c528347130c7fa419f948604ec49f41958d6209420c8cdf30c3637c20bfc2511205008e0e785cf0045055e29d85e0829f1b94056893c829311bc2e885d7151503e62e785d112ad03de335898c81af075c02680d701ed037e1848a60809b01340eb81d50996039c06e801d0066002c83a805f96722ad40cc8b54809b0cec1b5804d054a017c055404d81f2037c18a85fd0b7201345c840f981be0c5419480f90b7215440a482a1159e273a0a4c32901be0c5407c85b90aa20cec1b582a514ee037c18a832901f216e40eb81d900be3a1c00d801d006e2b0207cc6af2181037e1948f0481af00245a4801c818f0c24162864d0d09026e04d867b013f14dc05b409b8cf6034a027cd7318c6069467f40258ac2159c31d4023869e067c0d5819b0f260094722820903ee1e040fc40218132027c01081850be605fc0ef4021813e0d4c027837b065a0264010913302ae0712010c0c70132027c02781a309f20d4c1bd832f06de025c358833306621a7c7828021023a047c074854f028e10bc0138f17004603ac0f482c10179008e04d8fd702bd0086027809f06a60dec28783330662031c04c807f0116055c01081bf0b463d341dc8022813f0d4c027837b06de0cb404b869f018e3c1429b80df0ce2027c11e8f6b03d20414066829f0532056c00a84ef069e089c45a80f91b8e1e943258307032a4354075409f82b60d4c027837b06de025c06f869f0a6e041414c815f002a1afc45a80d503e5013e04f80d70522052418883150d3619c47b5815f060a037c08280cd0532056c0758015044e013c6de41498322035e18a8311029e05247d3806321da035a0a7d10302a105260a480ef065505262dc814f0291081e31186170c5238da0a7c15f045e0ad40664149809a357a06bc6b10a2a408a04fc09f030a06dc0bf8188813f035c287811f023a027c06180c501d2062433a8149038212ac27c868307f20a2c31a826322e1052606b811d01d206243c6811f018a071c0008148813f035c04c811f023a030c06280ef01d2006c3c68675085e053c00081492266152c0e3832509560c5404f87350a4e02e410e8213009a328c1208dd2829310bc0a481c109f21b0a0a7c0d70516047a06bc09902ae19d4186808b0132055c33a807f1f220214217854b0a1e070c2449133064a0b2c26483b901ae16e47538207065a153404f828d08be044c27c82a30d060fd40a7821d809a02e46f740d78afe1cd41d98634804702640ab80850be6035c04c8157010a17cc2a681a309f2008c217807f0f1a022c0df84c9061a000426d83f50c6e18d41a9809b065e0dea011c09902ae02142f98023037e035e899832501ad008e04c80850be6055c217808b09923a1c0458099010a17cc0d18157085e13240e4854d09f201fc3c6800109b600841fa82a70045068e25581a2804708dc01182e084270914425824c804702640ab842f010a17cc03f878d0a9a022c0009173061a00f4779828901ae44cc0a481bf09f2132426d83f50046053e2a6808b00c61a7c109821d0486093411d823914860c1c0a7421d8c16188c30b83d31c39084e109821d056a0912170c09902ae10bc04285f300fe1e342a6808b0236000418680212266152c3234021885e052401081bf09f21204264423780fe022c11b429587b21d5439341af835e09da003c00705290b7e00382e08017001c00540b9800e) (ReplayFast.packedGroup 6 0x7c1da82bf02c107f607e84ad01b612bc09481c305261ab40fe429386220c5429c8671003e0ed403785e502ca319a06dc0db0a8109a663082e118b9084e1538c96840709a43cb829883fb03f45e882730cba417a0f9c509027a3f2c7f7413d9fda3bda094c13d03e604a4286836d1e5d04f609e81290d5e14ac09441f382523cec09ec203027a11cc0e7ca2b057a275a09ec129119e05c407e8aa90a820db47da82030aa60d4c2b7837b07020c1434f813d04ea0afc515413d85660adc52189af027a2742094c021040604a20dec009075505b68bc816c836f02f40bf829e82eb16441fe87c5077903e67e38d6e80fb225c427889b216e21ba025c2ff1499011e18383190b72011c039807d06060c440de81c3036e012c2f284d9217a05d407c894d03e62a640a08d1482eb179409c8da481f3070c0db8311037a012c2f290bd119e0d2435081751232250449785e903a20da42828af1058a38ec07c879306ee0de48b382cc809713cc391842708b6012a0bac311037a3f4c2f28175149e05043268d1482eb06dc3508fd3068e073c18888cf060a0d8c162910b1326141407c84c121b20ddc1bc82cd04d61c6c3c9821281f31a847e985070ece197c34587a51c8e084a03ec073038606dc183804709b2141c18881bd217a0c140cb8e8d1356246c4d886a1058a05d4885807d1e9e271203ec05b13561d7c03e89c3200a179410e80f9138905d628390dd074605d44e24073860e011c28383190b720c440de90bd036e070c1828a4312962984162807303fa43741d18a9702eb13040ba910a83fb290c02d875f00fa2a2480285e5025a2a5c07cc14102fe343a039d0bd1296273c1888a430a0e3d3c24585e5025a2a5c74381410df5011e18c85b906220c1c0db81c3032e07f415d866d00e60a4c07c8047003d0a4e18881fd00fe02141de817b8a760882039c66d119e0c14039831302f6290c5538a610a561a7c149417b860a0c0c74689ab136205ec14986670c4e34c2189ca9d0606271a15dc4d90ce1011e2dc8573138e357c15a82bb1446011c4fe41fd863206f418390bd036e070c18d869f0d5a19c42a085b9003e07f40b0830306250c6e0e1852b060d0c6618381c3226d01ce039895081ef033c07b42c18582362c6ca82af1af90c0617b815d1af5052e6568cb71972052c65a42eb9b2a0a846be42c185820bac1808d78858336241608d7a862736542358d2280fb00c403e83a8861b0c3416b82a71c210c3671282a11c0d01f6279807c860f0084188902a802f0f6c00b43038b3e005a180c3d9002d01be037801685ff104400b42fd883a005a17dc3d7002d0bde1ea801685df0f8400b42ed879e005a175c3cd002d0b961e5801685c30f2400b42d7878e005a165c3c5002d0b061e18016855f0f0400b42a7877e005a152c3e3002d05761ef801681f3057407c41078a92041a151c6a906010a861e98016853b0d3c3868e5c853341dc0d740e78532039c66d82f119d5039e17980e68533335c6744295809e06bc25483a680bb01748a04121824208ba148c1e9020a0054282815b0f0a03aa0aec15d1a7611b4718428d801612bc75d414984de0d4c1b5834081f334dc70f846b1c5501b6036801681ef14f44888cbb01f203da078c53d01fa052465d87b501e227d2145c1af07fa18e2144c58b04f307841de4275934e1d244334193810e020400d4179839a064c00540af815e18a40bc417d82fa005a12fc40f002d095613285b8840f014454482071ac218a46d042078c36093a03dc20700f63582127cd7d1abe188c1f58a88815f02bc6af42439fd60c6c2d8423b80fe3c0a08ac017022a1e4437c42318ace3b8a090c6090d3e018c34f8121042f0dbc12841f395321934522406580ca227a0d8cafb026e06c2038c071002d013e0278016800f001c14241df834a0fac66541af87a2005a0bfc399002d05e63088d6280ef01dc31086191abd01de6b4861d1b51005e0bc81af03be29e4350801700ee261404d893522d629a203bc1df14f21a84000801702f22f0c50b836b00ee0a7413789351d46074c27a8ff10f263f4453482e522ee28d203bc01713d2174415e86092125005e0ef8a7902f2223c0f98537130a05fc34f8077142e0dac023801713d229bc524834d0ba213a486d909880ef05e40bf869f111e07cc29b898503be29e4404912900ee1e9449a8e4721ce27a47638a6882ff223c0f9817f142e223c29b898503be29e44048179222a01dc49a41f382f206be0ef8a7914ee1abc29581f3130a141452481af095a42b488488ed14de13d421b893483e729dc0bc86af06da026c102869104a224d453489e909e628d485b8a6e83bf08c40f989e902f2446c49a81df042d08c63568178842f1a6c53b41df94d20e140ef41f38ade05e20efc65d142d045608a83d707c634320eac6291c7106ee1d5856b075106be338801f10ee29e209ac35322ea3f7c2ae81348043034c01080b6834f0dbc0d7419d8c7a16f4332844880ef13c403b86a103e5059609c864d02c905d634f90d882cb29bc2088a7a827305d434f80b9222a04e40b288e08273065c0b4892b02ea19fc51d8a3d027233fc51a8ea9089d05d60ba80b902ca1c2449580b902ea1abc51e88e102d234120b2c0b902ca1abc0ba41658172067452281650c2628f42958a3b095a139c51a8399081e)))) (q (q (ReplayFast.packedGroup 6 0x1e1200cc0af01761a7c31c859d0c6e08f40b3911d019a42ac00c816705a2056c04f810501aa1a7c06980b7223a0334113823d050a0e7408f806b04b2094c38086f082ef40940574167847a1a7c48140bb8d3602bc04f810505aa07440ad80d3016e1a7c31b85c90c7210248578097004203ac0b38133023a047c1a482c522de02a40af8079019a407c1b58270815f1a6c00a80d3016e067401081770a1e085c0db83511cce0c4419680bb03d221843d286ef015d06de10b819d036e07a40bb802101d6449c05e84ab04921e4c11c8132836f034c05b8ad301e202e42f281b71b05067610b8285033a07a406980b702ee056c14f8f9902e61bbc7948e470bd63b1c8a581330fea026405e8af101d50676282809f03b60a4416782ad02b63e640b984370dde1bcc7948e470f52394c592819d116904de09b80ea844318ec08e811f1f7e0a2a088cacf0221085e04f810483ff078c7ec41f98f2200247ec41f1a3ba078e018826e810f021c13741df8a0a00520e0c53d05a636aa0d6c25f01c2228a0a1c63301b1050610b81de80fb158c73b406580461a6c4524013816e3cec188857506321abc29584ad095e1b1c2f281ed0296004c33688a4804702dc343802311461abc03e8f3b062214ac25684af0382019433886c70bca34644408141113501f601188a3069e225c0058143016e1abc44b84ef03b62174443836d040a09440538881026e01f40f190ad0dc206b444f4143816e1abc34381f10a0a221c21b87851f3205cc44d88810dde1bc437990ad0dc61c543d4889f031e01943388af9231a2c74164886f0bd6088431b863910fa176c18581f910cd008e1a7889709de173c3508b7f0f261e84011857d04e6225c277834f0d42173c2be8b7f0f261c1c0a188870d4202dc42e8ae106da2aa406a800b1fa6226c0ff88811c82219c15a829a84e71a8444f8fa10285008e01185ed0287050c42e40238046225a137c037023d09661b08b88844309bc883836b05c5085e150815d1bb9077e6ed82f71bcd059e045830680eb12e41fe81de8027085c338836f016e142c88d8bbf0b2a3e547a183bd00ea004c004853102ce071418a8220842f085c338425783864102127c11307fa18d4103424b84960bdc1538e28849738541708e0281c30bf407040418082005c1768d78845708ac17680171c1108ae64c82af191908761658e26809301246f042138116084662d82e51af1083e17d8c628403188c3068200841706d4311860d1bbe0bec63d42019bbe0a9c6f241df81e20c320e4c1c918b6077617b8c6083930a940e441cf98b20bec6b541c985f635f2058c4f50161071e7078e0505da321a0dacc631afe0b2c6c641a598d6361c1658d92830306046498c9d055e32120c0c1811c1a0bb47014181802e0b2c710416d8d7205f20a5c14b1c0e0b94644414b85f6084a0a4c1a507de077a0a3d06f03760ef209ac2a51c6504c66c38d9f002e31aa094c2fb18d5042e1528c6a81ef361c1538d9281e7361c17b8da881e341e4084811e81b30c0417540c9819235f406bc2a71b15032617b82e11af102be5a2868d01aa083a056c0ad0a6e0412056c17302b5020e030828880b3188c0ea404998ee0b2c6ed404385da0abc639404198ba0abc62d40398086034c024831500b207f409480390082007c2ba80970d5a0acc05682730106095c79082110032073a056c0fd0aea0c547e9801f077641dc056874f1d2206ba056c25705820ff4057917b060229841798d4c8107034c01c80490aea0c5409481fd00b2010404b86ad003e0acc0218fd304e602241d683011de2093c8c18da08087034c0fe8049007215d418a809704b2099439d873d0f55010618a80970d5a15d41058315012e1ab433886431e2e16ec32f869f0aea03f40208043075a0b047ca8595039219bc2a485df010644e4733820d028e0cbc07b80cf01e22bfc8924083862a03f411180d902da40d2021c0430d96088a02cc0d300920c5404b86ad00b2007c3388fd3218d01660698049062a025c3568575007207f407e82b300b211940cb8fd30bca44e410685ab20ee033c053814a80b315d47e9849a8093034c0fe9137007203f43a58274808715bc7e986708073034c01c8f3b012e1ab402184f30092435c14940498086034c01c80970d5a1a7c7e88f3b01b204a407e805902621d042a08671003e01240b081ab057a183c4f18a0701e6257202cc0d300860dac01c8fd11cce07f409481c9039a020c044831f0e460ae4100404381a60dac01c8fd101b2399c0fe80fd0bca010c02c82bb019e32cc65b8cad08763a9202ccf3b00b20af4056894a80b33f443da80970d3e0162021c0d306d6399c2f2837b064e0d0c04b86ad0d3e3f4479d80d9025203f409880c91dd6184c09682bd1242010c0ee86e11d46281a021c7b500b100e606c80d306d6399c14781fd062a011c01c83530ade09bc12581350526141c166810b0bca035c0e3804304ee08740c08d0081af0d4c137836b059a0c540da8713091240e4322822b01ae0522085c03901a60dac18a856f04960ada01cc31506d6399c0fe8039062a011c06c836b1cce179414c80fd18ce042c15dc0cf197d0ade7e9829381fa150433882928533399c0b241fd81a612b40fe80970d5a19c400f81fd012e1ab479d84ad05310ace22e82b702c10a6617e81608527) (q (ReplayFast.packedGroup 6 0x50e75381428243078c7ae40eb8a5a03aa044cfe7017e0472021c0b3008501e61658c9e802f005c711403b80f2051a00bc1c7002e3252008c077007602240b883a908ae0042088c1d91f9101de05c80d904ca00ee05c803b018e01dc655403b807602e4063805700b61324260809902220b0201dc0c7017201dc01880471dae031c05c8077024206cc01d4121806240a2088c5b90916162406380af055100ee0aa84c88023044409084270172031c0c181590002004401d419d833a1bf426881a8833b031c37e807d0909066e05b8076828f35ec1538d88800f051c00340b18162001a07cc0f9000d06560f98006827b04f40034191851a001a0c6c2a3000d05de14a800682e306ec003403b8076001a0b7c24d000d059e77b800682bf07dc003415ba212001a0abc1a3000d05560c6800682a708540034151840a001a0a7c43f000d050689b8006826f397c003413384fa001a090c393000d04662b7800680cf019c00341118e46001a083c691000d041686b800682073cec00340ffa15a001a075cf87000d0386861800681ab439c00340d39de2001a066cec5000d031e2838006818b147c00340bd8952001a05dc4af000d02e62568006816f142400340b389e6001a057c6a9000d02b6357800681531ab400340a38a56001a04fc529000d02662918006810b1484003408189ea001a03bc00700ee02046c4853101e20a9c6bd408180ee001c29880f100f30b5c1508d7880ef001c042808b00ee3f9c2c5852b031a01e487a86310b6e3bc42dd80e502dd01e605d8077800e14c407880d880eb05746c5405980b20642031c06305f60bdc65240639c320a94645404983c606ba022c5e90271010e7688006804335bc003401581c206b444b4007800e010c00a8150800f01141b78e6b002a08bc00380210b9e0a7a010c043002a048401081e9026e06aa003c0430042065c0228007002a08bc06980b7018a254c496871d017212e407881031c5e18a40a04043802a018c024819500ea0ddc01080150242034c02180b6809302040b88063009201141ab8015024208bc04f8195065e446403b86d509a63e7c03a837700f20a0c140875d04fd01d603a804481030834022407781a602dc02280c503d202a40b8806300920054090822f223201dc0408f2303361bbc2e780ae8103008400a822f013e0b0c1408569052d01de0318015032a0ddc06980b7008a03140f480a9000e0054090822f00ee066a031c049008a001c00a8121045e034c05b836f0e66018c03a9119010202a406281e90222079413d4081808a0fec04f801506de1ccc03180750042065c0c785111e6e09441ab821905d20b740838f0b0a8e19a4300902280c7034c05b8015045e00840568d1b0c52001c6914049808a034c05b91030091011600a82d3000e0054090822f008a1ac429e81d51be501261b580150329011602280d3016e03bc1b98ebd0556089432f801500420484117809f020a04cc14f815b069a26045bf817303d21e4c29287110fb50116066804503d20124099404580c60054169853d026601140908df30d620dbc29280cd0132057a031c01505a604cc09080cd045e0a7c1a6828716fd011600a822f05620332010c045001600540108e6702a60dbc0fd840880430054022800b00422b4c2f280b90381012600a8121014608ba022c28503d2027c16c801500420b4c0248311221a0204022815e8093027c082815b06c200540908021026608bc72e8793069e03ac162829d0e360334135801501a602dc02491010d61012600a8062808b011411a82330a76002410f4045800e00541178fd7212e0c0c6e88deb047e37f2021c0ad1a4d0066024804500863762003c007002a163437e4007818e0064133807500320054117809f017a031c2b182670b6201f42c3858b02ae02cc06a839105b6063c25b80071a7a183c69f40d5802a1ac404b40b3802a048411780b307221ac46f9860d1be902ce04f818f096e02ca063c0150b7102f600a80d3016e02ee04585b88167181c08782c6815f45141144079819a08f400a8121045e0ad46df8df50bda0b7a00cc01900f2098c0af4099861e0054090809f020a04cc075815b04360a7c0e8826d01663b1a040c0150f8e025a020c04118be36241658d7a80f3158c00a80d3016e01d404b86b106de0dec1a8909f02aa088a03ac0150ca639aa022c0490086005c63a4019847a005411780190d6201140d386930ac6358c2d987290c1a3582022c23d002a08bc02285631dba185c6324045847a005411782410ac63b7430b8d4e803300540908044802b00642fc807900ea034c05b8015013207a200ac0af003217f4066807902b6027c082869f00ea10241428173010205dc187815f01760b2432f830b0e2e1bcc8a28014817708642c14079815e1a7c03a8079087a057a040c15b013e041400a8505086e02f203cc23d015e04cc34f807502b6006488e80cd21da1eda03ac0af013e04140ad869f01a602dc075807503d202ec14290af0042053a03ac0af01d6027c08281d102b61a7c07f80cd00ea42bc010815f00f204ca03ac0af0d3e034c05b8097053e13b4075834902b60064142831701aa18ec2e48075023a02043fa80c7017901d606980b70232044c40f80b90bca01d206ac0af0d3e035200cc0af0d3e18e400c815f01ab098c04b40bb83be) (ReplayFast.packedGroup 6 0x3405d800b00da02ec0068095156a00342218451026e0314000803700e204dc006808b112e02ec04a803f01a20fbc623408b801a110c2288137018a000401b80bb012a022c1708c610f2a2f4201bc0b303a61c2c36684db006e423a045c44301662ad462e8f97021a01c601b807080df01bc4654071888602cc7f684da80db01c4036886680ff356c1538d5880b3047408d805b024901260178774801b3a9c02c81370176012403f81130126016c00685f50b710036006809280ff04dc01f80bd023a01ec04483fd00c5012602c80bd018200ac024808900f703ec1084049826e00fc0048159017a01240ba80638c6a001a02cc0bb016a1dd2007c5c10bcd000e00781030172016404480bb03e2000c10985b880b302ec078805900fe02e403180c900533f2c014812680c7016400180b900c601ec089808b028e092c3118a8907de33441708cce811702e402c8063049e01ee05c805900fe03247e5800701f1018e39481eb019101660078003017602e408e820300f601640d7806300c23f2c1de8595000e2eda02cc0b90176000c007807b040604740f190f700b2037c29d8bf51fae273a03dc203044202bc83b80638ce206bc0318797030e120a02cc1e3075900a601f8634801f02ec07881c3023a047c18a800f015a1d1c145400f817603c408e80b90b7206bc03083fd077a0334394859500b205840314003817202ec06b800305ee0a9c6c5800f054e035c05c80bb0006045c0dc8d1f038606fc0cb807b0abe33e46c780291ad901ee0e1808b0b6e3fcc2c68a4d00f60bd41788dcc80f7108c6e1400f817202ec06b8003054e0fac6c6400385ee02243cb823b1f960ef431a807b0a8a14ec544831d001e0fac0bf8dd1000638da07dc2fb054e317206bc2f7054e02ec05c803f01ae097c1f6817f01f601fc0458a97024e04ac0ab8cd30226059a093cfe71f9618e207dc03f072e02e408e80fb011201841de828b0e5103ee1cb81af0e620e5c01f81af0c5a057a06bc03f05ee0bec15383970172035c08e81270112317206bc03f017204fc06b81eb01f61ca206bc2f701ad04fe01f808b01720224095cfdf02bd049e63c828b194e18ac54441238102027a08bc2fb18b9037e068861b0c4601ec63c82e51eca378a02cc05901be01ec08e83fd01e206ba06fc0590c1201e437e858b03e2082a02cc10901be2e5408b824b00f6016c7e5812300b218940774123810a000421041178c120952077cdeb0c56016206fc10901be01ec311861f0c362f3c6ee8059179a0a9c0428de301cf016c2108fca81bf182403c86fd0b16080206cc0ef116503563de817881a3083c7538d7e8163002c055c0bb01720e92050c0a105c20bdc68540a19a220a9c686408d818a04da03ec2e11b2900ee05b803b00ce03c203bc07705de0b5c64c407799420b94713403b81b200ec0a0805f8b161bf200bc01900be00fc00b405f80ee017a00bc1810c1e005a03cc5870df901de30a8017802e071c157807880bf08ac709821d194100b603582a503cd003e1f582f71bd5003602d80c8800f003408e811b080a016c0158007001e158c12140079fd2001a007c00d080a047402d80c5080e046c050802b0036406401f800f01a200b400580b9011606e41de91ad02f500d623e818e805b047408d802b080a016c0cb809300f609841068a4301be050a007c03f00f60034202811d00b60314203811b014200ac00d8fc3016200b48518a43037e3e4c091814d001604b4130808d14c2181c18480e71bf237142678dfe801b00340aa81ff001e01f401680e501aa003401f8035239601441008a88806b0354006803f158a06d2006c0e9010a000400680ab1f2d009e02f800a801b003c06a80e501d2021401f800109aa1d7c04180770a76009c00683ab005a0344127811e805b031404281fb0d3a38fa013c0850002135404180e901ca006c01a81e3007e081a007c0e9018a0214000800f09a21354093844703421002007d06f01aa03b407280e9018a021401f8001004e00b406e8113037e006c0078f97040e002c03e80e3091e12d4225812b00a2045c1008d39054e34ca095ca891486037c0a44027a0de0394074811f0bfe00cc00d80d103ae05340a28f97096a06bc03e802681ab03940748085007e00043c68159003604ac0b880d5024e3e5c83780c5024e06bc03e848f035e01f401f80a90416058400f40d5807e03a40b881590256039400d878d018a021400080d51d4e045420081af09a216e40978263065a39aa08ac07707723e5c21584b481ab00fc0b88159032e02e405d81c50752045406a82630b71035606a803f00f606bc544879712962a5c09f817f03060a9462d418381fa320c70b8dcb0bc637720b8c1131d4e09541034159801a0972095c0e90f1a03b40728085007e0004007801b02563e5c0ac81710b723f64106820b1cea052c230812c82e306bc83b81710176063a0acd05902ab3a9c06441218242360a0a3cddd05c237620a1cd7105ee35aa090c2f71b4900fe056803f0242005201fc03f0e521bf4064403f8e5200fc29e407780c209e201fc6fd028602142e48001002a048406a803f02aa04740f58077028e02f4005820d02d2056467e82f719ed05660cf825f03dd05560748278828f016c0f58077012607847fe41439d4e050c0a386fd0b1600ea0a3cea701b1))) (q (q (ReplayFast.packedGroup 6 0x3a9c00b80c900b211dc06e8f96803f3a9c0e440118076005c063808d00d1003e00b803b001e04dc25a80c7024602748e5400f823a002600880a30922005c004802500d6025c09b84b5018a056c005810909ba003c21e82670f5a048402281b10271003e0518017026e12d40ad802b1f82007c0168fdf026e0024007810902260142016c15f0057028c00b8137096a056c01c8010803f04dc00b8011021218e406483fd00b10046051801f047a00342dc81090021007e015801f002e002c0518097026e10f413384b5018e048c0b4819f0f5a04b40848d1505ee343a015c00904be003a00fc0090b72273c03880a3001a08c42dc801180220322004c0a30006002400b847d0055002609b810901ed000e00180091d4e1ec407940099d4e03da001c10b006a349c0018ca7001216342c5858918e2069464c80cd1d7611b417c800d047a014a004c003194e1bf40048c99005e04a46464009875e007c01881a4800700b400182fb1b0d000e17280350006349c7b08fd91d76002c00480ff03321e44689402d85f600d4001808b001641bc016403580ee04c4017803502ba0bbc653403580ee04c40178135194100c607f8eba805f3aec07f81f8804b0c14812401f805e15041d7801f002600dc01a8024803f0ebc01b8fe5002600bc01890cb02020eac122801f08da023c02b806e806f3a9c01e402f875e00dc01780b4806f00dc017803d85ca0a9c62d4037802601a401d800d0ac6021c1d5402f9d4e0ebc0098069005e010c064402f875e10140098069007600341d7802f006b0994064402f802601a409b80010076023406e80b30886136c01f8fe507f218d2015c13700d1009600c803b0129004602d802f0021006600180368023024c00b8090800b025c0028325065a0e02002c021010202748e58021010207d405990df20be03a42a780c320ee04640108081098e13040518005016e004418b8019006a0b9c097401980421304051852d035e0364836856305d204bc7be81528023028c0ab8133000a0c3c0b7812f031e11f403d400f801e2a2434f8011012e038c00c8071023214f2008c00f002a003c34f813701e20042007c69f001e009406380c501fe00f4015805503ea00740f680050016040c133830f0266055c0b780ab03de0ff4050402b807a1a7c01280ff03da03140078609000a002c3d1804701fa05040818267061e096c0b481ef014211f40158cf319de33545998cf0808f00f40128897018a001433b403d800a002c01280c50d3e03fc0079025061e07bc0b481ed007a0bec67b403d800a05a4625402b800a002c4c781731499009634f8005004a12d405140258d3e04da007c69f001e00ac0f680ff03f20092015c00f000a1a7c015813700d2056c01cc05907fa08b2015c0050d3e225c04a802b0c760a2c1ce810c80574144007c69f026e07b403d869f000a003c0a0813703da12d40ad81570056032426081030a6e031c12b80391e6e123a01cc69f026e057c2fb81ed019216dc34d85ba801f1a7c05b800f03da02cc0068098801f1a7c00785f7000a02540d7862d1e7e034433f814a801f02dc002863901d618dc202806d0a5a00342ae84d1001e041c25a8ff300ba053c052402982fa0e9402740198d422a3200bc0030075004603d805f0391001600280038006004c00a4005802e066c0028011008e025c05480db004500160028011002e066c02380970a8202a434f80db002645e406781f51fa21e8c33880390ab2043c748860714c229348b5892e800b005c0238097007e40d40028011002e066c06d80a6800b004c29e80a9002219c401c8cc7198600140b04017802e013c00c8011005100660be801780e601d418a803b002601e406a8017007a006203ac0130b7101ce2c580130df900f601c88a28023004400980b903390046008803c808f0c54023403d80e60c4418a803d017205f2039c0b9039a05b405c81cb030a01cc06380b3084e04441d04073898a0412034c4b50075010e3188136805703a40b340258c7200940de8fca8027040c00986090056010c7538040808701cc13380748057004c051810301ae1824021802b00e607ac2a2853b0b22082401f80688087028c05f873901a500ae06b801302fa00a602183a48027000c06b8029110e227c1238012805307f401480bb005601fc0848bd08053035c015802900b6047c06d8197016100a601580d70f2201f4014811e80fb035c7e58541077a16540c6807d0056032c01f805102d5032e06b8fcb0f2218e2055c0ad0c7101f606b80bb0056065c07a811f01b602c2015c0df0006035c06d80ab00fa037c0cb8191019600ac03d40cb9e1a04f2055c07d01ae02243c880db019501f603e80df01ae02ac0e4805b005101f606480df017641e203ac07505ae01f203ac0751b11037e06f802b01ae00ec06d80cb03ea065206fc0df00821e5402740df81ae00ec06d803b01960ef43c8853b1ee605f40fa802b0329035e05c8140816302c40e48791017e072405b80cb021a225c028803f0c5a055c20340cd9c5a0b9465440c5810202b40ad40b584d20b941528d8a811732341528e1a80e3189430f80ee80df347c1708d228047008c452406d816e100201bc00d0969008e011884e801b003405d806d0176003404a803718b6077401b80bb001a0254828807a80db01b40378840806f) (ReplayFast.packedGroup 4 0x8c05381651dd63322001c001002602bc8c28095006a000c23f8018801302b404b80131f9a0382002c009001e003400290770391003e0078005014618c4753817c801f003c004c00920c5003e002800f0392003483b400f800a02dc0be800f00ce0ea2007c0012036034a004c005016e14ec2fb8009001e0ee400c80670051003e02781770031002600080b70b12162c2008405014a134480d805d1fb2006402040078bee02b455e8636800b00040098094800300140048001003a003c0c981d7007600fc042801f01ce001c3d88634801f001400480010076021400f801103b203941f480e7080d001600f803b002e00140e980810002047c08e809d0182018408a801a800b003c00f811d07fa00ec0028021007e018a002c11d01da047c01d80850009003e00f811d000200ec0128083010a003a012c01f01120474030803b017a047c00b878d02c6009a007c017003e022408e80610076017c75980bd0b163ce42b1811f1d4e000c01281cf001e06240c586c91ef210c200fcea7019200ac132801d803e16e400e802d001200bc08985f4805f00b400b8048805b0074015cea700f50076000803b003e16e400c8011002e162c02c85b700c20ff42ae80e507ee18dc04286d10106006c00e80dd0066009a00fc03b003e002404280010032)) (q (ReplayFast.packedGroup 2 0x140b28007128224ac09d8d00800f34040268236800b02dc00080ad013e0204032884e8007000c0a780030bfa02ac05680030bfa18dc0038a6480070004001869f000a026c0a8810706da033c05982510012179401180a702ca3bac6624003800a026c0a88107015a0db40598251000600042f280cf015a) (ReplayFast.packedGroup 1 0x300020052001c005009602dc00980ad013e002c001810301661eb409984c701020c3c0ab816f09ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24474 : (runProg 6 (evenMask 217) (s24474,get4 s24474 0) p24474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h80 h82 h88 h91 h96 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4564 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R (R Z5500 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6554,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7734,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z173,(R (R Z4835 u60 60) u124 124),Z173,Z173⟩,⟨Z1119,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1119,Z1119⟩,⟨Z2229,Z6841,Z2229,Z2229⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z356,Z5046,Z356,Z356⟩,⟨Z1384,Z6068,Z1384,Z1384⟩,⟨(R u45 Z2394 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3510⟩,⟨⟨Z543,(R (R Z5268 u100 100) u102 102),Z543,Z543⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R Z6308 u16 16) u80 80),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u49 Z2589 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z933 u81 81) 82),(R (R Z5569 u60 60) u124 124),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6600,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2855,Z7777,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4895 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z5861 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2255,Z6868,Z2255,Z2255⟩,(R u62 Z3266 62)⟩,⟨⟨(R u1 Z408 1),(R (R Z5099 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6122 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,(R (R Z7300 u16 16) u80 80),Z2473,Z2473⟩,Z3594⟩,⟨⟨Z574,(R (R Z5307 u60 60) u124 124),Z574,Z574⟩,⟨Z1736,(R Z6402 u88 88),Z1736,Z1736⟩,⟨(R Z2649 u60 60),(R (R Z7474 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4748 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R (R Z5644 u60 60) u124 124),Z995,Z995⟩,⟨Z2159,Z6680,Z2159,Z2159⟩,(R u113 Z2927 113)⟩,⟨⟨Z284,(R Z4928 u102 102),Z284,Z284⟩,⟨Z1224,Z5986,Z1224,Z1224⟩,⟨(R u109 Z2314 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3331⟩,⟨⟨Z478,(R (R Z5175 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1499 93),(R Z6188 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z7386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3690⟩,⟨⟨Z607,(R Z5386 u102 102),Z607,Z607⟩,⟨Z1820,(R Z6452 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2713 113),Z7578,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4065⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4785,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1029 82),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2187,(R (R Z6787 u16 16) u80 80),Z2187,Z2187⟩,Z3011⟩,⟨⟨Z328,(R (R Z4988 u60 60) u124 124),Z328,Z328⟩,⟨(R u82 Z1342 82),Z6030,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u45 Z2331 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3451⟩,⟨⟨Z504,Z5222,Z504,Z504⟩,⟨(R u29 Z1565 29),Z6256,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨(R Z695 u16 16),(R Z5447 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u40 Z1836 40),(R Z6490 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2782 u126 126),(R Z7653 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4577 u60 60) u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5522 u91 91) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6561,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2840,Z7740,Z2840,Z2840⟩⟩,⟨⟨Z181,(R (R Z4859 u100 100) u102 102),Z181,Z181⟩,⟨(R u82 Z1138 82),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,Z3216⟩,⟨⟨(R u40 Z363 40),(R (R Z5055 u60 60) u124 124),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1416,Z6080,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7235 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3540⟩,⟨⟨Z556,(R Z5278 u102 102),Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4683 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,Z5580,Z957,Z957⟩,⟨(R u109 Z2115 109),Z6640,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2859 40),Z7782,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z247,Z4906,Z247,Z247⟩,⟨(R Z1198 u88 88),Z5954,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2269,Z6883,Z2269,Z2269⟩,Z3298⟩,⟨⟨(R u65 Z446 65),(R Z5118 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z6136,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7320 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3632⟩,⟨⟨Z581,Z5339,Z581,Z581⟩,⟨(R (R Z1760 u100 100) u102 102),Z6414,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2653 u60 60),(R (R Z7478 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4756 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,(R (R (R (R Z5669 u60 60) u91 91) u100 100) u124 124),Z999,Z999⟩,⟨Z2171,(R (R Z6733 u16 16) u80 80),Z2171,Z2171⟩,Z2942⟩,⟨⟨Z294,Z4948,Z294,Z294⟩,⟨(R u93 Z1287 93),Z5994,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R Z6981 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨Z489,(R (R Z5184 u60 60) u124 124),Z489,Z489⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6206,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3712⟩,⟨⟨(R Z614 u80 80),Z5408,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u40 Z1824 40),(R Z6460 u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2734,Z7590,Z2734,Z2734⟩,(R (R Z4109 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R Z4804 u102 102),Z139,Z139⟩,⟨(R Z1040 u88 88),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2198,(R (R Z6791 u16 16) u80 80),Z2198,Z2198⟩,Z3037⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u82 Z1348 82),Z6038,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7105,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3456⟩,⟨⟨Z508,Z5231,Z508,Z508⟩,⟨(R u29 Z1569 29),Z6272,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3763⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5470 u60 60) u100 100) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6510,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7671 u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4595 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z922 82),(R Z5531 u91 91),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u40 Z2043 40),Z6578,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2846 40),Z7751,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4867 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1154,Z5842,Z1154,Z1154⟩,⟨Z2242,Z6850,Z2242,Z2242⟩,Z3242⟩,⟨⟨(R u40 Z372 40),(R Z5064 u102 102),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u96 Z1451 96),Z6090,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2420 109),Z7259,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3572⟩,⟨⟨(R Z562 u91 91),Z5294,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4700 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,(R Z5597 u91 91),Z968,Z968⟩,⟨(R u109 Z2128 109),Z6656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z7821,Z2871,Z2871⟩⟩,⟨⟨Z263,(R Z4912 u102 102),Z263,Z263⟩,⟨Z1205,Z5964,Z1205,Z1205⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z459,(R Z5137 u91 91),Z459,Z459⟩,⟨(R u93 Z1491 93),Z6156,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),(R Z7341 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5360 u60 60) u91 91) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1786 u39 39),Z6428,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,(R Z4011 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,(R Z5692 u91 91),Z1009,Z1009⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,Z2982⟩,⟨⟨(R Z298 u102 102),(R Z4954 u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1323,Z6008,Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z6995,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩,⟨⟨Z496,(R (R Z5205 u60 60) u124 124),Z496,Z496⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6220,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2523 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3724⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5414,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,(R Z6474 u88 88),Z1828,Z1828⟩,⟨(R u62 Z2749 62),Z7618,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨Z161,Z4812,Z161,Z161⟩,⟨(R u93 Z1076 93),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2211,Z6817,Z2211,Z2211⟩,(R (R Z3048 u91 91) u124 124)⟩,⟨⟨(R u103 Z341 103),(R Z5025 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1368,Z6050,Z1368,Z1368⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7176 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3463⟩,⟨⟨Z512,Z5241,Z512,Z512⟩,⟨(R u93 Z1593 93),Z6284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R (R Z7438 u16 16) u80 80),Z2575,Z2575⟩,Z3774⟩,⟨⟨Z724,(R Z5477 u102 102),Z724,Z724⟩,⟨Z1943,Z6534,Z1943,Z1943⟩,⟨Z2805,(R Z7677 u88 88),Z2805,Z2805⟩,(R Z4384 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z927 82),(R Z5552 u102 102),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u40 Z2047 40),Z6586,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2851,Z7757,Z2851,Z2851⟩⟩,⟨⟨Z194,(R Z4875 u102 102),Z194,Z194⟩,⟨Z1170,(R (R Z5851 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2247,Z6855,Z2247,Z2247⟩,Z3260⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5070 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z6106,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),Z7290,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3581⟩,⟨⟨Z567,(R (R Z5300 u60 60) u124 124),Z567,Z567⟩,⟨Z1723,(R (R Z6336 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2617 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4733,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z986 u81 81) u91 91),(R Z5621 u102 102),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),Z7836,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z270,Z4920,Z270,Z270⟩,⟨Z1213,Z5978,Z1213,Z1213⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6940 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3320⟩,⟨⟨Z472,(R Z5159 u102 102),Z472,Z472⟩,⟨(R u93 Z1495 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z7365,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩,⟨⟨Z600,(R Z5378 u100 100),Z600,Z600⟩,⟨(R u103 Z1808 103),Z6436,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z7567 u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4777,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1019 82),(R Z5697 u91 91),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2183,(R (R Z6782 u16 16) u80 80),Z2183,Z2183⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z314,(R Z4970 u102 102),Z314,Z314⟩,⟨(R Z1332 u18 18),Z6018,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u109 Z2326 109),Z7057,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨Z500,Z5215,Z500,Z500⟩,⟨(R u93 Z1532 93),(R Z6246 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5434 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1832,(R Z6482 u88 88),Z1832,Z1832⟩,⟨Z2757,(R Z7643 u88 88),Z2757,Z2757⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨Z165,Z4819,Z165,Z165⟩,⟨Z1095,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1095,Z1095⟩,⟨Z2220,(R Z6823 u88 88),Z2220,Z2220⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z346 103),Z5041,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z6058,Z1380,Z1380⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7193 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3500⟩,⟨⟨Z524,(R Z5253 u91 91),Z524,Z524⟩,⟨(R u96 Z1645 96),(R (R Z6300 u16 16) u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2579 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩,⟨⟨(R Z748 u16 16),Z5493,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2019 103),Z6546,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),Z7694,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4553 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4568 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),(R (R Z5503 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6556,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7736,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z175,(R Z4842 u91 91),Z175,Z175⟩,⟨(R Z1120 u18 18),(R Z5807 u102 102),(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u40 Z357 40),Z5047,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1385,Z6074,Z1385,Z1385⟩,⟨(R u45 Z2395 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3527⟩,⟨⟨Z545,(R Z5270 u100 100),Z545,Z545⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z6309 u16 16) u80 80),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u49 Z2590 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4663 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z934 u81 81) 82),(R (R Z5574 u60 60) u124 124),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u40 Z2056 40),Z6630,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2856 40),Z7778,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4898 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z5863 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2257,Z6871,Z2257,Z2257⟩,(R u62 Z3267 62)⟩,⟨⟨(R u65 Z434 65),Z5101,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z6128,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2482 u104 104),(R (R Z7301 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3596⟩,⟨⟨Z575,(R (R Z5311 u60 60) u124 124),Z575,Z575⟩,⟨Z1737,(R Z6404 u88 88),Z1737,Z1737⟩,⟨(R Z2650 u60 60),(R (R Z7475 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4751,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z996,(R (R Z5647 u60 60) u124 124),Z996,Z996⟩,⟨Z2164,Z6692,Z2164,Z2164⟩,(R u113 Z2933 113)⟩,⟨⟨Z285,Z4931,Z285,Z285⟩,⟨(R Z1226 u32 32),Z5988,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 Z2315 109),(R Z6977 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3333⟩,⟨⟨Z483,Z5179,Z483,Z483⟩,⟨Z1500,Z6194,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z7387,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3691⟩,⟨⟨Z611,(R (R (R Z5387 u60 60) u102 102) u124 124),Z611,Z611⟩,⟨Z1821,(R Z6454 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z7579,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4789 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1030 82),(R (R (R Z5706 u60 60) u91 91) u124 124),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2188,(R (R Z6788 u16 16) u80 80),Z2188,Z2188⟩,Z3012⟩,⟨⟨Z329,Z4990,Z329,Z329⟩,⟨(R u82 Z1344 82),Z6032,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7078 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3452⟩,⟨⟨Z505,(R Z5226 u102 102),Z505,Z505⟩,⟨(R u29 Z1566 29),Z6260,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3759⟩,⟨⟨Z696,(R (R (R Z5451 u60 60) u91 91) u124 124),Z696,Z696⟩,⟨(R u40 Z1837 40),Z6496,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2783 u102 102),(R Z7654 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5526 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2029 103),Z6564,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,Z7748,Z2841,Z2841⟩⟩,⟨⟨Z184,(R Z4861 u100 100),Z184,Z184⟩,⟨(R u82 Z1140 82),(R Z5813 u102 102),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2239,Z6846,Z2239,Z2239⟩,(R Z3234 u61 61)⟩,⟨⟨Z365,Z5058,Z365,Z365⟩,⟨Z1421,Z6082,Z1421,Z1421⟩,⟨(R u109 Z2411 109),Z7248,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3545⟩,⟨⟨(R Z559 u91 91),(R Z5279 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5581 u60 60) u124 124),Z958,Z958⟩,⟨(R u109 Z2116 109),Z6644,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2860 40),Z7785,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z255,Z4907,Z255,Z255⟩,⟨(R Z1199 u88 88),Z5956,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2272,(R (R Z6886 u16 16) u80 80),Z2272,Z2272⟩,(R u96 Z3299 96)⟩,⟨⟨(R u65 Z447 65),(R (R Z5124 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z6146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7332 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3633⟩,⟨⟨Z585,(R (R Z5349 u60 60) u124 124),Z585,Z585⟩,⟨(R (R Z1761 u100 100) u102 102),Z6416,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2654 u60 60),(R (R Z7480 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R (R Z5674 u91 91) u102 102),Z1006,Z1006⟩,⟨Z2174,(R (R Z6749 u16 16) u80 80),Z2174,Z2174⟩,Z2946⟩,⟨⟨(R Z295 u102 102),(R (R Z4949 u60 60) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1299 93),Z5996,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2319 109),Z6982,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3353⟩,⟨⟨Z491,(R (R Z5187 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1508 29),Z6210,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩,⟨⟨(R Z616 u80 80),(R (R Z5409 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u40 Z1825 40),(R Z6468 u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2742 62),Z7591,(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z4806,Z141,Z141⟩,⟨Z1042,(R (R Z5760 u100 100) u102 102),Z1042,Z1042⟩,⟨Z2199,(R (R Z6792 u16 16) u80 80),Z2199,Z2199⟩,Z3042⟩,⟨⟨Z334,(R Z5001 u91 91),Z334,Z334⟩,⟨Z1349,Z6040,Z1349,Z1349⟩,⟨(R u45 Z2336 45),Z7126,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩,⟨⟨Z509,(R (R Z5232 u60 60) u124 124),Z509,Z509⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6276,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2556 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3767⟩,⟨⟨(R Z720 u80 80),(R Z5474 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u40 Z1936 40),Z6512,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2787,(R Z7673 u88 88),Z2787,Z2787⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4599 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z923 82),(R (R Z5542 u100 100) u102 102),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u40 Z2044 40),Z6580,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2847,Z7753,Z2847,Z2847⟩⟩,⟨⟨(R Z191 u100 100),(R Z4869 u102 102),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1155,Z5843,Z1155,Z1155⟩,⟨Z2243,Z6851,Z2243,Z2243⟩,Z3245⟩,⟨⟨Z380,Z5067,Z380,Z380⟩,⟨Z1453,Z6092,Z1453,Z1453⟩,⟨(R u109 Z2421 109),Z7264,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩,⟨⟨(R Z563 u91 91),(R (R Z5295 u60 60) u124 124),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4711 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z5608 u100 100) u102 102),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z2133,Z6658,Z2133,Z2133⟩,⟨Z2877,Z7822,Z2877,Z2877⟩⟩,⟨⟨Z264,Z4916,Z264,Z264⟩,⟨Z1207,Z5968,Z1207,Z1207⟩,⟨(R Z2291 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3317⟩,⟨⟨Z465,(R (R Z5148 u100 100) u102 102),Z465,Z465⟩,⟨(R u93 Z1492 93),Z6158,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z7357,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3642⟩,⟨⟨Z593,(R (R Z5373 u100 100) u102 102),Z593,Z593⟩,⟨(R Z1788 u39 39),Z6430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u124 124),(R (R Z7485 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1013 u18 18),(R Z5693 u91 91),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2178,(R (R Z6764 u16 16) u80 80),Z2178,Z2178⟩,Z2992⟩,⟨⟨(R Z299 u102 102),Z4962,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1328 u18 18),Z6010,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u109 Z2323 109),Z7003,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩,⟨⟨Z497,Z5207,Z497,Z497⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6228,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2524 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3725⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5416 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u40 Z1829 40),(R Z6476 u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2750,Z7620,Z2750,Z2750⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨Z162,(R Z4814 u91 91),Z162,Z162⟩,⟨(R u93 Z1077 93),(R Z5779 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2212,(R Z6819 u88 88),Z2212,Z2212⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z6052,Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z7182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨Z518,Z5243,Z518,Z518⟩,⟨(R u93 Z1594 93),Z6286,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1949,Z6536,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R Z7681 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4388 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4612 u60 60) u102 102) u124 124),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 (R Z930 u81 81) 82),(R Z5555 u102 102),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u40 Z2048 40),Z6588,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u40 Z2852 40),Z7758,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4886 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,(R (R Z5854 u60 60) u124 124),Z1171,Z1171⟩,⟨Z2249,Z6863,Z2249,Z2249⟩,Z3261⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5085 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),Z6108,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2435,Z2435⟩,Z3589⟩,⟨⟨Z568,Z5302,Z568,Z568⟩,⟨Z1733,(R (R Z6340 u16 16) u80 80),Z1733,Z1733⟩,⟨Z2626,(R (R Z7471 u16 16) u80 80),Z2626,Z2626⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z2152,Z6672,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),Z7841,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4922,Z275,Z275⟩,⟨Z1214,Z5980,Z1214,Z1214⟩,⟨(R u45 Z2302 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3321⟩,⟨⟨Z475,(R (R (R Z5162 u60 60) u102 102) u124 124),Z475,Z475⟩,⟨(R u93 Z1496 93),Z6182,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z7377,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩,⟨⟨Z601,(R (R (R Z5379 u60 60) u100 100) u124 124),Z601,Z601⟩,⟨(R u103 Z1809 103),Z6438,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z7568 u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4780,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z5698 u91 91),Z1023,Z1023⟩,⟨Z2184,(R (R Z6783 u16 16) u80 80),Z2184,Z2184⟩,(R Z2996 u124 124)⟩,⟨⟨Z317,Z4975,Z317,Z317⟩,⟨(R Z1333 u18 18),Z6020,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u109 Z2328 109),Z7066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3417⟩,⟨⟨Z501,Z5218,Z501,Z501⟩,⟨(R u93 Z1534 93),(R Z6248 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩,⟨⟨Z671,Z5439,Z671,Z671⟩,⟨Z1833,(R Z6484 u88 88),Z1833,Z1833⟩,⟨Z2764,(R Z7645 u88 88),Z2764,Z2764⟩,(R Z4219 u102 102)⟩⟩,⟨⟨⟨Z166,Z4820,Z166,Z166⟩,⟨Z1098,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1098,Z1098⟩,⟨Z2223,(R Z6825 u88 88),Z2223,Z2223⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z347,Z5042,Z347,Z347⟩,⟨Z1381,Z6062,Z1381,Z1381⟩,⟨(R u45 Z2383 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3501⟩,⟨⟨Z531,(R Z5254 u91 91),Z531,Z531⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2586 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3800⟩,⟨⟨Z750,Z5495,Z750,Z750⟩,⟨(R u103 Z2021 103),Z6548,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2822,Z7703,Z2822,Z2822⟩,(R (R Z4555 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4575 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,Z5505,Z776,Z776⟩,⟨(R (R u103 Z2026 103) u104 104),Z6558,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2833 103),Z7737,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z178,(R Z4845 u91 91),Z178,Z178⟩,⟨(R u82 Z1127 82),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2236,Z6843,Z2236,Z2236⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z359,(R (R Z5048 u60 60) u124 124),Z359,Z359⟩,⟨Z1413,Z6076,Z1413,Z1413⟩,⟨(R u45 Z2398 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3531⟩,⟨⟨Z547,(R (R (R Z5274 u60 60) u100 100) u124 124),Z547,Z547⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z6310 u16 16) u80 80),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u49 Z2591 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z5577,Z936,Z936⟩,⟨(R u45 Z2084 45),Z6632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2857 40),Z7779,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4902 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z5867 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2260,Z6872,Z2260,Z2260⟩,Z3272⟩,⟨⟨(R u65 Z440 65),(R Z5103 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z6130,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7305 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3613⟩,⟨⟨Z579,Z5335,Z579,Z579⟩,⟨Z1758,Z6410,Z1758,Z1758⟩,⟨Z2651,(R (R Z7476 u16 16) u80 80),Z2651,Z2651⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4752,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R (R Z5651 u60 60) u124 124),Z997,Z997⟩,⟨Z2165,Z6696,Z2165,Z2165⟩,(R u113 Z2934 113)⟩,⟨⟨Z287,Z4932,Z287,Z287⟩,⟨(R u29 Z1255 29),Z5990,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),(R Z6979 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨Z486,(R (R Z5180 u60 60) u124 124),Z486,Z486⟩,⟨(R u29 Z1505 29),Z6198,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R Z612 u80 80),(R (R Z5400 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1822,(R Z6456 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z7585,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1031 82),(R (R Z5754 u100 100) u102 102),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2189,(R (R Z6789 u16 16) u80 80),Z2189,Z2189⟩,Z3017⟩,⟨⟨(R u103 Z330 103),(R (R Z4993 u91 91) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1345,Z6034,Z1345,Z1345⟩,⟨(R u45 Z2333 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩,⟨⟨Z506,Z5228,Z506,Z506⟩,⟨(R u29 Z1567 29),Z6268,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z714,(R Z5453 u91 91),Z714,Z714⟩,⟨Z1838,Z6500,Z1838,Z1838⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7656 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z920 82),(R Z5528 u91 91),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u40 Z2041 40),Z6574,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2843 40),Z7749,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z188,(R Z4864 u100 100),Z188,Z188⟩,⟨(R Z1145 u88 88),(R (R (R Z5815 u60 60) u102 102) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2240,Z6847,Z2240,Z2240⟩,(R Z3235 u61 61)⟩,⟨⟨(R u40 Z366 40),Z5060,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1437 u60 60),Z6086,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2412 109),Z7251,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3547⟩,⟨⟨Z560,(R Z5281 u102 102),Z560,Z560⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6322 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4697 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R (R Z5585 u60 60) u124 124),Z959,Z959⟩,⟨(R u109 Z2121 109),Z6648,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7796,Z2867,Z2867⟩⟩,⟨⟨Z261,Z4908,Z261,Z261⟩,⟨Z1202,Z5960,Z1202,Z1202⟩,⟨Z2275,(R (R Z6902 u16 16) u80 80),Z2275,Z2275⟩,(R u96 Z3300 96)⟩,⟨⟨(R u65 Z452 65),(R Z5133 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),Z6148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7336 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3635⟩,⟨⟨(R Z588 u16 16),(R (R Z5353 u91 91) u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1762 u100 100),Z6424,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2661,(R (R Z7481 u16 16) u80 80),Z2661,Z2661⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1007,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z1007,Z1007⟩,⟨Z2175,Z6754,Z2175,Z2175⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z296 u102 102),Z4951,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1304 u81 81) u91 91),Z6004,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3357⟩,⟨⟨Z492,(R (R Z5191 u60 60) u124 124),Z492,Z492⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6212,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2518 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩,⟨⟨(R Z617 u80 80),Z5411,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1826,(R Z6470 u88 88),Z1826,Z1826⟩,⟨(R u62 Z2743 62),Z7603,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4123⟩⟩,⟨⟨⟨Z159,Z4809,Z159,Z159⟩,⟨(R u29 Z1044 29),(R Z5768 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,(R Z3046 u124 124)⟩,⟨⟨(R u103 Z335 103),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u82 Z1353 82),(R (R Z6042 u16 16) u80 80),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3460⟩,⟨⟨Z510,Z5234,Z510,Z510⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6280,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R Z7435 u16 16) u80 80),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3769⟩,⟨⟨(R Z721 u80 80),(R Z5475 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u40 Z1937 40),Z6520,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2796,(R Z7674 u88 88),Z2796,Z2796⟩,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4607 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z924 82),(R Z5546 u100 100),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u40 Z2045 40),Z6582,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2849,Z7754,Z2849,Z2849⟩⟩,⟨⟨(R Z192 u100 100),(R Z4872 u102 102),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1158,(R (R Z5844 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2244,Z6852,Z2244,Z2244⟩,Z3258⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5068,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u96 Z1456 96),Z6094,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7280,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3575⟩,⟨⟨(R Z564 u91 91),Z5298,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4727 u60 60) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z984 u81 81) u91 91),(R (R (R Z5614 u60 60) u100 100) u124 124),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u104 104),Z7830,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z265,Z4917,Z265,Z265⟩,⟨Z1208,(R (R Z5970 u16 16) u80 80),Z1208,Z1208⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3318⟩,⟨⟨Z466,(R (R (R Z5154 u60 60) u100 100) u124 124),Z466,Z466⟩,⟨(R u93 Z1493 93),Z6162,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z7360,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3644⟩,⟨⟨Z594,(R Z5375 u100 100),Z594,Z594⟩,⟨Z1789,Z6432,Z1789,Z1789⟩,⟨(R Z2677 u100 100),(R (R Z7486 u16 16) u80 80),(R Z2677 u100 100),(R Z2677 u100 100)⟩,(R Z4015 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4770,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1017 82),(R Z5694 u91 91),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2180,(R (R Z6780 u16 16) u80 80),Z2180,Z2180⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z300,(R (R Z4963 u60 60) u124 124),Z300,Z300⟩,⟨(R Z1329 u18 18),Z6012,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u109 Z2324 109),Z7037,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z498,(R Z5210 u91 91),Z498,Z498⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z6234 u16 16) u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2525 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5421 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u40 Z1830 40),(R Z6478 u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2751 62),(R Z7633 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4167⟩⟩,⟨⟨⟨Z163,(R Z4816 u100 100),Z163,Z163⟩,⟨(R u93 Z1082 93),(R (R (R Z5780 u60 60) u100 100) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2215,(R Z6820 u88 88),Z2215,Z2215⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u103 Z344 103),(R Z5028 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,(R Z6054 u88 88),Z1370,Z1370⟩,⟨(R u109 Z2359 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3467⟩,⟨⟨Z519,(R (R Z5244 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1595 93),Z6288,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3794⟩,⟨⟨(R Z746 u16 16),(R Z5480 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z2015 103),Z6542,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R Z7684 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4487 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4619 u102 102),Z35,Z35⟩,⟨(R u82 (R Z931 u81 81) 82),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u40 Z2049 40),Z6592,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2853,Z7759,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z221 65),Z4888,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,(R (R Z5857 u60 60) u124 124),Z1173,Z1173⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,Z3263⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5093 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1474 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2458 u16 16),(R (R Z7296 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3591⟩,⟨⟨Z569,Z5303,Z569,Z569⟩,⟨Z1734,(R (R Z6342 u16 16) u80 80),Z1734,Z1734⟩,⟨Z2628,(R (R Z7472 u16 16) u80 80),Z2628,Z2628⟩,Z3878⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4736,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z989,(R (R Z5635 u60 60) u124 124),Z989,Z989⟩,⟨Z2156,Z6674,Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨Z276,Z4923,Z276,Z276⟩,⟨Z1217,(R Z5982 u88 88),Z1217,Z1217⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6942 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3323⟩,⟨⟨Z476,(R Z5164 u102 102),Z476,Z476⟩,⟨(R u93 Z1497 93),Z6184,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z7378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩,⟨⟨Z605,(R Z5383 u102 102),Z605,Z605⟩,⟨(R Z1815 u100 100),Z6440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),(R Z7576 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4781 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1024,(R (R (R Z5699 u60 60) u91 91) u124 124),Z1024,Z1024⟩,⟨Z2185,(R (R Z6784 u16 16) u80 80),Z2185,Z2185⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z321,(R (R Z4976 u60 60) u124 124),Z321,Z321⟩,⟨(R u82 Z1335 82),Z6022,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2329,(R (R Z7069 u16 16) u80 80),Z2329,Z2329⟩,Z3433⟩,⟨⟨Z502,(R (R Z5219 u60 60) u124 124),Z502,Z502⟩,⟨Z1553,Z6252,Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨(R Z692 u16 16),(R (R Z5440 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1834,(R Z6486 u88 88),Z1834,Z1834⟩,⟨Z2773,(R Z7646 u88 88),Z2773,Z2773⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨Z167,(R (R Z4823 u60 60) u124 124),Z167,Z167⟩,⟨Z1111,(R Z5801 u102 102),Z1111,Z1111⟩,⟨Z2224,Z6829,Z2224,Z2224⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z353,Z5043,Z353,Z353⟩,⟨Z1382,Z6064,Z1382,Z1382⟩,⟨(R u45 Z2385 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3505⟩,⟨⟨Z539,(R (R (R Z5255 u60 60) u91 91) u124 124),Z539,Z539⟩,⟨(R u96 (R Z1654 u88 88) 96),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2587 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3811⟩,⟨⟨(R Z771 u80 80),(R (R Z5496 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z2022 103),Z6550,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z7718,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z4556 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4576 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6560,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2835,Z7738,Z2835,Z2835⟩⟩,⟨⟨Z179,(R (R (R Z4846 u60 60) u91 91) u124 124),Z179,Z179⟩,⟨(R u82 Z1128 82),(R Z5810 u102 102),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2237,Z6844,Z2237,Z2237⟩,Z3211⟩,⟨⟨(R u40 Z360 40),(R (R Z5051 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1415,Z6078,Z1415,Z1415⟩,⟨(R u109 Z2409 109),Z7224,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩,⟨⟨Z551,(R Z5276 u100 100),Z551,Z551⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z5578 u60 60) u124 124),Z941,Z941⟩,⟨(R u109 Z2110 109),Z6636,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2858,Z7781,Z2858,Z2858⟩⟩,⟨⟨Z244,Z4904,Z244,Z244⟩,⟨(R Z1197 u88 88),(R (R Z5870 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2266 u60 60),Z6873,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u62 Z3278 62)⟩,⟨⟨(R u65 Z441 65),(R (R Z5112 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z6132,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2484 u80 80),(R (R Z7306 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3620⟩,⟨⟨Z580,(R (R Z5337 u60 60) u124 124),Z580,Z580⟩,⟨(R (R Z1759 u100 100) u102 102),Z6412,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2652 u60 60),(R (R Z7477 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4755,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R (R (R Z5663 u91 91) u100 100) u102 102),Z998,Z998⟩,⟨Z2166,(R (R Z6716 u16 16) u80 80),Z2166,Z2166⟩,(R u113 Z2939 113)⟩,⟨⟨Z290,(R (R Z4934 u60 60) u124 124),Z290,Z290⟩,⟨(R u93 Z1286 93),Z5992,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R Z6980 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨Z488,Z5183,Z488,Z488⟩,⟨(R u29 Z1506 29),Z6200,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩,⟨⟨(R Z613 u80 80),(R (R Z5405 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u40 Z1823 40),(R Z6458 u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z7586,Z2731,Z2731⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4796 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R (R Z5757 u100 100) u102 102),Z1035,Z1035⟩,⟨Z2197,(R (R Z6790 u16 16) u80 80),Z2197,Z2197⟩,Z3018⟩,⟨⟨Z332,(R Z4997 u91 91),Z332,Z332⟩,⟨(R u82 Z1347 82),Z6036,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u45 Z2334 45),Z7096,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩,⟨⟨Z507,Z5230,Z507,Z507⟩,⟨(R u29 Z1568 29),Z6270,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩,⟨⟨(R Z718 u80 80),(R (R Z5464 u100 100) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6508,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7667 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4587 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z921 82),(R (R (R Z5529 u60 60) u91 91) u124 124),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u40 Z2042 40),Z6576,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2844,Z7750,Z2844,Z2844⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4865 u60 60) u100 100) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1148,(R (R Z5840 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2241,Z6849,Z2241,Z2241⟩,(R Z3237 u61 61)⟩,⟨⟨(R u40 Z369 40),(R Z5063 u100 100),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u96 Z1450 96),Z6088,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7254,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3566⟩,⟨⟨(R Z561 u91 91),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6324 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4699 u60 60) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,(R (R (R Z5595 u60 60) u91 91) u124 124),Z960,Z960⟩,⟨(R u109 Z2122 109),Z6654,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7820,Z2868,Z2868⟩⟩,⟨⟨Z262,(R Z4909 u91 91),Z262,Z262⟩,⟨Z1204,Z5962,Z1204,Z1204⟩,⟨Z2281,(R (R Z6933 u16 16) u80 80),Z2281,Z2281⟩,(R u96 Z3310 96)⟩,⟨⟨Z455,(R (R (R Z5135 u60 60) u91 91) u124 124),Z455,Z455⟩,⟨(R u93 Z1490 93),Z6152,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R Z7340 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3637⟩,⟨⟨(R Z590 u16 16),(R Z5359 u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨Z2667,(R (R Z7482 u16 16) u80 80),Z2667,Z2667⟩,(R Z4001 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4765 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1008,(R (R (R Z5690 u60 60) u91 91) u124 124),Z1008,Z1008⟩,⟨Z2176,Z6755,Z2176,Z2176⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z297 u102 102),Z4952,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1307,Z6006,Z1307,Z1307⟩,⟨(R u109 Z2321 109),Z6992,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3359⟩,⟨⟨Z495,Z5203,Z495,Z495⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6216,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7419 u16 16) u80 80),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3719⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5412 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,(R Z6472 u88 88),Z1827,Z1827⟩,⟨(R u62 Z2748 62),Z7612,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4136⟩⟩,⟨⟨⟨Z160,(R (R Z4810 u60 60) u124 124),Z160,Z160⟩,⟨(R u93 Z1070 93),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2210,Z6808,Z2210,Z2210⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u103 Z336 103),(R Z5023 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1356,(R (R Z6044 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u45 Z2338 45),Z7175,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩,⟨⟨Z511,(R Z5237 u100 100),Z511,Z511⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6282,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7437 u16 16) u80 80),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3771⟩,⟨⟨Z722,(R Z5476 u102 102),Z722,Z722⟩,⟨(R u40 Z1940 40),Z6528,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2802,(R Z7675 u88 88),Z2802,Z2802⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z926 82),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u40 Z2046 40),Z6584,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2850 40),Z7755,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z193 u100 100),(R (R (R Z4873 u60 60) u102 102) u124 124),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1167,(R (R Z5847 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2246,Z6853,Z2246,Z2246⟩,Z3259⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5069,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1463 u91 91) u124 124),Z6096,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7282,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3578⟩,⟨⟨Z565,Z5299,Z565,Z565⟩,⟨Z1712,(R (R Z6332 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4728 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u81 81),(R Z5618 u102 102),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2150,Z6664,Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),Z7833,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z267,(R (R Z4918 u60 60) u124 124),Z267,Z267⟩,⟨Z1211,(R (R Z5972 u16 16) u80 80),Z1211,Z1211⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3319⟩,⟨⟨Z471,(R Z5158 u102 102),Z471,Z471⟩,⟨(R u93 Z1494 93),Z6164,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z7364,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3645⟩,⟨⟨Z599,(R Z5377 u100 100),Z599,Z599⟩,⟨(R Z1791 u39 39),Z6434,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7487 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4775 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1018 82),(R (R (R Z5695 u60 60) u91 91) u124 124),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2182,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2182,Z2182⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z308,Z4965,Z308,Z308⟩,⟨Z1330,Z6016,Z1330,Z1330⟩,⟨(R u109 Z2325 109),Z7055,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3384⟩,⟨⟨Z499,(R Z5213 u102 102),Z499,Z499⟩,⟨(R u93 Z1531 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5428 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u40 Z1831 40),(R Z6480 u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2754 62),(R Z7641 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z4817 u102 102),Z164,Z164⟩,⟨(R Z1091 u81 81),(R (R (R Z5783 u60 60) u100 100) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2217,(R Z6822 u88 88),Z2217,Z2217⟩,(R Z3051 u91 91)⟩,⟨⟨(R u103 Z345 103),(R (R Z5039 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1376,(R Z6056 u88 88),Z1376,Z1376⟩,⟨(R u109 Z2362 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩,⟨⟨Z522,(R (R Z5249 u91 91) u102 102),Z522,Z522⟩,⟨(R u96 Z1639 96),(R (R Z6298 u16 16) u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2578 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3795⟩,⟨⟨(R Z747 u16 16),(R (R Z5491 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2016 103),Z6544,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),Z7692,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R (R Z4503 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z932 u81 81) 82),Z5568,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u40 Z2050 40),Z6596,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2854 40),Z7776,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4891 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,Z5859,Z1190,Z1190⟩,⟨Z2253,Z6865,Z2253,Z2253⟩,Z3264⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5097,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1477 29),Z6118,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,(R (R Z7298 u16 16) u80 80),Z2467,Z2467⟩,Z3593⟩,⟨⟨Z573,(R (R Z5304 u60 60) u124 124),Z573,Z573⟩,⟨Z1735,(R (R Z6344 u16 16) u80 80),Z1735,Z1735⟩,⟨Z2647,(R (R Z7473 u16 16) u80 80),Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨Z88,Z4747,Z88,Z88⟩,⟨Z994,(R (R Z5640 u60 60) u124 124),Z994,Z994⟩,⟨Z2158,Z6676,Z2158,Z2158⟩,(R u113 Z2921 113)⟩,⟨⟨Z281,(R Z4925 u91 91),Z281,Z281⟩,⟨Z1220,(R Z5984 u88 88),Z1220,Z1220⟩,⟨(R u109 Z2313 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩,⟨⟨Z477,Z5174,Z477,Z477⟩,⟨(R u93 Z1498 93),(R Z6186 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z7379,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3689⟩,⟨⟨Z606,(R Z5385 u102 102),Z606,Z606⟩,⟨(R u40 Z1819 40),(R Z6450 u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2708 113),(R Z7577 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4061⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5701 u91 91),Z1025,Z1025⟩,⟨Z2186,(R (R Z6786 u16 16) u80 80),Z2186,Z2186⟩,Z2999⟩,⟨⟨(R Z323 u39 39),Z4978,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z6024,Z1336,Z1336⟩,⟨(R u45 Z2330 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨Z503,Z5221,Z503,Z503⟩,⟨(R u29 Z1564 29),Z6254,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R Z694 u16 16),(R (R Z5445 u91 91) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u40 Z1835 40),(R Z6488 u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7648 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4227⟩⟩,⟨⟨⟨Z172,Z4834,Z172,Z172⟩,⟨(R Z1117 u18 18),(R Z5803 u102 102),(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨Z2225,Z6839,Z2225,Z2225⟩,(R u62 Z3169 62)⟩,⟨⟨Z354,(R (R Z5044 u60 60) u124 124),Z354,Z354⟩,⟨Z1383,Z6066,Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3506⟩,⟨⟨Z542,(R Z5257 u91 91),Z542,Z542⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z6306 u16 16) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2588 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3821⟩,⟨⟨(R Z772 u80 80),Z5499,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2023 103),Z6552,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),Z7720,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4563 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24474 ok24474)
