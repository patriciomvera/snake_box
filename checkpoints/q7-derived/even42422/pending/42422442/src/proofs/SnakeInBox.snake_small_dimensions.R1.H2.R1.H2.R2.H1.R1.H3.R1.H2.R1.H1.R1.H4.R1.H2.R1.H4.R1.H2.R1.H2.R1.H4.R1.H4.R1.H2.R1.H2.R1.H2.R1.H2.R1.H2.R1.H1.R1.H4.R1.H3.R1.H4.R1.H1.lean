import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s32943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 8560262135479863541828) (lf 57349)) (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 614467) (lf 900818887292551220) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 8781587004781436207116) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 810727103535677456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 1130533258238197772) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 1134986279256612880) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 7379562404179991855128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 1130537660177088582) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549861) (lf 118760409858116) (lf 16980549861) (lf 16980549861))) (node (node (lf 84022336846697872777953286) (lf 819750800632234030) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 9076680864566774104072) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3408193) (lf 1153035867104346182) (lf 1597575)) (node (lf 99517413499013) (lf 138546787303459) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 918834385313693750) (lf 13758931077) (lf 13758931077)) (node (lf 1892515) (lf 118756785979406) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 8265042144118633463824) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 12349300792) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005))) (node (node (lf 9346855575561) (lf 83568655622168) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556881) (lf 1130538762373087342) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577773750) (lf 129756331606096) (lf 16577773750) (lf 16577773750))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 9002983960264349253640) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 9076897052742051069988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 9076843033735778336848) (lf 4630683653)) (node (lf 1515687) (lf 9297843639466133225488) (lf 1515687) (lf 1515687)) (node (lf 57729796874311) (lf 918844280918343752) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 8707836058382994440206) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957189) (lf 98966985793588) (lf 1140957189) (lf 1140957189)) (node (lf 1433745) (lf 8264852997332330070040) (lf 1433745) (lf 1433745)) (node (lf 112713566560397) (lf 16375832692) (lf 112713566560397) (lf 112713566560397)) (node (lf 909415) (lf 101166076067876) (lf 909415) (lf 909415))) (node (node (lf 936828446616682632) (lf 900827138461597726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564237461) (lf 6124994647185017716744) (lf 14564237461) (lf 14564237461)) (node (lf 2056427) (lf 130857722298476) (lf 2056427) (lf 2056427))) (node (node (lf 119307280490633) (lf 900819991971561526) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 9297969756748374245422) (lf 4362592311) (lf 4362592311)) (node (lf 1024093) (lf 8707529812508821061644) (lf 1024093) (lf 1024093)) (node (lf 3277079) (lf 7674737348549831868472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 8781713156148537688168) (lf 4764803079)) (node (lf 7181017131) (lf 7527046280379342618640) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527523827993837576) (lf 1130512367248523272) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 17181081620) (lf 7449927751) (lf 7449927751))) (node (node (lf 918813498284261508) (lf 878307490117713936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 783709903817916440) (lf 12282388627) (lf 12282388627)) (node (lf 16040845521) (lf 1107975678689460260) (lf 16040845521) (lf 16040845521)) (node (lf 7986913395) (lf 129753513033766) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 864785690750451747) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 8265042151815214858270) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 17180983304) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 9076545771971115532324) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1279072875734794252) (lf 105558888153123) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 864796144030826654) (lf 8265060175009817395246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 6125057699778824273932) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 9076897063737167347768) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 8707908145663846449220) (lf 155659)) (node (lf 1466531) (lf 112161125482572) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8265060178308352278580) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691536) (lf 9076770938758344933388) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 7379517363785671557136) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906121) (lf 16845488142) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 1153049057888632852) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96217938927759) (lf 878296495538143256) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 9298023787849274884120) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 140751448268880) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 900827139535339566) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 14564270233) (lf 8560181037701221892104) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 8707836070477622345764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3547567) (lf 9076770970644182138950) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1135030259721961539) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 1135007169977696310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 135249460641806) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 9298077826646756917264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 13288824902) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8560027923010472411158) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1224988445433233416) (lf 1134996726496591896) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 8264916051025648255006) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 140753998405750) (lf 7718232147) (lf 7718232147)) (node (lf 7986815065) (lf 17181573200) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846103) (lf 918841538447507508) (lf 48932092846103) (lf 48932092846103)) (node (lf 499765) (lf 918828887755554860) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 9076842994153359736840) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 7674728331454972461094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 1153051260938453072) (lf 11074084997)) (node (lf 15637880999) (lf 6715326490739862650896) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1135017065582346312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 82473304375316) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020005381) (lf 711647910458277904) (lf 3020005381) (lf 3020005381)) (node (lf 12953428113) (lf 6715389545532692463640) (lf 12953428113) (lf 12953428113)) (node (lf 130306960629957) (lf 2097307) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 118758262374436) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 86867190505502) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443285653) (lf 90169080578056) (lf 16443285653) (lf 16443285653)) (node (lf 1711436585126035516) (lf 135255903092846) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 972861642219094152) (lf 100061330038838) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 91268860657676) (lf 1810637) (lf 1810637)) (node (lf 3391773) (lf 9076734934150581715000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1153055660595642472) (lf 2617434119)) (node (lf 15772000427) (lf 6641611572038928285712) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130533257969762312) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 8560036929110215540756) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401540) (lf 918813493921341456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579237) (lf 7084360455804573614104) (lf 31339638579237) (lf 31339638579237)) (node (lf 13624729743) (lf 1130522264866586662) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 107764488110136) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 918828892922937388) (lf 10268876933) (lf 10268876933)) (node (lf 12953526453) (lf 9298077834343338311710) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215052822) (lf 7674593206973476683784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720439936224313406) (lf 8560118002699601379364) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1288081174635470870) (lf 1008911880586788928) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 9298167915131978907694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 8560027917512914272268) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326245) (lf 7969885260326791331908) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1153052359644790852) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1008918473160097859) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 82472901722126) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277828) (lf 3195253) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12684992653) (lf 9297978747454954586128) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 1130517865612050452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 114359276273686) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 819744752580083736) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 8265060162915189489688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 140751985139800) (lf 14027432137) (lf 14027432137)) (node (lf 974903) (lf 118760544075846) (lf 974903) (lf 974903))) (node (node (lf 6715326495144419672198) (lf 107214061355054) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 819749695953223724) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 7969930263337716285448) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 1153040262869221412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1153051260267364422) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 6420151563962208682000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 8265042170506912530496) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 7305649321597894688782) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 12819226767) (lf 6346391613663047041048) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 14496784472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 9076626829067826954262) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724190736521) (lf 878296495940796446) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7084333437505344225310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449555) (lf 8707493781512778776584) (lf 16443449555) (lf 16443449555)) (node (lf 7852597305) (lf 134154915053656) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846089) (lf 1008905283517022260) (lf 48932092846089) (lf 48932092846089)) (node (lf 1024061) (lf 1135001672419557420) (lf 1024061) (lf 1024061)) (node (lf 1663131) (lf 1153051256106614792) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 8707800042780114944038) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 9076843038133824847960) (lf 13221601413)) (node (lf 15637880997) (lf 711647911733346320) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 9298167931624653324364) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 101165002326036) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 774702704563159064) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1130511269615927332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 134151425392676) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 1008913529518686238) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 9297978755151535980574) (lf 4362543159) (lf 4362543159)) (node (lf 1098997070428668052) (lf 108860778528776) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141304224653533) (lf 17181884534) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 972878684850651272) (lf 1008913531129298998) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516143) (lf 864786791738638382) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 114358605185036) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 9002983986652628320312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1153056760912593012) (lf 10134560903)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 140747891343368) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 89619862044688) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 8264952076524132401176) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159878) (lf 1130537659237564472) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 94563771899948) (lf 1237015) (lf 1237015)) (node (lf 864792845495992472) (lf 6641611587432091074604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 7969822176946659196936) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 9076626836764408348708) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999886538786652302) (lf 1135014321366990912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 7969741114352389636108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 1153030369411907652) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8560226107782356140102) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1135019269370642508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 8265006136212335362102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709974640019669132) (lf 8265006115321614434320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328511995280900106) (lf 1107970730551590934) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315742765) (lf 130851950936086) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222791) (lf 900803493190197272) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 9298167903037351002136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 1130534364192292972) (lf 14027399313) (lf 14027399313)) (node (lf 16577872102) (lf 135253218738246) (lf 16577872102) (lf 16577872102))) (node (node (lf 819742003801809030) (lf 1008913530592428078) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 9076734907762302648328) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 9076843009546522525732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8707836094666878156880) (lf 1409392645)) (node (lf 100617059360903) (lf 7379382255796850196496) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 9298077853035035983936) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1153011674090078222) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433773) (lf 7084261376612771282968) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114897932) (lf 15838961772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 1153040261929697302) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731940489) (lf 864780749256523806) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832836805) (lf 81372987424776) (lf 14832836805) (lf 14832836805)) (node (lf 1693418338862694456) (lf 130857453863016) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462601) (lf 1135014320561684532) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 7379508373079091216430) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 78074720927756) (lf 8389402717) (lf 8389402717)) (node (lf 3293461) (lf 8707908129171172032550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1153052360986968152) (lf 1105927)) (node (lf 15637880969) (lf 6641602564839673528336) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852041) (lf 10402988040) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 127553281785876) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 6715398552731947221016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027415751) (lf 1044925283906158628) (lf 14027415751) (lf 14027415751)) (node (lf 202317522370664) (lf 107763280150566) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3556941843) (lf 783720896249823267) (lf 3556941843) (lf 3556941843)) (node (lf 3825639449) (lf 8265006123018195828766) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 129751499767816) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131228) (lf 7969741127546529169444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 156134677839884) (lf 900825483422752832) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575583) (lf 900815588757667886) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 130851279847436) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 9003074058645175894072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 16845471756) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 1153030366190682132) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 1008895936393117712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 7527091320773662916632) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065127054) (lf 1130533261996294212) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852564533) (lf 135252279214136) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 7527055302971760164908) (lf 516147) (lf 516147)) (node (lf 5973401625) (lf 7969876220142187741192) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 918844288233209928) (lf 1335331) (lf 1335331)) (node (lf 17248559289) (lf 864790090273521716) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 1153029266142167052) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 8781587035567761784900) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 8707836088069808390212) (lf 90117)) (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 9002947933666353479692) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856010252) (lf 8264952072126085890064) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 140747891376140) (lf 128106595131529) (lf 128106595131529)) (node (lf 860263) (lf 1153040261795479572) (lf 860263) (lf 860263))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 7527136356769936703512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 1130538759688732742) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 127556503011396) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438467608) (lf 1153029265873731592) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 9002902910864219226148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3473729) (lf 8560262136579375169606) (lf 1204363)) (node (lf 125906229436549) (lf 138549404860502) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663115) (lf 16845832248) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 6789140491931134230550) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 107212584960024) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 7379472335485979164702) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085524113) (lf 140754334629998) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913385) (lf 130855843250256) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 878307492533633076) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 900814489246040108) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 9076770936559321677832) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 1153056755543883812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 1153049061915164752) (lf 4630814725)) (node (lf 1368201) (lf 6346391609265000529936) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 8265060189303468556360) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1153040261392826382) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020038157) (lf 734170311808974864) (lf 3020038157) (lf 3020038157)) (node (lf 12953444497) (lf 9297870665461944008728) (lf 12953444497) (lf 12953444497)) (node (lf 121510062301381) (lf 16846323828) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 107763145932836) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 918823944785068062) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 810734800117071902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449493) (lf 7305586267904576503816) (lf 16443449493) (lf 16443449493)) (node (lf 2072701) (lf 135255768875116) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007061) (lf 900819985864613942) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 82472767504396) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 1153030368606601272) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 9003074085033454960744) (lf 1543626759)) (node (lf 7181033515) (lf 774698306516647952) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485861384) (lf 936833943771676680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 6789140490831622602772) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 900809545336029200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 8264925054926368129048) (lf 16308953267) (lf 16308953267)) (node (lf 14966988943) (lf 1130538757407031332) (lf 14966988943) (lf 14966988943)) (node (lf 7852679219) (lf 130853024677926) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 864785697394393132) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 9298059819944828796958) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 8707601867903835865096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 7231952429390097743908) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 105558888177728) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9298077843139431333934) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1153055657374416952) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 9076843027138708570180) (lf 548875)) (node (lf 1351717) (lf 112155958018115) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1153040261258608652) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 3539313) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 7527091316375616405520) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 1130493675953225742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 90170020102166) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 783709901133471768) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460757) (lf 900803494129762328) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750363153) (lf 1130533263338471512) (lf 53331750363153) (lf 53331750363153)) (node (lf 974963) (lf 135253084520516) (lf 974963) (lf 974963))) (node (node (lf 100615582834823) (lf 918829986595848227) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 8707754990291166740488) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 8781623046772594769956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1153040265150922822) (lf 1597587)) (node (lf 10847144912193109418018) (lf 1135030264486920288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504384708614) (lf 9298167919530025418806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 17181032462) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1008885487811346448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 16845946950) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 9076536757075279380502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851340) (lf 1134990677303123992) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 76974940848136) (lf 1990867) (lf 1990867)) (node (lf 7986815033) (lf 127557845188696) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 98966985949236) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 8265060173910305767468) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 1153049057083326472) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 1153029267886997542) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 1153056758496673872) (lf 13221568645)) (node (lf 1515685) (lf 7084261372214724771856) (lf 1515685) (lf 1515685)) (node (lf 48933703852101) (lf 9298167929425630068808) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 8559964871516177481748) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489029) (lf 878288798419763216) (lf 5167489029) (lf 5167489029)) (node (lf 1581201) (lf 7084324427007554584600) (lf 1581201) (lf 1581201)) (node (lf 121509793800333) (lf 2097403) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 127554355527716) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 107212987613214) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269854691524) (lf 91268592222216) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 14020088509751603462204) (lf 17181818990) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 972878684850667668) (lf 107214598225974) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 9297978763947629002798) (lf 4228309023) (lf 4228309023)) (node (lf 2072797) (lf 101164465455116) (lf 2072797) (lf 2072797)) (node (lf 3440925) (lf 1153035866164822072) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1153056760107286632) (lf 4764917767)) (node (lf 11745452171) (lf 6715398548333900709904) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118569510) (lf 8560117993903508357140) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1171471) (lf 918823943845543952) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 7379508360984463310872) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966907023) (lf 1130537658029604902) (lf 14966907023) (lf 14966907023)) (node (lf 16577880275) (lf 108863999754296) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147957909) (lf 918841537910636588) (lf 12147957909) (lf 12147957909)) (node (lf 106115288703129) (lf 1008893184392740894) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 8707610875103090622472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224555201) (lf 8707691955289546227748) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1288081174635470862) (lf 1008911876090257472) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 7084369478396991160372) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 8781388846397831544844) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1153055658179723332) (lf 1138821)) (node (lf 10773348927599370608674) (lf 1008918479804039244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940559313576148996) (lf 7379562420672666271798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 1153003977508569102) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349229) (lf 7379562399781945344016) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769480) (lf 1130522263658627092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 118757322850326) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 9298077831044803428376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 1130533264412213352) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 127556637229126) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 1008901980485435427) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1153055658313941062) (lf 1409359877)) (node (lf 12282355879) (lf 6641512492847125954576) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 9298059838636526469184) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 7969732108252646506510) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 16040583343) (lf 6420178589958019465240) (lf 16040583343) (lf 16040583343)) (node (lf 100344237589254090412032012) (lf 16846094424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1153030366324899862) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956877) (lf 783715955963707422) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 7379481342685233922078) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352149) (lf 78074452492296) (lf 14564352149) (lf 14564352149)) (node (lf 7852466233) (lf 135254426697816) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560988180) (lf 1008905279020490804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1153052355618258952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 1153035864956862502) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 1153049062452035672) (lf 11074183301)) (node (lf 1515657) (lf 8264852992934283558928) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 1135030259721961558) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 107762072190996) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187603) (lf 8264916047727113371672) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 891802896575283236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 135250937036836) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161207443) (lf 1134996726899245086) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 7379562407478526738462) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269451923604) (lf 114358336749576) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224653501) (lf 6789149506826970382372) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302683) (lf 1135007172595253302) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 8265006131814288850990) (lf 516127) (lf 516127)) (node (lf 794719) (lf 118756651761676) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 9076770962947600744504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 783705505771405328) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 698136016963354636) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 8560172037099036901396) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 79170609111056) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412501) (lf 9297969744653746339864) (lf 64324987412501) (lf 64324987412501)) (node (lf 999913480043151502) (lf 1130538758749208632) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389566579) (lf 129754720993336) (lf 8389566579) (lf 8389566579))) (node (node (lf 17044108140563) (lf 107213927137324) (lf 17044108140563) (lf 17044108140563)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 1153022668803866632) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459926) (lf 918844280247222307) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559295) (lf 9297978767246163886132) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490649) (lf 7674674273965792755724) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 7969930296323065118788) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 8707800060372300988486) (lf 1138823)) (node (lf 12148121765) (lf 123156241842262) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 9298023804341949300790) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 107761669537806) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 3424633) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 9298023783451228373008) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 1130538756467507222) (lf 1679563) (lf 1679563)) (node (lf 7315693613) (lf 134150485868566) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745353871) (lf 918823944382414872) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 1130537662727225452) (lf 15101206673) (lf 15101206673)) (node (lf 135805928259766) (lf 17181491270) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 819742003734659206) (lf 1135002774548742190) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 864785692227010604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 1153035862943596552) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1153049058962374692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1153040265822011472) (lf 2483134469)) (node (lf 127005875364007) (lf 7526956208386795044880) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1008911876090413120) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1153022669206519822) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 12953444525) (lf 7379409281792660979736) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 16846258284) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1153049058022850582) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 864777994370547742) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482329) (lf 8707529810309797806088) (lf 16443482329) (lf 16443482329)) (node (lf 1693418338057388088) (lf 134155988795496) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119307280507017) (lf 864791194952532022) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 794717) (lf 81373255860236) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 1153052357631524902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 9076897081329353392216) (lf 1006706695)) (node (lf 1044936279761125512) (lf 6715389541134645952528) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 129752305074196) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 819744752043212816) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 7084333434206809341976) (lf 12282405043) (lf 12282405043)) (node (lf 14027415695) (lf 1130531060825522212) (lf 14027415695) (lf 14027415695)) (node (lf 202317522370640) (lf 108862791794726) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 3556974613) (lf 783720904101576748) (lf 3556974613) (lf 3556974613)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 130851011411976) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345000124) (lf 8560036937906308562980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 156136825323532) (lf 900827140743299136) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 134149814779916) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 1153051259327840312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 11068316684945203691532) (lf 7084360451406527102992) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 738675560435449868) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 8560226080294565445652) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879765196810) (lf 1008885487811190800) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 64324987297813) (lf 819738700836945944) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770662473870) (lf 1130538759554515012) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329300533) (lf 17181376568) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30238650327059) (lf 1008913530458210348) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 783720898934194220) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 8560172030501967134728) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 109956934729763) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 7969930265536739541004) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 9002947964452679057476) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 9002983993249698086980) (lf 90119)) (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298059832039456702516) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 1153035863212032012) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 9297969740255699828752) (lf 11611234469) (lf 11611234469)) (node (lf 128107668971721) (lf 1130484879860072462) (lf 128107668971721) (lf 128107668971721)) (node (lf 860233) (lf 8707908119275567382548) (lf 860233) (lf 860233))) (node (node (lf 87420906365063) (lf 774702701744513048) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 864774697110732824) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1130533262801600592) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 129755526299716) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301523) (lf 864786790463569966) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 7674737322161552801800) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 9076689887159191650340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3506497) (lf 8707836089169320017990) (lf 1335435)) (node (lf 8412526040113556504708) (lf 138546787303491) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315))) (node (node (lf 13490135177) (lf 3375485) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852390) (lf 918813494592765968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 13154607172) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 7305649325995941199894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 1008889885857701912) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 1130538762775740532) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913369) (lf 134154378182736) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 900818886352863267) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 8265042159511796252716) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 1153040260990173192) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 7674674288259443916838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 1908903) (lf 6420178585559972954128) (lf 1908903) (lf 1908903)) (node (lf 57730333745223) (lf 9298077857433082495048) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 8707908115977032499214) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167521805) (lf 878285499884830736) (lf 5167521805) (lf 5167521805)) (node (lf 1581229) (lf 6420241640352802766872) (lf 1581229) (lf 1581229)) (node (lf 130306155323589) (lf 16510050422) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 108862657576996) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 918821190502998046) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482309) (lf 7969669054559328321544) (lf 16443482309) (lf 16443482309)) (node (lf 1711436585663037500) (lf 17181802604) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119309428007049) (lf 918834390481076278) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 8707538819708075819020) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 7969930289725995352120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 1153051262549065832) (lf 2617368583)) (node (lf 11745468587) (lf 8264916043329066860560) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 972862740790706184) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 7305649324896429572116) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891648401546) (lf 900799095143686160) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 9297942723055982067736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 1130511269750145062) (lf 16040730767) (lf 16040730767)) (node (lf 7986896947) (lf 135251071254566) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925139) (lf 900814488306475052) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719513) (lf 918821191174160414) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 1153011673687425032) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 210014640521278) (lf 7305739405685070168100) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1288063580368977934) (lf 107215269314624) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 1008901980485763118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 7305649320498383061004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 1153056756886061112) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 1153049061109858372) (lf 548883)) (node (lf 29140078338053) (lf 112163272966220) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 1008905279020646452) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 9003074034455920082956) (lf 843843) (lf 843843))) (node (node (lf 9740205143286557491204) (lf 3391859) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185293) (lf 819734302790434832) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 936833944174329870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 101165136543766) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 810737553325326360) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 9298059816646293913624) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 1130537661385048152) (lf 5436416017) (lf 5436416017)) (node (lf 974951) (lf 17181474884) (lf 974951) (lf 974951))) (node (node (lf 100615985488019) (lf 918829992434565166) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 123159866572952) (lf 9002902895471056437256) (lf 123159866572952) (lf 123159866572952)) (node (lf 3416479) (lf 9002983975657512042532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8707908146763358076998) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 5829855753602429288464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 11745452175) (lf 1134986279256768528) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 13959913552) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7305658333195195957270) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250851336) (lf 1135014318682636312) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 6641611579735509680158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (node (lf 7986683961) (lf 129756868477016) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945329673) (lf 98961818411060) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 9298077842039919706156) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 8781713103371979554824) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 7674737338654227218470) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8707908156658962727000) (lf 10000375941)) (node (lf 1351817) (lf 7379409277394614468624) (lf 1351817) (lf 1351817)) (node (lf 57729796874309) (lf 1008918473160179788) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167751181) (lf 774698303698001936) (lf 5167751181) (lf 5167751181)) (node (lf 105564794618000) (lf 7379472332187444281368) (lf 105564794618000) (lf 105564794618000)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 129753378816036) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1008895937332641822) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 819741999371829278) (lf 3825655861) (lf 3825655861)) (node (lf 990910679371776148) (lf 101164197019656) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141304224719085) (lf 135256305746036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7969822186296669536392) (lf 1008906383028650038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516151) (lf 7379562416274619760686) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 8560262128882793775160) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1153052362329145452) (lf 4765048839)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 1130537656016338952) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 8781478922788425629716) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 918841536031588368) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864371) (lf 7527082313574408159256) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 1130538757541249062) (lf 16040648847) (lf 16040648847)) (node (lf 16577880243) (lf 114361557975096) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 94563771711523) (lf 12147925125) (lf 12147925125)) (node (lf 12416622745) (lf 1134993975838162974) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1153012773199069192) (lf 1777753) (lf 1777753)) (node (lf 17249042656) (lf 8781478931584518651940) (lf 17249042656) (lf 17249042656))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028280) (lf 7379517383576880857140) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 9076536751577721241612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 8707755023276515573828) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1153056757691367492) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1135019267223158860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940561512599404548) (lf 7527136373262611120182) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885))) (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 15906218125) (lf 7527136352371890192400) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 1130534358286712852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 127553416003606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 878307490654584856) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1008889885857857560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 1071984265065775208) (lf 14027432081) (lf 14027432081)) (node (lf 7986896983) (lf 129755660517446) (lf 7986896983) (lf 7986896983))) (node (node (lf 819742003801809042) (lf 1008901984982138926) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 8707800026287440527368) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 8781695104366632828964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 1153056757825585222) (lf 2483101701)) (node (lf 12282290311) (lf 6715299469142098378768) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 918839882871832640) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 16040452239) (lf 6641539518842936737816) (lf 16040452239) (lf 16040452239)) (node (lf 100344827885064449117683724) (lf 15570526312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 8707800033984021921814) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956873) (lf 810737553727979550) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091735) (lf 7527055295275178770462) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443400389) (lf 8707502788712033533960) (lf 16443400389) (lf 16443400389)) (node (lf 7047159865) (lf 17181638744) (lf 7047159865) (lf 7047159865))) (node (node (lf 84122774184073) (lf 1008913530995081268) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1153055654153191432) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 8707836071577133973542) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 8781713147352444665944) (lf 13221666949)) (node (lf 1908921) (lf 9297870661063897497616) (lf 1908921) (lf 1908921)) (node (lf 57729259970569) (lf 698134917183275016) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 114359142055956) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 783705504496336912) (lf 112711552835723) (lf 112711552835723)) (node (lf 7717953587) (lf 9297933715856727310360) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 1130512369127571492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 17181212708) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 7527136360068471586846) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269854576788) (lf 118756383326216) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141304224522429) (lf 7231871364596804927524) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269907) (lf 1135014320695902262) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 9298023799943902789678) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 127552744914956) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 9003056044246666379320) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 8264925050528321617936) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 1130484879725854732) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 9002893894868871446548) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750407) (lf 107212048089104) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 1130512371275055172) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679221) (lf 130854232637496) (lf 7852679221) (lf 7852679221))) (node (node (lf 30238650343447) (lf 1008900880973791267) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 7305793433487435923464) (lf 5973401673) (lf 5973401673)) (node (lf 17248813248) (lf 7305793448880598712356) (lf 17248813248) (lf 17248813248))) (node (node (lf 999903581552459918) (lf 918844286085726280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559225) (lf 7379562419573154644020) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 8707691942095406694412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 8560226106682844512324) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002947965552190685254) (lf 1204359)) (node (lf 12148056197) (lf 123151745466435) (lf 12148056197) (lf 12148056197)) (node (lf 15369576645) (lf 900819986804178998) (lf 15369576645) (lf 15369576645)) (node (lf 1990887) (lf 108861181181966) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 7527172381168909221904) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 11007123492) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 135249997512726) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 918841536568459288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 6641602572536254922782) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 140754334613612) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577872054) (lf 118761215164496) (lf 16577872054) (lf 16577872054))) (node (node (lf 1253401) (lf 1135002771931029550) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 8560262102494514708488) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 9076861023945032040484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8707908152260916215888) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 684626313969074192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1135012667535835200) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8707800029585975410702) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957195) (lf 3506559) (lf 1140957195) (lf 1140957195)) (node (lf 11745468561) (lf 7526983234382605828120) (lf 11745468561) (lf 11745468561)) (node (lf 130306155323595) (lf 15973179502) (lf 130306155323595) (lf 130306155323595)) (node (lf 909419) (lf 1153056754604359702) (lf 909419) (lf 909419))) (node (node (lf 14026940557) (lf 878307491057238046) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 7084360459103108497438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836757) (lf 1153002877594271752) (lf 14832836757) (lf 14832836757)) (node (lf 2072827) (lf 135255500439656) (lf 2072827) (lf 2072827))) (node (node (lf 119309428007063) (lf 864791188510081078) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 810743596210094126) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 7231790286609372577804) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 7674728341350577111096) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1153055659521900632) (lf 1543577607)) (node (lf 1400875) (lf 7084324422609508073488) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1130504670667014152) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 130851816718356) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 864780748316999696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 7379481339386699038744) (lf 12148170899) (lf 12148170899)) (node (lf 16040730823) (lf 1130534359360454692) (lf 16040730823) (lf 16040730823)) (node (lf 202317522337872) (lf 114360350015526) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 3556941829) (lf 878297596391964716) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 7527172388865490616350) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 134149546344456) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513899808129212) (lf 8781397866791225835556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156136825651220) (lf 918839888039215168) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292319) (lf 9298059828740921819182) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 135249326424076) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 9076870042139403075640) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 7379508356586416799760) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 882790748511567884) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8707800032884510294036) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879765196806) (lf 1008913528579162128) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1130533262130511942) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798452) (lf 108864805060676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47832446984211) (lf 1135001675037114412) (lf 47832446984211) (lf 47832446984211)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 53332287234073) (lf 8707745983091911983112) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7969885242734605287460) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 109956934729795) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 8560226075896518934540) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408175) (lf 9076734940747651481668) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 1153040265016705092) (lf 548871)) (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 918833285802065972) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 8707836057283482812428) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234445) (lf 7084369458605781860368) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013001) (lf 10403037198) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 9003056024455457079316) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956871) (lf 774708756306296856) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 8265006119719660945432) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448785) (lf 1130537660848177232) (lf 5436448785) (lf 5436448785)) (node (lf 1135041812513980596) (lf 130855037943876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 900815587818102830) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 810742496698466348) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 7969885227341442498568) (lf 15101272217) (lf 15101272217)) (node (lf 3318163) (lf 8560262117887677497380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3522881) (lf 9002983994349209714758) (lf 1597579)) (node (lf 1368103) (lf 138551552344150) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 1008906378532274230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328842320922066958) (lf 8265060158517142978576) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921869) (lf 16845930564) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 7969732112650693017622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 1008913529116033048) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 774706003098042398) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 140754334679156) (lf 1728595) (lf 1728595)) (node (lf 7986913337) (lf 135253889826896) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 918833290969448500) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 9298059827641410191404) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1153022670817132582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 9003074071839315427408) (lf 10000343173)) (node (lf 12416508041) (lf 6641539514444890226704) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1008916274136924232) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 734173610343907344) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417361) (lf 6641602569237720039448) (lf 1417361) (lf 1417361)) (node (lf 114912724033677) (lf 16846340214) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 114360215797796) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 9297969747952281223198) (lf 1515577) (lf 1515577)) (node (lf 14832672917) (lf 1153003977105915912) (lf 14832672917) (lf 14832672917)) (node (lf 1711436585662906428) (lf 134156391448686) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 828746454143238280) (lf 100066497577014) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 819750795464851502) (lf 532543) (lf 532543)) (node (lf 16980386013) (lf 90169349013516) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 8707800052675719594040) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 9076897090125446414440) (lf 4764852231)) (node (lf 11611234443) (lf 9297933711458680799248) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 1130522262853320712) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 8560027921910960783380) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 900827137522073616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 16040681671) (lf 1130512369261789222) (lf 16040681671) (lf 16040681671)) (node (lf 13651122103080490516530) (lf 17181229094) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 99516071190661) (lf 900827139401121836) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 8265060166213724373022) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 7969822192339821985828) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1288081172555022350) (lf 1008911876090232867) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 1135002771931185198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 7969732107153134878732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 7674737355146901635140) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1008918477656555596) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 1135006070466068532) (lf 55530505183301) (lf 55530505183301)) (node (lf 106994141370981130044981282) (lf 1153052355886694412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143287027277830) (lf 3424627) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15906218149) (lf 8264961079325340647440) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 1130494775867523092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 108861718052886) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 878300893584719896) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 918817892639277080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 1130538760896692312) (lf 6510223377) (lf 6510223377)) (node (lf 974935) (lf 114362497499206) (lf 974935) (lf 974935))) (node (node (lf 100615985488007) (lf 95668451065902) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7527091331768779194412) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1153030365385375752) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 9076770951952484466724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1153049061244076102) (lf 1089541)) (node (lf 10847144912192639614982) (lf 6346364587667236257808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 900825484362317888) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 6789140487533087719438) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 9298167898639304491024) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 16846028880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 7674674279463350894614) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1225023080250834952) (lf 774708756708950046) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104703966975552176150) (lf 6715398556030482104350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352197) (lf 7969624018563054534664) (lf 14564352197) (lf 14564352197)) (node (lf 7852597337) (lf 130856380121176) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846101) (lf 107214464008244) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107757) (lf 1008900880974135340) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 9003074032256896827400) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 1153030367398641702) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 9003056061838852423768) (lf 11074117765)) (node (lf 1908901) (lf 7526983229984559317008) (lf 1908901) (lf 1908901)) (node (lf 44535120437257) (lf 1135019264605601868) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7527046284777389129752) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1130504672546062372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 130852890460196) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 1008893184392585246) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 8264961087021922041886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854691476) (lf 107761266884616) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141304224719037) (lf 17181868148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972878684850667656) (lf 1008906378532118582) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 8707836081472738623544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 1153055660864077932) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 7379481334988652527632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 1130538755527983112) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9076626827968315326484) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 79170608848912) (lf 17043571204103) (lf 17043571204103)) (node (lf 29140480991253) (lf 810731501582188568) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845455) (lf 1130522266074546232) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 118759604551736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 94568939438124) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 9298167906335885885470) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 7674674271766769500168) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249042624) (lf 9002839860469435924516) (lf 17249042624) (lf 17249042624))) (node (node (lf 855771350710796430) (lf 1135012670153392192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011896) (lf 7527091336166825705524) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401323098192) (lf 7674593209172499939340) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227943) (lf 9002902928456405270596) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 7969930297422576746566) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1135019264605519939) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758963909) (lf 864791189785149494) (lf 13758963909) (lf 13758963909)) (node (lf 1876163) (lf 91268994875406) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3375481) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884133) (lf 864770299064221712) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1130538756333289492) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 129752439291926) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 900803493189935128) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 1134990677303279640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 140753058881640) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 130855172161606) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 1008901980485607470) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056363) (lf 7379562415175108132908) (lf 2056363) (lf 2056363)) (node (lf 1558297154291384394) (lf 9002947931467330224136) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3383707) (lf 9003056033251550101540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 8560262142076933308496) (lf 4630585349)) (node (lf 15503646887) (lf 7084234350616960499728) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 8265060184905422045248) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 9076536752677232869390) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 6715326495137909162008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 16846225512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1153035863883120662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026940559) (lf 878300893987373086) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 783713202352799774) (lf 135802102669463) (lf 135802102669463)) (node (lf 14161584277) (lf 1152999579059339272) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338862825560) (lf 129757942218856) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280507029) (lf 1135006073083625524) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 1153056753664835592) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 1153040263003439142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 9003074076237361938520) (lf 13221798021)) (node (lf 1908873) (lf 6420241635954756255760) (lf 1908873) (lf 1908873)) (node (lf 57730333810761) (lf 698136016694919176) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 118757188632596) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 878297594512916496) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717969971) (lf 6641611576436974796824) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898083468) (lf 1130522264732368932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 101166210285606) (lf 7315726417) (lf 7315726417))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 864777995645616158) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 127552476479496) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664527037) (lf 7305658340891777351716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269899) (lf 900825489529700416) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 7527172397661583638574) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 129751768203276) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 9076843020541638803512) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 9297942718657935556624) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 10403020812) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8560181044298291658772) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 1008885487810928656) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 7379517368183718068248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 936856485035114564) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389566517) (lf 134152767569976) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836387863) (lf 1008900885470511148) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 48934106505241) (lf 7674728314962298044424) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 7969876235535350530084) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 918844280247222339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 7527136372163099492404) (lf 17248559293) (lf 17248559293)) (node (lf 123709890961617) (lf 8781478918390379118604) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 8707800059272789360708) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 9076734941847163109446) (lf 1335431)) (node (lf 15369412773) (lf 123158389325910) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 8265042165009354391606) (lf 15369609413) (lf 15369609413)) (node (lf 1892547) (lf 114358739402766) (lf 1892547) (lf 1892547))) (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 61026049810447) (lf 900799096083251216) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 11141341222) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 17181098006) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 83568655360024) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 6715389548831227346974) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 1130537662861443182) (lf 114912724066449) (lf 114912724066449)) (node (lf 135805928259766) (lf 127557308317776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 9298023798844391161900) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 8707836055084459556872) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 9076870031144286797860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 8781695128555888640080) (lf 2483200005)) (node (lf 1368229) (lf 8264825971336519286800) (lf 1368229) (lf 1368229)) (node (lf 48933703852103) (lf 9298167925027583557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1153035863346249742) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020005387) (lf 3539327) (lf 3020005387) (lf 3020005387)) (node (lf 1581231) (lf 711652309779857432) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 91270471270436) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940553) (lf 900806791725080606) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449541) (lf 82472499068936) (lf 16443449541) (lf 16443449541)) (node (lf 2056435) (lf 17181769832) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 8559955859918876213260) (lf 761933) (lf 761933)) (node (lf 3227927) (lf 1153029269094957112) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 1153056759033544792) (lf 2617319431)) (node (lf 3154485291) (lf 7379472327789397770256) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 1130511267736879112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 135249863294996) (lf 7986864231) (lf 7986864231))) (node (node (lf 774698310208405636) (lf 864770297789153296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 7527055291976643887128) (lf 16308936883) (lf 16308936883)) (node (lf 14027382927) (lf 1130537657895387172) (lf 14027382927) (lf 14027382927)) (node (lf 202317388120144) (lf 118758396592166) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10182836929063844724740) (lf 810742501865848876) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 900806792664645662) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 135249057988616) (lf 65426781003799) (lf 65426781003799)) (node (lf 9335178535360133824700) (lf 9002758795676143108132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651212) (lf 918839882200670272) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819226783) (lf 918829987267182638) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 17181016076) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 1153052358839484472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 7527082309176361648144) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 936833944040112140) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1153035863748902932) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 1134996725959720976) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 9297978751853001097240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1130534361642156102) (lf 5436448841) (lf 5436448841)) (node (lf 16980549875) (lf 114362363281476) (lf 16980549875) (lf 16980549875))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371881738282) (lf 9297942734051098345516) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510288921) (lf 9002893888271801679880) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 109964249710664) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 9445746397716005191888) (lf 8707800028486463782924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457327) (lf 1153035866970128452) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p32943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404851ad88d21a228d5c669229146a61fe91a8a29b1f243ea482da29a20b28d4c0370825469e0fe8667065608ba8d2c1fd0cd208ba38fc31b0e3d468e41d919d045946863cf919f903a20f47f0429187fe19942ab8428850f0a44143839aa33b21943f8477b8ef620aa8cdc6752333435c8cbc6230d9d465614a84cd01c5464e1fe863d08254646332856108510c1e026802301620c1c1cd518f811a1e76432879c868719ec03a843286830d041c58342a25b07ec89648818fde1e9e44a87a68f8300440c9438391021f0218cc51b225d087610e816d062b0c641c18314a31b1d948c5d08503d146262ee8604a30f147435a4199833239440d68eee833306ac0d88e56832b066400e8194a30b0f142ea9118a307126c27946b9829605ba35ac5c30b0a1802309c6b90c261ad28c0c5bd018e4494351828122ff22b43fcc8890ff145f612f82a8a2f7195411251798a6e16ca8bbc68d0d9d45d605780dea2e7044401651718b8618026ffc0c71bfd45be1ed833aa2db052c0c9516b8c22184c367509da13a0aa28b4c64d21d108560fd803b04f208528b3c0af0239459605780e28e431cf43b8471d8e3a187439050bd83a642f42d95163840a08f633e823ca2c316642ce84f08c13170c89741f38bc207ca303c6090b32181a8afc8bf10370dfc414881aa2bb0cb445c880f913a203a0fac3df03e9456e1eb86cea2b3177c3005157815e0382448c83711462242183c30702dd099e1038267005945260309148906b0c84117477b8ef620d421346ef8a561bba82dc01f0c593f86334842787fe109a159c2b30d9d3f4e7f087310e5e3f4a7f0cfe10e6a416a10cc63f0432224e37e87e51102224a8aac2db07353f3639387251f99454e8518798a2a31774279514f81161f863f0914d91461e6a8a5c52f0b6545261ff84270116451e41a88a10f3144ee316873f0dd616ca898c64b0e9a1abc89d84c90a7e44c28a2c35306b6304a453c3c307cd1e36453878d10d217a244dc8ab0e721e3e3c7889aa2870e943a2441187fa10426dec03b008636f28a0c8a1106944fe0fd8214a27b01c405345318a6216ca89dc64b0e9a1ac4357874d0eda44e614a9108a26f0ff431a844d08211f8e3d187e2a26b126c26851338a6a16ca898c76d225f1774300512d85ea18dc01f821681d31c0c3ad40e581ca004c07450a787ba429a88cd1190bd144ae2e4841709a144a61e5817503d1446e1e1911aa24f1c0437f862c8ec31c3c3b05125875e1a8c3a451238ba244862f5911987d6164e4378871104912e60e981f2896b12d42c984b8a21f16f434e90929db743d43eb475d8b9a1d723bfc79b0efb003c3bf877c9c3b17ac708c7670f8b420c43342af913a1f1202cc05d00be018402d80591c2238747478edb055e0914789910f0cfa3c6439582411dd5443e1228f13040a090411e8eeb06721cac78c51018c6e0852708c12700ba016c8808e9109be3842880c12700be016c02c910f1c3e3b7415782452202090478f83391dda1cac793510f80be016c02c91190cfe1ee412084df048a388c71087351c311ee6203910e8f0f1e1c3dc45458a6a15142d9511f8b92134a88ec2db0679446e1d283eaa233137c70b5117880a080c02b802ca22b17242d951138caa015c211483190ca20c2888c8a30fc1443e23684328fd305341cd478b8f161fa205cc1d7017144262e2849b0a2613423cac7dd0bd61e5443947d3a2121f4a886c64f0d65442e28e8600a21322d4433416982c605a401651078c461c1a882c5c90a99440e87b85ea83eb17840e9811b03e94406102867f047943fe2e2851d09a11e8e44a87a2905f057c41787b791021eda87ec73d0eb943ee451882c909b22d442650f98f9221a23fbc8a90fed43de847886890ab21c442a50f58f1e2142408c85510e22042879c83110ca1f9a878c5cd09a943be405889d0f9543b61e383d1179943ae37b83ab0e8d43a634686b0a1cf22cc36d50e5917205c43c7880f0659438e3378688a1c31c447a450df8c221c6a86ed0dd0e5e1cc477750dd9de21ccc79550db9dee3cc439a8f3aa1b31e4c45750d78cea1c6a459c8b3116a220a86ac16d08421552443d0b50d3e22b436d87918f22221a85ac3ad2169434e84188a4a1a322dc867d08f218b0ea486250cd868a0e4c15b50cb840e08241cd47eb8fd6228441550c98e7a0ef4356875ea18f1c943918f2aa18b170437b8746a1871e443d7812aa18320843e4c8a90f9142fe85683e6a17b054c0f948099152202285dc409081616ca848d0910dbd42e60ab86f10a9d42de34f8280a16b170434f8748a1670b6c858c26507720e6a857c5c103b942b684788208f2f1e5c4268566a15717043a350a982d60742853c1d3031207ca852c7df214722843f550a1a0fe0fb284fc8bf07ce209e3ca882690eb1dec43a860ea13b1d9c45d87ff91121ffa84dc2a911061fee45a87faa133052c016509783a607d284ac21d04b5424e36d874921232214847c8a9114d42361e283eb211707ac844c81f210f22d43e95085917a1f6e43887daa10722d4459508187d641fe45988b5103d1f3e1d183eb018620940ef87938f261f3a83ec0c303be41ee09583ef8f9222a43d643ed87de0dcc1f650798b760e8c0ee50778baa0f140f445ef814a07422f6c5ef0b1e17b283ac34f07820fb2839c4a109e1) (ReplayFast.packedGroup 6 0x3b0c6e38ebf1052051401c83fd015207f490e4f77a1b601d44508f791eee11347c3416384ae058c917c1c50a7e3b2c76087311da148b621186510a9d48ae2ef81f0a40302a43be41639d8e486490081632453027c0dc9227953e48967628ec90ab23a2a911cebf1d8248142aa8ec4a4433b2c39a8ec0a40b0c7c745520182c6012c0dc8ec700ea0d0c451921108661844211849b09ee178490481c52432027c90251fba3f64802904c343241148161a09205153e2a240bf87171d55487e03a88a082c702540b188a10c8e13d4907c66d0d11058e763816300ea468a866c49f0171334e6698cd50b6538de1ed90cc82c73b1c0b18425234522a62f081f082c73b1c12988a90686058c71b8e350e5638ba454c8a91efe483c29f87311f05058e7639219009606e42198343242218843088423093613dc2d1824304a6027c025840502c600b405c826b243d48161a08a5114921c5c7b892051ec1058e1298243013e058c0aa838b07260adc90fc3411d823afc9028a6b05423b3a902c31f06423aaa8c8c4ab082106e68c8807103722284902521d8ef220aa90dc4ab1b8d06e60dc919180e2464400a907c837306e4902d1910096011c0dd9204a43338540918dc6a40b47948e8854c8373464400a807120fa47dc0dc81bb23eb47d49024f7988ae112c7bc5217a1f6104a90ac5dd0b19484e2b8857f1615484633b8432a41f3da42208f64a41b468c763520b9d9611347615191a322094c76052099d963b243948ed2a40f3b2c22b8ec8a40b3d9c900cf710e523da28ffc4ab226d464612b919100e247d40dd80a723fe4802901c64d0845480603882430272385483e8ec51d7e371c033814302960ffc0fe8fe10152393c41b80390ef947fe8fb91fd9d961cac76951fb8e5a1cd47cc51f59d921cd476551e3829641f28e8c5a30b5613ca8c8d1911d8d468e76584411d89464603882571d96110476284330cee1b5476751819d9210fc7625131a11e42d2880c5df212d220607c8881045922a64548f7d08823e1a86ed12f0bba47ba86dd0db1efa10dc7bb50db889610fc7ba50d58bba460a85bc7b7001d41f60c9819707ba3f362f09096916b190c34448a988ae10fc7bf48a38cfe10ca450c67108652276079877c912b44bc2ee91e2860f075c183421983f60862447c3ad20f91fce03687f2911b19d48e848898cc2468a43fc3af230121f6346913090f70ebc85b4879a1ba436a438c40523e921be036919090cb1c8c7e6486383f64402074c73d01d11d862eb876090c3172486a421383f6084a108c1fb0421085e0fd8216882b0ff420a423183fa08c2114c1fd045110a61ff8428845b07f4116422b83fa08aa215c3ff085520a622891ec8fbb20a43ee47d190521f423d8c8290f61205e4388816909321c4437481d90e221223c4c81d0f111e7e40e879e8f0b21943c2483b90ca20ea3d4c8650f51211e44488469083222442047af91121eba373c89d0dcd19ae44e866a90172274405485f9152217a40ac8a91029200e4548802908b22a44224819916a206224cc89509311e0e45187828ef322843bc46e7911e1b9a42fc88d0dcd19ae43f866a8c1f21f4307485b90f6183a42cc8790c1d165e43185969087217c2cb481990b2165a40bc8610b2d205642d85968933210c24c437f90320dfa402c81706fd200e40a837e85b3201416c478390060b62007c783001d1e063c0800e8ef31de400747858f0a003a3c4c789001d47e631186b0a34b01b48d2517b840645ea377c73f0ddd085631d82149fc301b47f04dbd807e36f23aec73d0eb91ee603f87b882ab07540aa426f840e09ba112c20304491a563a086948eb71cf43ad47598e7a1d62219c40708650b9610482e483e3074c0f841f783a607da0f7c1d303dd1d7e39e875ea1570ec48554423880a108a8fbc67b09f146c610391b0a227101488950c98b9a43223f9c3ff0cd246943f9881d107a3f842ba842aa3eb131c21151f3830a00b28f8c7530ee547be2ce84f6a39311448e451ed808247228f5c16f23d3008c06f51e788ea0d0e2038342a3cb16648f1c59d09e5132e32684caa3c30f6c85951df903a1fca8eec49f09a5476e24d84d2a3b319d438c50738d1a41ca70ec5d31c39475e2f091d5893613c28e9d0c107c947468cb8718a2f3151c8bc51bd83fa0a84116441387fa104a117c1fd045d46ce0fe865d237946c634791b0a34707f48d982a123450ce6090808a847b01f410283390479473e32d8426a39b00cc0d6808ca397044c01651c987fa18d4209485d8ac621462cb8851113a21728e3c82d011947160a281a3030511ce03f84728a6714cc2d951c389d616ca27cc40700fe10ca27ac4f50b4a13e23d2c8a10f49204e45a881306fd135e2e484d6a35b19c48d651c18dd21c628cfc1c1008e029a2aac06d233e46922a8c5510b3615528cec06d233946fe0368091233f467c3f947bb91421eea8dec31f045d132e202805109954676148919d012146ee03091a1a34202328dcc49b09ed02460fe809083e707cc8b344738ce2101c23951b78c3e1884016519187fe0cac8c891a5233b467441d44cb899a108a260c4cb098216ca8d6c647235946d6203866f08e711cc21951b38cc2109a8d8c2ad051202d413751af8b8e0c6243bc8a310ee183a41ac1fd00be02463338834811f1a343594001811e)) (q (ReplayFast.packedGroup 6 0x6c48e39192913b00cc8e6882d23911eee40987f5050118360198f6e83031e643dd90a30f3607f4754831f028a1834114889d030138d623c8e349ee31f8410b4e338c8238ca7b7c45308253dae137839a8d271a4c1374f69806e023219cc03100b60ce23dbc7b7042d14e61508e3089c714e429784db09c616ca7b3c64708f621c602888709087211c4214ed18c8e3b427b2c4e923853d7e17b8f5e9ec719143444f618c8210427afc63f042d3d7632091908cc31984018812722913d6e16d833e9eb3052c25c4f578cc6017c09282a101163d568a9822c9ea7023490b879a9da311a42114ecb8ef21e863d080ce9d5706ec89e404180820bd410b4ea980d20c7c1174ea785b60f6c19f4ea58b4618023c5c8330f16085a751c0430c82485a3f2c4810fbd1ede3f287b702bd3a86320913f21e6104a732d15f0ec5398e88882169c9f178425c4e35898e1492719c043082538c632e822c901b1e6c3cc91112146085c89f822d045e0e9c177825f0792200c406832c9c5b017c8e64de1805a063408e45338a7a14ca0c0c14503420602058c68f016121f63fc88048ddf17a440a886889130b6c18742478a920c420b1c2e30ddd03f6136862c81f7168c2d584f6800b03f400280fa812f025c1238de1084a025c0b18ec11c5a122476487330e5a21f2716cec11d961cac3988ed31c5a3b42717c5a90b6213ca6f6c61b0d5d378604b81631bda38bc6f082471eca1cac3988f851f0638b633e91c0816302c41374ded9bda38b47624e2f9c5e3dfc2448f7c9c5f11d423b8f869bc337840b14e2d82c611dc7654ded812e1a0412392209bd307d45714de38b4615326f0c4751d91336e1ec8fcc99b312a489b487d90fa13d23acc5c70eb108c63f8823090fb3b4c0dc8ed086670ccc0cb486f80d246ca3bdc8190f8d025e12b80968dd71bac8ec46918b86153232dc67b2381050e2bf85711479025e0b1843504a6025c0a18f5b1ed23ddc7bf84751f0e47ec399867b23823e5a0a1c09704a6058c21a865b1c5a38bc18f8555028638c232dc09702c63b1c32d82531bd1196e12984350cb61a447b2886f0aaa3dc418d871c8d2311d47b391fb0e5e19ec8e08f6e8cb7018c21a91b30fe220ec7f087350cb611d439586d51f0a1cc47558f80812f094c0b184351d8e025c7168e351c5e050c718872b0aaa0c6c36a887c890345047f0414388ea38ca04bc25302c610d404b8ea11d46050c75292050aa9050e75482531d4611d439a8ea6812f094c0b18097014a028c04e84350286378c240848b1bc2336c66c8f7f1eb63da40338fe111121dec2aa883d1f2a0c6c19091df032e06547cc822d02a619d43484de19d8e37846f4cf530daa1cac3988f5d1ec206e47af4de19d8e1dec6f08f651ec63f8431a8555106e0c6c87d81970046052c36b8e631ed6010414a8de89bc301946f68197063608bc3f88de110763f8439885431f0537b6032814b1bc208bc116809106360a8443e4de988221294071487d8e623b1c36b871d1f463e7c7ce887d1f4137863f687f121f620ec7f08f7523da3992240cde30286094c0b18097014a10d42408de119b633647bf8f5b1ed23e1c033919d1fc222243bd85551f3220f47ca831b0cea477c0cb8195045a054c348c29b23ca17842d986910d9d37861298097014a028c04e84351d8e37847b28f530aaa0c6c0cb8023232a1b5c7b54de1890237842408097014a028c04e84351d8e1cd47be85550636065c01191950dae3e226f1c14302c6025c05280a3013a11d42358de320f937962e284ce9bc7008c0a581530a9a17240704de18e6a3d6232dc72b1f1e1cc47c686e923b21b547c5414384a6058c04b80a5086a3b1c7278de91bc6468c6f081431eae196c7aa414383fa46040a183fd1ee937866f28de10aaa1cac18d871d1bd9050e05480650ef646047ba803d0285468e21a80a51bd2120439a91a29bc73d947a991811bc5468e7be8f592302379a6f4cf7f1eb637a48c0c0650152048c7f0855510720c6c3d3819503c603da727c25302c6025c05280a31d8e11d42358e4e8287436c41590a30ef208bc0a1831b032d393e8c091e31c9e3b040d78ec8a303486483e814b02a63b0c2a685c9243628ea0b1c24302c505560b28154a1b700f48ff4eab9f0606e637491d882c7095c75581630372094c9114eab84a60d0c75547818f0203e27bcc04b1513191c211416384ae058a3bdc65d0cd23dfa0b1cec7234601d44509211086618443bd8ec72416058c02584230936485427b477b9d8e460403a88a1240d058e0b18a890ef606e412181c5244522561ec81ee82c72a243bd8163037204e47638895244e48942878c469c671cd47194f77863e1552544c0750686228454481c51d5747f47604e8b89ee126c059c0b301c12a2603a88a124111dee763877b1d563ddc763477b84ae48347638075114248bc90341639b8e3b1c0b1877b243206e40e28f7915123b0c2558ec72432479489a809f15392a2603a83431142228c1a08e8b1d822a2475f4f799d563dde76284371d853aae03a88a124151e063d387808ef71dec70a48298a9a16ac268477b84ae20a232dc65b00ce00f43bd91fe90533b1c90c882902c63ddc914482982c606e403a8343114620a2544c31f013e2a22745cea91d461cac7554829905206fc8fa48299d163b240318ecb1c9e) (ReplayFast.packedGroup 6 0x204451517b80ae45ea993c5b70a0617aa17fc2ff04f54aae2df92aaa4f7177c93d53258b7e0fa486092aaa64716ec1d4857f0bd243e4954532187a61d9290cc3b10b821f2484781dd243242aa98fc3bb02d61c0c189531d846645ba7cec5d71f394c6e2eb83c70e1e4a0c98753198936144c27b531787420f92191c5db210e420c0f483230ec913262df84c883ef0f7c08d81f6a62b174c2f453138ba24c462dd85e8a61f0d6c1f6530d8b8a144c2ff530ba1061d8c1938812a61307ac6a0812ca16f02a401c90b6a60f17640bb81e8a60b042c0a053038bc24c060859096a5ff17a497ec7c50ec94bee0c483dd06754be62e081de89a7126c28984d2a5ef031461652f58a0e04aa8b1c07922c512fe25f84f6a5e71ab43ae51678f2a07aa264c0c503bd12fe8b3807b09e10dfe1e0825f07ca0dfc18e82a2866312fc26485b2865f0cc41bc832e9c63017c71852f188d2020445052ef80e2052c0da8196a5db17f43b652eb98ee048464352df9972075c14a92dea5d30bec10b52e784960c4a972c4dd056d32c66528cb1087232a2208c64100861042444c06d1111416e010905aa1e714443574411882243cc89f52c188f64b028c7c0410356463c3f340418c820102971c6350821119623292c0a207440c3a452e187f21dba96fc051099a039a96ec6430d654b6e3818316a39b20b48e647b78c7e0bec3db52d994b2033453f52d7a14a44fa96ac43d084d4b4e02680dea29f453c89f52d18b6216a40eb81d3023a0ad427852cf80ea012c63e846b0c32108a966c2a10cc62202646c5db03d531fe1d185bb230931ce2e083b10e91318e84483e898af1fe44114c5598ae3154090812318c5315662a812518fd315e62b8c73024e323295ec5db2462421489446618886198285bd0b702bd10a60d3855908511936326804b08fa4af295ad2b519494b2e31286170a3e1aca88bc40709e131f60ea81d7080a012c0164a9d953a033452f4c7b83aa075c63d911718f946ce2ed91b298fb00c401b8c7ca593329421e8ca8a20f441c35852c78c861acc30d86888fc71f8c0674c7b806a00c463d52c5819a295a262c64d09894b0e02a86b8898b131404752c18c9a4af295fc1d503a6064a95ec4c508454aee03092b9836202328dbc1d503ae46da41dc56d0a9910ae8d287f1107610aa000c00104294ade52f80c517414ad6654843b196900063f3879d00014ace208882d01154ac62ea9296a55f101c27d52ad878a0fa267bccf7095a12a463e4cf798fe12bc67b41e782ee079a074c5cb077603a2955c0cd03bd4aa62dd9192a54f174c2dd8814a54b101420484cea547174c91e87c50bd14a861ee818903dd4a7e1ee818f03dd4a762dd9292a26744cc267529b8b764a4c87c85e8a53316ec94990f90bd54a5e0f582838fa617a213fc28306ee09fa94ad083210e0f4c93581eb0d7603ac27d5293875a030c0ef529189361352947cff51b2610f480c528d90420f9a945c51522694a2603d8432a24b16dc8fe9124a50f209c2cb5273813e49ca942c3e7250741fc3b252638b8e498a940c5b921d549fe1db876b1a8549f62898600a4f7161c3015279876e43f293bc8b724d549d61d9836b07f549ce2c390a8a4e3097c35080cd050148362e3920ca4df47dc451833ca4db1b14935c3d30bb61d9a934c2e91025499e1ea839a8947128c05c52658a06439a90cc1572431498e3b590fca32f18748cb52618b7a1d223ddc25f0f75497e38882d122be1d9292ec5c70ed6483292dc70f24b3226c85552578e723e8c3b2525590261fd413e5253855220063ed880085ff0df417f52518d8a1d8a927c25f050149362de9124a497126c2674431886213d291bc4a3246d08e611c916ea4930f1c911c5d72445491e37890aaa48b1c3c921c3c70ec9490642a8566a3f7439c36d859523f6221291fd083247b174c7cb40d181ae034291dc21b061d48e6362876681a303440165237820602e291ac2db062548ce11a833aa463176c7cb522fa15a1d22914c76f0c0d2046408832c8963207425852278b860c62910c3ab244148963288422913f209c44f52238e1e1d92910c301101622ac3a3521f8762170434b8748a43b086c188521b8f221b7290cc6f10625485e3888c1ca41b146c8c4520b82d60c4a904c5c30b0e0c62903c6c521cd48162ee8602a3ff177428d85c30c0947f645788490bc9439e8738766a3f7211425b51f58bbe429a8f6d17f04f947263ff82a49f3f1c5c1688f9ea38f0f441e98b329f170f7c7c551c38ae217b28d9c3d30eca468e84281eaa327056c0ee5191916e460684790eaa28f165425b5137a1a61d1a84cc7391f471e3c45c4fa1902e22f27cfd15f0ed13e7638b87649f3305e41964f97879a1c443b24f958b46152a7c6c2d110253e167c284b29f1704248804f878b86180a7c2c8470f99215642a88bc903b20744574f83881a12c27c0c54f0a963ab602a92028c47192c38386230d5d359e0b88709067d350e1ea836507f535063d787d880d73ab46a1806d00d635026a1cead1ace01a46a14ead80ba017c0308eac8853017c2238669011a451c2144f7f88ee487a7bec07721313dde334822c85cb05341724f758c6e00d43cd87992222428c43182171c620e9c12f8f748003023402c80009eeb197402f8e31045e0b441e4880585521ffc4024f6f806e))) (q (q (ReplayFast.packedGroup 6 0x4daa11ec0bb0479508e0d18d3ca84322c43a5541f85160e6aa0ec4b900ee425aa0dc8a521063e720f9c1d303e607baa0cd17303dd348e18e8d22a82f1c448d95415808a029a11ac23506be494416287778eee30645e986c528271c447a5919b1ea150460ab830ea81f19bc38d401380260472a05c50d0d0a1b729d6d3ad17914f6e5e48be516724ebe2ec83d31f3a05fc8c553ada80a2d3a8cccf2d1e5e1b447954e6585ba0e6a691c3c906420a7473246798eda0fea134c5e109724f6c84b423d8f264afa11ad251058a2f4c97d8227046a2d641e793ae846b4bec92882c517a627b410d83b903a619e43b986c5047a0b6c11a8237061e09a40b086cf1a464eb211ed2510ee6306411e87111ea119e60e992fb24a20b145e983b90ee61b1433c82db046e09a48b1c6cf1e9519e633c8b06847b08f48b181ee8cf330645e986c506a61c447ef8fe50cf2466297dd251058a2f4c97d940516b14bee92882c504360ee4a0582db1eba0c3c97d8777160e30ec2a185791e6950360388196a81749441628c190eee1c4438e8f50a7030ec49c0540986a62c1aa01d251187e0da4a01432f901e0cba445c12d0dba1ec63d8888aa80f0f541fd53af81e24d7c36293af0fb1500ea018b6f24a230fc15d8be9280b0f3ca0053ad87720e6c9d6816704cd500e9288c3f0eda0f641dc83faa8031b149af908524d548ce0c79232a4a30f8c92853fd8bae48e29fdc5db22514fe62de84ad0e9149469d5877324a20d7c9fc93ab078e0e941f5881f21064d349fd525185720f1c9f9881f210620843b9925117d24f74615525184363b5484783c704e20b9c9238f4f0c7e084c3ef90a327fa095412982411e7e35847738e310e4649429ffc68501194ff61d29380a6d742bc855815726d54fee9118b14a7c7055c9f153f9a69a2c629fad3f5032d4fde3bb8efaa7eb0b740a5830ea7e70e8c1f553f1874a1d1a390c72119954fbe11f82b6a4a71b1492953ed96524d7c5be53aba7a64eaa9f5c70926314fa61c582dd27cf45cc84b53e58b961d7a9f1c0bb03b14f868a6935ea7bf1dd477d53dd8e2249429b8c08326e14eae9d583a3078e0fac40f90832446314a9edc18522e510c6366802d239610c29ecc50718991a561f683eb06a20e845c9426d84da1a529b9c0f126e54f5e9c784c8a7ab0d8416d931ea7a71dd407453d18d2e1d3413e820b06214f3e7798ec104f2372a9e2c5cb07764f12974c3bb16fa030c0ec81570e061d7c18a869725d14f3638193548d7f0b3c98f426384c61afc15453cb8e0643229e4c23325f54f1e1d184c8a78b1c0c3af53ab86da4eaa9ddc1bd09714ede9968b28a76b4ed45c953aba7764edc1d283c727560b6c1f583db103e208484390830f924e349d485db1acf4c646b381e8a7574eec9d553c38b3616ac26a53ab878e0e941f5881f1042420c3e493a51f3a4eaa9e0c27b277f082c18a53bd84124de29ddc2b9276d4ee686c92bea76f047c16683a5078e0fac4109381a11e491c3e49381215d09a63a0826907354dce84387fb26e6204a9dad23116514d7e2ed935ea6174c2c15251f3830e47ca9d9d32d16f94ec634f825f04f94ebe3ff82aaa703055c9c053ad87720e6c187822104cd430e86187d8a7574cbc5d753a9a65e2ca29d3d32f16f94e969978b92a2e7045c8b953a38176447a9d0c2cf10254e7e1e781eaa39704648e5539d82ae04562e083b127360772087c115021d4d0e07883cf26854e6e86c90aaa7331fe43e6539782d60c3a9cac4c917c14e4e90c87d4a7230d6c1a88afca71f43041f5538d831207da9abc5c926ad4e2e84483eaa7130f141ad8c63260d4e1e1e183c516714e160b58314a70709741cd538184360c52087c10f00594abe20492aea6ff12e485e8196a6fb25dc4bd862ca6f71a7c5d5469589421a529bcc2dd00594dde90d8822a6eb172420b93310a954dce151832503c94dc60758128a6df0ebc2e0932f21b21d229b6c8210f924cba9b5c6f1062d4da60b59354a6cf17242675365893a127c13740fda19603f41cd536187864d829b1d0c107d94d861e08bc8a6bf03c40f550df8c2a437a994d329062d4d761cd90cb04d218b288bc409222d4d6e0118196a6b3429410b5357882e133a05ac0b504dd4d5620b85890aa14d4e66491e0a6a3144405d91daa69f172499a534d86b63bea9a5c52b0a954d2628884d6a68f055c3788550a68b085c852822ea68717640f5534190424cfe3e484c8a67b1444895533b8a22476a99cc2a901d6425a99bc3dd07354cd620b924aa66705fc2ec81e8a1231a74283909124c14cc62d584cea4c31a74930532f8b824a4a996d0b50b824364949532b8d3e3d12994c39305314ba6105827e830301a40c0520787a2481a966c06525994ae602f92b8a577111c95d40018076000244ec451113948e61e89238a5ab18fc974521d80c24b520f3c5d903cd464e1d491929ebb0ee490e4e2d88ba38b229cc05f0a713a8601d8f5c8667010c750415182a20cca8cac0512329484e2bd921285b3080416c478384021e0a24cc40109314c861d692aaa633176c9904f9d879a3e72986c5dd26314be62ee930ca57f0ec497c44d38b8a134a7b0c0431ec1498e33a91769eef01b47bb4fd380fe4afa7e8c3d922013de67e987230e561ca47e841f78bc207da451c3b724c5120e2418f788103) (ReplayFast.packedGroup 6 0xf6c33c53b781620a6c173877304820954129824b1dce3cfc6b08ed51c6218dc01a9358a6db4db44005391846a50dc11a93b7257a516a40ed391281112d625a881d2499519e9c88c18a8cb0fa484493faa8c702c41d983d70cf151863098f44a8bf16442b3545d87820f92a2dc23505ce50dc9db83cb0e22176c91891b3116e22f484180ef0f921f6c0f4817b28ae25e44ba9459876242bc85b92bea8af1f1c9975455882e4412111c2230629514e84f8766894709ac251544da10a1d92a25c7910db150ce8bf8744a34749ac1e985db2345193e32786b08ed31c5c3b453e98d961b3431653e78c361ac29e4c18f031a00b29e0c2db27910ca61e685db26320ca40f4533d89364cf2058c235023e0b341b480b09f331c4c7cc53bf90aa158a9d9c5e121764f9a9c1c3a107d54d9640f930e8faf1f5c99cc2af03654cde34f8d198d8a3462974ca0f142600b2929c71d1df1359e2ed83d3210e420c6b3523387ba0cf2905c5e127d1439e03f8196a12b0f749194db985b64cda6a0c3110736082c12e827c8ea303c4929935e8d934d941cd44e59a8204a21bfc7ff267102c605886c885af047c16640b185ae0eec1bf875101620eb4061825f277e512c9e040b185ae08d43a883bb0e7a0dfca0283d10d8a2ca40e983d909ca1d7c34b920b175602c405d909515a64ba45c982db06220e6c5d7824f26ca175c43c90e70b1a13f489540b18d2e08d416b940516520f640e986c507a20eec39e837f212a2b4c9748b9305b60c441cd8baf049a46c405885d71a5636e409290e6a5d31c441a98ef924c63bd284ac235280a2ca41ec86c507a225dc4bd8baf276a175c91190e7117614343ff8791174a0aac36c8269014a089c3409094a41716fc90544e587b2047c2cc85cd01ca2eac28380c5212e37442728dd8a41703148fd475185ae08d45be93b3023e0dfc1dd80c3286651343a892e9116e1cf490581d307b24e0c16d8bc9079a488c5f252e9846a2df41d687c90fee4ba29c1d3832781482e59c83d317ca482c9118ae328a322f43ed9306a4170b5c1dd837f24164f6aa27d083263151363af85cd286b03946eb54338d2e1a843af85cd17c14ece07482d6a74f4e64140534d844e0cf2985c3d10ff64c2a905c2db24150b5e11a811f05ae0f8c16650d78f922084400c3c707d50b5e1bf823505ce200461f8bd3173a0ec4061825f265e4efc9d393c107020b5c07580f11f9a2d62400c37f046a0ecc9d9934d2766511c9d983b306fe50d411a880115a64ecca1b835328660b7c86b419180ee064286bc76d0d8a1c447ef90d71fc950ce1d99219116e500a9a6cbb3284a0eb412f93c1059e4efca198bb304be4d329dfc3ad0f8e1fd40ec93bf04f54f061d683110626082c0ab93c0a8970b3c1e88812a86b0b6c18983b102ae42bc3e39083046a50d2a23c25f01864cbc3e687f910f550ee1e493a0a78350ec0ec53bf82ae4efa9d9c23510e9491e028917490030dfc11a9247187e2f4c5ce83af265e030c12f87cd0ff220029d3c2cf05b6204c1e48c18a69b0f244095247846a1db443a924707b249d243ad3b317d120060b593c086ff1c0c1bf46c9823e08d416646c7a15a0faa1bfc801288e1bc411a944b274e513406183ad05ce0b5c9978b19187e1dc49a642d787a2097c3e387cd0f921e4c3fd88130f5e1fe441082a905460804094828104f61b24363805f0c7600d410b87df214608bc16b837f13d621d2a26c6f1100208d4a2593a701e2513407594470bc2425c1ee83bf0ee2513c9978b19269a30faa27c6f1046a1f2441093930d2a30faa26d39316dd512e5ce8bb316fa0e8c1e183eb289342b485554478de208d49d58c3f27262e72400c70310015116362909d87a24272a21c3d128831b14154543f87b2425aa1ec49b26cd50e6286812ea8670b6c61553ed8d0a1b7a400d439287a097c06193ed07a21b1440082a90ff64cd2400d43310014fb6a1c93ed287b1bc411a8bb3215622948419435a7fa2ebaa19c3d927694fb63789392a7c3178485353b581d63f32870c6c521c14e9634b875ca737420ca0153738f2622f299ac3ad0f561f1c3fa812b2526132492784fd0a1a16d46288697266a312a3bfc77f0119491e11a83d1248e46368c683d127c24eda923d40116dd4636a028b2890030ecc378823528720f44a1a924705b60f549b9825f27262dbc8c6935f044e20029c9d39b265d4dce11a8bb327264fb2923d4390de208d41e893a5286a4ed4a1e9433075e097c9b988a5248d50f6a0b8b6ea8774e6413d53b5a7da1f6c45e93b4a8731bc411a93a6a86f4cb45c954218fa250829dbd3b716dd4e9e5f4939b274d4f869f0932ea86b03c45b79433a7364ea2400c801054550960618bb2a74b30ac9d28b4f0f8e0f44843935ea83f0d6c4934235858a4f4c11a51fb8a0e0f4436291faa823017c1174239841650420c5c18b0471500e1e493dc860b0ee4182941ea3373be48cd8ef4a4a30f641fd518d8bb60f4c16d833d284a1dde3848171231908d692882350eee0f5c1ef83db16b23064a01836d257a2c1aa18c3b109911dde3bb8241280708d41c594030772086c7ae939d861e4bee378939c8eef0b1492892fb06be1ddaa17c157285b0ec4857542b885a13d211ac2b90469462e1e985db231649aaa14c70f184d509e21d8d84a84b0b6c19d536b8762)) (q (ReplayFast.packedGroup 6 0x76473087c717920134841825d22ea49ac2c1c6bb056d0bfe1ab8b5885df094c125825506ce358476a8f3f23d600d402f8e311cc21fc40ad879d27fd09fe15f8128809f194c027822483e707d4094c1f302522ca4a028b7c825304a416b4261878a4e0a094c1f3016204a45a28bbf04be0f3c3a84129969e0bbc4cb899303e62ce406183ad0bde0f4c2ed812901da03bc17f9293233607642c8837d04c2056c0ac815d05ea0be43c4877d10ae1ef43f6834d244208a43fa8883112e09fc34d86e70c1e1b04386868324d61cdc36e88b9117a143433587db0b0615640f446e78e16217c45b931885ff07cc84a42ef969e265c4c981f31672030c1d685ef076e0f4c09480ed01de4254949939503b216d42c8815702b605640ae878915c61df41b787bd0fda1d7491087f5100e220c177926b116e21d417f86970e9a1b649aa868517b50bfe1db875f0de20bfc13a8ef285df1af436086f505fe083c30782ef0e164c6437388b88deb1bd437c860e8dcf0bfc373820f0c1d48862ed83d3210e420c0f4922326321c440c1475d967203bc4cc89950eba1d6c35291270cae08b47d3823727b542563e3908316724c643878be48253030c1e985db133226541d681eb0faa1f643e487af25264e540ec8129025616d424d815702b6020c27e850d15c62f6c20b858928aa4d54267848d092a14ac38086a51f1b19c43164b4f84be030c1e88b4f1792466a5a7c25f03e60f4443a87fd0faa22dc06183ad26be1b1415282271f1a0dbc84a87c710260b3c1688b4f07aa0cf438487629f1b02c408f8ac102b648840ec83630f8e3e349d6525397f60d6c5784bf186a22fc243ac0c310e9466e06183ad10fa0762877d083247107ce0f982d690fb0bd4175887d04f52f261d390ee860f493c9cc92aa83e707cc5be86c5060e0fe41b1941317250c1e5be86c501622e241838b93069a1c448cd430796fa1b140588b89175e1c3c183835927c22b4a183c3071de90dfe2e59278860f223477c41f38bde07cc18383d1079a2f22183c0c3076e0f6439e811f06fe494c1b783f924b22b8c0ad8ddf060e39821bfc3d901622efc5f886c504be0dfc9ee5253a4b22f24388834d24a5496606183d9276a097c43a87fd288107ce1b180c30162047c0f9925907a22efa92cc3d127c22b8c0ad8359244107ce1ec80b103e62efc60686c504be4ff41bfc8bb0bc20dfa0f9c36301860eb40f98be5244622dc45d87c90f5e07640ab815b15c606249509371038d07ce1b183d904be030c1d680b1023e21d445b81f3212b4a4c2c7923883e71f1c3e688130ff20b3c92c827b212a372c17781f303124882867c3b707f521d61d687c90fee200c0ec82ef04f517be43a85ef16de433c16b8c3f078a2ecc1d685db07d6423440f80eb210e420c0f4931924d605c438486bb18a605fc6159335846638da867c8750bde2dbca128bb328ca03c4a40933490eb17bc9b68b2901622e241d88875078a433a9b6c875231b0ec49b648758bde463443a82bf27514ce699c87ca8bdf51ac5d985ef284a30fc1d680b118220f1c9c1881f1042420c3e4929303b2163c0ad923916322fa49c6946f185551ae2f780b1076251ac5fd936d171151ae1d8946b28d30f1c867d0cf10424b4e1ab83e8860f0c1c96952219b9639448f5c04d23d53e7e1d894708bdf17bc9108f9f185548861b180b1182250941ec811f0bc2429c58c815b06b248827cfcf9f28cb0afc5f44f9f976602c460883a904be314c1e486c50bae3e7a877c7c70f9a204c3fc92588bdf17bc877932f0fa222c4862947aa88f0cf411382a4a4b30df4174827aa443425c6e58e51009a45d2877c0b11712170487588af0f264f84a3445efa1de52142f750ef83ea02c4a329447177d17be0588b8917260b442e086f7069a43bc5d7871324b248842b6857502ae17bc5d2515d879a1c5c8ae8f9c8f1305640ae8788a90b5214a3d4745903622c43a25485868e0dbc1b1946521dd441e3259106a1df02c45c98b8915a60ea4a34815b05a21bdc87754838d761d82a40d08719190aae3628fde854f0aac1bd82a6a8ff4314a3ed0d3244551ee058932d171151e63698748a8ef1a5c26b5475a8aa16ac89554738fa222c48625457a8ae4312a38c7c9211e42bc17c90aaa8df3e7462954698b8251a2a36c2fb215551aea328b9ca8d3464c9978ad2a8cf50c486c9260a6670f2c99954658dee4e4aa31c6110e0d46462e091912461516e3228706a1df43bc1805457915e1e4c8c954218b820ec4a1092bea89f009400b80e0a853102c202854a846b1c44a1440b181624f4c11a544da89e207a058c2bf016150de1d0827ca5cf4b9c18b542b8bc242ea9e0c36d27815026189805306214ede00d801101c53f9638e8fe4a757009c00c80dea723176c1e981e8a6cb03aca15432387a60c8a646c3d3191908d605881f5046920762e484d50b56154a33cc81d28cd08d633c93b7016208d41ed82db272219e461f93ab16322dbc6b39364846b4e4433c8c3f27562c645b783c5046a2ecc1d08c2b069e519233cc3b301620f5ca04835d0cf150269c88b6f18560f2ca31836b1632176c9fd871128994e46a0493b727214ea69968b9ca7235024058939107b60b6c11a943716522d649d483af21ad50dea1b8d6728ad50de5ce83a5078a0fac6b3881ea8130ecc9c8835d0162) (q (ReplayFast.packedGroup 6 0x1c9c1f4489b91364fc2a76c3a50d3e48bc9c154eb873e0d5c84f47018d521c043af54e987a6488a8afc25f22be48e2a73c5d10ae217a2a72c3a903b915a63878568a9c710cc27a53cd87a24bfa96ac16b27994aee01a92baa4f7170c93d52a9807e4b52251c3a92551044e08984a284db1b2c13654e1806a3b1a406c03f10194a562ed9294a4bf0f3492f4de180ee3782881c5b9220549be03f926ea9bf0f345e151d38746474a708c5d31c2217a2a6ecd79089a3672a34c57f28d1536e1d681dea9b30efc1cd54d78f92529a9b9d37320f153567ce8b48a3a7474c0ef4247848e0c3aa69d0d9249953463a488af10924c528b6c3c5260d01f603e916ca99f14cc2988312a917522c522539f81e24e7a1f0c3e10735533600d801101bd1f4e3e985eaa9970144211549fa93e28e42b98a9ea9931d2484794c7878e4a32a62c5d3078e0e8c89054c38b5616742a754c187761d7aa35d46b11794bf697e85eaa97f174c92154bd87160e0418854bb8ba60f1c1d09120a973174c1e39120a96f17b42c9c59307d952d62578dd0a93f15f4a4f54b3880e52c62d385af09e12c7e9518b1ea95f4a8c52441558a5a0552a56c52d033552ae22a8ff29b73074c6dc54a98ba617aaa53c3a303bd528ea519001087a408aa52d4a31af210ec6c354a3889211547f454a1874a2002a4fc56f147952761d08800a93719143248310a64b0eb499252ff8ba64bfa267c5cd099d52661e992b0a92f080c102825aa92b290c9908a4ea92715ec61754918af63122a47c0d90059055616e8154a91b012c211548b94d64ccc5395489979e132453645318a7614c2a43c82d25714d761dc935ca90b1f249905481a02e40dc2248d90a8f733dc65c547185ba0c5a3e9c7d303d10a0e2ea828303d151be1e2908aa8db16e49f85379a1964de41cd546b909217aa856d0ad07d91b1e1d286c727e151a62b88ad0a52f17541e29296a8cf21242f6535b80364d6aa32c10b2541517e24d80db0a2a447aa29c4ff27d9514699090c1a1824e0a84fc3c7213e488a877d0ef249d512e1ee9302860f03343508306a88f517c8755441a89622eaa12c25f0549501e45b9238a69b172c893875aa1df43bc3fa47d78af205dc3eb9306a60348e48699260a4ef17841ec9300a1cb16fc8c950cfa1a61d22155c04f05960b1415f8a8314ca29d41d383d104be433c52985db05560d8c92f8a8e8557013c16582c514ca0afc53a825f07a22a0c1d382ab151e0b4440d88bf28050aae16582c5057e013c54190cf14a60aac1db94068557013c53a83d10d8a2994557869f05564d3493b50cf809e0b2c15f8a7507a22a0c2f083d9219e0d1c1b18a8f09720b4438890e52805433e1ec804f05960b1415f8a83219e013c5328a7507a22abc34f82ab269a22dc9fe8aaaa72b0b449ca52538ca61c1a8c7c037231d416e910905b0c59004e0378013014d0646a0c81908bdf17bc92954198046007408e505ba0b6009c08e541387b20dbc1fd53ff8b96152a9eed09f1f3945767d1873a979305fc8ae42ab85561a547ed487d979221f40f053db878e21d29ebc5c926754eb61ec8e4e8ed30f343b4530981e24c229afc3d126bd1d161d3827305ee0ba43a240b58d1e02d29d4c29505994e6e31f913ea7334edca0a513b8cf644ea9cac25f074e200a3a5c3ab0e954dee07584f4a6e30f4ca28922285df03ac177477787b608cc1e985db263a1ddc19e536d87aa0d8c1fd53638fee200c178827c8d2b43a43468694a69b097c1d787f710060ba49d847d98faa1f6440187ff059e4d341515341a68231443508bb2a6831a749bd52f3877a4bca969c35526c6464a955c3bd073542bea3690aea4b31a1478f5221804a007c08e51ef82ae154a8cdc3b128cd1c361a4945c809f1c3415c804e97e3466c5f88bfaa3370d5c1a68c1885c70b8c19e45998b3247ba84ac3c728a511c623880a6989b03146264b4f8b821d724c9c39f0c1d1da62eb876890af0e8c1a8945d100f4e6c40f470d8e1a1dd4386804f0162215c1de92f3100e2efc5e98be107524d0430748078e1a013c42b83d1077a4bcc058880717f6302443ac3a327ad201e1e883bd25e60ea440383eb103e208484187c909924ff4626480787520ef49798c370992201c3e348578e1a02c442b8bbf17a62fa442fc3a328d1215e42b83d101620e8c1f5881f2106217c9fe8c0c90bf0f4442b83a307d62084847881f2106431413f485781622fec61f90c5114a201e8418789a7fa30ea3aec35523a6464a3a8c37d059e511a386c2c5009d1b9e0e9873d0bc2173424d85b321764324356852d0a6a1b9c87846f9808a0382373c0dd01aa4f24a0c46958c221b3a17fc17922b909fe9fe8c5282531704a2b404f809e04a413f81f5165202c45c483a905fe2e4c9d78bae85ff08cc17f466ba902207a307c3c725a50bfe17f8b9c8b07207c8419222809f09fc3ba804e83e7421c8418c8d24d603ac2c1404f809e09fc0f9860f078e1a5440f882121061f24949858f2446490c3888c268c1f2d6460c93af187517be1ab8359160d013e0f9812904660eb413f80b1009e2fec5a282ff878e176c84683eb01d6207c843908303d24c6493582ef82e21c2435d8e36809f09fc08f81f302520f6c11980c3053602c46ef8ee705de4f7c17f85ef05f20bd47a7804f1da917be1e98ddf075a) (ReplayFast.packedGroup 6 0x47bc45288af0f2650b495f84c92642464c0ab84a711fa4df44da92a510324b842a986f125da27b4a0f945d07d245b444d89d1077e0f0c4a8855d05b626640e98cf521614bb650f93fd05762662970d2e1059227b2970c5a10b3e4bb28f7c4fd0b8243ac8b291ef25c14bb6a0f945d07d227441e191e113314b864938a1f26e225428f7c407081217848f752a5880e10242e785d923de25428b0c9230ada17048b08d07245b21a498a51ef821613ca8b0c9230b82458443491eea2c3248c27e85c1080e10143e4908f257e31cc05d869709ae47bc433914f21062834a41916083cf079c8f2513b9906248c27e85c1080a44ec8df8e8f23de219c43490830f92423c95f8c7301761a5c26b922d1419079e075810b03ce251a916c6d30ec147be2b69314a37f16144914e8f9426172474751a1878e0fa2491c92309fa1014203848d0e86185c01580190c5202940518cf711fa02c4383816f0aa1459647e80b113693c762568f04924710142e991650b8217a427e8407080a123468d85710afe28344918505014223d2683c3b10f92423c9fc92be9907320c78e8a031a0e239c8d084fd0a0a346c4fc51a19e3a280c2e091a10bd617444ff51a1990610148b2c8691a071f248478d029a0f3c745018c830b8210142058d070faa21a42e985eb09fa45946fccdf90a95459620391e501d6042c6468940a27712ac2548d20a1b343646394f1d990633de202840b0b8633dc6fcd2fb0a9933de202840b29f9320e1d88019080a009c2b68f1d13f227fc8b288e701c2031426487c90fa221a4458931318e6280c64185fd0bf217cc67b8c792175320e2028df9190612a489d8e04a2cb27fc2b68f1d13f20ec493088a5115e1e4c990896721064ff415e8988a29f101420587c9211e50b48558157217f1bc42a94f8d8bfa332489d4f1d9e3a42fc8a7894103a644ec7c6514f8baa144c50150bf9d1e17147c6c5d314053c767c684fd217e44ec78e8a02a27717f42f885f7199642ea85fc4fd0b4242fc50185fd199142fe2e08405081617a4a7888690de21f248f7942c9f1b17042028e8f0b8a280ca3b85e89ea717f468f4f1d880a17b4a7888690de21f24847942d257e31cc0ab80bb0d2e2072747c409080a4a9426886971a4f02ec690d3b918e5347e2028f0c9a371024202840b0b92152c9b384d10de21a5c05d94209a0f423c3e484051a0742ac9a3942c99ff184430d86b299fb04840434cfb80b6049422d808a99b3017466c4ce580c200d48a74cd9806a06940464c97875e1a7c2dc8748992b47d438e4c8f991e3cac78e84411e21324e6498e8f0ab63c62649c5590aae3a72648d22d0a99323e6478f1f088a3c3a647c457087e3c4a642c4fd09e931862e394f298b7316c6378c6118ce0c842ab8c1c98eb0ec485f8c7298d7178c3b648898afe4fc2419c73d25c10ad615a84f2905719bc186479f9a3a17f43a0c73d0ed9195602e81a51ed1194e01b8cd880af08fc02b464f8f3618c687d839880af092c02b43998c6a11548d4430d8e7e1c6202bc057049e32da0dcc7410e7e101c7c640579946015c0dc428d826645920dcc24d0e5631bc398951d18da06e4635405780ae328c39f873d04061cd43958731051a194c929830d0c6219541cc8455235220ac41990a30f3e193c38e87190636195c33d941119cd193e6768c9700be06ac7b443998e8216bc1cc85a70b3e33ec67a8407227518c631a86310c9e33e232ac44900c2015c65187350e561cc4146873f0e7a494c1868655191e339401981ab1ea51956224872b0caa0c6c38e8cc68cab46943f690fb2352329a146c73f0e7a34346928d2723b2347c36a92ed1a0d015e651865519fa33fc02b87350e62343202bc54900ae1cd467440579a061124030951500ae46842248033192632448ce8c970cea1b5464a40579a061124a8a80571a4200cc63a8c93027a0a34263919d22ca325c642867511123252681c1b10356324a67fcca319fe1cc429f8cea99ff54546518cff0cea14fc1c483950a824b9c8bd828f1a06346a690c449237531d6018803318e9346e3988d1e9a071cc43688d1a99ff195467e8ca32a3211248df4cfd994633f429f824d0e6231b267ec24d0e6a319a32acca32a2a193c32a8cfd0da233fc33a8d028cab545432a84050e8216bc1cc85a70b3e080c89d86770e5634843688f42aa3f00c4093808a8c9f1d0439e864eaa3b1d0439e86d118d2193e147864eaa3314fca8c4f6988aa3da2a8dc70f178d272e38789ca98bf546c62f844719e9546e21c845318c1503e39f940eaa331cc46925517994e10ec6554d038e56340aa8ac7410e7e080c20286550c5953ce1db94f2aa27140c34e9102aa231a8434f8aa8a7e30f1c2dc93f0aa1f1b1470e55098a1e03c4a84550d878a1754890550b875e1a7c88155098baa16e48b3545d86a25172a83c5df07b212e288ac49b2229541603780a6aa0700d40455501916e423c63954ffa71e41e2941c3c70bae4a0ca50546ba8d6490aa7ec5c30a9553ee2ea85eb0f8a4c622cec5ab0b3a152a97ec5d325f953e62e4854aa9ef15fc2f654f582ea0f2c14154f38ed61d6a994c3b904364ca2a78c5c10bca43dc855547790d21f2484792bf18e602eca3b514da85a45340f442ff85a20bfaa77c517225d19ae33583eca7e30e9498a92ff10d221cc847882727e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4a8b0c2db06ba0f5419d514fa64244ee87c85eca22f140c4fc50f38a1e23b286cc3d11c21070e18b81c306213e167988eef05ee3b227a9c5050bd518263e285e4894f129c30f86170c121a2268cc6cf1a3139d62e28513225d182628b86089ca727e431286170812102c50386af0d3a32e468e85b2905f1a846eb44a7991e20bc72989db078e101c20484a703a616a44a083a307d64a5440f44a79cea171c39e84a69ceb323c6548e53880e101428b848a905f39d430385171ca639d441786069ca739d472986069ceb1dac6478407080a39d42458ca89ceb1dac6478e749d1f1a7434f896a9ceb145c654c1c5140d20be647811f0a2627e46549205105e171c50380c50d3a375a729cc8f0a2e146c4734cf799263a4a647cc8f1ca6111467b84350c3e185c20286891e05394e2028cf7080e3bf267bcc8f087211442038e751e2533d60e28a2a991f323c12b8f2b19ea10ec2028f0099eb101c7884c8f880a101c6478e752946111c22e84531fd532c6202840b27fd323e30b861f086a323c2028407294a1a246ce4c8f8c2e187c21a8407196210e46474cb1880a101c21a861f0c2e35d46bc84450d1235ea654c019004e0382647c4510d123622417c6250c2e48142e386ae8fa717541e587d28c7b143c48145f9880e101474744158bba445a0f3c407080a10520e2c407080a079c0e28415882a18f42fc8cb1195210dc29d463d880e32ac21d8e75196d17e631e8409081620bc64785f30bf216ca647c4071cea323a417c409081617d42fd85b28c7b10542038f1b1ea610e429d8f34882b33d42038405194e3c3477e8ca5087e157478041c583ce10d420384051f0a39d420a8efd1dfe3c0c22484451a9e3c0431e85ed10d2423c855882f038a1cc4774482f80420064879463d882a10142038efd03ce3e1473a8f030892353c77f863d027e459231ec415080a101c77e81e71cea3c0c2228f010892353c3a182e7105e394c0ad863d124e0714774482f805600640e0816e8c7b0b9c30b8629080a0be43838f08882b079c7c28e75086a008486c843d087210ec78f8f2b1aae44ec7788415017604ec95f919f0f921f4472c8869116217b485582f922c910560f390d908763e1473a84351e3e10e4795843d1aae44ec77887430056008400c80271baa00f48a7863d233e3aac0538e591d2a06740a2841510d217b48b292e905ce33da20acf9f105e105231ec1e71f0a39d486c843b087a355c09f8f1e882b423c855863d0829453e3128617094a12bc3578f36a277008400c913aa1b3079c7c28e75086a101c01080191e1e3c4c22a84511aa23c4486c8eeb22770714879c13f014d43660f384071cea3c4c39589231e3142fe8528f5e9f0b079c7c290b1880e10148588efd08823c0a858c437089a3c4a7c2ce7503cd3d4e20384051e1a10dc78d4e75886a37e630f86170d11347e22a942699ef1d0c30b86290e0e1024202840b0b92154c26a81570d2e320e86c942c93530b6c1dc923a923b534c990489b8a7a50c241dc1ff0402200a2d0c3cf2a1112c62e084b118e514ee7c68cad195e157479444a78bba42ea0f3cc8303ce161467b41e783ce320c25391650a7620ec2c48129124d14ee0f384a7123a39d2253c1e7094e00ac0108019004e347c2cf85a10b924ba429d889b116e079c2e086250c3e185c3148f9713a237e44cc89a9115e1e4c99082bd26f937e69fe8a1e923b14ec00c802b004e00840f385c925d2226c45b85a10b3e129c64185891f2e249c50f89d127fa24744cc4d1f83ce129c8a788b7143e1c3c9fe924313320b0c4f64d1b881210142e4851f09a1340e1d98a0d85b60d7490c491d8b82189430f86170c5226a445787932642464c48e49a98c4a187c30b8629249a43ac48ed37d23c226d241dc405081637e2253c4a703ce320c2c285d7143d129e0f38c8319ee39d450f85192549079e2538c831076079c48e85ed0ada144468d491d9076079c641840510d21f2484792bf18e602ec34b9348907714ec41d886911371f2484792bf095e31ca41dc4a70b8252a20f3c4a71a3e320c2e0840510ce21a484387c9211e42ac63986f10d2e340c8a7858921d6247450689a9107623b4203851903cd20eea1692bf0176055c997932912d514f60628f848a77129c2028eff190614f428c853a8a7b129c67a889b1906170495f87cd0f92211c43485eb0b2a12cc2888d1e8a77129c67a889b190614ec28888ed07621704a8992610d3a1654258453b817614f406280c30a7514f664187430c4a185c879453b990614442538cf5113620ec641840512d6347c4348d030b1214f448e8a0d0ba214ec99193291351347e8e18a0c907720ec0ab942d0f921f4443488b10bda42ac2b686f1285120ee202840b1a3e22bc424883b0bd9347e202840b217e42aa67accf51a3e10142fa85fb194e329485d489b9136320c20384051cea3a3e28c80a3091939d62e087430c2e18a420288fd22ca02c48758707115e15443c9942e9137129c64187430c2e18a444d8e8f0a3223f48b280b10dee1c1c2c4802b00321014493815b02de39d2747c4a719eb101477f49238c3e18a438c489b880a3d4c77f44a7990644ec8df9161094e13f4747455d8bf217cc85d44a79246458468388210faa22dc2b684fd07621704312861f0c2e101c3148405081616242c28a1f124e) (ReplayFast.packedGroup 6 0x4b2c071c839044a13540718509222d038e35b8f210c4a4b7431286170d661adc26a8407080a406c7fb903d08760b2c4fc89670032009c0718dff11cd1ade47684d51bd61ada476c4d51bf11ade4b386a113f11356203840509aa1adc24788ed049a3b1a476c6250c2e1acc26a88ed080e101435b848f09aa001400c8027124625ec7fa903f128e25ac36284af12ba37f427a810d01c5251e00c802704f2251c6fe497b9246101c20286b7091e13540028019004e25ec4bf8279128e38024bfc005080a3fe400c802712d612bc05180e31c0125ee3688922928f04e407149238c4a185c35984d50d6e40f41fc8fc70e56248c7a146b78d6e10142038257091923b600c8405004e412407391ef12fe381235bc2cb0ada006401380e30c4a185c35984d51072089420282bf0d6e1e7c010896a8f3f174c94d46b791da234446b85d30d42481a26ac407000a13d4075840909e2178426a856d107208942dd94990a06251a26ac839044a42c4002840709ea101409a848c811f001420394b10e7a20e426a8c8f044a023c27e851112ce281c2e9950a811f1cf441c86250c2e1ac4047876d1a39135635b89cb12f6167c39e8409080a04dc26a86250c2e1ac226ad3ab09a91ade4bd86250e7a185c35b808f0f3d272e2d38005255d25fe13c896a92f70014a5948c58882116c6ba4839894e3e3400284148ccb434c92645f98bbe0f7425c455d844a161c25344f3878e0d6c8e944ef8a860c3a270d13b094512ae867926a895312ac2548dd6856b189430b91810d65023e747897f0d422862010ceff296a3c82002c61f0c4a1b3c047840708120ad401080050c3e1894367808f195217e42b686bb044a143c08f8409080a4b2c2f68867210649ac974897a8043001430f86250d9e023c2fc86bb195215b401084e1119649ac2ed88bd10924c442c3822489c332a42038409021a13cc2ee82250ada1382010cca90ada101c2048021021a13cc2ee822509c313844a587610f8a4c4a270c3d3084f16ec70840218812101401084cf0d5a4b2a010c8c51196187c01580210c521c6447a81930e1e05dc64c8ebd193615743b642b58bba0ad2033c7111395001630f8005086a185c3448005011e37aa002c6250c3e13842ee822509de1b3c14d85f90ada1aec20386291406047c2dd8e531c564c5478d886700ce420c38c8f510cca109c41c87a724d60012729c6250c3e13842ee8a030d9e0b0c3ba4a0389c21774964822489c3187c31286cf011e101c20482b4811f187c31286cf0bf2185c27090f10bfa145c2fb851314061cf485d838721fa0ae40474a038bee17f47298a032176187c30b8689080e1014a8b8cb69407101c20292b504ae101c2028a02a1e343c430f8625057e1b3a878c22509fa17e42b6861f0c4a1b3c0fa85ed10ce138435d85bb080e102470e9295078e24f2183c3ad060d33d6203840522c932a620384090bc2046c279463da18607aa2fcc6250c3e1b3c0fa84a7044a323c35d8409080a17e431e894119520f4c93585bb0b9a387445b84fd19ea1f2426890f10176536c4b3463d894e101c2028511091a028c2048405259618f4974c6ad099d18f6112876d1e52071431e52cb8c4a185c20484052756134426b91818b9a1ac22fcc6250c3e1b3c0fa84a7044a1aec2dd91810bf24b2685886250c3e1b3c0fa86bb0b76174c70e85eb06e60f4c43488cb267e251a8c0c4a7044a323c4a089f907a6140c70e5165814a1232879c3c527e542c628190f28bcf16ec2f34df7a2da42249564deba162101c2028eff1e1e10ec78f492d838a24b268dc5bb07465432481c1c5120533d6287850911cd28ae2248d76943f52144344a13819a377a501d2c918b127b68c0886893a3519c45749b58b76223a2f3c5e721f2128a4ccc35d07f525ee0e2895692a3056c0d94927879e4c2247ec1dd0f92531a43ec7c91042183a205c16b25c1089649386250c3e185c2048629080a08944f683a3038a28ac205887d22ca23f41ab83ed10421f240ee81d9099216d405d80c314261354356937c90fb08944f681c514560e8c49386250c3e185c0158021003218a40138951104221f43e4937d03ba43c42df92e892a351741f683eb13a20d5c1e183c5136a26649e0895090fb08944f683a3124e1024202882110461f243c881dd03b24c842da80bb142613542688d1b0d2e13f443e440b844a27b40e28a2b0746249c015801908121014a0f83ed1042208c3e4879103ba076420585b50b7e02ec0b78a1309aa134417386970d5a13f48b292cb10fb4fb4501440b844a27b40e28a2b0746249c2048405081607740ec85b50b7e02ec2a98a1309aa1d347304225844a0fe467a4225858a0afc4cc86170c3e189436283d10d9e287c4da83a9003225ec112825f059623f49d580c31bee37ac43e82e90b1e457a67ac2ab143f0b2c1739164924f287c493815702b626d49708cf4a37f0ecc8df52fb87760c4a970c40508161c0c2e5855297930b441a68bc8a1a31c3c8689318943f18a430b861f25c216245018689143e1c64342870f1e794bb628a84cea1e3102420286ad01b643c2970d2fb25da4b8297dc15724754bb60ab86170c5210142a8836d0e0d4b866478a0302ae185c3148405254a23f4058855124761c1a952c0a103a148ee202840b0b9615328f7cfff095e38128dfc2db06ba)) (q (ReplayFast.packedGroup 6 0x235a43ec5c123a621f463a48d7a57e31cc43ec0bb0d2e134a41cc3d3210e420c6468767106703ac35d930c800b00147be482d800a4d72415c00527791f8600293788f8300149a64741800a4f22395c00523e51ba600293e884d300141344675800a482a316c005239518a6002917288630014218410f800a043a07ec00501f905a6002816881a30014068460d800a3782133c00504cd16b600291268a770014316402d800a00b227dc05d034a021a278c05f1eea1572277c07508d610ca1cac12522910c368e6860c85230e5414884fb19961d042fe8caf19461cac66386d50a760c321cbc5b929a10e5614884fb19661cd4651438987c61dba148ccb704ae0a42190c3210d3e1a745c2432198161a845c54291996e13ec148832118ce317402b873f07120e4439e8395048a0e5c636945b1ec60c3c33786710a920cf462f8c5a872f319c3998c5c86433174277824518da13c4a07872718dd0a4665b84fb048a0a4427884ef281e330c663872719450a4665b84fb048a015c1488cd7064219d42d68cde8643015c6668ccf072e0e441ca845908a6111c7638cd119aa137c26e86470f8206e464582b719ba0cf467182a1064226022d6c057199a017c66785af0b4e167c2d68f6f19a2191c3148cd3233a20ac671462980ae33346678391072a1f040dc833d19c60c844e04291996e13ec12280350c5219d414887c10fc220b46878cf30dd233b2416c03505221f043f0839507220cf402b8389062220b46778ce905ee0c845f6482d8e5a328a3f0ccf11a1a33ac69292b922a620d23e0c391072a47dc19d940e852332cc65180350522340467386e99ebe1f8495c4291806a018495d879b0f3244448a08f5f052220ac6924675996e13ec7b1866f194632cc3968cc68c5318a46598447195518a665b91ad1966114c653461f9d4220b4a8f455d80be540a29dc675197d13ee4198cca885719a4036842a827704eca0a44f18e7e0e441ca833d0cde1c62277c0570e7e0e2439e839509de516a253c67f09f1102e0238071036a029a203c6110e3110169c781de85c7446c844935e844b143c89041c5800a034ca474067802a1f02015c6e905c5009e1e2828280330d847534005804e20e411281c5005600640028941129615eca7593f1126e102c4ab400580ce46cc0758405000a20e42b88224800b20e4112802b0ba6490c45e8849000a101c64285ec880b20e4112802b004e0f1c4ff857b12f64bfa033c61f0c521c64013802b1072089400280670e1e27fc2bd840511ea142c2f68867210e41dc646935f02e203ac99a8990880b009c38789ff107208942bd802b0ba625ec2f48873104e219c8418261247210144b944158ae24bfa013c97b005620e411285d3082a13f42f58867210652fc4398827004e1cb41f640279072129c01389ca894f162400c441580560f1c41c8225038a006467a856d25fe105494b870f12951056002840726f510262b08f10880b0af44c841c58032157401581c5074616ec20a80190812219c4399083104e10144768593297e183c1ee8189068e1c247ad89b8882b15b401583a3038a15c45138cb124761c0c0ab89af10fa41e2202c1d30e7a172ca1542b587465172015c02b003210540508407080a146415a44158056001425382250a361052253c02713b6323c4f2870f0b7615b401592ff07a613ec49e41e785b6359a015c1e7005608920f3c019004e129c2c581e713b500ae01388e1003216ec2e9850f0bd6219c841802b127a27947ce93e1137d00ae01385d30b76143c2f5886721060f4c91189e48033006411284a70a760064112800513f10066013801909e221a43e4802b125a24542c9907911ae243a496c5e3004e128c50393d3134500ae0138019038a24b450389f0803315b400c857f125900660158019247632c4381816e99331dd497944f18b7610260028407081213c250cc57f140f0d6c2c9c5bb0b2513c62f485ed0b9e13f42784a03873e280a27dc5e109f5280e1aa83e889f700142038409021613ea4fcc4fd0829164e2c99314921f243c013835b06b2268a487c027122a0d5c48749d58b3e169c30249cb8eea3cd24c4d3bb24a125fe2dd893092f720e42dd82248c4b0f54312496b86ba44724b3c5d3247125762e99322928f143c498c3d12a1d009e162802692473b947a482a11c5124262e98f52920715fc95146098c1248f2476d23d13a9235e0ab92e091a3055c0ee48cb8f9221a4a7b462586ba3d6a30bc3d3260d05460a8839a84df376476782791e81038e0618dde811f1c44a7d402791da0edc16580270c4a0afc13780e309fa023c41c82251196074c1ec839b0ba60b3c46885bb0c2d234646888d7075a239e1e8915e9197239c2dd861711960f3c46b48ed9072089416580e3057e13f42dd86171205239e2dd86172a1e235a35bd0eb0ae247f230bc5d30bd6219c43490830f924a7491c895c89ab174c90340e3880e101435b80e309aa028415ac5890919038e41c8225056a038c2dd8909000a101c8eb84f512e624c4075857329310ad607182b50d6e4b2c05d8005080e101447386170919239e41c82250ada16eca6d87c924591ade07182b50d6e259c96580bb1072089420484050b760eb40e281df140e1f3426787f90d2e493c16189888d6f37e46f542b58812101426882b509ad185e09884f489ab) (q (ReplayFast.packedGroup 6 0xa6272cc3f30ee9394e2dd950e9c33143c68d4e0193062374a0089389bff1ab44ee4df9803e009408e82051266231c4a6850f1c3e3b741508f229bef03c48614deb87460fac40f8821210e1f240ef858f0b7625344ca939f11f137867a08f230dae3ce26e7c74d0621343672e8e590daa395266ac3a30b7e0772659c5031a35329ea20926a936f44242ee8e750a5e0cc24d5c3b10b7253fc17d86c683f307e44d0499f87620fac41087c9257e02ec4128849211e16e44e086970ba2230489093f9044a238c9eb88ea918315bc98941f9862a26c40fc899f08ef0ad491f881e83f30c544d889b71356081410481f907ba11dc6598189194e0d1223bc315136222244db41f9862a26c44db89ab0b76373c18a89b1136e26ac66a85d5078a16ec46083a303f234348e994ff230a11dc0a2857f00c642da6e7c7270e66255a4d5c5bb28da22bc42494e7135524a649488209b7b030c0628968997f081c1048cbd197e0e6a695c58722e134961e283c1078624cc8fa89809a3b24344104cefa15a42d2511c5871ce927e6085851b21b925be1048203126b4e74188431592de0f1c31586210e3208141048315068e0d5c1a0833d02e231e41c083dd13f224d44d59223210a4e424fcc20904064e5a18ac3c7062a27e45114315878e0e8c10185c113a633bc47e86f10dee055c4d5835f0629274e1e389f892df0e8c1048203078e274c1f6881f1042420c3e4908f2446288c63a8cef285a4afc86286970de2055c05d89ab062e134c1dc8a09019a25ba4e9c35113a6271c38792829a1f042c83e4d0d8baa318a680d0f729cd33d68b885c31f2933c62ea912899df51241f44ced8af21c4c39c4ceb9b4a3ae40cf8e8299d317542bf8ce78b7217a2671c5d30ecd337e12f86c52615244606181d8913f0fa444f873a85af0b5c4cf89bb06aa244266ec3af2a25335e29784c099ab1bdc49a45ff8b0a17fa669c71113a5285650a897d19a31a744b44ccf8ece1b4c2f54a158d3e1a8450a4ccd91fe1bdc46c4cb187b20edc8654ca98b8a281a63cc205003e00a410481932466065a418ced51df60bd441849298f92423c7cf90af1d8124363e4908f11ad241e1ed81f290630bdc08a475d802e009406f92f3289d17fe2ee85170bfd104e401928c86170ea43ae42d785ae0d2c1a4891285af24341a789a081fb14743034041823e005c01280fd1962010416b80df1b96095c3988dd485af32c408f820504120b5c19d916f07aa0b3216bc203040a32c412d804101fa007c18d8ca91b8e37246e58d2b0c7e0bdc01a82170fbe1f9c851879d234a20d46e78ddd236a47dc6e984352571010602083d507b60b5a020cccd196203f408f8205002e0824101802506360cf419d80df1b8e37246e5830b0a8614fc6dd8dcd1b7a190402087df0fce428c41891a50826373c21a91f6861703f408f8017004a333406f8c77040e31e46588209040a0cec1cd8dcb1b92080c6e38dd3061636ec17a81af120e074439a82571ba9241e48689070e064e4c494430b8616152435c8dcd036a010c3208d2b08a6521c8d44ccd823e005c01280fd01be376a661c77521f932c608f8017004a0c6c07e835f06ce037c6584cb78b72539a659c90d0dee24a2658c2051b92080c6e38017005205bc6dd803f19620bec6ed825504a63754695865d00be08bc3f687f121f61e741cc8e2d1b9a14fc6e94cb1840a37241018dc704aa094c6ea8d2b0c6e197402f9344995f257c0ad890699572084a504ca9823e005c01280de9943047c0e992211942328e975825318b103f606180fc8aab246c504931b13b911dea3783ec81fb03f41b1896306be257ca75896e854f155415340fd9952047c07e895b08ee0f74497922101e2386223bc0fd19523284651811f21960b341fb8efa81fb080c6548ec10076081476b8ca11946189c31086190c56082418d829b07b64c7407e833d08ee1fb48888215227e3bcc31f8ef70eae1ac223bd1a5045608a4775865d00b247dc77884771a9932a61a3811f040a0824653833d07aa0f6c1664ca78c4218ac38c4c9b993a09e465c42b787b60ada647c711151d322e6458fcf0e4a3f62645c7270e5a415a642c07700fe4792637d51114c21a745334c6d81622a82245c53b122a19b42454c6780360044070415187b2177ca0e95071fa2074c39e83b711461dac1fd91b102a1318e63181e88b57170c20b90ff0b0a16ac2a64c5f85b60d841894c5d8b7e03148e94c5b87865142605c3c527164e7a5f6c51523b522a608588a897171dcc7a24b4f8ae605dc1e98282944f15cc2f44a078bba144c30249ff8ae64c4a4fcd0a1244527c62dd931493cb541c0268fd08e974d8c3a549db8baa4e7a4e5c0c3274e4a724e0c3a5245e0faa29ac5cd0e021cf40e985e1222a14ac24d84f72306270448a85350ebd270624d84f7230624549b349bf878e280a4dcc697278923f61d188fc935f1f24a16454b8a9e4b0c2a549a38ede18124c8c3c7073e2d3a002c5df2202001425c497b86b60e946fb49738f92423ca1690b90e8d255e1e392fe8c3f113c30f494b806a017c96b822e852f0a2c14b839a92834b44717493d8e7a167c35786b1052a44d249bc293219524b601b844f00be4aca026c0af009a001248ac68d0cee14ea487c05b006233f247acf271c5204946af48ed8bb620e2470c7c7114a) (ReplayFast.packedGroup 6 0x18fc23f8f40853b09cc14e82c112b50c9e1018ecf006a3d2c3f983270db91fce10a82171e820bc423fc74d1e8d0c9e32e80650fbe1f9c851879d045e0ce41938325086a11247a48e9923ee3c5a13ac2810ff60adc7a582c704063b3c26783bf0702189c30c896304ea1d343598f470c7e268477a82c104aa094c4c18f391ab6097c01a881305e211fc791851f0d0a275a23fc2031d9e085c160825504a61f9c4c18f391ab61e7467d82a8863b129409c84cd1ab624b47834275856e0b1c26789630502080c7678939011e0efc1c086211e8209bc34d86a104ea04f409c89dd10263c8c6f08d5b0b9a24b43af8f071ec6095423f91ad1dea3cbc78b831d0fe50a0615b82c7040624e4267808f077e0e0431087f5103e220c4a6898107d6258c14086970d361a8413789dd027a04e42e68f231bc2356c3af892d1ec6105c783428184063b3c7a5808f1e821b6414086db0e9a02ec01d84fd1e8e268477a82531ab6050402f845b01d63dd404549a18412080c1a382f7062226824c0c4cf07460eb44b1494d903e0ddc1f5896304be0b044c149398c4e188410282b31dc523ae1018caf06e24f3a471c621003e042c4fc851b0b16538a463c64112591c6e31f894a899f0b2c15bc08f099e23741d183c70e360fac40f90872106238c47588c7191a4c6493680eb11a60adc38888da91d7023c1ef83dd11a6500c46d471b811e133c46e83c707460fac40f908311c61c6c46986c5197e0ef4166471b840a081c0f9871a91c7189c31086bb0d9e49ac38dc1f5118d133e047873d0c4e188400b8025076e32c446384cf11f216ec1e9871b219616c449c86bb0d9e384470e82bb0af613f428180df11c644ac4754939876e023c65f86c5057e234a38dc6270c4218ac1eb83d522b6234c46d871b21c1230e3628f4a899f1dac04783b70e7a1884103862b0412133c461927f11b61c6c3888d2907360f5c19e88d2899f023c3b58cb1118e0edc39e820704124af4664926711b50cf614d86270c421b148b141c3a14249b2047c1c303ea023c3f0833c811f0cf40478207040624e42ea850f2532258c1de84cf017603146ff8298899f023c19e85d50a1e4a644b183bd0b7617ac43487c90412080c0ef81db0752055c96d89a083870cf404784cf0386260c49c85bb0f2b17544ed850f0f29070e267833d129a0f0c19e84cf0e7a070c08f894d130216ec103820310ea37ac3e78943017624bc1de8e5c9303047c9108207041217540788c0b190e38ac1ce8e590735253670c89328fc3143c3ae44cf899e074c19e808f0e7a25341df83c7219627741de87e0929b143c2dd875d1d06260a3aec5bb2989133e08f808f099e4bcc16644cf8386023c3ba433d811e070c4f483a3067a26541e183eb103e420c9fe8a1a867b070c04789e90746081410383c707d6207c0fa9087129a07cc1ed89cd2666286a047c2bf1962070c0478995280a2532047ccb10386047c3138621067a0efc1ea86cf011e133c6fc84fd1ca5133e658833d07aa023c08f922101e20fcc715408f926626042dd850f011d0cf6658811f24420edc39e86270c42081410490cb0eba1b3c2878cbd134e24cc2dd94fb0e12133c1fc833c934f327c64382a119791d7639e83b72196047c65892210eba328c1fd4913874653fa483c39f04491f864b1929d0ba6183e3e48869264d15561d484c8899f1c4436289808387183c0e189130ed6133c10382030fc2241c1de82990d5a1552483c029002e05bc020837105ae372c72880c3195d15563b585548fc31dac2aa83bb0412080c2698e7522121d342a083168c1f070c489876b099e1cf43108619002e12943f083bb018a183c2838dd10a2e17f43448423138a275a3f0c017005205bc3f0837105ae03146e547e18e7a081c1018041077a0a643a680c50c1e371c6ed8dbb05f62682307c2070412031443a8c7729b1070e489876b099e171c39e82070406070c3f091f500820ef414c86ad120e183a48dc3c510e9241e103811f04124f6c49c80c507a631dc70083db0735183e1028207134e27744a1839f0c1e0f1ca00881f120e26323f0c6210c561c6c48d858729de39d43f0491b8b0e188430c94ef0d12246c06289ba938b374c6e684511ba9246e0628ddc8fc3188430c86890c561c6c4e289f50e221a1479e41c392261dac267873d0c4218ac1dd8c5d03861c6c48d81f50fc126ee6e987291ba91f8600f802903361f8450441c38776082410184d31cea1d340e147e1840a005c103801f004a03146e48c771bba370c3f0832b077e21d44dd4a09938a250c9d78a089237133c4898c5d0ed6171c31386210d9e246c8978e7509fa3a3c5038d251d4131761dd82070412080c02083611b9e0a62503c6c51305246e1dd876b023e081c104820303861d3414c82cc922717742e386030b0e188430c85dd0b8e181428b8689140e133c08f873d002e081c00f8209014e525c1a38ea71d7a0ef415c8ca107360efc760891318ba246a760cec113ae31744fa4ec1810a358275ec5c70c4e1864359804121fa0eec1b84ea78c4e186445182c50d650ade1028207056d32c60e9873d19613a861d183eb103e208484187c9278e2634a0189c4899f047c00b802501be038435690c9093639d4289853f099d3a3e31086191e923c8c28b85fd0d123cbc3948f389d07143ca874e5d8d5a)))) (q (q (ReplayFast.packedGroup 6 0x3d347af87df214608a426e89228003021c79e84c500f2021c79e854100023b4c1288f331df215243998f4c800301e40438f3d0a823ccc6628cc700023c6423485470a6e04f474e81a71eca049a09ec67109f1049e03c80871e7a000478c92f10a923d3401a81271e4e084412a82f71df1049e03c80871e7a000478c92f11dca017c2a48f4d006a15047998459011a1e6c8888f5f1a4900060008ee500f2021c79e8541027a3cca000c079010e3cf42a08f33088e092401a8055198a331c21486691d3a049c7938f67258212ec6ee8f4322f218ec10a827900021f7c4a58ce5033a428c18d811f02423ddc714829b03da0642093c03500f215040938f32849300d403c80871e7a1504799864700aa3b442118f1908f63c9c1248ee5024f10a43348e9d072a38a403b8126849301e40438f3d0a823ccc02a8ed11e3204f62a48f4d027a092477c413d8c7e00d495d82f71ee1021e03c85491e9a021c3978f32810f150403cc087027a3be403c8ca11e790ce675584f9027e19dc793824b8daa3d2209ec0791e7a132c0928e5f04963b4c27182531abe017c09e80511bba18dc7a692a90fbe1f9c3ce951f06723c9c7148481143504f61258ed309c6094c6af80870f323774263805f1cbe021c95487df0fce1e74a8f8f2708f204f468f479984963b4c03c8f3d09c6094c6af805f010e397c31b8f4d25521f7c3f390a30f3a08b42ae829b023e3d441fc93a91e861b5c79385fd1c6918de29f808689c7092c76984e30c17094c6af44e380f23cf4113805f0892116c78c8f2709ba182c3ef90a309c608b2305cca3010d131e29f8f4c827b11947a1860b04e209e46ee8871098e04f430893b70865182e03c8f3d1cbe00fc11388630fbe428c11684dd09c7137c49142f58c22108a0c0c6d71e4d021e17a8ef9030201e479e82f51df2132c79980871abe397c019863709c63b9402f8e2d101a1e6c3cc81712222428c0e48217045e0b9c18d837107f23d42271c2f504823be2265c65d02490bd603c89c71e7906061258ed2824b09047724087810e3cca044c2531df1021e03c85a51e7901e62628e5f00f202242658f271c520494019805b04aa093c1228ef91da63b9465882f5010e1e6c0c091111d3a085c239860b1e320e56221839489973d9c12a8ddd1df200e412b8d5f1962093c1228ed305ea0842044c089098b095c6af40899e6601e47148e5f0106016c01981ad04aa093c1228ef903a23b4c17a82111e4e23d422c808909c61e6c78c911108d2085c51c863b09960502108cee51c52016c7b38ddd19fa1e6c3cc91112146084410b821504e2182c7a1822d098a248a271c05b01121e648a08fe11a5101e627180791dca348c6ad4dbb8bba4452271c4e31ab7093c76944e39cbe138c694c2451dc9138e2718f1908d22282271c2571abe00fc6628cc7024e3c9c69491bb088e138c7994d298356349612a8ef89a47095c6af803500ee01ec74e8f1908523ccc2a0853f1cbe3d340cf87b7828a1eda093c1271e7a095c6af8d23086a110c4508f189a47049c79e82551df2095c6af803500be32c40468799235a347e2408f18996306c40d58f330a82397a651c53f1cbe4aa47a64127824e37740578133232a1b5c7a1412781d6328c6af845b024e13c636a84f0995f16947994ca384a63be439a8f33194314fc62ec7311e99286e26f8f18941327d47a449f989da38a2265c4cb1e8527d626e8f2693b713747a449cd9c663c2a4e3c7351e65169612987351df101360268e5e8b4716942d1912b27c6515225ac6a30969271692584210dcd130e21184c30976452a4ddc0150022065a4d3c3af2991268625190f913fd263e3a081f693030e8c88c496b874a4e2a2b4c5d70ad10a5e02b8296929b174c9224939889a347a17fc34b05fd17fe2e185fe925b0f544b547018b9a1c023f9c3a726c51d1613c87448fc70a846914751a83a4dfa1bcc3790ea11b9e0e993b28db30f74373467586a63e62182c057060910c6310843088ff0ebc9d84327841219d218ec50f0563470c154c867053b420ca7442818e7a4aaa13bc6210c561c647a882770e1e263a13bc62b0c421c647a882051dce007c01483df07b6066c74f832b0e1e271a09bc1371e960fcc047876e84eb189c310915a826f189c31082b2811f189c31082b3056e3d2c16381371ab604e46ec813f1e4609d409a8e270152080c767803b127211fc140808f0e860efc14e82a90e9a3d1c158827710261fcc37182f111250ac601d86d88553095c6f0426f8c4e186410186b304de25a213ac6270c320ac209bcf4b04063b3c15b82c71272023c1c08621002e009418e82b7058e133c09b8963075a09d209bc2b71272080c76782c7026e0a7414083bf064d04de1018ecf006a3d2c23f82b7058e023c31386191c4e04dc0998f231bb20aa405582b1894a12b43598f408553389c15882810ff6133c1df82a913060c9e19383a3102502ae13980ab0db31f8c89f432784063b3c01a89391e9611fc14087fb056e0b1c1df838106fa0dd41f588230f220c9c71382a9056204cc4ad8dd904f21fcc36c87df214638c2193c2031d9e3d2c15b808f0c42005c0128327063b3764073813d1e4600d423f84a50b9a0c74496875f1e0e37847b191ad086a46ac78b432781d6020c7a582031d9e11fc15b80bb028213f4193447f8c76) (ReplayFast.packedGroup 6 0x188410280170052028c1298257013e05bc686854d23ce13e41a082d711d50c360208135027e189c3108619002e0eec3aa874f0582028c04f84230d9e005c014816f01f6154a184c2c10d9d0ade3b7829385960102146c02109523c72143c1450072013213bc95b28a2263213ac3c3078a24ca128c963019a2772125c6270c42186431589e926fa283c62d8994849322a400f802911c641f2120c3af249a1a8c8f6422b8ba60602108c5e12371082684388e08303143ca85413d8e22000206fc70f000101060c082b701be189c310804112a607d44cd86cf0d8a1dbc7a540418082060415b813d280a0ae44cd404183020adc06f89ef027a0b344be81f512a609842ed8041103e420c66992428353174c071c50f2531037e0c0813d056e06a41628017004a25f406f80e28353189c31083f707e60afc4cd86cf0481060615b81810ede06a20fcc69d0b7a07b61e389c0835306a40c0813d056e07b418a919b195227720f6c04f0a1e07b415c81f9140e3d2a0fcc6270c421b3a0f6c2031daa332c66482051dce188430c862b04120cf413b90cb050e20b41498ddf03f23d1410a883113561f7c1a383c121460fb411588230cba198c90d41a983020b3415b813d03520c540f641a9835207b6996896283534cb44bb850f1a3607b20c0c2b703020ed41d983f707ea186431386b104063d1434f883112bd060615b86270c4218640c081a9057e084486586cf05220b14358824912664cdc49742498b4e167c09e8017212e09241468dbd19021a7c6684249802e009406f933a84831b1465f4211856e189c30c821119720b14358421183a606a434f82c5125d07b60fa892e83530afc0d441c18a2e1ad20d4c1e3030204f415b86270c421864315905b035203c46438c89219506a60d489950a1e1754a8582c512b506a631386210c321b3c98686af131a1a7465d8cb92195064628b84f6830318ac30c862707b218841eb905b04ea0fcc09e82b7058a1ac40c08933125e1b1434f906c83030604995895a830303c43628e46827b04f40c888dd07e20fd40c04191856e0f1c47f831511f2267c478413d856e23fc101813d11ba0e940c8896f11b20f1c49483ea83230adc09e819111fe233c34f86190c4e1ac446e83151715064615b88ff027a23741d2820305720ee446988d91252446a09ec13d07ee0fcc0c0c2b711fe189c3108619057e0b1446986b1119e1a7c65c8d19219504f615b88ff0c4e188430c82050c5604f41d983fb04ea0f541ec83d711b6416c46986c51f76391c7ef87e3075e0b14467413d856e23fc3138619058a1ac4467869f0c3218ac3838ccd20dd049e2dc89c0824b15fc8c2408d835206946aa40898b9a1d7a03cc70f244615e48ae4061828a018c3bc404d80c602a43c0400180f23cf40008f0b009a11546af808900c23be402680011e1601e479e844d1e4e10ec78c821108a23ccc22a8d5f011a06ec0e08e9d1cbe44b43ef90a31d52049a046c0611df2013421a80011e1601e479e844d1e4e10ec78c821108aa357c03a84511e66090c09f8ee5233e029c72f8015225a1f7c8518ea91d3a021e26f907c80c301e479e80011e16013422a860a809b000478580791e7a04f46af803700c23c9c0928ef9009a1e6c87d92e30ca6436c2528f431bba3d4414a86130e9a3172026c079000204f40438061091e3c9c6af8f3d009a0604125404d80f2000409e80611abe049477c8f0b1e7a195474e80371e4e33ec714808d2a3e06740d58ddd18f20132092c13d1abe01e40008061024a3c9c7858f3d0daa3d243278079010e000409e8061091e3c2c6af8037011613b447a4061827a357c0008f0b00f23cf4327813d1abe021c03c8f3d00023c2c030846d09be10bc7998e2900b622747b48e5f033a069c8f18e9c80c30004785813d1abe01e479e8f1900c2473c31888368303016c4fc413d80f23cf409e8f430302021c03c81ed1e7904f61268ed304823d241218ee5032201e479e808704923d343978f3308ea04f2124c68d00023c2c3258f510e9a43a43578271094a1042120c0791e7a021c36a8f2703db121c6574087810e357c0008f0b00f23cf431881ec842301e479e865913b507b63f6879b010e357c0008f0b00f23cf431a81ed1e661cbc39a8f4d1df23d4426583f9024a3da4186819d1cbe0c2412083711dca0c6c117412580be04920f6c79b00023c2c0438d5f006e3d440f6819d011a017c02e80611dca3a742538f1883db1e6c03c8f3d0d0607b478c82111e921b5479385fd0b1908460008f0b010e357c01b80791e7a13b47148cfb13e907b641b80011e16021c90e8d5e810f021c093c2431dc9021e0438089849a3b4a043c0791e7a021c78c80891e861b5c3688a08811301e479e80871e32049c0448f4d0c9600043f682530b4a3be4799886f1d3a3d440dd84f906721d342c6861b008a4424357408980f23cf43988088832300047858ea3106d021e0008f0b008601e479e863504a63be40438837107a44448ef8217069a4692043c0791e7a01b48e74079898a34946ad8079010e1e6c093d0fb024d04f67f08f18824f00044e64087848a3b9402f80011e1601e48c78e5f006e4ae466c8f331d3a11cc78c82451dca1f947af85431e9901e61228ee500be00047858037086a10f4229844f1e323ccc793867108e6137c74e8f63063e)) (q (ReplayFast.packedGroup 6 0x141c29e40318e3a00c22b5c40307fe1c3c91185d7277d159635d811b01f508f620b823d0de24dd42ce86971a4e44aa2a6c411109e1592291c5230a9915763e494308a9b177c35a45478b8e1dac8c4453d87fa10049e385bf0a79150e20b9357011e1aa49a582928a77100c1ff870f0ad514d642184b289e3100c1ff87170ad513be20184010b2e1f740f444ed874a4ab2275c69726ad138e84387db103e22f4956872d2485133e2e2910a8247100c20085970fba1f440f5812303bd132e0508140898f02840e644c58d3a31ca258c69d096112b62e184a98b0a53ba253c3f121ea22e4a74448b91da207a243c40307fe05dc2b244818766455223dc57f296d104e1e3825f0742104a23ac0c51bee4e7a236c2db25f511a618f90f90aa910a62de890888231004201881487eb144c86a43f18b22163c387856287830ec4881423d8b9204548558157115e08f441443bf8d4a022a1cac6dd116649aa1a6c35106a60d34574438f80f62282146c5c70ebd005e1468016870f177c13484b880b7010c02d433d878e0e949f885b907d21cb43999137297d0ce60c492a1038e03fc0828136863f16dc48443158a26460a184cc6d18050b5e4128849103e420c1e385d30b72333c09342b78bba144c8ea400380062712159c003131d0a6600185348527000c48a42778006122a002c003000909d600189e4838b000c0e241b9800606e2137c0030f8109a6001874084a3000c395424b80061b62124c0030dd108b60018268842f000c3734205800618b2101c0030c51043e001810e82d3000c63e4137800605a2068c00301a102ae001860c811f000c2d6408b800614ea016c0030059016e71986410f15010603491a6807f00fc3db40318e260002014c57f22310096894908920e9007e12f9442802f12a46e640038006005c02085150c4e1884102820305823b9c76a8f290052007c01880251e89007e0148041002e0b0428a86270c42007c05186cf29c500c679484a5023e05046b084cd118e3c32014c0030082005c28a80291e52080c76a82051dce1734654849b023e03ac09a81331ac22fb46ef913500623bec12a8f3f08b613c2018c2051dce358402f803104063b5402d875b1e9e0eec7af82f70fce26c43ce85090115016e664873d0eae432c04786611e3613ac2a240298006005c0208515058e0b0430c86270d623d147948621004b1b4c8b14017800601043138619002e1abc7a282c71429005e10280031dce332c6648293008200a486583bf011e005c08583df1c56281c15082c704ed005e02082c719963324865808f04063b5431386210c32005c31580250d66039c7a290fd1bbe16d42e3825104f21b4c9be83a32a1a24ba014c00304063b5414980410c4e186400b802507020ef498186b301ce3d146ef8279058225a412484ad0496146c7944003856e133c15b8137008214542528029023e189c3108205003e080c0558133042e0acc27a94e3086a023c13780031a92352c699866300ca0a8411687ed21f63d8413a8d4e800710d425282050406000c75f8e17006a016c045879b21f63d8476c82758da61b5426684691e6d000e21a82751c2a3d5c00192cc84eb10d42528035118e3d5c70d84cd08d2389436b8e2284df08141018ec71aa6387c76e855d00ca198c1508f54842f04dc02080ab02660adc39e85150052047c3138621003e085c8658753269e0c24a714217894a188400f8e2f086610d41028203193e32746568c590aba1e6c87d8f61194a4b7c23486d7196902ae09b82b70b9a1cf4020851517da44d43a980ab0582085c86584170c4e188430c89d70d12281c36786851a2902ae0558217871e0adc02081370b9a2fb439e89b70ee902ae02082c1056e04dc2e68bed0e9a1d4c39e8743094a00a486583a303a6316413a801f18f6010408f820307d631dc6608c9d103e18fc055881305e21b8c4498216826f010416581368273498409c88a4826f04dc3b742498b6e0b5c1d182750a065434a28892e826f0a6402086270c4204dc0fa86cf0492092c137830d130627741838962861b0e8c400426f903e420c186826f12ce2632186c96712b50926085824884df5214410413780820b0409b413f878e514209bc2990eea04fc137813685af258c183898284df281c1d18314827f189c31086cf004a0a6400b80e70e7a04fc020851b05ae432c1ce830d062a3c8c6ec84ad04dd0c5650383c707d609dc40f882121061f2418a932124da250a18ad26d125d0c36020851b0c4e1884367813f00520c34102801704063c846ac8f411d9a3b84330805f1e2a187c36a8f051da23cda186c025002e039c6eb42d78082146c65c8cad0da632f214cc2c7008104fe02086270c3204fa103c3eb103e04e6841926c805301043138619005204e409fc2c70d6504e60208139026a04fc08f86270c42081410385a92372327c6438c7704ae01940548cb50cba1b3c14d8880840f00a41498041027204d409f86270c42186414c8207127a44d42e685990d620acc49b42998c4e188427a91830566169c2ee91f12195081e31084ee8053010409c8135027e188401491db09ae13bc8f24029808204e409a813f040e080c01483871c5e4b3c14c947b18ee326c4b4402980820b1c1498041026a04fc3138621056e1cf418690cb0566166407d84f509de4f140208139027e) (q (ReplayFast.packedGroup 6 0x1c20184010ba64a9c21686ef116e1f5443485eb097213c40ce834b07fa49ac2b183d3191a4e4498c81710e1248f44e4818307aa0d949ea833f0f7e26b416787a70752206c091829f01f10ff61a584f1097205d42e985bb0806100495388690bd613f4377856d085a1f4445b94e70af648f44a483fd141627f44e492d5214e26b41d485a2869705d42e985bb0806100495388690bd613f4377856d102e22bc21687d10c360ec41a592bf21561d249fc815701761bc434b94c3223e539c50544f189e205d42dd840308024a9c43494e7124113c60ba85d30b76100c200857f0ddd12e625c84f102ea174c2dd840308021bbc49d856313c512e625c944b02ea174c2dd840308024a9c43485eb09e2143c46f44f182ea174c2dd840308024a9c3778821116e13c225cc1750ba616ec2018401254e1bbc41088b7097213c61d183c7297e1cb41f444b982ea16ec4de860d13c510b60ba85bb080610042e98596882302ec34b8bec87ff17840858515237105fe06684f282eb05d450e817507fe24940bf85a713d50ffe0ba865502ea05fc4f583ff139e10b42e08a2927aa1042216c17502fe27ac1d183c70b5910464d994eb14390ffe0ba817f13d60d4438890a1248505fe165817e8697100c200856a82ff05d447d841102fe24940ba80b11366056c1d485c1145216fc50883ff143a0d2c2bc9371139e0fc44a7884f04961f24488897882ff05d450e817508221704514817f139e4f544d983a90e1e16fc50885b507fe126c9f0894f094e53a48d9856d0aea22dc0758a010f9214449ab85a3230646e4346842d0a8505fe0ba84110b1e0f347ce85a5117205fc87a84b8882305d450e84010806196440c87c70c822494208884f0cc212e64a7817507b2178425c90a702e213c44e746618802100c0ba865910321f1c94989790b2e1f749af82bb132d19060ba80b10c8119660ba86558bae2872329c6f118bd193e1e188748c83464c4d9463b8e4a1d1a31bc51126ad18c620b851f0b3a134230dc5711449167e34f89a68ac7100c2008fa107a618c229ec25f213914ee4f685e887fb14141fe4535903e5282116c3d904591406082929e89df0f7472744b18b72340487544ad895a4452230c70f08c112b629682028697175c1e6871702f213c41a582d11021121e26c853288c30d6439c445f8bba15320bac461095a100c1ff848702ea175c387845f13b2186c4ef85750ac643d445c84b1127648e4315898489630ffc23084ad13b215d4253445f88be05d424383ff0a7615d429a84b1094e2512258c4ad02ea117c28084ef096114ee256817508be140424389f709de2812280c5d7080610042e08535102a15d445b863a89df1dac65444b58d0a1cda258c175095a0ffc50289550aea129c29a445f82ea175c256950702e218dc29d85c110a643d442088b9096215b42c38151140a24ac25a89010a1a117a25acf8b27fa2672258c5b50bbe4564289853c82eb121c5058a23090e05d450543fda4ee23ca0bac4ad08c2278c0ba894902a22894148892107b2177ca0e8fd103a6171409489ad0766126c0888e750ea242f4016853106ba0b6ca0441759cea11844f183fd0b0e24840ba85c1144a1dac630853f1e1905d61e985db0806100440a859709de22dc3e8817102ea464c4e489ad27d61892243c5bf0c3612d42cf8641090e0b2428044878b7e186c32085c30bbe121c8ac854d09fa12c451246418c3612b420184010bae14d431b88150aea05c445b95070c7753a449f459f895a25c42cf89648c37118425689d913c6167e2ba8534896b03342df83fd0c36167c2ef95070a9a05c431b8a2522e213f425a4637880610042eb88510a75167e30d85bf0806100431b85d70b3d18de91385008c3716fc20184010ada121c29a89490bb6167e2cf85968a6b100c1ff84010bae1c3c42e4501895a27f44a4853511e5121e2b685bf095a541c0b8848713fa49dc2c388f302a2140430d8a24890f175c243462791da238229ac5010bb616fc29a461f81d64c3230dc3fd0802226a29ac3fd0806100406285348c17212c2cfc7d12641127624e808a8ad750b42e0877a8a9b171c3b586028a7b16d430184610a7a1dac2df89de8a7b17042df8a16890f100c1ff854c88c3121c29e8461078e15ac50544619cea11842b685870c1511861d1835b1cea15b4243868507fa0ffc1e3859f261e227c40f88230c3e23b4420861b08c2512c04288f2890f12b429e89f7090e24fc2ef86350ada167c4fe4487895a189c24385871231189e256853d0c4d18d62e2927c8c6313bc316c55b263118ae2ee81f702364c3418a86cd09f118a614885b28c4f39d44fb456b8aea15aa22fc3fd07fe021422f4031863600c2310c71d0001187e2cf87111391186e2cf89488c17167c490453d8c1614f230cc04b00ea029a243c56d095a27f42ec84871db645b2306c4030802175c7d08f9c8a7b14f41d184ad0c1a13fc49f88e5078e3e2ca2589871386201c1f5460d8a7a183446484ad127e0ff41ff851b1dfe3c3c8d692588c1b0e8c29e84ad0c1a23941e3868503ea2354362937707d518362568f8b0a360ff41ff8eff1e1e46b478f8685130e0c1c163896489630ff420084b08c17176c2df83a3078a16b62018401250e0faa2d4c5c70edd169e2bc859e8b4b175c91188550a75167e1e3856a8a7b) (ReplayFast.packedGroup 6 0x13c14385b9070e000c2e9859f07f60f142d043fb80060e1c1fd82870b3e174c2dc8b050ee63324665850f030217ac5cd886710d2421c3e493fb182e47842518bf88b3f174c2dc8b57157e0e94014c3c700510a1e1c38c3d162e000c28782868ac74e0c41087c925390fee00185d307f616e42b183d30b3e16861d282248b3f16845e845638b722d5c1d283c7138252e434b84fd0a0a142c2b18b6489d713ac617456389364d5c5af43fb8ba62db461e8be70746302a1c3c003009e0afc1c343d781c62ec21c3c0030ba60fec182847b0b72501428794fb0bd61c244338869210e1f249c883d7232605c41c343fb96da17041fd442d86ba10b2279d2a3169911eea028ae087f7251c59b43d7a6be4fec5e343878c4a2ef2182cb6d280a2f9a16bc3d326be03c412f91b30e121f62144d2bd1721086e3888b4c80fb189403e892c82930f741c380af2201048e2c785950e064f142a886971f0502d62e690c909361ab42d985452785000e091814914a2174c55582890246086c556814914a21cf40018a97078e163c2e781d306160d6c54088fd0776055c9e2870303ea0f5c1ee82db246a36e484b8317060a02d2101c7030776218410182988437048c2e98aab0292294410d8289947a47d41eb421b85122a940018a97078e086c34e8c748513048c2e98aab00062a5c1e3814914a221f410d8a3d23ea0d44546421b868e048c2e98aab00062a5c23d8a6313220d3c5408a8d02eb0ee410d82db1269000e091814914a2000c0a882d68007052452885631fa203ac55681f514e6000c531891d04be2a9448687fd2885000e0a48a510ac607d45398aad09e622dc0018a3d23ea500c5464003829229442b1812303ea29cc1e886c5155a13cc45b87630762163c0018aa524c222bc3c99193150205d41fd4003829229442b1812303ea29cc1e883d90d8a2ab427988b70ec60ed4a8385cf03a6171428981290e222a04546918705b60634148839b0512000a2b1c12305af174c5554123829229440918aab05ae054454b83a30ac6165e1e39081247105462ef83d9076e1dac0a889890a9915961ad859e88f7247455283e9921a32aa16bcaad02462aac0a48a5103ea29cc2799406850f0d6c23d414385ae446a091c14914a2048c2b28aa482470a1c2f1877507d2050c531812307524f2c5404143829229442f085bb075a048c54b83c7270652e440f84fd210648e43b38a730d76046c8dc412387d216ec0a48a51024617a40a193e107ad048e433886921061f2491e81dd151a4f8451e84a302461c0c540456ba182536a1f4cc6b050f0a1c1f48aad25e62a940a48a510acb4c9c2b5886687d30ec41f4951315490fa60a48a510ac6259c45b9083211e126c639869707d10a1e1438a9714c616ec1e38565154a4c9499087c70f92420c43492430e5a17a22b2c287152e0f1c5318597155a1cf41d685bb029229440e985cd270652e440f84fd2106178424d92390ece16cc2b28a72850f298c1438597155a0edc0a48a510b76158c0a48a5107a2097c362950f213a13f40758298850f0a1c53145978292294464b88a50ad7420c91c856383ea29ca279c3b10f92423c93088d7154913c603180f3068b1f24847834487d316e43e38867257e17ac05d84fd223d060e40f8867114a0fa4673873328d905260c18a7324da22fc41383d302924fcc54b4149858a05221a2c00707621704a1681df24c2051401c8eca8293060c53985db07a6298c12f8345152e0e849c1881f210e420c4098329272232343b3814901d603d407986bb000e4e0c412884910421f241d088ef18b62a949868aab122616ec4f891c503be1ef4064877c868b060c5398a6304be176c1e9926d0d8a22dc45d918b213a1f243ff80eb054a089c0b88a73075a0c1c4738aa5059e0c9454683d522c20cec1a28a8106ca223451e930d09462aaa263c69f09735404936432987a6421c8418329102510b61d982db24320a12201c2db06be1dda200c3a51f2e41fca2e43fb8e222a32143caa501ca284a08ad391022a32320c1c00703062a0414d83d311de0ea41438aab057e2a5c1f5881f1042421c3e49391191a23b455285bf19aa529c0ac815d00990a1e0c18a8107520a6c1e988ef0b760afc54b83eb103e208484387c92722323414394a687af2a3409ec71d02790d2e2f193d2853f0b5ca5041838bb60f4c14f8a6306962aac2008aad03062a5ca289383154a20e440f418387760f5c3b5818307f5100614f8a630bb6247455290b5107222921a5c29f14c60a6c2ed88ef0bc616ec1a58aad07fa2a940748775080615ec200814288070f4c951828325fe079c5464401a5aa2a7a1feca1f264d0d2e00385bb075a325c34f88a5115e3484843879301924e44646834b03b90a7e003829b07a623bc15d8a9707460fac40f8821210e1f249c88c8d053e0a1c55588ed154a3354065834b828a0132143c007050e41e214fd2bf294e2ab42df93cb1549060e1b5835d147a4af45464115800e1bdc0318129218a0454457814502ba1e4c0c192bf24021ef2142c7d5116e4c649c881e78e1205c431241758d3a079c0ba8a5083cf0b6c1ae83b3123a31cc53188af0f2650b40ab830f00ae0a146dc4175a57a31cc0948a8d114a2a041ea835d03cd048e0ab815b237e2a02006c5110479002e2c484c6800f05d42dd800d0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2e9929917360e0c64c8c348707174c2dd85eb10d21f24433908300064a645cd865500b21cf423484c917f20dcc3b287750e224d4c60b420d841a083c260400f8706003a1ebc5bb29750e1e0a990e6865f232c94e42b58d561a9c04541298ba6165a060d44d056901863888c1680b303040308a23000604a402c8bb101860fa4627412d878e158a060c12900b2314c00185d307ad01661628058817b0cbc45c4059825230f4214800300b20f1c1d1887507d6313c40f81f511da2db202cc129187a000c030842917ce0e8c1c38b6d01e20f0c510819d211a43cc43a858f103e20844118c4f210e1f243d7879103ca0774a538157028a02ec05e80c109a61a5c02c850d0b56312202cc12d0dbe0164342874e870f47d41c346d98752077a363d0f9278d10a636382bb0252314c00185bb08511b1e0948c530006143c3ae8c3c8853143c4988be6850f18548fc41298dc6000c09480e50c2610a41438dd68abb1a5c9e142e38d8a097c98588a4845703942148dde84132f7ca028b6482530b141158061000604a41d282e30b8208241e388750d8e1f3c36c8b650de22ea40b585db0772100462f8c20841347d464a83c7000221d429a41298456082409481f50c4e2d5a094c12900050b8e1e3877a841308ac030800304120f1c43a94a11042157448682e28abb47d438e8001121a14d2104cbd104560184001813d16ae08249af8c350aba1f5209ed1f5027a305a374c351114d1b8e11580610b0e39d4115c22b009e000a115c29f04551b6642f8c068b4f45fc43d422b8b4e0afc11546538a1a4fb2260c4c10dc508ae61d8061000608ac61d80030a1e16e43298bf9218a22bc42494a88ca716e41dc816b0ba617ac43388692106423c7cb90ab0ca6305a30dc7111721169e30d80030b4e013a30dc003187616e432a459f8e22546a29ac711184110a606280c317510e26a1887c910d210a2182c50f27b10a1e34e869f175104a68cd8c3480c301841c48c3d050e0c14094853516da0f142ed8839103e4e0c15c8bb08a6b07d41824389857e0c161c4806117ce0c14143800307860e8c1f588230f2217fc3748c4887130e24182c061187a018429a8305000514d6143812900c22c5c0018fd101d6177c5f386c50db2461c624412980c204a461e853516da0f140018875189d14d60308003189e04a461e864f0b3d04a60308c4f000604a418280c505762ec41f4c0e50c2620ba0e0c377099104a60308c4f050e000c2ef8fd101d616fc283888f17622c5c09482bb17cd04a636286d903823122030c3e900060a1c094919b161e018457081f5157e23b429a4061a33601845874419827a2bea1f4c00302520a1c1f4861b08324634a50877d8a3a207a30dc3e90252000ca5088210f92186a3bdcd1d07d51de608d930c87d30ae41f4441983ea0fa6094828707d21062245c48b07d51ddea76858f0b2d1d5e3b7918880c3347488d4007800e0182026c00700991d5600394588e9f001c3bf46f5800e1bd2007c007001d1d0600387788e63001c42c46e3800e216a330c00710ed1306003878488f703ac0b8922a883304a41f182cd0b82000c398919b22364b4c1e18821180e1b1c4e0835b0f921bc434b91d3285a02ec0ab932885c72f7c1718b648253000c0948b0508320aec9968ad0883304a40018287160a2b8420c84c108f62afa260c5df1fa21b148c38b0b098214344438ad089831b8c73a441995c2000c58785c10d3a141c20c8abf1fa203ac2604419818a1982094c12908311cd68f48192851314bc88a4129850e04a439a82888e7f1a1439d473583ea000c99688e1057614764768b2685130a1c09482890006243447088850a3a1cae4768b3716be1ba6362940a85133f442ef85c50a2639d414480bb1a421a5c92580510dd245d2144ce750936177c0e985c52212452c010d1870521005e00b80208253000c39a81f50e560aec30d81290f921f444588c7306420a1499682888e6b000c1438731280a1cac7e880eb0bbe466c36286d903823102398d19b17bd1cae8cd8b648dd3461c371c49b0bbe074c2e282910b6612b429780dd22111b6628686e289831b1434e8507221e1b6c1bb837321350826104935e88330a1c20c8b570006466c3138c3488330a1c00186e90bbe074c8cd8c350b8a144c315811b03ee4c3418a842f265a2e6c36c80bb01ba0354690802d0d2e054c92584c108321cfc12446d9a33630d498686bb0db11ba60018bd10d8a466c61a8513093624343d686d90176348434b86e726ae30ba36ec7230db91b9e04294388db3466c61a849b0a260ec42e084d30d2e424c286912b185d147628e86d88dc70214342888a8db3161411e46d7810a1434342812f0f621b7a36ad40517b11b4e8618c8c8d9f1ad461746b181f614b410246a39e1a1a0e2fe8f008cc303c409587ab0f5a421c4229147273d0a1e0018287009d19662e091928b5b423c3f991428b430e942dc94b8845708ac5cd42878b5a000c2d085b9050e2c141d2850f29710a1e2d68287000616840fa85b9111219564a38bd08053174c0144641827a309a2d6c5ad18a62c5400185c10162515c60645ad8b5a07d4143461ba65e50c45d4460d810a1a1423145ad8b42169e00185b904560b142d2c50f12622dea2d0c003050e0fec2cfc1f517cd0fee287897e870f04f461442878006) (ReplayFast.packedGroup 6 0x15cc2db87d98fba1792373c3b50576174c2b985b70bca219c8418869211e1f6450686e68fbb219c84188690f9213223ecd3fd14ed1b9e9fe86e689c3174c2db822b0ae62d3c2f488690f921384a4a8505057e1f62270c22b0b6e15cc5a787dd0a0624c415d84e08993132442fc37324451f762db850312620aec522919b167508ae001813d032208aa279c7dd09e649dc2b985d10b6e17a443390831f3a512c4b381f517851f762db85d310be49dc279c5d30b6e13cc5a787dd07fa140c4988b21057a2cc23eec5030fb913ce2e985b709e6217e1fe850312622e6c15e8bd089e7174c42f857f0b6e13cc2db94f50a0624c41fe8bc705762e4242fc5d310c215fc42f48618b6e140c49883fd166e0af4593485f8b6e17a44339083210e4e4498c81710e12189428189310586179c5de47dd8b6e2d3c16187dc8c773e7431d485d8e3a037a31dd3fd165d0cf638793cc83070e941e385d327e20cf40c188212106423c31d94be90b716e4a76485586aa2152092c3a30b76049242cd19317ed21561a78bee90a728645aa485199d2213e87b8c96908f2c941d681dd1087055c38191be822b43144529087022920f64818b4a9073464c53f4837a3262d02419d19314b120be3a68f24905b0f6c8aa4829819a290a40dc5d52645206699080cd274d205e0b8914c902b0f449ca48118a1e274464b480d8d8a3842403d193170920068c98bba8e0b296c8928a9084471c140b682228fd31a743508ad48f831a743508b2a8c1303943e08dde89c316dc3ec8ab30c1213845978b2d0e060d7416d8f5c8fcb45ac90747e386b225423eec2c90fb316dc2e9893107fa2c6a3e0c0c525891efe1e88ab28f7b0e841d28bac8c6317243184293a32e0a4a240c3d509011866235861884ef1a3413b47b7878a318a3d8c35319d91e6e1d689ca8f3303ac84e478b8d8a1e162bf8e108f034c8452e477f828a01323bec69d024d1dee0668a5c8ef34c84562475da0fe1d3e1d088a68c13174c304472ba47a2b22149d16b05251c369518a348dcf29dc9408a688daf0f3436b46e39ef2413a36ec3d513311b6e1e884278d8a15fc21344eb8b6e13aa36bc3d114d51b4e36290d88d9f49b452a46cd9b363adc0cf8e7e8d974f0ca7c4199833234e46a681af1aa919563088dec8b570f4c1c145a583aa1fa22cacc67282914d62dc85b71625147622e84511aed12ce2598f3e89d7140c49844d58b364cc225bc50f09a912ce21d8f1a892f174ca35447186e20d3477d44318096480a214c04b00aa0722182c371069a4f7a06ac30501aa00b21c1c5d522cd0d361c1834d06b60d5c5734383869a2bd41ac8bea86ff255c9e68a6c860b0c140164333a51e24e45158fe6862f0f1c1e894de862b366c71f81211c090c1613390cc86070e7c386428185c20a02136c07508e101be0538eab00de07c20c8c0dd0576037400185e3027a01649798191052a0dfa09ec05901ba000c3b5830304da19049f0813c84db000c06e80590ed60c0c1368baf01860eb458a80b1181a056c0ec87c70ff6190409e83d503ea2ebc5f293b5003d0c0e00180dd04da16ec0d482bf0b4909b616280dc842f259c28787c529ed064662683050b7603144988bde827b0afc09e4023804605347b5413d97ca50145b5412b8bc23d6410b411ba48e492a06ec13d000606441c180590a26126c08d83c701ba09b41d183eb103e208441190830a3a23b43e487af0f9e07642c781570ece1aec98680eb025614345af9357082e17fc2c2874d0aa109b61e383a301861df41f540dd878e126c28985dd0b8e1cf486486ad09a6492c06e80d50ca21bfc2a2935703aa0e8c1f5881f10461e44395826d0862022a08dc19109360e0c28985dd00b2171c08d805907060644166849b0bba171c39e81d30a260c0a09ec19107060164001813d000601641c18b57280a2f442ed88390f8e0c5c5cd80c3075a07640ab849b0a260c54582858725f20ccc61793550e9a4d5a199c50d0d0a1b4c4198394862f126c28985dd0b8e1cf486486ad09a6492c13680dd01aa151404781d508610c565ab83830bb6000c41c87ab0a261774a028bd105722e6c06186e70d9d04f609e8b05062a0c5c5e843158b8e177c289849b02371de408d862b0d9a1b2c18a85850a850c5e2e381d30bbe144c18b8b9b075a030c24d833317f2056c0ec87cd0f5e1fe437384eb249d0cce0e985df0b8e1cf424d85b30a5a144c10193c50b0a0cca18bc49b0e7a0c0e86486ad226508261ad835715dd0646104819106060e8c1e383eb103e420c84381f516ca32349c8931924d603ac0b887090a6a1aec99a42098006064402c838306060e8c5ef83c30e7a0fac104881f1042165c84187c90b1e500c0ee84291842055c1de91f5161e0c2c6038db905b64f14381828b062d0c0e00193db03230c0c0018c350a0e0e0c15c8b9b018e1a842df9321111e1f3407588470f2212dc24b85dd0db6514c35d8190852b0a546ef4191832230ba199c6970dae30ba181c003186a141c5e8830316ae176c23a430397a201641c18c350d8a0f440018507018a16fc18385ab17f20ea42aa87c70f9a1f2c84187af108e1e44405813d160a0d640ad86e724721d8c2ca86dd09660ccc18145ab8b7e03144dc91fa8ac71f244108992880b0e8c20244298f9e2ea21c1c003009e000c287875d00b2)) (q (ReplayFast.packedGroup 6 0x215c57141c1807a2c445608b0703820b1c56941c1878a514201ec1c1007a0b144518c610c961acc346876b057e07e44618ade83f30afc3b588a318c2192c359868d0d2e497407287ad1c1e1b143bc8a310f9a141c3c88e0528a6145c56e403d807a07e43278819159520e690388378b1e47ea40ccadb060e2c0a327c1f90c9e2b7c1e18acf108e5272327c1f9027e2b141e183a307d6207c841922315a107e60fc8b0315961a843279321075a1f1c40c908306f61f9691180dc8c9f07e47c58ab916062b2c99087c7210653a458241f983f20e8c1e3884707d507e60fc83c727e61eb441087c90b7e529a0fccf8b03f243cc40f8821210e1f241d185bf264233540ef8039107107e609f8ab0807b0ae401e8adf16060f0c1d183eb103e420c41e403d8572070401e81f915b60ef42e385bf058e28dc06291fb0d2e1d7c09e93fd116e1f242aa870315d107e616381f90746165c2eb80dc81831c440604471877a1aac322875e881f4ff406e42958fca3c8a140cff5206e114c6c9426f8bb6165a11bc26507b60a0201ec1c1077a171c87e86a70eb60ae42ee920d2312180c2b6853f052a1a8c147803d1daa145c1de82710c9e103c89f87df214609bc664873d01d214c423884d9063608dc78d91a51dcd193e3278adc8f571254338848c8c9f28e43278b0083f32b6c1e38adb10ea28c20e0c1f903821db20fcc1c116222c6434e94610382013c51f82c903f107060fc81c1058a1eac567869f05964dbc51d47ab83f2070416286130f561a7441b47ab8d3a131448e8d210196229445790870f2650b441c87ab24ee2ac241cc905023e0a6c7c58833156120de0728dd70f5b03140668a2e8f57466c2ed869d076213146909301114a22bc065890b210e1e4c9c88c8d0efe50b20e0cb130382184c56a87e90f56290406394348f570b0c1838ae483832c4c1648a41106e2b0c7e880eb018a07d457292f50f561eb43fd87c90382510a41bca41280a0aec57243ef818a4bd41f78554900f05143aa41f983f22c4c5848b19078e0e8c43a8a4128a22b544038ac31f162b9441c8b16900f176c2cb82bd15c907e641b81f9100e2c0a0fcc3c703f25284423c81f2106488c587483da7fa2c3a41bc837160e2c0c262891d114a2b2c841883d15723e2c56d93fd160920f684182bd24da2b6a41bc3c7074a07e458885c129da2b3c41b8abd1f162b7c58788398bae165a41bc3a50bb6165c15e8ade90674e443bf8c8c900f466c51b480182ee1e5e42f91928b2321bc8c944f38b221e5a1bcc50f14e1079e3848378828715cc2e983cd0e2e13242c892fe805313cc0f3814306fe178c3ba80e90b7620cc01490f910b113ce0f3837f143230d20f3c37f03ce217461085bb1205079e27981e7028616ec1bf927707b2074c1db873d10020d7416d8db9278a1c0c3478311052e4432400c83310ce420c4b388690f9215cc2e9880110720aec94d880689e70dfc2dd85d30afe17a4433908312ce2f7c16182bb00064a6c5d441e786fe079c279837f0ae6174c41e859126e213245a544f396ca4af461041e782860dfc0f385bb169e20cc433886921061f244b38837166a0aec42341e786fe174c2dd8860828716ec1bf81e7028620cc43390831f3a21a4429887109e60a7c60a4871943230e2279d08f0f92074c4b38c97053e21645e78b9905b647841dc805709e5214e1bf81e7028620cc43390831f3a21a48478853184a42d44b38b8f05762f12429c37f03ce050c41988690f92219c841885310ee21c44b382bb17c521de1bf883310d2423c433908312ce325c41988691a0620cc43487c90ba6201c99182bb1775214e41988672106214c4b382c317c5214e4198869211e219c84182c912ce325c1618b78828701646279277186a050c0fa8bde83cf16ec1bf81e7169e20cc5b4886710d2420c8478967216a2cd459282bb10a5079e2dd85d306fe2d9409281e71869179e2e987c70f921f448418869116249aca3c85ea89933e740bc85e6805313240148c0690e32eb49498aa890df056c1ac9338907b2d3c41e486196ca079e1e9857f25464c8c97f82831842079c603485f82b64ce2419c5d1144d1f76281950c8e0b140c38283fc8f030d7424447058d42451a279d08f0f924daa270c35914f50e4e135882c86270e4c1c2831286ff28641bf44c98ae61c3c4ab4029873e00a21bfc37f0b6e13cc27080dd0ae6174c2f4886710d2420c3e484c90f011b9e2588bd486ff13cc27080dd0b6e174c2b985e30bd2219c8418f9d10d21f2439086e70992074c2b98a8723260f743878a7b21660dfa373c5b70ba603742b985e910d21f244339083169e132452545e78e2e4902270c4f30e0a140c11586e709c21f742db85d30ae617a443390831f3a21a43e483b70e7a15cc2e985e72642296452d835d05b636e438193c506221a3c886470589e61b9c11585730ba616dc2f488690e0a14143e48d072642299a382c4f3045616dc2e985730bd2219c8418f9d0dce1c143eec5b70ba615cc3ee85e88e0b16dc2f488690f921c148a788331a06299a373c50304561b9c43085b70576174c2b985e510ce420c7ce88690f9221bc2f3893114d20d7442f846d83ba055c381846c8dcf140c11585d30ae616dc2f2886721063e7437382bb0b6e21bc1c48931179521be4988a6a8dcf08ac37388618ba6) (q (ReplayFast.packedGroup 6 0x59c5d58c51186e1ef45f083c72342097c2d6882082cf00649a0834f07be30fc5f483c72896059a1efc01926820fb21a7c34f07bd0fb61d585bd0e9222944589083104e46843c48bd287bf30fc5b781c317d10d3e1d585bd0e9222944589083104e46845e9926d16b105fe5ce817f186d0a6619c829886930054008819a86730ce428e82808673112c22b84591af50c967968d59035a396a182ce571c92069c69c42fd8d3a3042159cd93290211146c24299a9ba3642139c0550845090603f819282ff2f4c61f825f0481006600c80db00320b243ba80e902fd09be391800082ff05fc164801884a300440b7417f80320af40bf8251033a0c12128c26f04a2512c5ac425182fe06742f783c704e609445f0427387da207c841923927fa163c9698c0c84df05fc08f826f17a62fec61b926d116e1f24872426f833a17bc0e180cb17c109463fa8bbe82ff0064164801919321462003c0070f41036e06d86ad02fd026604c8250838f027c0e341f787764f420d9c15b036607dc3cb41e789364bb20bfc5cd17d9044e1d6927080330064089817f24ee2e720bfc17f24ee044a0bfd3d3022605fc0f387b725420d9409a833883cf05fc089819d053214620bfc11324ee0b040f383710032044c5e9817f0b9a160a0fbc4f30f85079e00c8b0717f60d649ef417f80320c1c61b4113822600641658b9c8227044c00c81f682270b0408981e7059600645e983ad079e4f540bf8c1883cf00640f381f785962d620f3c2c102260b2c0ce80190a322fec5e985cd074e097c1e7851503ce30643ba85db0d8a49b484e88e7231622ec07582cf02e21ffc152822706ce0cec1a08381111a1d6c32d84f483cf2f2461d418fa1061fec40981e70ec505fe362825f0bb6500c8c588e711760c948e44113859600645ac8b0726e230ea00cc2c102fe00645d585cd07460f8c5be81f71726063c1378113171109be1a48641175d07de00c8b7d02fe2eac2e68583031f0e8c1378b28803305fc00c82fd0982063c0fb85cd033a1cf40e0c3df038107de1e383a307c64f4c139418f89820bf400c83a302fe07dc2e683e3031e044e208810b0bc2145408941f798462f841a78cdf103e46820c7d361293a20843e482730b9a07dc05d810b0a2a063a0fbc1d929b6056c2c78597177d063e2f08bed022746e41499182821304242f081f70936145427b818f031a460c0e29211022644d420d82b28b070f7408585e103de126c28a84f7031e06348c181c505262fb2260d44b05f90b4634d84c084e7302442a8c2302b6280c168827285fb0b0400c83a305f909ce139882085fb0f1c9c1881f210e0f1c17e9307103110461dd8cc2870f50dc208827a85334c0c085851507020a6211ac5750e7d006600c823503ea0e1a0e0c5e103810e1e1e39383103e420c9118b6a846b00641d182fd046a0f1c9c1881f070e0f1c2c1438797ca337c61342358746519411a42fd9672165c2eb8b6a846b0bf42eb8b148383074c24d810b03de14542d9838723a100663f983c50bb6168c9c1881f210e420c0f481710eca1c240e080190469168e1e287bf01d61fcc1e283e30a3220242d18235a706207c84182350ec9168e1d183c52706207c410908721061f240f481710a2a1d9c3b286bb0e1246e427a8e37010216242d14809962a53ac57844d18206041c01681c5084213423f9c3a310320f142c1c58327050bf62cb8ae284e720243e481d905fa0c0413c82730fe505fe1f184a50a3220e42df817e90730f8c3ba84a50a320f1c2df830b01d22e22346c3a10d1920661378be48feb16fc18547cd8e1e42649fe47b78e3a08d4000479981fe027c374c161038d173e1e288368a33146461b803d0f6e2d9c16381f517560e845f0825f0d8a173c611930b103e1ba22e7d0a72542173c3cc47b78a3230dc2ed87b717560e8c2cb82bd17c11ede2ed83a10b2e0b045f045198a3200f416387b705822f4a3dbcb9d0d421b143db8b5910320eb492787f521061fec00f80eb254230643b48c3a8f6f2e7435085db10320eb487740d1a60622a41c68185030e094406892368c830f1c9ee45198582146401e44058b7e101228cc2c70f9a14641d185970b9e175c853864081970e8c1e383ed104220ec2ed83a30b7e0f1c1f691d30f6e23f440f80cb028a421c02681ea8f9b14641d185970bb60c1c59445198f9a2df20b3c39f114e2084847926117664e54615416182c2059c01644cb8a32132a41bc5c129d920660668b9c840307fc10088128f9b0c1c09f8bd28f7f422c13043958d8a0e523d6c3d30f7d19962e3876b0c091666110802c88f7199491143779152042c6428599242247921bad26911490cb61a89403117e209c45d87ff1172203c38888a706ee0dd4a21847b06591de6a74870f0aea22e43c784b48ebb1dbc8ff474f8a0e20e2359d40306a21d72346c68d249d12ae36284aa8d1b315c3a7464f871e13da209c5c30a9d0fbe1d8897283f30d241688412838353a458a403d807a070432781f905762b8a0fcc03d038207e451f80b115e22c44a028ac107b2178484b80eb07dd193e01e81c103f228fc0588af116222b4c1d3864f158237a4063c0c70d4220dc877464fa80a0afc57141f9807a070458881f905922b4a325c3a924bd07e618382c315c5070601e81c1009e28fa0e0c03d160e0704a2581f515fa) (ReplayFast.packedGroup 6 0x2dd20c0c181177a060456b800d26e22cb21b9c2c903210cbe01c804c85d32f542dc878d192e2dd20c0c00d06e60b2c0c0422b85922c6a0c0c181005208ac559831d1461060617482c507660fb42ea81810afe0cbc2dc8ce929ea21a4506841a865f0cbc53b418194622b140c08ae488372f2c4288b7287db2cec5598a450b5a2c6a174c3ed2796106c2ea82e926220f4c2ea886710d2421c84187c919e21d949c8870902e218945b9929d14d50fb65598a450afe143c2f688690f924a741bfc2c516350dce006834b07da0dcc1dc834b16622b6c5ea857f0b7233a4a7a886917860b6c1af921886e70d2c2368373078a04941bf446d96622b6c5ba885117a90dfe572885b15890dce59d8ab3163616e42b240b58b6e1052006c00d016a0b569f0841e816b0b5400680b506e649dc2f74373a4ee2b6c2dd85c91206160c5e140b5801a02d456b837306fe2eea1b9c00d016a174c534850f0bca0dcc5e0950b058a2dc21b9c00d016a2b5c534850f29ee21ac3c788690f92219c841857f0ba617342dd929b16e2064435690c924461c3c3788373096a077c9a88bb8816b179400680b500522b7c5708a310b6e140c2e885710fb102d61d981d308da28c42e9850f0b764a642f58ac510ce21a40c890830f92105491e837315b207740ef85e105b60d740ab80bb243212245728057016911b620d82c508da0ecc52b80030b7627fc1d684cb10d20b6c1ae87c9243207744218a7688db0ecc318886710d2420c3e485bb253a16bc5bd82db06ba488c90c837308da2dfa318c50f0bd90cbe1978b7e8bcb003416a85e5176d17be56d837f179d1796536850f15b6178c2e987750afe53dc4338869210648f45e1835f01d24a6c5ea938116e916be4818b728997240c53542e994624a6c56242178c3a518a006c21724ee085c00682d512ce174c45e884905d216bc5c085bb0bde2fdc281810b01a217945fc80d70ade132c5fa45ef842e061417445af87a210440c28bf685d3003416a8ae912ce22f442489ff17f1085e1748191042e15769f0885c85d3003417482d514f6000c2e883d914b2097c36293b5213914662dd855c85d3085c2d782e9076e0dbc28c92508b7b03140618b848b5f003416a81a91701109e24d8636842f085c1718190842f003410b432f8a1e0cba10bc3d1042e109c51942178ba6085c0718ac68b5b15fc40845a38d3e0e5a2cfc41515dd0cf61b6833c8abb143c44744ad83a612b228ec16d091113ce95f8c7301761572082c5092a15003616a800d09e649dc28e40ff86d6225407f8105026a1ba22c6c571292514761ef871d00020186387806089e7003427983d924ea1466171813c8a0313040c844f387a20374260c5bb082b1c3c20a433d8e064f141479384842316bc364400d801a084493b834a8423003416a82110052174c93b8b0916060ec49804211801a0b5419e83d10ba616ec93b8b090a2a08441d886bb0ece22dc84787490d2e517c64b8aca867b00341e885bb0a2a084435d8784801b003401485bb128e24c42818a3a840746fc3a8400d840616ec006870301d2432409e94690679080e2e985bb001a03a409e833d0bc2074c39e91150a5a15b410184fd0a224a64a4f400d87a216ec40680590ada15cc1fd949f001a2902174c05905c715c42dd833c85ab0b5426082e905c616eca328185177a2ed45dd84978e2e140c24b44c185d20b8c56b8029078e0b541d1835509731aec1ff4211821608421c6c57106790266981838d11524c1491b8098893b02ec31844118ba61b14350926485c70b54174841105c60f7c20f42e38052106c1718ae088230614208441f8e3a167c000441b8afe15c4570441187c6178c9e983ed8b7628640c18ae487bf4a841b081890a021e621d5c51f0479061e2e686ad0821061608585e1115206140c38515230607148dc84cb24210d562dd85d31c22425467181af26e50b8e171931285d30e8c09442d587c603742e885bb05aa17a4171c8672106253216ac3e305a715c406e42a38ac23c6a13fc5e32426163479a426384be1e6a112c5bb07460892106c5bb130107969d08d6682cf1bdc39c889711322134847944680d301a400c876d055501a6163827f17f601a45ce8019187e0eac0fa944b17a6306417190b480d301a40b382fd04fe01a415e8bd316b2006425c8c3e80d30b040b3827f17f62d6400c8c3f07562e745e983cf05d21a7c4f383df07da03ac1e7825f0d3e0eac2e090b51a4202fc1aa88a5115a1f543fe88130ff207948be82a304c60b54169847f00d21b0c10643ed8a2a050412993f687bf00646938c3e874f126c2e4911f22d244d21aac3ab211e1d2a13fc27f06aa0af45df80191822059c2e083c305fa27021aac35503ea09fc5c48bbf0786006441b8c1086ab0b1c1aa4375878a446c40f8821210e07ac27881e886ab09fc5a280191822173c5c4427f86ae0dd40fa839f00320d545f488a7103e420c13f437580320d545b781c305822fa217ec69728bd0ba612f869f05fa0ba43a287ba869f423c1a74355878e0e7c1f58821211e1f240b38515093631cc95f869727450d3e90f945e85fb495417681eda86609f20bfc4d7223e107c24e4167859600640b38c1118122fec2de82fd03d9059e16080190a320b1c0b38355173a30dc5e98c3f02fe0e9c926825f07a20dd20b3c0192682)))) (q (q (ReplayFast.packedGroup 6 0x2c841d681c716b62d5c2b885a2838f178c0e3424980b60db40c081f50b76087c02c85d1049215c494d85e914aa292c43483b324320b6c2dd929b295d0b762dd857129ce106c89888688493087c02c85bb00b60db40c081f516562c842b894e7076621a41c9921883030b040c041c785864f4a0c0c21f038e060402c41c7843e071c1e284c100b1071e201824910ce421c434821f0baa071c9998058838f423c85a81c68493100c4339083057e0de210fc70300b605ac1b6821d263e4e14189838b05be0b7410f8249040a4fba194c17b17350c8e2dd8e19078a0c8c0ff832880c738642dd83c50baa4e0c489881f1042421c3e4907703d6536c0318145019202fc0af80f90f4a1eca21ac5d306e51066013939087974e440268c8c87270b6c58f4379a4622e321b9c3c704190d2e06280c316490bbe028922482c30b6c0c581610553075c1c941c79522071c94c8b9480b7016c1738239057a09ae173823900b6178c13582bb0e4247843ba8cc884ff000474885611e1d09ae02d885d0321093e70892ff25620bbc1414233957e15bc55d40ad8bd2219c843886907a6384497f8c8d272220ec345865f0e2a157c39886ef015a1262114c5b9076211b202dc05b045200a429a82a90466539c434908f0c26178c26587e9171608a402d80290a6a0aa411994e710d2423c1278867210e4ccc13582db05ce08e41d9835d058611fa135caf91592493457f424f957a2b0c9268ab0846700a41bc8b0f15a22c5c2ea8cdc845313441a5410190ba106202dc05b05ce0b0411c40b984d6040424f80d30171017e02f93590451016e1e580e905ce08e414d827f086a105c786853d0466016c7738ed5049a093c1b9453d90ba01621e5c5e30796134617382bf0471015e02b831086ab0f1c1aa44cb959e42d458944aba0763adc2ac9020893b110c811447f88fe4864520447f8f924a7490c8ad487974f4c3b843999d6e3f2c0d08e7e86e73cfc6b083990fd638c2174c3ad0b7607720e0c10903810aa617381f5047109f62e4849b09a1098e1d986dc8473033c171800a838f143c54841818b76539a06ac24d0911033e0678373001613ac006800b019e098c13e80d5038e2ea206ac2a900b2047c1b583cf0baa03544b68bb1024e15b40c0857b1745035615480590b760dac1e785d50766035411c85e90ada524405090a88553071c2dd86d30af64b545d141c786d616ec3ca8003075a16ec3628967231622dc0b887c911a2071a13ec00b074a09f417482a884730eb412f83cf216a229445688af10261fe43c982cf08fe08e40ee42e980b215b4909851f047a15fc58b427d8b7609f4a3486d284fb16b42dd89670da622dc2b692130f921c0c24e94da84c7098c2758b6484c70ecc131827d05922c9a13ec3b309562db41d8825f079642d434f80bb114a22b445787f90f26212413e942d0416055c265836b05d22afa265c489061e50ec5a642e9a9ee142417444ab855215fc2bd8703157e4da45af42638006016409e8191164e0c1c13193a516c9035643487c910ce421c1d680d503b911b62f381dc883729543cf8b2a8797097c2d38c96874b00a4587437f81764cf21bcc029157d0dd63628ca6868b1a7c1d784aa82471b1429e40cf8016132c0918345079e175408f834b07460fac40f8821104a421c3e487f7109207ac83b932701e603d42dd81251226529c0a2803902be1ecc3da87410f4607ec510847f019d0d162ea811f13c20d2c61e83b12a2630d428a81270ada08f42c641278b760f3c2ea8283256217a403180f310d2423c093432f80522c1217ec5cf06e9049e85a83448247003400584cb16ae16ec1d183c312260fac0ab88210f92529c05d812316da53b43be8127164e0bf45b2412387860fac412884910422114197856d0afe15ec3818abf16be4da45b2850302464c9a197c3c307d6209442485ed0a0614245b282e9a67a2d7a154c5bb0da5002e2dd800d00162cb40bd800b177908ae2dd817a83034a940508157102e073a06ac1570ac9024e28183788017002c1658092813f027c8544093801a0cbc00580930b7203540c8817b8552539a06ac00d03020cbc00580930baa0dac1d985b9033a03544ac8a570762143c2f5886710d2421c3e4921905b62dcc1e587d3004e07aa06ac74301aa05562b8805881ab16e442785e88127024c11585b9192e22bc42494e7166d024e522932d06fd009e031880703b9002e0068181065e160c23685d5004e15b42b8857b05d20ee420d83c5074a25ac0f481eb2a2605c4075816b02aa05ec1b08489001607341108bd7012603520bdc19d02f60eac5ec417b80c60e945e2898b28ba05ec41087c90ea90ba62dc841b078a53b45bd4027823e0b1c2ea85b90bd221a48478c970f921d0c1748959074a4a5c01381df00c602a41a2458388da160c2ea85b90bd2219c84388690e8616bc2f28361270117960c89333291638645e145af8baa31fc17445838ae2132e0c882cc88db16e40c18b30865f0604006846d0b060cbc16584cb0b06175453b850f0bda219c841929b16fe53a40c845ad827a03a22c1d3d5083d15961b581e902e2071a265cb3b166e16eca73886721064f5431d432f8ae22f9a191c5d5210e0c8c83b81eb23a623f40bd832e88db0034236834b17aa2f9c1e284c088db0d2c59d441b8ae22f421f6cbcf07fa) (ReplayFast.packedGroup 6 0xf0c15242778bae1322130c5e10959093e2838474846f15b419c41ff83aa08da067c2e7019d00a60ce80288047075401141df88f2130a094c2c7000d048e2e886b6800f077c00385bb0472060409181ff07a610540948b8683ff060458e8b2508d2290a003c123000e093c02c40a189fa17ac43487c9211e07fa003c0a1024616ec2e48239000e077c1db8701049e04f4593800317461d6c87e850f082e162428883d30dfe1a9413b838326ca022a127c239014216ec0ef818129ce219c43490830f9253a458e8b2306fe1b62050c123049e016412781230b76172411c800703be0edc380813d164e000c2bd875b21fa142c3ca83d329f61bfc3528b7b0c360284045424f918221ac3c788690f92219c841856f0b7608e40ef818129d22c74a72870f0d0a093c25a4115a3220452127c2f90e7507fe27983ee8207325c08180fa83bf077c2ea812304c1077e0ef81230472174c1fe80e3149e000c2dd94e710d202e63e480b883bf001c11c812303be14242bd85ed10ce420c2e99239057e07e60718a4483bf06a4526413799163d0a094c00308d22ea2091c2cb000d04364a38b32820f2a140828a7c820703d445240d387862cea050c23b049d001e003823901a6040c050810d03f2175407583ed079e16ec95883830a0607fa081c5bb01a6001c0758239020e2c840818a5d0a1e16aa083c00701d614642dd80d30472174c083810302f60372081c0eb02060f4c2c692b0820f03ac525810d02462cc2081c5150206041c13e8137082e1624296910481a7001c07583a301a6175484640d3847204a400380eb0302034c0ef8b25163a290c06285550a0a41ea0efc2390252034c2dd800703020a0c3e4882101d6077a141d2932929077e4c98a47168214144da40d3847204a406987e11485034e09485bb04720f1c3e780d28253001c09485d501d60f140f585bb252e0e8c2ea84e282530e8c0038239021a077c0948b1a83bf04342dd8239078e4e0c40f8825210621242e985e90ae2259c59b40bfa10653a406e40a1830202845908a5d17322e042ea860f0aa9028605085d501c60ff454a40a18b76077c525884b0fa24a4a007c8b70faa21a405f85e8800f16ec007800704720ca45904007800e02842ea826181c607161e980f38b76105400140a1801e08e40038a4b01c6174406e400f847206040078e19014204b45928469163902860078239025a0f1c70c83a30b7652e41f5850b10420284591400f81e6001c0c0800f14b2018e2ea83a30b2e0f142dd891307d605740ac881f10420364a6b400f833a018c1e285d5074616ec8c2891307d6003c1bc40638baa0e8c2cb806281e708e40038181148e03cc2b1949481e708e452180d38b760f1c1eb93830a12208452680a18f920c4a003c007058202840e2811f01a603cc5cc84eb16e903ce2ea83fd03fd034e2dd86d301f62dd2003c007058207142b6858d0a2a034a003c4a5058202840e2811f04c217542dd85e910d21f240c0896117022dd436c94e5079e00e4958828301e6001a130c11f014203ee2ea85bb0bd21b4c07d41ff8ae230d207dc867210e4e4443487c90b760eb417494db0192051406cd08707a608041e540a1838a08e459085bb01f602845aa860b03bd02860508b310b76259c49888b70a121f245a980b986fe536a050c0b90b9215b42e98515093607fc2848b530142105c1d5933d084e1eac2468b5b01b21a9418b85430d6107fe2dd85eb10d21f24a6d80bb16ae4cf42b78b5281f708e40e285bb05821b4c59840d38142105c99e8427091a034c14980fb062d071613082f3086a07fc1c383a30baa07142cb8b7a838b0e8c2ea856d0ade0c8c05084170a3e123499e842f01a6071429683168647165c5bb41ff886a0bcc13083a3027e07fc2b885d50b2e2f7a0ffc3a30baa06742cb81fe84c30bcc21a832304c20e1e2b88cb3175109861d185bb05360f142ea811f033a018c130891306f3207c410815d02b2421c3e4907703d6529c41d804c86470bcc21a819d053607fc2dd83c5030215c45c383570af6474c1bf8ba283ff0e8c2dd85c9078a175408f806304c2244c40f882102ba056484387c90fee41dc0f594a7009a07fc0fd838685e710d411c818106460bcc2dd8379078e08e4592839f164e140c8914379827e08e42b88b64864710d411c8379078e0c8a1bcc2390ae22c9a191c3a30b764e0c489882102ae1f24a5380bb0ada174c89084fd0a1251d42b88b5e862f5154217813686270dfca5341f996422d541838b3083bf2c845aa80cd0e0903d68439083017f18b49c8400f83f20e8c2dd83c50baa527486b881f1226077c8439083040205740ac80bf20ee07ac3b2855b01ea003c8e241f983f20e8c1818323103d0bce58e813f16810bae05d86d885bf29f494e8b828473157411c805901ba04f41db941285bb4f845434249a9d6297211cc185047209240fa944b18422e445e383d10821092611c8185049207d4a25800d0b760b742b8927707520c5c5c68bc32446033412f88b710061f240f082f305d61f3216ed277182909260fa94eb001908e601885d308ee07d4006927717362f4412f864a843f15f42b78b04817b02f47ce405780ae35020c0c2e7030208e2108c5b10421071e1e784c083030b040e383e301ba07d42dd821f03020b740c18b2a838f06040fa82490586)) (q (ReplayFast.packedGroup 6 0x2c342b78b1682b304a458b85bb025202d40808159158502862b785730ba615b400580a10fc20aec58040a18b9216ec20b80a10479056607a815d267905560318155001d018e00582bf00c503661e687170a1e4bf2031c15901b202d42e6873d001e15c42dd83c7061602d4094811f0016018c0e08abe82b303640ac800e82bb1f1c17541598afe04a42b88b0481b30b4c00740d78ae20032007c00f00160b0c005829b001e047c2e985bb075217a443388690f921b64a72815d02b203642518873104e04a40bd80d7160a08242c9417b93262ae20b1c08f02c5003e007817b038a174c2dd85e910d21f2484784a321d6174c2dd85e910ce420c5208aff25363e740c88ad4838b002c00382bb001a12c4006931310ce420c7ce8873104e264c60d417b801e05ec0e285bb038e16ec00585d30bd221a43e484a30db2290406182bb15a9071e2e9853a838b048c0bdc5d302f60dcc2dd85d30bd221a43e484a3211e003c1d4800b161228dc1918397071242ac0c886fb015a07d40c5417b801a53ac00684b1001e003498988672106002ca74938d16b5003e2e9800f02f607142dd85e910ce21a484187c909461c3494d810d0e55071638e80df001905ee00785d302f616ec2f4886710d221cc84187c9104e128c0e2929b08d2071c19183031591071e0c88f9d024e2be20e2ca37060628d20bdc007001a05ec2dd931310ce21a484187c91f3a049c0e2832e82f700342e985bb0bd2219c8418f9d129a2a1a007c00f025b0afc005410d8576002a007c10d0ba604b42dd85e910d221cc3e48827094605ec007832282f716ec2e985e910d21f242518873104e28bca4e8a36825b04342e98127005216ec2f488690f9204b43f08328825b00a42e985bb0bd221cc4138993146d04360058007057616ec006931310ce178c08684690eea001c093800b04ca0ef41ed85cb0eb643f437f82b5047607cc9c681c516a90436003800b001a4c4c4338265077a0f6c2e585e30eea1d6c87e86ff056a08ec0f994eb00164e3452540f3a6e2303a071d3711495003e1e39383001e0faa06dcb5529aa1f1418f40b982f60032049c29f1619003e1cf8ac6801b001c09481908017002c05c85d301b649dc006800f0322038c5bd400f801603cc049400d8016036c93b8093001e003206dc0930172002c00689a101b62f42049c5d3001602e4006809324ee04b40e3819103f2043428785bb0bd6219c8418f9d15b2092c14141f9801602e416a41c784720c72096c00b24ee02e45188123858a001a049c1230016047c06e800d29d6024c00580b9025a049c373800c825b08e4562812d15b5024e2dd8092838b174c0e24093823e174c05c800b001a024c2f588690f92071419c41238172002c00681c70202048a0e3c0b9038e04a457041c781720c4c51840cfa496109c21080ce81e7268400640b98172174c0059323001902e61fd80b907a2002c93b80f281730fec05c41278bc6326205cc0b90016049c2e9800b001a0e7c2cb4127801a28dc06b8b04819f0a4413040b987a204a42808006801f2684001400b819e04a400780b90016257455940b98db602e206dc9bf10421f2425140b9801e033c09485bb071a2afa007c0cf0172036c007881b0015003e09485b9016a047c5708103001e0d3c56240db8172002c2ea93230172033c0948ae5025216ec00580b5023e145406d8ac515c2003c3e480fb29ca1b642b6856f02ae02eca3a8adc8173033c05c81270b721b1411486d30346462a093c0b50a2a16e41e784150b7202d4094811f123e049c498856d0a120bca05cc0cf017216ec1e7878a8173071c0948b170b7602d409480db15a2259c4988509116e02e4585418b9572268459e400f8baa003a091d4eb14d90436014800b08d22b7a067c5d3021a0644067818b07f607e458d410d8552033c0c5810d02462acc4d0800a8247143c4b384b7117a1a5c42485ed0ae6109c119410d8552033c287818b021a16ec4a3800b02462cea086c0070d5a432437885bb29ce1c3c2b8886b0f1e109c25a810c8553033c0c583fb001611a459a41c5878e241a067c18b0ba629142759239149e22f442481c5148e060406793cb196e29520e2c5d30316291491c88b70f9207140c88007094628b20e2c18b05c629120c5c5bb055206440e2850f031617542f588690f92001c00584a3063b038c56242a9863a07120c5d405038904760eb811c82c30ee41b082a902c20b6c244818b0b310de60928ac681a32d0436380d086e3089452a433987525222197c55518290ca62aa8b028647001c94d8aca81a70f1406941238b72048a18bd0c700010c4e0c8800685e708f4585426b84d628ca174c0c517310ac6a669414854b1cf42e681c081af0b9c93b812901ad0406a25885c816b02d41618129054a04040bd870f056215c425391b309fa10940758001111a13d205ac129020200a41e980b50252016c01482e915da53ac58742e982020f4c094805b005216dc2cf85b702020e7c3ee40b5960602d4197410185d20b0c094810100522af42db8abf0f5a1052174c129020200a402d8ab5157253ac55f42a580522b8427583a485072b842588ae4820304a4014944b0201035e2f1944b0eea0dc41a6870f1fc903469938b408133034406b8098817b1c5c05e416186c2058202fc03500bd07060c281c084fb) (q (ReplayFast.packedGroup 6 0x2f8a0f6c49b0a2617740f642d5857e0b52149c057058a0afc16a8b7e83db0fd414984f680af0b2c16282bf00ae295c16c8b1b0c4e07b216cc5dd00ae0b1415f87430596541c7e882d90a26046c34a82e3056e1ad427c411b8a26171408d84d285b3295c0f6d19b16f106be6e08df5035e381a02bc05705960afc0f6420ba99a48441fa41ed8bfe1d0c02c81ed14de0b646548bd683db1a7c0f6865328a632a453841eda26222120b6d4410ec104462ee91870a2639d424d911f26ce0a4466b40cf8bba170c8c38513056e13e417180ce80af0afc16583f307f20fdc996869f216a229445588ad05d6420c3c787f9148a541c7e8805714d2000c37b92230dae4f8451880ab8af2118202bc111075e1d0c02b86f100b2488c1bd86d703da0b6c055820b02da0c3a10ec7610005015e0e9821d064e015a175c8a5210653a400142e59ab2375c0908e2485c718449f3411d80f6074c08e42df8b8a492a16cc87f06f611ea16ac3b70ed64db420f429f8d3e1a745bc429d94ee030c5bf42698f822c9434f8b68847731bc451822b0d42060a0e3c15d04c20bfc0d441ab9de635640d58e5a83170f741348e4e830f024c0c581c70032061c163826b0b8253b41e182c1047506463c382d881270a74049829f06a200a41304093853a062c049815d06ae00a40c8409385aa003c04942d5853a00a41d193e103e6176c2018597049d0a76007823283170d6c1ac818b053a00a4119429d833a0a74a25835b03f2006407a83590316067414e82d5080606840aa926d135e22da16ac35b06b207e40c5840323161b140aa42d3916e22f48d987c90fb610620f5c3b1098a320c69088a50072421c10081e90efe07aa003c007270d00660038018807b001c01e42ab800e0c22154c007191d0a960039340853f001c5f8429d800e19e214cc00726c10a0e0038ac08503001c4ba426b800e2b4a132c00711ed09860038a8e849f001c53a424b800e2df211ec007167108ee0038ae28473001c5f44237800e3142119c007153108ae0038aa68453001c60f4225800e306210fc007185508360038bae8413001c62341ff800e2d820fcc00716b107ce0038a52838f001c58341c5800e30fa0e0c007186106a60038a828323001c578418b800e2fea0c3c0071631060e0038a648303001c5d9417b800e2ca20b0c007173905760038a3e82b3001c5574155800e2f4a0a1c00716dd04b60038c4a8253001c6214127800e2a82092c0071805048e0038bda821b001c5d24109875a2442056c3170159041e0628c38820b16142a841039ac2067c73040af815e04c437c4063800e03d454d8c3f187a144c61c8103018a0ae4031410396b6176407a8a9b049e2f52031c0f501ca184c0318dd68203177c28d8377134503ee1ac81b281eb1dbc00391ff187d036e05b917881b3001c5d793fd16f9035e6498409000102e628d80b881a34824034c00700d102e62ef8d2a8133146c04c40b5816a1b8c7bc8fd50e5a419a05ac6f110ca3de482887331fad02b679880ad1e7502c63508b54815b1ca400040a1853208dc0508281089e4002050c45b2955024e0038a8306ae2a62031cb9f0d4230e202dc70f07a6495a027d41b0e8d00a600380b0801f001c027400d85ca0f82005c2ab000f002c0fa80290b72060c03180070302016c00582bb0252003c01485b9001a292c06c8b4880c700a4003805b0b7202e2014c0070302016c00582bb0bc604a400685d1001e00a4031818716a22d6c1e6837080c7001c02d800f0b7600342e88063078e0894003805b0252003c031800d1492125c5274063800e016c00681290302002c15d80db149500a6003805b04560032007c00b000e0604132805b05760ee42f1800f0ee63324665882c801f1cf40ff8160800f001c014927701260ec40318029000e02d4007800b07fe1aec1aa85c902122fe40a18bea80c7018c049c007005249dc0498029000e02d400780a117fa0e8c25c8354814300a400380b5054a002a049c029000e04a4007810115dd00a6014800b0586001a031c00f000e04a414f8ae88053003c2e9802900c62cf41e3820d0ae62d0a031c5bb001e04945a78bf88053003c0038129023e002c5748ab5057a0f1c1bc938301f6207c07a8aee800f001c03180290712174c04985b9001e143c99685eb07822b1c5c2886910da1a5c3e4908f108250b495f90ab02ae02ec378881d081a105c16f857d0c19001e08680068053174c049800700c61d0c007826b0052043452c869f020e0dfc69040938246001e03185b9001e002c00385d30762024c1c480d1035204140c880a10bd20e5c434908f215618e405681f50fc2062a003c0070572002a031c12d001e018c06b809301a206a40828191024e15cc57940d781ae018e00780630ba6024c94d80d1020a049c08141058fc22e02068c0290fc22ba2049c00f04d6286453d4063801e0034989886721063e74031809301a2040e3f08bfc81a300342e880070016049c14e938d001e034459e4093801e00342e8837314f5018e5f587e114f1003e0ac8155016a003c2b680630ae615f41d584a3075216ec4c885e7185e49dc5af406382b2055405a8063001e15b41d581290016174c049856f0a1204142d08ad10576087a049c129023e002c58581010466024c0818b0105762b320acc15500c6003c2bf812902b2) (ReplayFast.packedGroup 6 0x7145fa8c2f26e200f49ea8166838b060c08f84a502ce07149ea803d06b6032a0e2c3a301a208cc01e4183824e003c12584a502ce060c01e9371000608ac15d86d483070f4c2c3927f06ca16fc02c9223116e22f43e487db272205c40e5815702d653940c1412782ce092c05f881f024e07144c994051525071605f87c7280a297c53e8a93038a055c66a4127824e2f3448d8a6e824f092c05f87c7024e09849e3840317e9098615c8a5e824f02fc40f812713262a4a093c0bf0f8e1552007c00f024d092e2ed94850faa208412582610556049c4c9939f05260702130c24b0032096e48e812c8497521441088b726421f44458924d04960f4ca748c4924ba4e0c617424ba90a1f5445b85db29d20374001939f057e2f6211ecbdd18660b0c55142398b8a09d42a09290846b0f8c3f24233a7123002115d3711745089e2de92d883e70d2c4148a4e8347068c01e41eb84d64ada087c10f055a36e44dd41cda3ea059a0e3c0e50c2607ac6eb41a9858e2c8a0c2c81f21e5060ea168c0482cf1c74000870f242d055600c823905260b1c0aa824b00d2173c11e415d858e024a0acd405052500a6014800a8127003c005c26502ce07cc0ae826100160b9c04985c107620aa491892bd05a5024e05281590017024c052800a82bb024c052815d00150566074815882bb024c13180a58eea0a4c0b381f3038e06a41e7818504c21db42ed92390d8a22e445e918b0f1e1f6c0b88003260e05741b2818302ae089c0938589014a0732113c70f0ef20be411a41838e1e176c91c88b70f9222e43c783a903ba07642df80bb04564cf40938779046a1bc417690c911ce060a0e3c16703e6061413082db06ba0a6c1ea876d0d8a0a148c587f702e20cec19f867d278a0a2c8bb8cbc830b059c0f993af0005059e011809384660e8c049832d02ce1c3c06e405387661e02011c1c704c20cbc0c281c704c20c440d4835902b60ea40ce832d07b2074c14d83d10d8a48e445b88b91176423c3c787ff218a056439e83b70b96000c38780ab046a01e437881270d021d7c1b1831d0046014c04e825b058a089ca128182804705bc35c82e10b4a0cfc12e868f24c6200c01182f1052e3db218ece6d111a39ba188c32d03a60a4c91c88b70fee0c74145c35d07660b6c39e93c501d21c0c240831104ba0a2c0c183ad03ed071e001831b0e3a0a4c19683cd0e221d9445c878f101e0c6c1ec81d305361b14199815d038e0d4c33a87b102f20ecc1b48fdd19e60b3c3788eb107363d749ad869286670cb41e687110eca22dc84782c506de060c1d690b5102a239c0ac86bf03510cbe9f0815c864f17041a28326804b176c012432d8bae000a194c0652146093a18fc41d0b390c763b6826286330edc9f242b385660c7418c831f1b0d0bae2998f8685d318542034217842e4702152c70f181d0a662e3801884d709c40618a9c849f198c8de422581860ba210fcc450d422e9a0f5c0c51539063e28b8290830f049437b812c830b07d412740d98d520efa034c06924ee063c1638161075e07d40aa90b5114a512c66f822480d3063c03483c3106e063c0fa82c70032036417582a5030a09aa034c1f5058e092c0c78837031e07d4163824b00d249dc14c83df030e33ba0e2c35f1351063e00c9277038a0f1c1638181074201a4160823904be1b14359821f07ba0d7c1ef8187114e063c40f40d9aa02036209cc3b1027207aa065c1c301950c9e362926d2316468c27888b683d7176c0f543239d7636ac0cf8e88863f0c742208d9c863b0acc18c8457087e362218cc45b08b21272159c2b3290211742239018862f166c75243138b8e11c20dec1bd066624e4462430b9d2e35640cf8e5a861301e45ab42218772088428e43058b0a444a0d8c1b11d25068e18281a3033e06b474941a39aaa068c69f427786ea2d5a114c651051906f619981bd089e10dc6c441bd9af6110c7f541b786b21f5a08ad0d1022906ce2c5830282cf0f1c94241238366163c3cb41138af2496a080c35902cd02f63b580e881730b8c45a409f813202e404f405180a22a2204fc01924ee4c0c16388a9030a0e2c1c08773054a184c03480bd06da027a05ec1b7037a06ec1878db12226403c22a843d20ca11cc818409982460bcc04c83c32896040405e832d26363072080d44b024602640688101183a0e8c84f834724e50406091809905aa0bca05ec3c3065a2bda04cd44b024649dc454817105e60f4436280991602304c61782290ed215b445c90f50f1e0bfc13b81010ad214a48a287b10e8601e405e86331fc2224437e4099824649dc60982f30d8a30bc3b488b70fee02640c28b97022630b2181c6070b521802114c51b06ee0c62091c22903ea048a114d277003204b42e0944b04520f240e082c729da0432179cf8b2896107a175d31b041907ae34e81ea85b3060400c818282cf175c387857902cd0b561e6832c853b0004387813c821f074c1568e65021d0a4e15f80570596003c127405785260afc14e82cb00ae05443b582c50a26182459a42938a8e015e14e829300ae0b2c16282bf1676541c7e882d9019f046c34a80ce853b0a4c02b82cb058a0afc16a82d903c61774289849b053a134c08d94cd097e0fd433b842708650a761e98a77053a126c28985dd0bb6078c34a81ed097e03ac31e850d22562f7216cc29d07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x48e0a78153022b07240d1410d8dfe4d2a050c0a1092a003a07dc4ff001d02e69018229084502de00880151a1e064a014c2990b8e00a204cc00f09663c3202dc70f0005015e24982b3001d00ae24781bd001d008e2ec805a801f06a400781c1013239d400781a900462a4c05c8b970186015c5fa802b278a1a5c0e080b7185902e60d4800f00ae2fd401593c50d2e07040118a93279630b497b80b78e9e060c5e681f516a500ae0d4800f013207046198e750055029629784d4813306a400781c1014a30cc0158099121a22da04cc00f035202645cb81c10b0e2c04617937116a6074c148805717ea488c10590ec814b003c0d48099172e008c0e08587160230bc9b88b5303a60a4402b8bf515264f149e58697185a4bdc0b3874f23c22f3204cc00f0352008c0e08587160230bc9b88b530522175c02b8bf515260eb4061932d18660eec9e2869702ce43bc1ee8db9179a0ab488040578352003c0e080570ada161c5808c2f0bae1c3c07d817102ee059c2fc8b5280af003c0d480a500ae0ea461780990bae1c3c58081f50af20bfc5e680fb02ce4ff4362817107ba22dc45c88bb03de1f2487a87ff01d6077415383f0814b015c00781a902b62c0404cc1a9001e07340e040578352003c0118b53024e30b473a81c0805706a400780231526466c616402382ce06a4007811f289600ac0118c328057003c0d481c100562c042c381a9001e46bc0e0402b801e06a4a258b5326e230ba011c00f03522d4c1e981c10272189c616400f801e170c02b85df0056008c05c8635014a50b40ab80990522126c1ec81d30a62080a04cc0a5013202dc0158a7d265e0b145c1409980560294a1680570046056c04c8a39265a0b1456640a5801e015c2ef80b90c6a15b40a880a52a0e05c40118b0d021a30141ac870f0245043600780570172177c31a81d307660da40b3849b05220b6ca6740b9801e015c0a8802b0172311499082c5174d02e605b802b257e0b140f540b7a4ee015e02b810d016e02e407fd371000502e605c80fe80af02dca028057001d03fe086802b01fe19640ad812502120452092c10d005603fc32c835902b602dc0d4823d079e1f5c62440ff81fe30140928a7d05862ee407f89a5064e02da092c02b01fe301495f80b701862e0ca0282bb1771043605b8023021a28e40119405057e2b72086c023122e003c08f82c315ba0c9c92e8b0c81ff02dc0b38263085a003c3b58023161a4dc462440b7816e2d8c1658274816f003c3b580b701d22cfa05bc00f0ed6008c55d802b0752464c0ad85bf03b22d749798b23018602e4526402b801e00ac05b810d02a203fc59f410d80561f1c843802301fe2bac30b8c0081ff003c05e80b68173497400740b78fa222c43e39083016e03fc05c90b516460aec59993fd16bd02e605c802b0f8e421c3e48617046a300207fc0b700561f24602823516c502de00785c3001e1f1c01580b9014a1c3ca8381710af221342eb85670a4e059c000833721064ff414885df03a61f4445885b30936177c1ec941d2a0e06347e880b7005a07d45dc8bdd04420a7c63940b980561f44458800f004600f45868aeb0172177c31a90ab18e61bc434b8239237e059a05cc023007a1f1c00788ed157500ae0b3800f0f960abca39802b18c21bc43c787c72106008c0a880b901fe53a458540ff801e1f2c15794730056008c3c78c610de2054405c83d307aa0ea440587c702b60d64180837d06c6079205ccabb01562d7a015c00f00462c3462485790fc605c40bb950716c5008e007802301720ea40b383d506ca350c8fa927f076a00ac5b18ba70596015c16b8aa280570b9c37b88311e9e494c11f802a8173008c07f800f0046059c6a1927f076a30145c1869f1e8a02e488382e3050e1c640e240ff84c6059a007c2cb001d031e3b580190125029604c80588047059c01180a50ed647d407f80c7021a04565b18ba705920aec551940517b904360868b230592466c526410d87a6466c09c40ff93e631145ae8115085a2ffa063c271043e24740e3830705862f72052c02302520574086825b02ba04341d680230252006405280c70525008e135820904d6057408683ad06ca0f54011812d0032029414982d727c207fa011c12503fe062401180ff0051008e3a1815d021a061c9c994650045049621690d1024909ae3b591f504d6047c161828517b227ec5af832718910a168e3870f2446000445b888d121a2d8c30f91b284d747d43b5813d0e1e0004174826b0c4e09d6526932d058a2c8a135c5c516c62a8c8d9940501d62f7498682bb21d2046a130c82f1e4108d61428166843f087c34e869f174108ce2c3803c82eb0d7c0ba420ba3c2059a08dc5130236476c105930c83530f1c186881f210608d408f8261046606a413582751742032c1ab816708062e0a13ac2bd04d70e8c0d485db0b2e09841638b768353098404c81a88467098404c81a9046609961d183c7091509861e39383103e420c911813f188208cc1e39383103e420c911809911da2d7a125cca9007908ce007809903fe0f1400c812d058e20dc086422b846641a41159070846708cc391872f20bd08ce835872520a507160e2906920e2161c115c72920b9071679f87230e5e161c82f4183830612941e9925d038a08ac01e93710fea30ba115d209030507160c1925d094a) (ReplayFast.packedGroup 6 0x47c1608009166d07de41b8b6c830f353c11a8d5682ff3bc41298d5682db08e4781413381620444165835b06b22fe4160811106b602c4165800717a204cc176800701620b2c00f8ca90ede4f1434b8276826702c41658bd1058e2e6c1838c34819b0d6c08840b18596001c3ae811126e20b2c00f8111030e15e400380b105822cc417683d10d8a0c24155816d06b21bc434b8029167902c60c3801f05960b1c59083ad01622d54066813281b303640bf4187a6360442099c5d7003e0b2c1638b2121de0b045984111800e0bcc2c382c105960b1c0998acb15b6097c00f8ab9079e0bcc2b6800704fa14842ed85dd093632a43b7944501d6061c17f81ed09ee0eb40de8b05278a223447381110e1e0aac574917b05e23382099c13304fa09940034133800e09f4654827d000e04cc26983c7058e007c55883a10596047c3b782c1156607b412f86c5001203ac1a3835722fa201455a87fd059e1fdc0fb413384fa001c09982e7061f0b040f642e785e6001c2ee827d0a4204cc8c185c52496119c00f82e705822aca173c27d003e001c2ee852123064c3433b84f9058e2ac408f829b0d66465c55b808123b20b9c00442f3800e39d413e42d58d422fda032c065203a365c0f38ffa85571c3c9118fa30e6d09f60039209007909ee3a68f80841f083c13d82030416367a13dcd8b038e4092107cda7209a082481641b3a44e001a0c6cd611e1a05060f38f1a821736c481881e7201d03de0738d9f1afa08fc6d340e781ce400c0e3900881cf093c128904c816302c459040b7816e362c6cf81dd1af902de05b900304123fb205bc25103ce4092051c20d2011027e76394e1008635da032c0651fde07fc6bf406584720aaa030c20b1aa5007e0038061031a0b5416380612896027c003930307220bcc01e801f06b606341e18b9100f2148c0de401f800e027c981839105e600f4030818d03c6047c1ad80098742097c36283c3262e207c41090830ff6337c3fb8763003e09f4333806503fa08bc40187ed0fde1b943d380f7001202a43c1868d04f6083c34c8660813f0cfc0d94061800e146c051809f000e4c0c1c882f307020e2ca25810b11520b2c05b814104a60934977830f00c21c741a68ef88147001c981839105e6512c08588a9014605040d980b7858e02dc9ad80e6867f146c003433988ce10ca199c1bd1e7d0ab61568d52865f406c27c8eb4865b35541018d50864f414c0e2903a863b0c74803903b0472369218ec31d1ffe08a46c1431d82ba09446cd42c99aae0b246aa431186ba0ecc16d949b21c6091449643019e1a3ca40e68f1a83233c3479f82351e51057e8b091f7125905660ac815f1e060734789415f846a07bc77e4147a93a097c41083b10f92423c401942d257e42ac01c814702be1bcc0c84283837a087c39d420d847e077481641599e1e3bfc0f28f1e819f366c0f3902080430b2c0678021275a002c0ac8282819f00f465482cb027a00843b5803d0e1e033c98c88b7121a2904a0282bf15c9033ea83876b007a28b456188e1265a420c558922305761eb2010c2cb01260afc010803d0a26177433282cb041a033c7e8420d8a2617140bd84d3041a07b415b9419048100862ee803d0a260b2c01083011fa6250403b91828603144c2e2912f0bba0a2489c811080431774010803c85e7074c0fa810b05e50bfe28985dd0b8a460c0f6846724950bf625d917885e7144c24d8dbb03da39d42978de485db148434081bd0b0a105c05180a085cf0d1c1a042d9852e13b216bc0851ac10b4e6d5823f1b050b2611f8d4e858736946d582031b1d0af66a881dd1a9d0acea568412855f3ff480f81e71b310ab678f824f1dfd0aae6c681cd1b2d0aa62ee80b324223a2a059c5dd230602cc8a842a78dda1c6214fc217067d0a16142930c83f707ec33181a30d161fb48ef86f51cc50a66186881f210649245d44297817e207a0d9c0070bbe0b2c0d9809e851748240034281a3fe001a106c69523b5081e6a68eef034e3a320fcc10114d105ee03394cd0e69058611d828a82ab0e8c1e383eb103e23b498d8b2681a74f5401e400780d20b2c160801902aa001c07a814301a60e8c10340078582055416382cb02c201a400384c703f1001e03482c1000e0b1c165815502c20ebc3bb416180d2047c140816105b205ec17e85d904190a2e0de86de850f124413a42858c8e483a068c0d10079049e3b583b70b8e049c303427584ea3c4c79581dd1e0509d613a8203047e3bf213acf1103ca3c02135cf2b0ab63a5212dc5c31921003e231800e84a3114c007424f88aa003a11fc451001d08f62c0800e847714340074239889e003a11ac44d001d08a622c800e844315dc007421f8aea003a105c449001d0826223800e8407111400741ff8886003a0f7c441001d07ae21f800e83cf10f400741e58876003a0eec439001d073621b800e838f117400741c588b6003a0e0c457001d06f6342800e83531a5c11d4107820e064a0b1c61d02c504362e5810c83470194127419381ea2a6a0c6c2f300d100a601494c083130154211853705224452013c3b1004d061e0f681e68307191c139401d803a09420b3c0670d710576225800e829f04f406e927900b1035e06b8cf6810b0214007412d86b61382094c35b152902e602580b8824f43f4301864d1bc504960e881990079)) (q (ReplayFast.packedGroup 6 0x20ac00286f125cd02460498a670bae024452180a30802296a048d249117a1f6c45b87c90126299c1e3870f0bae0244466897b0b8207a401391b28127024452c809314b6492445e87db0146290c8b693d5145d028e00591f5263628ba049c35113a502461248023801602440118a2f0752024c53385c121a2013c52191f514b5024e0118a2f001649fc0a88a5b1792290a011c3590af20244005809314ce05440118a42812702441ac81128123002c37886f718c2299a046c08d1ae101ee00c920e80db06a43098f428087006c00fc71d00b6000200dc00b04c61dac16d835d0766010c188805f003e0b143098c6f0035007e88982468037006c2fe801e80bf02040af40438016170c254800a806f17148ee401f803e00dc81681cd207900de11a81e52035007e8048fed03de3fda00dc01b041a028c1018fec8037400c82681e52049006600f801b0032095432486470c8a1a1c0038257048a00dc6c190131f563dec01a8f5f0fbe428c41a901500863fc426f84dd23ee017c80840438c22185438f91a4806f19143248647006e070c0b180911aca363c0218f5f00da01ea048c141012501ee3ef90a3012246940668db6806f1914324864709be1374068803704a23d2c26f86450c921844067807b1dcd033e7218e390f72033a03dc1a300f63b52068cd3702aa35b2067c07b00be3b9a03dc7ed22223d7c7a7405f8cc6068c7548e12803f1a1c00d801904aa192432386430c8a18bc7f18f731f7e3f6c0218257048a35cc7d381e71f86137c26e8e3b03f63f7a00dc01f0032190c824801b0083001c049401b8c86191c16f8649003e3b1c12a86870c5e006c7de81d90086095c12282651f4a11cc757805f0fbe428c02082e91f91017e0038215227e017c6f9401b8c86191c16f86450c92007c763862f000e095c122809f003608547af913f1c06017e13880e48037192400f8647013e190c16f80190d0e1f7c3f390a30f3a366c18e80cf1f6611cc41a8eb7209613ec8da801b002201ec0708314803309f4321801f00323c8428d85130bfa017c3228c610bba006400f86470c861a1c34082c501ca095c14980b709be50fc17286df11062214841908f18e61b3a02fc01904aa007c32186450eea3c842fe82e9026d006612a801f0c92191c32186450d0e18bc07a80191d8e09f416f81110ede00a418980d10446001c12b8245059a0a6c11b82f7044e097c6968def06a2017a11bcfbd04f237ca068c02901ca034411b8eec81a3097c0688eec84bf0b545c040d186b60342111cffb04f2380a088c3f7022105ce00380e48223190c3228687003e03d413e828d00321dbc14982bf0d8a0a5200cc5fd0eda1dd41db801881eb190c322811104fa0a640b98029051a0c4c3b582570a2603d428d8227048a039432482cd0536088c31787330e4e34bc6f38df11c12033402f422381ca19146ed40f5870a0e0428d86490c8e19143438257048a0b3411180f509be4b92111c2f70e661c9c1748f8e82e71dbc13e82990a2617ec28d81110d0e095432486470c8a184430a8551027a1c6411182771f0a00042ab855b04be0bdc0b9840b1d35097e12f8ec51efe3522111c6870522095400f86490c8a1a04a5e82c5044604ac134839505250a6613e86470c8a33d213ec6430c8a1db418c877484f312bc13c802484ef1dbc162832082231a1c12a864704ae0442132cfbd1f8a09446b7425f9f0a0944761423785ee3c920fbc0b11dfd07667de8fc104ae0762044c0891ad1033e0678ffe83b3079c6b7414182660504351416382c636d20e1cfaf03ce35b20ddc1811aaa1a8c0f38f1083030af412882091df905ce7848d5d04a23cc2088ceef1a9a094477440f5822203d20b1d01303ce40ca0aacd731b6636d46c18d650346010c85f41438376019c7554133826608241288ff08267363c0ee8d82822304446bf81dd1b19047e0f3902a822308241288fee81eb401481381e71b41036626e9058819b0c6c86f40cb81963fcc6bb82091fcd032e065825103ce405a065cd8503ba3642044cfa903ce3eb200cc01901121492064c5fb0c5102c66a981e71e1d023e6a781ff1df901a611c8d58803f001c00f402585322e6200fc01f0e861a1c11d802500d2016432186110c2a1c643878f43058a06a2034c23b09fa002c2e187430ead0096343823b001613f4323864305bd007e34380fb047613f432386430c8a007c003800b18c20b7c554401f8d0e03ec11d84fd0c8e190c00f800b003201a40c982370286135c163924b078a02ec0c085b50ad5007e34380fb047613f43238643000e007c16f86430c8a2aa42e3802914fe53ac0a7401f85be2a52004c1590bfa09d2003c007003e02c406480cb02660e8c1e383e5103e033400480c907460f1c1f2881f0cd603ac0e180cb264a420c93586bb26321c2408880b1210e4e440b880c9004a001c28d85dd11da13dc27a8c2117be128471b8163010219fc0458585011e0c7a066c3c703ee173c99288ed189d032e06480cd01620b1c00f8b2702220324003811f019605545d440c98162007c1658b5704be49ac45b908f0f92001c28d82c717362784088811f2316468c1d69321216a05cc0758c3501ea4c341fa867704ca2fe40ad81d90176032406c804d0536465a132c007061e4f1212fc0b105961b141608bd080130b1c058801f164e) (q (ReplayFast.packedGroup 6 0xabc32b806b01121d34032808d027a1f7c8518713045d023604f939b1d8d022e0588d531dfe150472a819f046501260248129019e195400681470ce219ec34b8086809300340a380070091021e130826f1e3d01260678019037a3c7a006c00d018e0b14309400d822a003400c81bb0caa0a4c09a827a805f054c043400d8116003401e81b3022a0aec26f84dd015a09c41018081027a088413c8edf1e5e3cac12781a305921fb41369111005e01244318ec88117045413a400d822a0234165876f001a0454045808c801b045404684d909be050409b8291013602542198081068646dc30e865519fe0ae42d9874d0ea6154419e852d036a06fc13381f106820032046c0a1011a01d42198655026a075a08ac12507f207e419f876f0862480c0088ead022a04940ae81f500ce0d9c091415d830209ec295815d056a0b320aed1131d5a480c21882c70e861d3411f8cff04e20864040867d02ba368c828820b205108fe96380190ce609c410c41f9830207e4149827a824b3ab421881248433195c01781150432067476f89bb063608fa10cc125007a0d9c38e80011e623b2472b86e105f6086211fcd551e621c6c76441bb803219c40dd410d80ce44f2045c0ad028e043435386ab011608fc0dd8286847f19c40a38251047e0b22128c14704a20b22056c147258e33fc309874d021a1c6405642cb828e09d40ddc14704ae06ea163c21f02790b0616481bd047d09460e3824f04f108fe79582511e05057609e815d1e56155c789415d865a071c1058f10819704a400c408d82ba023202dc0cb00b6032c11f8d79039a361a15dc18103ad060e12b866d04c60334241818305750af60c7818102b50aee12a8124847f032c0ff82391fd1080e70d8e21047e388a0eec671003105760ae81c1040505760ee81eb02ba3faa0eecff503ba4062101c08d040608fc7f34039807220ca091c3490336048c12d408d811a3fcc7f481ef20010236046901703ca40da046c1cd046a408a020c08d008100de01b8040837706ec02040c98192010215bc759008100260048040850b0a14020425b84b60102159c69100810aa61548040816702cc020429b88be0102125c24b008108ce1198040817302e4020411b8236010214cc2eb00810a5e6dd804082a305440204295860a0102149c31700810a36181804083db07b40204105820a010213ec6a3008109e634180408293052402042778a9a0102132c62b0081098e15b804084bf0fd4020425d899e0102124c5ff00810016002804081fb03f4020424791da0102122cca9008108de4ea8040844753bc020421d98c2010210ad30d0081083697c8040840f49ec02041fba40a01020fcd229008107ce8c3804083af44bc02041c38d6a01020dbd109008106c62f98040835b17c402041a98b0e01020c7c5dd008106062e1804082eb177c02041698a2e01020b2c5130081058e303804082bf1814020415b8c0601020aac6010081051e2fe8040828317ec02041398bee010209bc5f5008104d62e38040826317140204129858e33fa093c2292099044e73a8040821f01041488e75021e4424088813124224c32088c0410b8a4a2c09883f4821f0104080813507e9040602085dd00ea05a414440fb81f604046cc82351b5104061278239208103ee8058d81038a3ff207ac4d3008103c60c7804081d7161402040e18082161414840d399d6034ca118d4681a706b40d38e4c81a3462402040cf847603ec027401980321a22066c1811aaa3c440f38f00818322840088a88811b354c2fe808c817b03c427293428157020c10381a5036100b60eb81d5005902460e38251201901b61698da480b708a40f5815d1ae9006e00c90e280170ec40279261114a420c10e804f0762498445290830d8a002c001805b0e3a3e7403682bb14d5002e04886c5009e0ec493088ab0f1e000c005801b017a00f4055950703ea05c40fc40ab948e1bdc05540bd8036000c027869d001647d45228a4705761c3c37b80e50c2607cc03682171c19024602783d30271013e0278a4f0bb6024447480bd155217040608a8b1f2e22dc45e87c90fb64af4a0b8027272103060488a7f0182006c54a40bd812229fc0608a95017a002a060c04f149e0f8c0488a7f019a2aa40608a8b019e04a406940cf809e293c1d183e3052e4ab2066c04f149e0f141f1809114fe03040668a8b0252100c0ba8a71028e2982066c04f149e0f8c16c4091809e293c0668091152903360278a4f019a00f40ad83d3036e000a066c04f149e002c2c3800321a2117c554404f8006013c53f80cf007a002c0668a952a0e05c40a881011551013e0668a950016006c54583b3019e054455485c107623f44a8380770006170c02781970de214b40b294710a9e0c142a940cf819a2a54067804314fd033e00591f51516033454a83cd00060544a3f8aa8819b002c051803d23ea007a051d31b0005024e759855b2069008e011800281230a5c4c94023812229740118a590126290ca7488b7117a423c3ed80a30c2e28ba051c00b06d6161c0b581cb03a2049c0388a6721561bc48df82b281271c3c0488a5d001605440498c950b0e39d403640938016054453385c107623f4407595070bbe0f640e985d7004629641d9809305b6006c8c382910736043c12e944514ad024e00585df283a296c4dd935b009e) (ReplayFast.packedGroup 6 0x1343d4817d0461032e2b085571d7102d615e8061800e06a405a812501ba01840a1804b2a0a02dc067842304fe18548ec84f4816b0a44092833f035a051c06e8cc9016a050c02580cb03be0ba40004133827a0164074801c825314b41594125824a09d2093c4bd0c2504960ac81470131048e12f803c81c3012c070411f81ba087402c4119823e469203bc3b3275a336c03b93f481e70fe40ad40db831e06a40aa40d781ae2a140c0807f15e6303c1529371168e05d49d6803100022fcc10b833701b603cc00d84850cde152c295871881e721e407581470665036e0e181bd0476006c78f40d780fe2bcc93b80f3168d02d605a8d6081ab097c13186eb111a0a5c08c8940816b3cfc1058f1a80b700240b4805a801300241a1828b035201d4450807f01ba00040de826a8013002400d828b035201fc05a400983520a2c03f8009016b035c06e4009813e06a408980090852108c0d4865121be0d9c43c4093812640aa04fc1a9057901fe0d4807e805f00bc0ee809e81371c3c10d407f80b60a6c0b4809b022601fc1458059058a184c10f919880ff01fc1b784dd01aa095c13a804b0169035615f888c816b108c32880b4800b01540e98cdb01b6001203fc10f031e09dc04d80d5010206040aa815b09be0fe466d81d1039e052c8fb807f09f2066c30e8611125a1c1c05a40d58302044c04d8287031e056c1fc81d104e6152417480b48137026c00380d5053a058c0b4806681ab0aec0b4801a81370774237805a80e306040d482230352044c0c081a903f600349e2876f035205ac1d9836b2152072c038809b04b608b429680d5033504460f79052821f060411140b381d6088a013c5c10762176438783d321a253a48d988b7117a1f2441d87db004e07a2050c18f0385016e0d482ba80af455c059405180b6014402b40898366319c21988a10c22532c05080af008a0aa2030c08900c100be01781f680f701ec131410ba06a412c0ff8db6811302240ff81c51e25027e156809f030d018678780611e3d03de6c181c52019038608880e0812301d404880e1a82a06da065c2a31d3d01be025806e806f062c0a48036816f541412f40ad84820654170926e813f0ab40e2816c811f051c6b040899aae07bc6a84069837a32d2017c08f039a08e46a84015805e01a400a820f028e41941059030802b005401780b7028e042a043c1650079005600a802f00cf060c00c4015835203842a081ad0c8e32e40ef801500220594119830b035602240cb8067066a136c7e64069805e01a41078d9f1b160cfc00d81811e86155c0a74069828e36c2017c0ad03ba103407b8069021e32e4634802f035a032426c8533019500be09c807f013e021c0ce802e821f093c79b4069815a043c0348d94821f02b411c8f20819304c40b2924a815b32e405680c9024a048c0c781650936049c087807b0c9d049e0b2808d2879048e0568123024b344c67c86470371048e0568125024e32e408a911309be137404080c101ce048a093c0ad03ba4022092cf05031e03240568125197203040c0903d0b6608a4297904c824b444c06480ad09d2139c04080c1207a08a4826853f0a82048e7c98e4520c23ee48318e850346047e85292a8821f049c81e40c9815a35f46d386470192108c00888a081930e3c14240ad997202b46be8c690192367c0e08d95021e36bc08ac18f09b21512087c0c90e5e367a073c18f09b245e2065c30b046503266348cb9011a02046b58c691972444c2a08d631a76060429f852f031e3d946d785b31a6a4aa427387df065236b2056ccb9038a02b406580e7010203248898541030214fc29780871cfa067c0874087831e1364043410f838a109465c8d051f623b1c823832f1eca4aa433b8e3d0fbe41148518538819332e406440e7815a032c0e281c72072342c65c818f09b245e419240cb838a071c06581b3207202047da84df02ca1374720911320aa3e2429c87ed0fe2444401a879d10c6243c13880e51c0d032e0e28cb9046603260588d05011902c60a38244815b1a0407381c51fee051c807409f82ca08ca04ace5b06163a5c0d082531de500ae03a804b0055024603a810e811b14bc14b403b884a095c121824d04a6399c73d8e691cd607ac04686691d0214fc0258eab1d0e5414725863f05ee3aa43f691111ebe084c01d82711b7e097c9cc408d811a07bc11a8e70811b39dc0e68e728117022c0468d8f03d6366a046c22904124082045d03b1b4a07fc8154089830206b4297808680db01b40489053049e401a035c06b205e3fc41278d8e80d701ac0f2820b1b05021e06485b301c2056a035cdab03ce4032032c133200e047c6d2404981061b340e2832280570bd419c400d800e01ac9018049001a051c0678eab005611cc156402b80d601240068eab019e480c0a3802b0c86438c00c82af0caa1d34032802b04aa1c9c0ec406b800e012400681470d2e033c03584f908e647dc043865480d700340a38049019e01ac218808880d73c3c0d48d530162082c77f8f1f052a14fc96380190ce63b1c79282710cae3b7431f89bb0636252a024c00d028e01240358431000e033c0458e9080d70124006814700d6032c0ac406b809200340a3806b258e0562035c28f04e201ac0068049028e022612b815880d700340a380cf009206c4839802b0c86438c00c86730d5e)))) (q (q (ReplayFast.packedGroup 6 0x2f400040b1800e1652056c161000102a6003817a814f001c8f540a582120002051c0072a09027e00382b08133001c05f409785ca000204ac0070235023e11d8000810b0214000408d800e089a03ec18f053101e61a5800080e3249c000406f800e04f202cc00700b101b6003840a80d3001c30c405d90ea000202bc00718cd004e0038012809f466c0004049a1220002022c18f0a65010e0768000807f03bc00040398186000201bc0c5000100d609780008057063c2d94029800e011402b4023831e001c000803d02be377c0b4859505ad007e0b28291022600d400f8037031e00040b28421051200ac26681d5040a315200fc18f000e044c0b28035052200dc0f6811d0511002e047802e8007033402e82c08003005400f800102a200e2000c0070006007c00081bd0086001c000801f0016001c00f800100fe00f401180d706b201e41e881f514ed007e00380dd0052007c0248193031e000407493c5007e0032014c007031e0004027801f0b7e00a401e857914f604b44008a4b03ea29b41e88079007e06f2024c0070bae0004014803d003e013c26283b1114a4c048438a6d0c2e07d45254029800e007c000804f00c201a4014819328fa1312014c18f000e01a4000804f003e01842df8049035204d40ad870f02d2003410f81bd24460aac45b88b90de21f243c793e500520a0c1ce83bd14f60be403581e080d3001c00f83cd05ba01ba030c00701b901260c781a9051900e60038001009e16fc03f803d018e00e40308011047a05c42c88049148d018606382488073001c000807f01fe00f2011c0070af200040278a8514aa16fc1ac8800803f001c000801f014600f200fc00707c603741e3922300e2008c45f8827078e0e8c0f1801f07cd008e00380390002013c09f82b9004500e600383a307c601bc000804f080a0fac40f88210f9233540309083210e080401c4061800e0f8c03783a307d6207c841840f1489007e003835106ae291c9f08a788003044c075818f00020f8c148801f02ca00d40ee803700d20a2201bc07d005d00d603d8060803f03ac0c7800703a6059400083e30522099414b8289014a4ea40db4001800203ac0c7825d0003044c0038245028e06a400f80350ede1cf4001870f00da000427780370103006c8fb8124806b044c0758165000e000c38783630522023401a8001000e0a4406a403587aa020419d8035068102360468037012a01f40ee84f90cf603ea04ac07b024900de0c781d3084214bc1988036811b001c1b183d500fe02b406a80008117063c0f94039a4da00e2043c165074d01f60d4809080570404015407580fe01f2015c46b0055016e02d81c8804f01fc013407381e208da037c3d3000e0f1c525406d800e038c51b406b800e08943bd804e80cb0d0c092405d88de0772026c02106ba0664174810f06220624092404b87aa04aa024c0c701d100fe0b481c28063001c013803d26e20372013c031004e04d406d4031800e06740498031007e2d52018d3e10062305201fc007033a024c0038169009e06a4a02821f179e0ae407282251ba5009e0038c39007e2d540ce8027012500fe3b78206807706a40ca80eb0021007e003801e806b19ec1534015830202ca008c0490022094c0ce803f00760a0400a8011006a011c1368098806b00d474f40498076004402d8086807f095c008403b8022016c12582810022005474f81630602064403a8259233e00d677d81a11cc10056140809f0022094c01a80110096029c03995050c3200fc00a8e9f012e012429f811f009a0e640bc805d1cf207bc01d405d83423f0c7f181191f4d0136a828122809300540b140358022012c0538619002a00d401e8a890a823c6c0998221022212aa01ac011009600d201fc0112226012c04f80358c3202da00ac2bd002219340258e9f035214fc0d686190a820adc0378165007a2a2408f80b5012a05dc1628268802300540d48011007e005400881a9010e00d479f81dd031900d600a8011006a06b42b682910d0201240358c71090d0126127827c807f150401a80b1007900d60818e9e802300540088d610d020a4412781c51ffe342401a81a9007d00d60d492150511004674f80111b5600d433986710cde35b46c7810b0ac20cac2154035802200646d540119e5200d400882391e19004600a8e9f035207fc2a08011026248540af4011951200f4008819f114239e201ac239002a06a407b8035007f00f42a08048806b08e407b8d17002a0a440464015802a022c18e8035007e013482182291b5501360e381c11b3500fe045831d006a0c9c6d24035841a030200ace9f00ba01b400a803f1b4a414c01a9053041640ac6888291022a08aa01acda5041640ac0d984df0cf60594721803d2226020421984dd1f223edc82c80350cba0a84026403f802a017474f803f0586071c104902e807f0194036829102ca045488980e70152071c6b28db5007e34f2054d0691f3600fc744406598e2071c68b401580ba01b40698055047a01b46d29053041640ac23280150da2036202ec1b300ba109403280a901a6152408f8221019502a602e81b30152024c065c0cb0036417a054c05d03663a7c2ac80938042037202ec1b31d3e01740ee8d8f034e008406e801b0125008603f802080bb0774815404d83fa017403f80dd18ce382c09080a901f2) (ReplayFast.packedGroup 5 0x3c1ec8291000a0214003800a8023003c0c0801103a6336c039807d09b60342008c249002606740b380108027092400940198002001c03c82690c26371469881a51be9004e00783b3002615041b492510032006c03a80168033003c1d9836924a2049402f803a8027021411e8da5000f001c0b480a1000f001c0ce82530486007c00980bd0681004e0078007033a0afc009825705d2006200fc007002d0066032834304be523200bc6210002026a003c015000e0d6404181bd04ae05fa003c007033a022c0344007801e06740038369049a01dc0c093ad00a6011c036804b01e20282003c00f19b602bc9d68151033a001c07580a1013a11f435c81050252188ca0682c506c60c8404681ae800f003c66d80af033a0b140468006801f005c04c800e802f01842bc808f010a0034030857904ae000a006c00d1ac1003e00a823d010a000c3b782571ac100366a981471aa9000e0de8f3f037a3cac0a38002801306f40d48f2b03ba019a001c1bd011e3c7a000c00103c6005400181310012007c04a40098006078c004800d037a023c03f81650262008404a808505c600646fe809f1b250036063801100fe02a40434009811e002411e80208013000c05d81b7081a06f4004800f010a0082004c247107d000e0b9808f000601fc01e8085000e00dc01c85db00e20afc5bc4007811e00246ef400382e6000c003806b1bbd000e0b9800700d600340d480270b7e005c45b88bd0f921f6c0ed939102ae000a00bd4e900c10036047800980a23742003c3d3011e0e8c0c290f300ba421c84182011042208c0128c8d272249ac98c87c90f5e1e4401c80a5008600fc0a286bd0d821c2c01a80ad00660b42001c17100b5000600a80910126000401e8027006e0b1400181e3009e018c01e81a900510006162800301260ae4042800717aa041c0008058800f06f4042808f076201245e780710bb20162001c2c50046067404c8003043e001a001c3bd013204d401181a903f600349f28093004e00dc0ce80171ba60bbc0018009000e020406f402381260ef404c8017026a00c401b802300a300f4042823d028e374c6aa80570275005e047813500a200f404280d11aa6003405880b9002e00c2028c19d0352009c01b8029811e001c10f8dfb011200a40284099826a02ca049c3e301320612048c245058a1dbc35680c9219214fc08940878122021c106409181d603f203dc1dd00f5021e0db80870a7e0872043c0f5058a021c17182632512085202ec3c700b901a604980690121024e12f811701c2028a026c18f0099001e0038092800b063c00240bd800e043205bc18f01e502d60c782fc8003)) (q (ReplayFast.packedGroup 3 0x1ec01e40078042001600280eb010a00142b68007011e0032002c181000a001c00780b7033100160058005001e001c00a823d010a005c03a805f062204942a08c650099002e00782c5001600440378579001e004c02a8019057613f400d83f90155006e003800f1a8a0fe402040198022001c0a380eb005d004e0ce80a7003a002c00780050022005c1ea80c702de00b40a6801301d60a441b182bf07ee01141088018802700040ce816f029a14b400e802d014e0604005800f000a004400b83d5018e001c15d80f10056049c26d809704d20fe405a829f0d95002e002819d02cd001600a8005047a02140038d54800b) (q (ReplayFast.packedGroup 1 0xe09881650166000a000c0050002001c0058ab90352018415d8169043e0022005c30d000e207c841924900c1000e15d800b0ada000a005c0050352) (ReplayFast.packedGroup 0 0xe000438e80df00c1000600193e10001000e00180050079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32943 : (runProg 6 (evenMask 217) (s32943,get4 s32943 0) p32943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h80 h84 h88 h103 h106 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,Z7748,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5611 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),Z7012,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),(R Z4832 u107 107),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,Z6084,Z1859,Z1859⟩,⟨Z2628,Z7272,Z2628,Z2628⟩⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,⟨Z1330,Z5002,Z1330,Z1330⟩,⟨Z2043,Z6592,Z2043,Z2043⟩,⟨(R u106 Z2989 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z533,Z4374,Z533,Z533⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),Z6846,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7775 u64 64),(R u65 Z27 65)⟩,⟨Z926,(R Z4685 u107 107),Z926,Z926⟩,⟨(R u106 Z1756 106),(R Z5674 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2514 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1167,Z4863,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2750 56),Z7307,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z354,(R Z4099 u107 107),Z354,Z354⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨Z2071,Z6696,Z2071,Z2071⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z7463 u16 16) u80 80),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4426,Z568,Z568⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6866,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7806,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4749,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1824,(R Z5755 u107 107),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z7153,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3923,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4932,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1957,(R (R Z6338 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7400 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z401 u80 80),Z4216,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨(R u106 Z2177 106),Z6766,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7479 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z606,Z4474,Z606,Z606⟩,⟨(R u29 Z1554 29),Z5519,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6912,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3427,Z7697,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7833,(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),Z4804,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1842,Z5996,Z1842,Z1842⟩,⟨(R u49 Z2587 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4008,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),(R Z4973 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2011 103),Z6394,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2895 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4325,Z488,Z488⟩,⟨Z1442,Z5272,Z1442,Z1442⟩,⟨Z2209,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7499,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4529 u107 107),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1604 u127 127),Z5554,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6946,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3489,Z7730,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7754,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4598 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2487 u80 80),Z7020,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨(R u88 Z1125 88),Z4839,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1864,(R (R Z6112 u16 16) u80 80),Z1864,Z1864⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7282 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,⟨Z1349,Z5010,Z1349,Z1349⟩,⟨(R u56 Z2047 56),(R Z6626 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R (R Z7450 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z544,Z4384,Z544,Z544⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2283 106),Z6850,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3327,Z7547,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7780,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4703,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1789,(R Z5696 u107 107),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),Z4874,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,(R (R Z6314 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2777,Z7314,Z2777,Z2777⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4114,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,Z5217,Z1376,Z1376⟩,⟨(R u45 Z2095 45),(R Z6710 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3060 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z575,Z4436,Z575,Z575⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5475 u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2321 109),Z6872,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,Z7589,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7811 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),Z4772,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,(R Z5777 u107 107),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3983,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u88 Z1241 88),Z4954,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1967,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1967,Z1967⟩,⟨(R u63 Z2805 63),(R (R Z7404 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4231 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z5247,Z1414,Z1414⟩,⟨(R u106 Z2182 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7484 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4491 u107 107),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3452,Z7710,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7841 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4813,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z6012,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z7221,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4013,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1309,Z4980,Z1309,Z1309⟩,⟨(R u103 Z2016 103),Z6424,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4334,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z1450 84),Z5283,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2214,Z6810,Z2214,Z2214⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7516,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4534,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5579,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6953,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3496,Z7734,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7765 u64 64),(R u65 Z19 65)⟩,⟨(R Z904 u20 20),Z4603,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3843,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1135 88),Z4847,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1868,Z6204,Z1868,Z1868⟩,⟨(R u113 Z2719 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4074,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z5024,Z1355,Z1355⟩,⟨(R u103 Z2057 103),(R Z6650 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z559,(R Z4400 u107 107),Z559,Z559⟩,⟨(R u93 Z1492 93),(R Z5448 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),Z6856,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,(R Z7551 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7790 u64 64),(R u1 Z36 1)⟩,⟨Z962,Z4737,Z962,Z962⟩,⟨(R u103 Z1810 103),Z5712,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),Z7086,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1182 88),Z4922,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1945,(R (R Z6322 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z7351,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z380,Z4196,Z380,Z380⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R u106 Z2165 106),Z6726,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3067 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z585,Z4450,Z585,Z585⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5497 u107 107),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2326 109),(R Z6877 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z7607,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7821,(R u65 Z68 65)⟩,⟨(R u84 Z1030 84),(R Z4778 u107 107),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1832,Z5809,Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z3992,Z276,Z276⟩,⟨(R u29 Z1255 29),(R Z4960 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z6364,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R (R Z7408 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4236,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),Z5256,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2186 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3198,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z617 u80 80),Z4496,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5536 u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2383 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,Z7715,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7852 u64 64),(R u65 Z116 65)⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨Z1851,(R Z6026 u64 64),Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z7248,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,(R Z4026 u107 107),Z308,Z308⟩,⟨Z1316,Z4986,Z1316,Z1316⟩,⟨(R u103 Z2024 103),Z6524,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2946,(R (R Z7438 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4347 u107 107),Z512,Z512⟩,⟨(R Z1462 u124 124),Z5418,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2248 60),Z6832,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7520,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4548,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1637 88),Z5593,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2466,Z6964,Z2466,Z2466⟩,⟨Z3505,(R Z7740 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7770,(R u65 Z23 65)⟩,⟨Z908,Z4616,Z908,Z908⟩,⟨Z1750,Z5658,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z178,Z3859,Z178,Z178⟩,⟨Z1146,Z4854,Z1146,Z1146⟩,⟨(R Z1894 u39 39),Z6286,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2738 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4083,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z5049,Z1359,Z1359⟩,⟨(R u103 Z2063 103),Z6676,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u107 107),Z4404,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6861,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z7555,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7798,(R u1 Z40 1)⟩,⟨Z979,Z4741,Z979,Z979⟩,⟨Z1820,Z5723,Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R Z7094 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4926,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1950,(R (R Z6330 u16 16) u80 80),Z1950,Z1950⟩,⟨(R Z2786 u120 120),(R Z7382 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u88 Z391 88),Z4210,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R u106 Z2173 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5511,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3418,Z7618,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7829 u64 64),Z88⟩,⟨(R u84 Z1035 84),Z4800,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1836,(R (R Z5970 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z3998,Z286,Z286⟩,⟨Z1278,Z4967,Z1278,Z1278⟩,⟨(R u103 Z2004 103),Z6378,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4313,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1429 60),Z5263,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2198,(R (R Z6788 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3205,Z7494,Z3205,Z3205⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4515,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5545 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,Z7724,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨Z1855,(R (R Z6044 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2614 113),(R Z7264 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4030,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1323,Z4993,Z1323,Z1323⟩,⟨(R u103 Z2028 103),Z6552,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u60 Z2961 60),(R (R Z7442 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z522,Z4351,Z522,Z522⟩,⟨(R u29 Z1473 29),Z5422,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2252 60),Z6841,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩,⟨⟨Z830,Z4556,Z830,Z830⟩,⟨(R u88 Z1650 88),(R Z5602 u107 107),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2473,(R Z7000 u64 64),Z2473,Z2473⟩,⟨Z3531,Z7744,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7749,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5612,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),Z7013,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R Z1121 u24 24),Z4833,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R Z6098 u64 64),Z1860,Z1860⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7277 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4044,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1333,Z5003,Z1333,Z1333⟩,⟨(R u56 Z2044 56),Z6596,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u106 Z2991 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u42 42),(R Z6847 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,Z7536,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7776,(R u65 Z28 65)⟩,⟨Z929,(R Z4686 u107 107),Z929,Z929⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3868,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1169 u24 24),Z4866,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z7309,Z2754,Z2754⟩⟩,⟨⟨Z357,(R Z4100 u107 107),Z357,Z357⟩,⟨Z1370,Z5212,Z1370,Z1370⟩,⟨Z2074,(R Z6700 u64 64),Z2074,Z2074⟩,⟨(R u60 Z3054 60),(R (R Z7464 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,Z4428,Z569,Z569⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5467 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2318 109),Z6867,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R Z7566 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7807 u64 64),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4769,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z7157 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3974,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1235 88),Z4935,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1961,(R (R Z6340 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u56 Z2794 56),(R (R Z7401 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z406,Z4218,Z406,Z406⟩,⟨Z1411,(R Z5241 u107 107),Z1411,Z1411⟩,⟨(R u106 Z2178 106),Z6770,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3158,(R (R Z7481 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z607,Z4475,Z607,Z607⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3432,(R Z7704 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7834,(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),(R Z4807 u107 107),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1844,Z5998,Z1844,Z1844⟩,⟨(R u49 Z2588 49),Z7204,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z4010,Z296,Z296⟩,⟨(R u93 Z1293 93),Z4974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2012 103),Z6396,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2902 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4326,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1444 84),Z5275,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2210,Z6801,Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7512,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4531 u107 107),Z724,Z724⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,⟨Z3491,(R Z7731 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7757,(R u1 Z14 1)⟩,⟨Z883,(R Z4599 u107 107),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7021 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3832,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1128,Z4840,Z1128,Z1128⟩,⟨Z1865,Z6116,Z1865,Z1865⟩,⟨(R u49 Z2682 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4065,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1352,(R Z5015 u107 107),Z1352,Z1352⟩,⟨Z2048,Z6636,Z2048,Z2048⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7451 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z546,Z4385,Z546,Z546⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z6851,Z2286,Z2286⟩,⟨Z3328,Z7548,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7781 u64 64),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z4704,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1791 u39 39),Z5700,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1173 u24 24),(R Z4889 u107 107),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1937,(R (R Z6316 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2778,Z7318,Z2778,Z2778⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4115,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3061 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R Z4446 u107 107),Z579,Z579⟩,⟨(R u29 Z1507 29),Z5476,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R Z6873 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,(R Z7596 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,(R Z7817 u64 64),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4773,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z7182,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3984,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z4955,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1968,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1968,Z1968⟩,⟨(R u103 Z2829 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4232 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨(R u106 Z2183 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3183 u61 61),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4492 u107 107),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1565 29),Z5530,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3454,(R Z7711 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7842 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4814,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨Z2600,Z7242,Z2600,Z2600⟩⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,⟨Z1310,Z4981,Z1310,Z1310⟩,⟨(R u103 Z2021 103),Z6440,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2933 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4336,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1451,(R Z5298 u107 107),Z1451,Z1451⟩,⟨Z2215,Z6813,Z2215,Z2215⟩,⟨Z3306,Z7517,Z3306,Z3306⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4535,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5587,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6955,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3498,Z7735,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7767 u64 64),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),Z4604,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1736 u42 42),Z5653,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2507 113),(R Z7067 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z172,Z3847,Z172,Z172⟩,⟨(R u88 Z1136 88),Z4849,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1869,Z6208,Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4078,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z5027,Z1356,Z1356⟩,⟨(R u103 Z2058 103),Z6656,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3009 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z560 u107 107),Z4401,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6857,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7795 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),Z4738,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1815 u107 107),Z5715,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2524 49),Z7088,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1183 88),Z4923,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1946,(R (R Z6324 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z7369 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4198,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,Z5225,Z1389,Z1389⟩,⟨(R u106 Z2166 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3068 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4451,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R Z6880 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R Z7611 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R Z7822 u64 64),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4779,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1833,(R Z5855 u107 107),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z3994,Z277,Z277⟩,⟨(R u29 Z1260 29),Z4961,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,Z6366,Z1974,Z1974⟩,⟨(R u56 Z2843 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z5258,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2187 106),(R (R Z6785 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3199,Z7490,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4506,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5537,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6939 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,Z7716,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z4820 u107 107),Z1101,Z1101⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z7251,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,(R Z4027 u107 107),Z314,Z314⟩,⟨Z1317,Z4989,Z1317,Z1317⟩,⟨(R u103 Z2025 103),Z6528,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 Z2947 60),(R (R Z7439 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z513,(R Z4348 u107 107),Z513,Z513⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,(R Z6838 u64 64),Z2249,Z2249⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7521 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4553,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1641 88),Z5596,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2467,Z6984,Z2467,Z2467⟩,⟨Z3506,Z7741,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7771,(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R Z4674 u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3860,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1148,Z4857,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6288,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2747 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4086,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨(R u103 Z2065 103),Z6680,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z564 u107 107),Z4414,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1499 93),(R Z5458 u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R Z6862 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z7556 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7802 u64 64),(R u1 Z41 1)⟩,⟨Z980,Z4742,Z980,Z980⟩,⟨Z1821,(R Z5738 u107 107),Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R Z7127 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u88 Z1229 88),Z4927,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,(R (R Z6332 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2787,(R Z7387 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z392,Z4211,Z392,Z392⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨(R u106 Z2174 106),Z6759,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z600,Z4470,Z600,Z600⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3422,(R Z7629 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7830,(R u1 Z89 1)⟩,⟨(R u84 Z1039 84),Z4801,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z4002,Z289,Z289⟩,⟨(R u93 Z1281 93),Z4968,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2007 103),Z6380,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z471 14),Z4314,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1432 60),Z5266,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2199,(R (R Z6789 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4516,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6943 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3465,(R Z7726 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1116 u24 24),Z4827,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z7266,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4031,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1327,(R Z4996 u107 107),Z1327,Z1327⟩,⟨(R u103 Z2029 103),Z6564,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2964,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z524,Z4352,Z524,Z524⟩,⟨(R u29 Z1474 29),(R Z5425 u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),Z6842,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4565 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z5603,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2475,Z7009,Z2475,Z2475⟩,⟨Z3536,Z7745,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z7751,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),(R Z7015 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z159,Z3827,Z159,Z159⟩,⟨(R u88 Z1122 88),Z4836,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1861,Z6104,Z1861,Z1861⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7278,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z331,Z4061,Z331,Z331⟩,⟨Z1335,(R Z5006 u107 107),Z1335,Z1335⟩,⟨Z2045,Z6612,Z2045,Z2045⟩,⟨(R u106 Z2992 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z539,Z4379,Z539,Z539⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2279 106),Z6848,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3325,Z7537,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7777,(R u65 Z29 65)⟩,⟨Z934,(R Z4687 u107 107),Z934,Z934⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3873,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1170 u24 24),(R Z4870 u107 107),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,(R (R Z6310 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2768,Z7311,Z2768,Z2768⟩⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨(R Z2082 u120 120),Z6704,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3055 60),(R (R Z7465 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,Z4429,Z573,Z573⟩,⟨(R u29 Z1504 29),Z5468,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),(R Z6868 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7580,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7808,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4770,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1826,Z5759,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z7158,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3976,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4952,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1962,(R (R Z6342 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4219,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨(R u106 Z2179 106),Z6772,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z611,Z4478,Z611,Z611⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z6927,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,Z7705,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4808,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z6002,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z7206,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4011,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,Z4977,Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z6412,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2908 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4331,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1445,(R Z5279 u107 107),Z1445,Z1445⟩,⟨Z2211,(R Z6805 u64 64),Z2211,Z2211⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4532 u107 107),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5572 u107 107),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),Z6950,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3493,(R Z7732 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R Z7758 u64 64),(R u1 Z16 1)⟩,⟨Z900,(R Z4600 u107 107),Z900,Z900⟩,⟨Z1712,(R Z5638 u107 107),Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z7028,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3835,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1133 88),(R Z4843 u107 107),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1866,Z6138,Z1866,Z1866⟩,⟨(R u113 Z2708 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4070,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z5019,Z1353,Z1353⟩,⟨(R u56 Z2049 56),Z6644,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z550,Z4386,Z550,Z550⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6853,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3331,Z7549,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7782,(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z4734,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1797 103),Z5708,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z7082,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1177 88),(R Z4892 u107 107),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R (R Z6318 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2780,Z7323,Z2780,Z2780⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4116,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,Z5222,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6723,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3062 60),(R (R Z7469 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z580,(R Z4447 u107 107),Z580,Z580⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5479,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2323 109),Z6874,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,Z7597,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7818,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4774,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1830,(R Z5802 u107 107),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3989,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R u88 Z1251 88) u120 120),Z4956,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R Z5252 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2184 106),(R (R Z6782 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3195,(R (R Z7486 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5532,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2363 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z7712,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7845 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z6020,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7244,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,Z4016,Z302,Z302⟩,⟨Z1311,Z4982,Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z6444,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2934 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4345 u107 107),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1453 84),(R Z5301 u107 107),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2242,(R Z6817 u64 64),Z2242,Z2242⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7518,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6957,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3500,Z7736,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7768 u64 64),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z4614,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1737 u42 42),Z5654,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2508 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3854,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1137 88),Z4850,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1870,Z6220,Z1870,Z1870⟩,⟨Z2731,(R (R Z7301 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z343,Z4080,Z343,Z343⟩,⟨Z1357,(R Z5042 u107 107),Z1357,Z1357⟩,⟨(R u103 Z2060 103),Z6658,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u63 Z3011 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z561 u107 107),Z4402,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6858,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,Z7553,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7796 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z970 84),Z4739,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,(R Z5719 u107 107),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1184 88),Z4924,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1947,(R (R Z6326 u16 16) u80 80),Z1947,Z1947⟩,⟨(R Z2784 u120 120),Z7372,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4202,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,Z5226,Z1392,Z1392⟩,⟨(R u106 Z2170 106),Z6743,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3072 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z593,Z4452,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z6882 u64 64),Z2329,Z2329⟩,⟨Z3415,Z7613,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7823,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4782,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3995,Z283,Z283⟩,⟨(R u29 Z1261 29),Z4964,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨(R u56 Z2846 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z455,Z4247,Z455,Z455⟩,⟨Z1425,Z5259,Z1425,Z1425⟩,⟨(R u106 Z2188 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3200,Z7491,Z3200,Z3200⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4508,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5540,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,Z7720,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z4821,Z1102,Z1102⟩,⟨Z1853,Z6036,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7254,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z317,(R Z4028 u107 107),Z317,Z317⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨(R u103 Z2026 103),Z6536,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z2950 60),(R (R Z7440 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z518,Z4349,Z518,Z518⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2250 60),Z6839,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7522,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4554,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1643 88),Z5598,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2469,Z6987,Z2469,Z2469⟩,⟨Z3527,Z7742,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7773,(R u65 Z25 65)⟩,⟨(R u84 Z923 84),(R Z4675 u107 107),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u106 Z1752 106),(R Z5666 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2512 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3861,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,Z4859,Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R (R Z6294 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z347,Z4088,Z347,Z347⟩,⟨Z1362,Z5209,Z1362,Z1362⟩,⟨Z2067,(R Z6688 u64 64),Z2067,Z2067⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z7461 u16 16) u80 80),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4415,Z565,Z565⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7559,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7803,(R u1 Z42 1)⟩,⟨Z988,(R Z4745 u107 107),Z988,Z988⟩,⟨Z1822,(R Z5741 u107 107),Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7147,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3885,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 Z1230 88),Z4928,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1953,(R (R Z6334 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7397 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u88 Z395 88),Z4212,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1408,Z5236,Z1408,Z1408⟩,⟨(R u106 Z2175 106),(R Z6763 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z601,Z4471,Z601,Z601⟩,⟨(R u93 Z1535 93),(R Z5515 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6907,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,Z7689,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R Z7831 u64 64),(R u1 Z90 1)⟩,⟨Z1042,Z4802,Z1042,Z1042⟩,⟨Z1838,Z5988,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4006,Z292,Z292⟩,⟨(R u93 Z1286 93),Z4969,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2009 103),Z6388,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7415 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4316,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1440,Z5268,Z1440,Z1440⟩,⟨Z2203,(R (R Z6790 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3208,Z7497,Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4518,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5549,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3467,Z7728,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),Z4828,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,Z6062,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z7267,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4032,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨Z2030,Z6584,Z2030,Z2030⟩,⟨(R Z2971 u42 42),(R (R Z7444 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z528,Z4362,Z528,Z528⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2260,Z6843,Z2260,Z2260⟩,⟨Z3319,Z7532,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4567 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,Z7010,Z2478,Z2478⟩,⟨Z3538,Z7746,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R Z7753 u64 64),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5619 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2486 u80 80),Z7017,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1124 88),Z4838,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1862,(R (R Z6110 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u84 Z2670 84),Z7280,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z333 103),Z4062,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1336,Z5007,Z1336,Z1336⟩,⟨(R u56 Z2046 56),Z6620,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2994 u124 124),(R (R Z7449 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z543,Z4383,Z543,Z543⟩,⟨(R u93 Z1487 93),(R Z5437 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2281 106),Z6849,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3326,Z7546,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7779,(R u65 Z30 65)⟩,⟨Z936,(R Z4688 u107 107),Z936,Z936⟩,⟨(R Z1788 u39 39),(R Z5693 u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3874,Z189,Z189⟩,⟨(R Z1171 u24 24),Z4871,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1928,(R (R Z6312 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2769,Z7313,Z2769,Z2769⟩⟩,⟨⟨Z366,Z4104,Z366,Z366⟩,⟨Z1375,(R Z5216 u107 107),Z1375,Z1375⟩,⟨Z2083,(R Z6708 u64 64),Z2083,Z2083⟩,⟨(R u60 Z3056 60),(R (R Z7466 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,Z4434,Z574,Z574⟩,⟨(R u29 Z1505 29),Z5471,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z6869,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7587 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7809,(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),Z4771,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,(R Z5774 u107 107),Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R Z7169 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3982,Z263,Z263⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4953,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1963,(R (R Z6344 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u63 Z2802 63),(R (R Z7403 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4220,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z5245,Z1413,Z1413⟩,⟨(R u106 Z2180 106),(R Z6778 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7483 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4490 u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5526 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2358 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z7707,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7840,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4811,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z6004,Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z7209,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4012,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨(R u103 Z2015 103),Z6416,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2916 u61 61),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z499,Z4332,Z499,Z499⟩,⟨(R u84 Z1447 84),Z5280,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2212,Z6809,Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4533,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5575 u107 107),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6952,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3495,Z7733,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7762 u64 64),(R u1 Z18 1)⟩,⟨Z901,Z4602,Z901,Z901⟩,⟨Z1724,(R Z5641 u107 107),Z1724,Z1724⟩,⟨(R u49 Z2505 49),(R Z7033 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3837,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1134 88),Z4844,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1867,Z6184,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4072,Z340,Z340⟩,⟨Z1354,(R Z5023 u107 107),Z1354,Z1354⟩,⟨(R u56 Z2050 56),Z6648,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7453 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z555,(R Z4398 u107 107),Z555,Z555⟩,⟨(R u93 Z1491 93),Z5445,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z6855 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,Z7550,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7786 u64 64),Z35⟩,⟨(R Z960 u20 20),Z4736,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1798 103),(R Z5711 u107 107),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z7084,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),Z4896,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,(R (R Z6320 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z7345,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4194,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨(R u106 Z2164 106),Z6724,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3066 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z581,(R Z4448 u107 107),Z581,Z581⟩,⟨(R u29 Z1509 29),(R Z5494 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6875,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R Z7604 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7820,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4775,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1831,(R Z5805 u107 107),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3990,Z270,Z270⟩,⟨Z1254,Z4957,Z1254,Z1254⟩,⟨Z1971,Z6360,Z1971,Z1971⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7407 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4235,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z5253,Z1419,Z1419⟩,⟨(R u106 Z2185 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3197,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z616 u80 80),Z4495,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,(R (R Z6937 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7847 u64 64),(R u65 Z115 65)⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨Z1850,Z6024,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7246,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,(R Z4025 u107 107),Z305,Z305⟩,⟨Z1315,(R Z4985 u107 107),Z1315,Z1315⟩,⟨(R u103 Z2023 103),Z6508,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,(R (R Z7437 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(R Z4346 u107 107),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u84 Z1456 84),Z5305,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2247,Z6831,Z2247,Z2247⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7519,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4546,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5589,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6963,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3501,Z7738,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7769,(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4615,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 Z1749 106),(R Z5657 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2509 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3858,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1139,(R Z4853 u107 107),Z1139,Z1139⟩,⟨Z1871,Z6228,Z1871,Z1871⟩,⟨Z2734,(R (R Z7302 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z4081,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,(R Z5045 u107 107),Z1358,Z1358⟩,⟨(R u103 Z2061 103),(R Z6670 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z3018 63),(R (R Z7457 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z562 u107 107),Z4403,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u93 Z1497 93),Z5454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6860,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7797,(R u1 Z39 1)⟩,⟨(R u84 Z971 84),Z4740,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,Z5720,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z7093,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z4925,Z1200,Z1200⟩,⟨Z1948,(R (R Z6328 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2785,(R Z7376 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u88 Z389 88),Z4204,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1396,(R Z5229 u107 107),Z1396,Z1396⟩,⟨(R u106 Z2171 106),(R Z6747 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z595,Z4462,Z595,Z595⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),(R Z6883 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,(R Z7617 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,Z7824,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4799,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨Z2575,(R (R Z7195 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3996,Z285,Z285⟩,⟨(R u29 Z1267 29),Z4966,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1976,Z6376,Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R (R Z7412 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨(R u60 Z1426 60),(R Z5262 u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2197,(R (R Z6787 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3202,Z7492,Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4514,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5542,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,Z7721,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,Z4824,Z1112,Z1112⟩,⟨Z1854,(R (R Z6042 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7259,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4029,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1322,Z4992,Z1322,Z1322⟩,⟨(R u103 Z2027 103),Z6538,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z2959 60),(R (R Z7441 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2251,Z6840,Z2251,Z2251⟩,⟨(R (R Z3316 u120 120) u124 124),Z7524,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z776,Z4555,Z776,Z776⟩,⟨(R u88 Z1647 88),Z5599,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2472,Z6988,Z2472,Z2472⟩,⟨Z3528,Z7743,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7774,(R u65 Z26 65)⟩,⟨(R u84 Z924 84),(R Z4676 u107 107),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u106 Z1755 106),Z5667,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2513 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3864,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1164,(R Z4862 u107 107),Z1164,Z1164⟩,⟨(R u109 Z1906 109),(R (R Z6298 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z353,(R Z4097 u107 107),Z353,Z353⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨Z2069,Z6692,Z2069,Z2069⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z7462 u16 16) u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u29 Z1501 29),Z5462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z6864,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7562,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,Z7804,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4746,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z7151 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3886,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4931 u107 107),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1956,(R (R Z6336 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u56 Z2791 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u88 Z398 88),Z4215,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨(R u106 Z2176 106),(R (R Z6764 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z605,Z4472,Z605,Z605⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6911,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3425,(R Z7696 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7832 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4803,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5992,Z1840,Z1840⟩,⟨(R u49 Z2586 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4007,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),Z4970,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2010 103),Z6392,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z483 u42 42),Z4318,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1441 84),(R Z5271 u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2205,(R (R Z6791 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3209,Z7498,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4519,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R Z5553 u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,(R Z7729 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1118 u24 24),Z4829,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,Z6070,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7271 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z4042,Z328,Z328⟩,⟨Z1329,Z5000,Z1329,Z1329⟩,⟨(R u56 Z2042 56),Z6588,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u106 Z2978 106),(R (R Z7445 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5429,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u60 Z2261 60),Z6845,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,Z7533,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4568 u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2482,Z7011,Z2482,Z2482⟩,⟨Z3540,(R Z7747 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32943 ok32943)
