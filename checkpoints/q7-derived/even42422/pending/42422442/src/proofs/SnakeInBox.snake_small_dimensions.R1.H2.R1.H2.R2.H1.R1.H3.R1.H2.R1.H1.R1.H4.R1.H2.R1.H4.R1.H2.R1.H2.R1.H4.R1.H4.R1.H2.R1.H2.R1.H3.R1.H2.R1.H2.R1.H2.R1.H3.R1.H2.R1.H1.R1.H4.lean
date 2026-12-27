import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s25824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852740864573456) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 7084369473998944649260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 135249863294996) (lf 59928820162573) (lf 59928820162573)) (lf 7986896979)) (node (node (lf 1188959098322862084) (lf 1008913530592428078) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 7822338321638029361206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 135253218738246) (lf 64327403610181) (lf 64327403610181)) (lf 25636552766)) (node (node (lf 6420178585566483398790) (lf 7084333429808762830864) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968320663) (lf 16845684774) (lf 135801968320663) (lf 135801968320663)) (lf 16980353229) (lf 3375405)) (node (node (lf 100615985488007) (lf 7084369466302363254814) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 666609716570521612) (lf 12953575599) (lf 12953575599)) (lf 16040911015) (lf 3318163))) (node (node (node (lf 1597579) (lf 819744752982736926) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 9298122878036193493036) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 135249997512726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662549)) (node (node (lf 1006739467) (lf 963877535526600768) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 9298122889031309770816) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 114355115524152) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 79724190736521) (lf 8264961079325340647440) (lf 79724190736521) (lf 79724190736521)) (node (lf 499755) (lf 15973179502) (lf 499755) (lf 499755)) (lf 17248821469) (lf 3211577)) (node (node (lf 156134677839884) (lf 8265096195010743402526) (lf 156134677839884) (lf 156134677839884)) (node (lf 581699) (lf 882782498684698636) (lf 581699) (lf 581699)) (lf 16040943819) (lf 3342697))) (node (node (node (lf 10000343173) (lf 1134993975838007326) (lf 10000343173) (lf 10000343173)) (node (lf 11342741640) (lf 7896071250339426730030) (lf 11342741640) (lf 11342741640)) (node (lf 1504262754050588686) (lf 90166933258276) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 7986798679)) (node (node (lf 3020005381) (lf 1135030259721961507) (lf 3020005381) (lf 3020005381)) (node (lf 93091568025198314593337380) (lf 1130484879725854732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804653068439) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 9298167898639304491024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 1130538759554515012) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 3547567)) (node (node (lf 1581201) (lf 9297942731852075089960) (lf 1581201) (lf 1581201)) (node (lf 15369674949) (lf 9076536752677232869390) (lf 15369674949) (lf 15369674949)) (lf 16980484325) (lf 3391869))) (node (node (node (lf 2617434119) (lf 1008898686447255592) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 7822284277342989189172) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 852024) (lf 1728595) (lf 1728595)) (lf 2097396)) (node (node (lf 1171471) (lf 7084306408210998558736) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 137998642249748) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3359007)) (node (node (lf 47830836371463) (lf 7895981169550786134046) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980123837) (lf 78074452492296) (lf 16980123837) (lf 16980123837)) (lf 16443547813) (lf 3293523)) (node (node (lf 88255274414891845003001860) (lf 9298113868637915480104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362498449544) (lf 140747018272782) (lf 114362498449544) (lf 114362498449544)) (lf 909359) (lf 756694357259911184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487811190800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 7527136367765052981292) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124497688531386380) (lf 90170020102166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662515)) (node (node (lf 1188972292932182020) (lf 1008905279020367907) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 105015105872015) (lf 9298113876334496874550) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623764) (lf 129756331606096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249050849)) (node (node (lf 783713206245908614) (lf 8264925050528321617936) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107986125593821334) (lf 13154607172) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14967038111) (lf 3359023)) (node (node (lf 1237141) (lf 8264961087021922041886) (lf 1237141) (lf 1237141)) (node (lf 12819226783) (lf 9002749775282748817420) (lf 12819226783) (lf 12819226783)) (lf 197919140266084) (lf 3514795))) (node (node (node (lf 1089541) (lf 878307491057238046) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 7527082325669036064814) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 107763145932836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549861)) (node (node (lf 11476787339) (lf 1008913531800387648) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9298113888429124780108) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1153035866970128452) (lf 48934106488855) (lf 48934106488855)) (lf 3326211)) (node (node (lf 14026940553) (lf 7896071233846752313360) (lf 14026940553) (lf 14026940553)) (node (lf 1564861) (lf 16510050422) (lf 1564861) (lf 1564861)) (lf 942181) (lf 3359035)) (node (node (lf 157234323775502) (lf 9298167906335885885470) (lf 157234323775502) (lf 157234323775502)) (node (lf 1630403) (lf 6051198666989325418510) (lf 1630403) (lf 1630403)) (lf 68726792478797) (lf 3342701))) (node (node (node (lf 11074117765) (lf 810740295393411107) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 7896125293534955274286) (lf 11745468587) (lf 11745468587)) (node (lf 6510223437) (lf 107763280150566) (lf 6510223437) (lf 6510223437)) (lf 16577880279)) (node (node (lf 95117487743115) (lf 6346391609265000529936) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 1130517865075179532) (lf 134702322573477) (lf 134702322573477)) (lf 1108007568553951382) (lf 3522833)) (node (node (lf 3556941829) (lf 6715371534432717832222) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 140754334302278) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 3342661)) (node (node (lf 303139) (lf 7527091329569755938856) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 7674593210272011567118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980484269) (lf 3506557))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 108864805060676) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 1140973575) (lf 9297915697060171284496) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508519) (lf 1130538756333289492) (lf 65424767508519) (lf 65424767508519)) (lf 1826971) (lf 3490079)) (node (node (lf 10671546515) (lf 6715398556030482104350) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 747672308692598792) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 3424599)) (node (node (lf 99517145063557) (lf 6641611587432091074604) (lf 99517145063557) (lf 99517145063557)) (node (lf 13960249480) (lf 1071934784022446094) (lf 13960249480) (lf 13960249480)) (lf 17248936173) (lf 783715955024183312)))) (node (node (node (node (lf 1335429) (lf 1135014318145765392) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 9298023798844391161900) (lf 127005338427527) (lf 127005338427527)) (node (lf 130305886871693) (lf 107762206408726) (lf 130305886871693) (lf 130305886871693)) (lf 9224480056519836713138)) (node (node (lf 9731907717) (lf 1135006070465912884) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260774) (lf 7822338327135587500096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 852056) (lf 121510330671253) (lf 121510330671253)) (lf 2105569)) (node (node (lf 44531361898509) (lf 7527082309176361648144) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558569) (lf 13959913552) (lf 35737953558569) (lf 35737953558569)) (lf 193520556769360) (lf 3522863)) (node (node (lf 10067542152) (lf 7896071241543333707806) (lf 10067542152) (lf 10067542152)) (node (lf 1441187619047702584) (lf 114358605185036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 197919140266024) (lf 3228003))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 7084369475098456277038) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449747527) (lf 11006705700) (lf 7449747527) (lf 7449747527)) (lf 16443547829)) (node (node (lf 1155085) (lf 954875284275494988) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 8265105231896812109908) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 140750776631366) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 3422724115) (lf 7896125277042280857616) (lf 3422724115) (lf 3422724115)) (node (lf 2056381) (lf 16845176888) (lf 2056381) (lf 2056381)) (lf 1990885) (lf 3522875)) (node (node (lf 14966579351) (lf 7822194198753371848744) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128261) (lf 6051207674188580175886) (lf 46734412128261) (lf 46734412128261)) (lf 68726792233005) (lf 3277173))) (node (node (node (lf 13221798021) (lf 864783491727163427) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 8265096203806836424750) (lf 15772016811) (lf 15772016811)) (node (lf 15101206733) (lf 11140923430) (lf 15101206733) (lf 15101206733)) (lf 16577650871)) (node (node (lf 112709673787525) (lf 7084261372214724771856) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460757) (lf 747682759824424974) (lf 134702859460757) (lf 134702859460757)) (lf 189121973370964) (lf 3293463)) (node (node (lf 12147925139) (lf 8264898036627138740254) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 138004547862616) (lf 4094074925) (lf 4094074925)) (lf 7315693637) (lf 3391821)) (node (node (lf 1351843) (lf 7896071247040891846696) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 9529917454) (lf 14430036103) (lf 14430036103)) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 11208351879) (lf 878307491996762156) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 8265096207105371308084) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 130855037943876) (lf 14430134419) (lf 14430134419)) (lf 139104664527037)) (node (node (lf 2080497675) (lf 7084324422609508073488) (lf 2080497675) (lf 2080497675)) (node (lf 93694038668630720082395158) (lf 16845553686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2056395) (lf 3309861)) (node (node (lf 12282224791) (lf 7895990176750040891422) (lf 12282224791) (lf 12282224791)) (node (lf 532543) (lf 9127526408) (lf 532543) (lf 532543)) (lf 7986864231) (lf 3277145)) (node (node (lf 6641602578041397330052) (lf 7895990184446622285868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 738671706507608084) (lf 13758980235) (lf 13758980235)) (lf 140753462198480) (lf 819744752043212816)))) (node (node (node (node (lf 1335431) (lf 878296495940796446) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9298077842039919706156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 10067181590) (lf 130306155323533) (lf 130306155323533)) (lf 68727329300533)) (node (node (lf 11342585993) (lf 918841539252813888) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 7896161332227578953792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 2097240) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 9297969740255699828752) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1405158271937331240) (lf 1269864) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 141302345490641) (lf 3424565)) (node (node (lf 156134677839884) (lf 7896125284738862252062) (lf 156134677839884) (lf 156134677839884)) (node (lf 17248559295) (lf 130851279847436) (lf 17248559295) (lf 17248559295)) (lf 7315742763) (lf 3178857))) (node (node (node (lf 2483200005) (lf 1008893184392323102) (lf 2483200005) (lf 2483200005)) (node (lf 11342758052) (lf 8264961095818015064110) (lf 11342758052) (lf 11342758052)) (node (lf 7449698319) (lf 135250937036836) (lf 7449698319) (lf 7449698319)) (lf 9298262528114529304756)) (node (node (lf 1140957189) (lf 1008922871206674467) (lf 1140957189) (lf 1140957189)) (node (lf 64325255864357) (lf 16845438984) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 17180721240) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 10134659219) (lf 8265096187314162008080) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 138001863344196) (lf 1466539) (lf 1466539)) (lf 1990887) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 7084333443002902364200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 7305649321597894688782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726061) (lf 3449251))) (node (node (node (lf 2617319431) (lf 954855485616750627) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 9298167915131978907694) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432081) (lf 13153894456) (lf 14027432081) (lf 14027432081)) (lf 17181884660)) (node (node (lf 918813498284261508) (lf 8264852992934283558928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574676) (lf 10403086356) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1827037) (lf 3440925)) (node (node (lf 14295670933) (lf 6715389548831227346974) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 138005084799080) (lf 8389107757) (lf 8389107757)) (lf 16443613413) (lf 3408207)) (node (node (lf 1351717) (lf 8265060171711282511912) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 9530179598) (lf 13356277897) (lf 13356277897)) (lf 909419) (lf 3539327))) (node (node (node (lf 13356032135) (lf 810743593928343587) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 7527136373262611120182) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610195) (lf 13288276038) (lf 64327403610195) (lf 64327403610195)) (lf 9445872513899808129212)) (node (node (lf 96216999387271) (lf 8264916043329066860560) (lf 96216999387271) (lf 96216999387271)) (node (lf 100617327796375) (lf 1130537656955863062) (lf 100617327796375) (lf 100617327796375)) (lf 15101305037) (lf 3326247)) (node (node (lf 14429905047) (lf 7527082316872943042590) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 78074720927756) (lf 4228243487) (lf 4228243487)) (lf 7986798631) (lf 3391835)) (node (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 9932832788) (lf 42336231399437) (lf 42336231399437)) (lf 17181819088) (lf 878307490117713936))))) (node (node (node (node (node (lf 155653) (lf 954842291477438480) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 7822239236948668891180) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 17181081620) (lf 59928551661581) (lf 59928551661581)) (lf 7986896947)) (node (node (lf 9740061023700435124228) (lf 1135014320159031342) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 8265060179407863906358) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 17181491270) (lf 48933972254741) (lf 48933972254741)) (lf 25636487230)) (node (node (lf 711647915559436422) (lf 7527055287578597376016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 855784546461073558) (lf 1130511269750145062) (lf 855784546461073558) (lf 855784546461073558)) (lf 1135030266232471756) (lf 3391789)) (node (node (lf 118209782210711) (lf 7527091324072197799966) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 666609717644263436) (lf 12953575583) (lf 12953575583)) (lf 16577781959) (lf 3375457))) (node (node (node (lf 1335443) (lf 819741998096760862) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9298167914032467279916) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 17181098006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662517)) (node (node (lf 2885787659) (lf 1008911876090232867) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 9298167925027583557696) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 6980042808) (lf 48934106587207) (lf 48934106587207)) (lf 3285391)) (node (node (lf 9731956877) (lf 9297978747454954586128) (lf 9731956877) (lf 9731956877)) (node (lf 516139) (lf 16846274670) (lf 516139) (lf 516139)) (lf 17248821457) (lf 3277113)) (node (node (lf 1302559) (lf 9298113863140357341214) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 936825694213242892) (lf 614467) (lf 614467)) (lf 16040943787) (lf 3178861))) (node (node (node (lf 11074084997) (lf 1135014319085289502) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (node (lf 1504262754050555918) (lf 140748494667812) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 7986798647)) (node (node (lf 5167489029) (lf 1135030262339436640) (lf 5167489029) (lf 5167489029)) (node (lf 93091568025198314593337364) (lf 10403020812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116066455) (lf 3178765)) (node (node (lf 1220629) (lf 6346436652957855711262) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 140750642962500) (lf 2056347) (lf 2056347)) (lf 8929278100447367282850) (lf 3195205)) (node (node (lf 1843345) (lf 7527082322370501181480) (lf 1843345) (lf 1843345)) (node (lf 14295801989) (lf 91268994875406) (lf 14295801989) (lf 14295801989)) (lf 15906676941) (lf 3416479))) (node (node (node (lf 4764917767) (lf 1008913530189774888) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 7896071253637961613364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 15838576696) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 17043571204107) (lf 7527028265980833103888) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772796967) (lf 1130533258775068692) (lf 31339772796967) (lf 31339772796967)) (lf 1827027) (lf 3408159)) (node (node (lf 47832447049751) (lf 8264916051025648255006) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 6125057697579801018376) (lf 12685058221) (lf 12685058221)) (lf 15369543845) (lf 3424597)) (node (node (lf 99517413531813) (lf 8265105207707556298792) (lf 99517413531813) (lf 99517413531813)) (node (lf 114362498449544) (lf 891790797451083790) (lf 114362498449544) (lf 114362498449544)) (lf 16040943791) (lf 774708755769425936)))) (node (node (node (node (lf 1106053) (lf 1008913528579162128) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 7822284272944942678060) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 738672806019235862) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275)) (node (node (lf 9731907719) (lf 1008905283517022260) (lf 9731907719) (lf 9731907719)) (node (lf 131404458746023) (lf 8265105215404137693238) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319301) (lf 130855843250256) (lf 134704470319301) (lf 134704470319301)) (lf 17249050817)) (node (node (lf 783713206178758790) (lf 9297942718657935556624) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974220062870) (lf 16845930564) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123160269340830) (lf 3408175)) (node (node (lf 10134659209) (lf 9297978755151535980574) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 91268860657676) (lf 1581121) (lf 1581121)) (lf 1621353597059760168) (lf 3539297))) (node (node (node (lf 872488965) (lf 918821190502735902) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 7822230230848925761582) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 108862657576996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549845)) (node (node (lf 13624270987) (lf 1135012670153392192) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 8265105227498765598796) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1071964470836396100) (lf 65426915254295) (lf 65426915254295)) (lf 3350935)) (node (node (lf 936828446616682632) (lf 8265006115321614434320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 16846340214) (lf 1548467) (lf 1548467)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 1288063580368977934) (lf 6715389554328785485864) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663171) (lf 6124985643284297842702) (lf 1663171) (lf 1663171)) (lf 68726792478765) (lf 3285391))) (node (node (node (lf 13221601413) (lf 810740302842593320) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 8265060175009817395246) (lf 11611234443) (lf 11611234443)) (node (lf 5436448785) (lf 108862791794726) (lf 5436448785) (lf 5436448785)) (lf 16577880247)) (node (node (lf 112709673787531) (lf 6420178585559972954128) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 85221547114508) (lf 134702322573461) (lf 134702322573461)) (lf 1108003719927611542) (lf 3277077)) (node (node (lf 5704425477) (lf 7084306415907579953182) (lf 5704425477) (lf 5704425477)) (node (lf 4362575917) (lf 114359611883600) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 3162439)) (node (node (lf 319523) (lf 8264961092519480180776) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 747675609374965774) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 3539325))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 7896125296833490157620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 114362363281476) (lf 16309199059) (lf 16309199059)) (lf 1711436585663037500)) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 140754333892628) (lf 65424767508503) (lf 65424767508503)) (lf 1728715) (lf 3522847)) (node (node (lf 12282159251) (lf 7084333437505344225310) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 747672311913824264) (lf 4362592311) (lf 4362592311)) (lf 7986815079) (lf 3178841)) (node (node (lf 125906229469349) (lf 6715398563727063498796) (lf 125906229469349) (lf 125906229469349)) (node (lf 630859) (lf 6051207677487115059220) (lf 630859) (lf 630859)) (lf 16040960209) (lf 878297594512916496)))) (node (node (node (node (lf 1597573) (lf 756694358199435294) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 7822338316140471222316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 108861718052886) (lf 121510062301381) (lf 121510062301381)) (lf 2007157)) (node (node (lf 92918464454789) (lf 954863187500105782) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 7896125303430559924288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 15838576728) (lf 134704470204565) (lf 134704470204565)) (lf 2105537)) (node (node (lf 44531361898505) (lf 7822230214356251344912) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 16846028880) (lf 35737953542185) (lf 35737953542185)) (lf 23623114840) (lf 3277107)) (node (node (lf 1302683) (lf 8265006123018195828766) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 9395961868) (lf 175926223028284) (lf 175926223028284)) (lf 197919140249640) (lf 3260771))) (node (node (node (lf 1409392645) (lf 954852741804097566) (lf 1409392645) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 7527091332868290822190) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436399631) (lf 129753378816036) (lf 5436399631) (lf 5436399631)) (lf 16443416757)) (node (node (lf 1140957195) (lf 963882476215304227) (lf 1140957195) (lf 1140957195)) (node (lf 31339638579221) (lf 9298167936022699835476) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 114356189331536) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3514795)) (node (node (lf 5570207763) (lf 8265060158517142978576) (lf 5570207763) (lf 5570207763)) (node (lf 1564851) (lf 936856485035114564) (lf 1564851) (lf 1564851)) (lf 1876163) (lf 3350935)) (node (node (lf 12819095695) (lf 8264916056523206393896) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565911115702338) (lf 82472901722126) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 13429720636300764741676) (lf 3309941))) (node (node (node (lf 1105927) (lf 864783498371137576) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 9298113871936450363438) (lf 15771984011) (lf 15771984011)) (node (lf 1712333) (lf 130853024677926) (lf 1712333) (lf 1712333)) (lf 135805995245751)) (node (node (lf 112711552868493) (lf 7526983229984559317008) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 10403037198) (lf 134702322458773) (lf 134702322458773)) (lf 189122443157590) (lf 3326231)) (node (node (lf 14295408787) (lf 9297915704756752678942) (lf 14295408787) (lf 14295408787)) (node (lf 499765) (lf 17181139032) (lf 499765) (lf 499765)) (lf 7315693605) (lf 3457357)) (node (node (lf 1368227) (lf 8265006128515753967656) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 107761669537806) (lf 15503777927) (lf 15503777927)) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 13355835527) (lf 918828892922937388) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 8265105214304626065460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 135253084520516) (lf 16309182611) (lf 16309182611)) (lf 9445872513900345131228)) (node (node (lf 2080497671) (lf 7527046280379342618640) (lf 2080497671) (lf 2080497671)) (node (lf 93696104730989123407855654) (lf 137998776074262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1663131) (lf 3326245)) (node (node (lf 14429708439) (lf 8264925058224903012382) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 9127657480) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 3293529)) (node (node (lf 8412526040113757855906) (lf 8264925065921484406828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772246155) (lf 91269397528596) (lf 15772246155) (lf 15772246155)) (lf 17181819116) (lf 864770297587589136)))) (node (node (node (node (lf 1597575) (lf 783713199668355102) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 8265096202707324796972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 129752439291926) (lf 130306960629957) (lf 130306960629957)) (lf 68727329169461)) (node (node (lf 1187977) (lf 954868679756480547) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 15972810856) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195139)) (node (node (lf 1225023080250851340) (lf 7084369458605781860368) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1405158271937314856) (lf 2056296) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 15101321425) (lf 3359031)) (node (node (lf 19059081228) (lf 8265060166213724373022) (lf 19059081228) (lf 19059081228)) (node (lf 17248559293) (lf 134149814779916) (lf 17248559293) (lf 17248559293)) (lf 7449960491) (lf 3211625))) (node (node (node (lf 4630683653) (lf 1008893184392585246) (lf 4630683653) (lf 4630683653)) (node (lf 92919873962120) (lf 9297978763947629002798) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449665551) (lf 17181212708) (lf 7449665551) (lf 7449665551)) (lf 2023543)) (node (node (lf 3020038157) (lf 1008922875703066708) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 1130534357481406472) (lf 64325255864341) (lf 64325255864341)) (lf 135804116164759) (lf 3211529)) (node (node (lf 12013707411) (lf 9298113855443775946768) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 138001863475268) (lf 1466523) (lf 1466523)) (lf 1892547) (lf 3473729)) (node (node (lf 1302673) (lf 7527055300772736909352) (lf 1302673) (lf 1302673)) (node (lf 14295867589) (lf 738668410120208398) (lf 14295867589) (lf 14295867589)) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 4764803079) (lf 954855490918711336) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 7084369478396991160372) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843409) (lf 13288128568) (lf 1843409) (lf 1843409)) (lf 17181884660)) (node (node (lf 918828891648401546) (lf 9297870661063897497616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098977826827436180) (lf 16845537300) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810643) (lf 3473693)) (node (node (lf 954862087049461892) (lf 7084324430306089467934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1024061) (lf 1130537662727225452) (lf 1024061) (lf 1024061)) (lf 15906676933) (lf 3457359)) (node (node (lf 29140078370853) (lf 9298077839840896450600) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382921) (lf 9530310670) (lf 14027382921) (lf 14027382921)) (lf 7449960495) (lf 734173610343907344))) (node (node (node (lf 7305658333200028598407) (lf 878307492130979886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 7822284278442500816950) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972369429) (lf 13288407110) (lf 48933972369429) (lf 48933972369429)) (lf 9335178535360133824700)) (node (node (lf 96217938927759) (lf 9297933711458680799248) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418983) (lf 747687708499165220) (lf 135801968418983) (lf 135801968418983)) (lf 16980386013) (lf 3457321)) (node (node (lf 100615985488019) (lf 7822230222052832739358) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 639588116658765836) (lf 516143) (lf 516143)) (lf 6912794663) (lf 3473755)) (node (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 9932963860) (lf 59928551710733) (lf 59928551710733)) (lf 17181802704) (lf 918823943845543952))))) (node (node (node (node (node (lf 286727) (lf 954870333050617872) (lf 286727) (lf 286727)) (node (lf 96218610196615) (lf 8264961094718503436332) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124497688531386436) (lf 936830092259754004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16577896691)) (node (node (lf 1188972292462395396) (lf 864790095440904244) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 96218744414351) (lf 9298077847537477845046) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 13959364688) (lf 64327403610133) (lf 64327403610133)) (lf 210014640652350)) (node (node (lf 783705509597364358) (lf 7822203192758487072784) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1107989974220161190) (lf 1269816) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101321431) (lf 3457325)) (node (node (lf 118209782145159) (lf 7822239229252087496734) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 82472767504396) (lf 12819292335) (lf 12819292335)) (lf 16577781927) (lf 3408225))) (node (node (node (lf 1597587) (lf 864780749256523806) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 6715425586424339398702) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707800064226900869260) (lf 91270471270436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213)) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 7896161338824648720460) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254355) (lf 17180590136) (lf 65426915254355) (lf 65426915254355)) (lf 3293443)) (node (node (lf 9731956873) (lf 7527136352371890192400) (lf 9731956873) (lf 9731956873)) (node (lf 417835) (lf 16375832692) (lf 417835) (lf 417835)) (lf 1153045214564942032) (lf 3309881)) (node (node (lf 1288063580368977934) (lf 8265105202209998159902) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 680003) (lf 1153035863212032012) (lf 680003) (lf 680003)) (lf 9224444023324234301610) (lf 3244397))) (node (node (node (lf 13221568645) (lf 774711505823563816) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 9298023799943902789678) (lf 3154485291) (lf 3154485291)) (node (lf 1504262753647902734) (lf 140748494929956) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 7986667575)) (node (node (lf 5167751181) (lf 1135030264486920288) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025196665124454420) (lf 16845471756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1108007568553951430) (lf 3408145)) (node (node (lf 3556941843) (lf 6420223629252828135454) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150015983770) (lf 140754334285892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876069) (lf 3260741)) (node (node (lf 1843393) (lf 7822230227550390878248) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 7231871352502177021966) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 3441021))) (node (node (node (lf 4765048839) (lf 1134999476013858856) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 8265006135112823734324) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 16509747256) (lf 5704933395) (lf 5704933395)) (lf 2056435)) (node (node (lf 1140973579) (lf 7822176171160722800656) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508531) (lf 1130534358286712852) (lf 65424767508531) (lf 65424767508531)) (lf 1827019) (lf 3440927)) (node (node (lf 10256632915856606773254) (lf 9297933719155262193694) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 90169080578056) (lf 16980091061) (lf 16980091061)) (lf 1099008066820014244) (lf 3539285)) (node (node (lf 95119098552453) (lf 9298122875837170237480) (lf 95119098552453) (lf 95119098552453)) (node (lf 13289160840) (lf 891790798524825614) (lf 13289160840) (lf 13289160840)) (lf 16040911023) (lf 774698305241579536)))) (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 7896071249239915102252) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871749) (lf 7231862349700968775702) (lf 130305886871749) (lf 130305886871749)) (lf 16577880243)) (node (node (lf 11342520455) (lf 1008913530995081268) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 9298122883533751631926) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 134154378182736) (lf 117112149942421) (lf 117112149942421)) (lf 17249050849)) (node (node (lf 1187857) (lf 6715425569931664982032) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 13288824902) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3457327)) (node (node (lf 1237129) (lf 7527136360068471586846) (lf 1237129) (lf 1237129)) (node (lf 1441187619047702584) (lf 9395699724) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1621353597059760168) (lf 3162467))) (node (node (node (lf 1409359877) (lf 918823944785068062) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 8264952088618760306734) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436432455) (lf 114360215797796) (lf 5436432455) (lf 5436432455)) (lf 16980549813)) (node (node (lf 13624500363) (lf 1135012667535679552) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 9298122895628379537484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 140750642413636) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 1204243) (lf 9298023783451228373008) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 2097403) (lf 1548459) (lf 1548459)) (lf 1892581) (lf 3473723)) (node (node (lf 10671546511) (lf 7084324435803647606824) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 81373390077966) (lf 1728707) (lf 1728707)) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 11074183301) (lf 810740296400142376) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9298077843139431333934) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 114360350015526) (lf 6510223377) (lf 6510223377)) (lf 16577781975)) (node (node (lf 112711552835723) (lf 6641539514444890226704) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 137998105247756) (lf 103915996881045) (lf 103915996881045)) (lf 1108007568553853078) (lf 3162391)) (node (node (lf 5704687637) (lf 7527028273677414498334) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 138002668650576) (lf 532541) (lf 532541)) (lf 7047258149) (lf 3260743)) (node (node (lf 352291) (lf 9297978760649094119464) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 747675610448707598) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 13355786375) (lf 864785690750451747) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 8265060178308352278580) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 13154189380) (lf 14295916691) (lf 14295916691)) (lf 208915598835772)) (node (node (lf 2080514063) (lf 6641602564839673528336) (lf 2080514063) (lf 2080514063)) (node (lf 65424633258007) (lf 1130494776001740822) (lf 65424633258007) (lf 65424633258007)) (lf 2056403) (lf 3178789)) (node (node (lf 14429642899) (lf 7527055295275178770462) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 9127264264) (lf 4362592303) (lf 4362592303)) (lf 7047274567) (lf 3211609)) (node (node (lf 99517413499013) (lf 7084333445201925619756) (lf 99517413499013) (lf 99517413499013)) (node (lf 876619) (lf 82473304375316) (lf 876619) (lf 876619)) (lf 17248936145) (lf 810737552788455440)))) (node (node (node (node (lf 1138823) (lf 774708756708950046) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 7896125292435443646508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130306155323589) (lf 114359276273686) (lf 130306155323589) (lf 130306155323589)) (lf 68727329415253)) (node (node (lf 11342520453) (lf 1008906383028650038) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 8265060184905422045248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 15972810840) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248821441)) (node (node (lf 44531361882121) (lf 7896017190651223769104) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937331252) (lf 1269848) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 23623114832) (lf 3326259)) (node (node (lf 1269907) (lf 9298023791147809767454) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 9396092940) (lf 175926223028280) (lf 175926223028280)) (lf 7449976939) (lf 3309923))) (node (node (node (lf 2483134469) (lf 954849988058832926) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7822239238048180518958) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747471) (lf 130852890460196) (lf 7449747471) (lf 7449747471)) (lf 139104664461525)) (node (node (lf 3020005387) (lf 1008918477656555596) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 9298167937122211463254) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 1071971067906162768) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3547567)) (node (node (lf 3422740499) (lf 9298077826646756917264) (lf 3422740499) (lf 3422740499)) (node (lf 1564843) (lf 1130517868833275972) (lf 1564843) (lf 1564843)) (lf 1876131) (lf 3375425)) (node (node (lf 14966579343) (lf 9297933724652820332584) (lf 14966579343) (lf 14966579343)) (node (lf 11953868503918561476612) (lf 90169483231246) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16980484331) (lf 3162487))) (node (node (node (lf 1006706695) (lf 864783491928686632) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 8265105211006091182126) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 17181229094) (lf 14027432081) (lf 14027432081)) (lf 1112522164304265398)) (node (node (lf 112711552835717) (lf 7822131135164449013776) (lf 112711552835717) (lf 112711552835717)) (node (lf 846776247694688404) (lf 16845488142) (lf 846776247694688404) (lf 846776247694688404)) (lf 189122443157588) (lf 3375389)) (node (node (lf 12147925125) (lf 6420241643651337650206) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 17181925464) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3490125)) (node (node (lf 1400995) (lf 9298023796645367906344) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 108861181181966) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298226494919463764140) (lf 3473791))) (node (node (node (lf 11208417415) (lf 918841537910636588) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 9298122882434240004148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 17181474884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445872513900345131196)) (node (node (lf 3154370575) (lf 7822194185559232315408) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 1130511268676403222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9224371956932425629850) (lf 3162407)) (node (node (lf 12282159239) (lf 9297942726354516951070) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 17180983304) (lf 4228309023) (lf 4228309023)) (lf 7449927719) (lf 3342681)) (node (node (lf 8412490009117514285188) (lf 9297942734051098345516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053954476615417994) (lf 108861583835156) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15973843152) (lf 864780748316999696)))) (node (node (node (node (lf 1204363) (lf 783715955963707422) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9298113870836938735660) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 130851950936086) (lf 121509793800333) (lf 121509793800333)) (lf 13724904574675183108148)) (node (node (lf 11342585993) (lf 954868685058244672) (lf 11342585993) (lf 11342585993)) (node (lf 3691421747) (lf 9298113881832055013440) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 17181802604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847)) (node (node (lf 1225023080250851336) (lf 7527091316375616405520) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516157) (lf 15838961772) (lf 516157) (lf 516157)) (lf 17248821471) (lf 3424567)) (node (node (lf 19059408916) (lf 9298077834343338311710) (lf 19059408916) (lf 19059408916)) (node (lf 140750441922748) (lf 17181016076) (lf 140750441922748) (lf 140750441922748)) (lf 16040960235) (lf 3260777))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 7527136368864564609070) (lf 92919873962120) (lf 92919873962120)) (node (lf 1504262754050588742) (lf 882795691481956388) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 7986896983)) (node (node (lf 5167521805) (lf 1008922877850550356) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 1130537656016338952) (lf 64324987297813) (lf 64324987297813)) (lf 135804653068487) (lf 3260681)) (node (node (lf 14161207443) (lf 8265105194513416765456) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 3506497)) (node (node (lf 1581215) (lf 7822203205952626606120) (lf 1581215) (lf 1581215)) (node (lf 15369609413) (lf 738668411193950222) (lf 15369609413) (lf 15369609413)) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 1543626759) (lf 963862685005709347) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 8264961099116549947444) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206673) (lf 13959299128) (lf 15101206673) (lf 15101206673)) (lf 2015476)) (node (node (lf 918828891447050372) (lf 6420223621556246741008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 137998641856532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810635) (lf 3490077)) (node (node (lf 1237015) (lf 7527046288075924013086) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 5460866824533992112136) (lf 12953559221) (lf 12953559221)) (lf 15906676901) (lf 3539279)) (node (node (lf 55528894308389) (lf 7896161319033439420456) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027366537) (lf 135249460641806) (lf 14027366537) (lf 14027366537)) (lf 909415) (lf 711647910458277904))) (node (node (node (lf 1122313) (lf 954858789453594670) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 129755660517446) (lf 46734814781461) (lf 46734814781461)) (lf 25636552814)) (node (node (lf 96217938911371) (lf 6641611572038928285712) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 11007123492) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3244331)) (node (node (lf 118208171532435) (lf 8264952079822667284510) (lf 118208171532435) (lf 118208171532435)) (node (lf 516127) (lf 81373255860236) (lf 516127) (lf 516127)) (lf 16577847527) (lf 3490139)) (node (node (lf 30239724216359) (lf 8264952087519248678956) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 129752305074196) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395) (lf 918813493921603600))))) (node (node (node (node (node (lf 548871) (lf 963849490866135056) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 9297978762848117375020) (lf 127005338443943) (lf 127005338443943)) (node (lf 12248998395249496195084) (lf 140747421188116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16443662547)) (node (node (lf 1188972292932182022) (lf 918833290969448500) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 131403384971431) (lf 8265096208204882935862) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 13959495760) (lf 64327135043605) (lf 64327135043605)) (lf 2105597)) (node (node (lf 783713206245908618) (lf 7895990169053459496976) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974220161174) (lf 2056248) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101321375) (lf 3506477)) (node (node (lf 7896026205551422750854) (lf 7896026205547059920926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 90169349013516) (lf 12819292319) (lf 12819292319)) (lf 15503777959) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 864777994370547742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7084360467899201519662) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 11006312484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706483601589)) (node (node (lf 13624254603) (lf 1008911876090257472) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 8265096220299510841420) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 891820484265033796) (lf 65426915254343) (lf 65426915254343)) (lf 3318163)) (node (node (lf 9731940489) (lf 7822284257551779889168) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371881738282) (lf 16846323828) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 843877) (lf 3326265)) (node (node (lf 157234323775510) (lf 9298122870339612098590) (lf 157234323775510) (lf 157234323775510)) (node (lf 1614019) (lf 140746884317196) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 3260781))) (node (node (node (lf 10000375941) (lf 783718705078321192) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 7822338317239982850094) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 11140530214) (lf 1712209) (lf 1712209)) (lf 13798700558169410289718)) (node (node (lf 81000834017446539126980612) (lf 6198817656675055681552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 936833944040112140) (lf 99517816152213) (lf 99517816152213)) (lf 999917328870719638) (lf 3457297)) (node (node (lf 5704425491) (lf 6641584558137745408030) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 1130534361642156102) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3293509)) (node (node (lf 123158188507280) (lf 8264952085320225423400) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289221) (lf 7305658328797149446158) (lf 117111747289221) (lf 117111747289221)) (lf 16980484301) (lf 3473789))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 9298023803242437673012) (lf 130304812884133) (lf 130304812884133)) (node (lf 102158438002440724053245970) (lf 2097208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056427)) (node (node (lf 17043571204103) (lf 8264898028930557345808) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772698647) (lf 1130537656821645332) (lf 31339772698647) (lf 31339772698647)) (lf 2056415) (lf 3473695)) (node (node (lf 10256777044238822162438) (lf 6641611579735509680158) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 91268592222216) (lf 16980091053) (lf 16980091053)) (lf 1892455) (lf 3359063)) (node (node (lf 125905692598437) (lf 9298167911833444024360) (lf 125905692598437) (lf 125905692598437)) (node (lf 13960265864) (lf 8781541969884674048014) (lf 13960265864) (lf 13960265864)) (lf 131407344877742) (lf 878296495001272336)))) (node (node (node (node (lf 1204357) (lf 1134986279256612880) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 8265006130714777223212) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 91269531746326) (lf 112713566560397) (lf 112713566560397)) (lf 16309182643)) (node (node (lf 1122439) (lf 1135006073083625524) (lf 1122439) (lf 1122439)) (node (lf 855780147877691534) (lf 9298167919530025418806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 135253889826896) (lf 134705007206597) (lf 134705007206597)) (lf 17249050817)) (node (node (lf 9346855575561) (lf 7084360451406527102992) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 16845946950) (lf 31339772813353) (lf 31339772813353)) (lf 193520556769360) (lf 3506479)) (node (node (lf 1220745) (lf 7822284265248361283614) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 108861046964236) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1621353597059760168) (lf 3195235))) (node (node (node (lf 2483101701) (lf 918821190502998046) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 9297969756748374245422) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747531) (lf 11006574628) (lf 7449747531) (lf 7449747531)) (lf 16443547861)) (node (node (lf 7453250302387237781643) (lf 1135014321366990912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9298167931624653324364) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1071965570348023878) (lf 65426781003799) (lf 65426781003799)) (lf 3449251)) (node (node (lf 1543675923) (lf 7822338300747308433424) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 138001863180344) (lf 1548443) (lf 1548443)) (lf 1925349) (lf 3506491)) (node (node (lf 12819095703) (lf 7527046293573482151976) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 7305577264003856629774) (lf 1613893) (lf 1613893)) (lf 68726792429613) (lf 3228021))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 7896161322331974303790) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 11140792358) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943)) (node (node (lf 95117487743109) (lf 6715326490739862650896) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 1130537656284774412) (lf 134702859460773) (lf 134702859460773)) (lf 53332287348821) (lf 3277079)) (node (node (lf 10182981059645083369476) (lf 7895963155152276619294) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 16845176920) (lf 8389140541) (lf 8389140541)) (lf 7852630117) (lf 3293511)) (node (node (lf 417827) (lf 7822284270745919422504) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 8781397854696597929998) (lf 15503909063) (lf 15503909063)) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 10134610055) (lf 864785697394393132) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 9298077846437966217268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 129755526299716) (lf 16309215443) (lf 16309215443)) (lf 208915598770236)) (node (node (lf 3154255887) (lf 6715389541134645952528) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 10403102742) (lf 65424633159703) (lf 65424633159703)) (lf 1728667) (lf 3195173)) (node (node (lf 10671546503) (lf 7822203200455068467230) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (lf 7047274535) (lf 3227993)) (node (node (lf 125906229502117) (lf 7822203208151649861676) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 90169885884436) (lf 15772262603) (lf 15772262603)) (lf 17248919761) (lf 810727102260609040)))) (node (node (node (node (lf 1204359) (lf 774706001822973982) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 8265060173910305767468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 10067050518) (lf 114912724033677) (lf 114912724033677)) (lf 68727329415221)) (node (node (lf 1122437) (lf 918839888039215168) (lf 1122437) (lf 1122437)) (node (lf 1071961176664227982) (lf 9298077853035035983936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 16509747288) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162371)) (node (node (lf 1224988445433233416) (lf 8264952072126085890064) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405154423445291048) (lf 2056280) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 193520556769360) (lf 3391797)) (node (node (lf 1269899) (lf 7822338308443889827870) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 129751768203276) (lf 175926223011896) (lf 175926223011896)) (lf 7315742795) (lf 3342691))) (node (node (node (lf 4630618117) (lf 963857187447791646) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 7896026214343152943150) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449698375) (lf 134151425392676) (lf 7449698375) (lf 7449698375)) (lf 139104664330421)) (node (node (lf 5167489035) (lf 1008918479804039244) (lf 5167489035) (lf 5167489035)) (node (lf 31339638464533) (lf 10402988040) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 140751447720016) (lf 135804116164807) (lf 135804116164807)) (lf 3383707)) (node (node (lf 5570224147) (lf 7896161305839299887120) (lf 5570224147) (lf 5570224147)) (node (lf 1564827) (lf 107762542116932) (lf 1564827) (lf 1564827)) (lf 1925351) (lf 3408193)) (node (node (lf 14966841503) (lf 6641611585233067819048) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 738668407972724750) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15906726093) (lf 3252619))) (node (node (node (lf 1543577607) (lf 918826693899681832) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 9298122879135705120814) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 140748628885542) (lf 15101206733) (lf 15101206733)) (lf 17249001717)) (node (node (lf 774698310208405636) (lf 7895918111459421437968) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574692) (lf 1130494775867523092) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 23220338762) (lf 3391773)) (node (node (lf 14295408773) (lf 6641602572536254922782) (lf 14295408773) (lf 14295408773)) (node (lf 499757) (lf 138004682096744) (lf 499757) (lf 499757)) (lf 6778560549) (lf 3359055)) (node (node (lf 1466531) (lf 7896125290236420390952) (lf 1466531) (lf 1466531)) (node (lf 14027382981) (lf 114358739402766) (lf 14027382981) (lf 14027382981)) (lf 1957999) (lf 3506559))) (node (node (node (lf 13355901063) (lf 954857684640038947) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9298167918430513791028) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 114362497499206) (lf 1744981) (lf 1744981)) (lf 9445872513900345000124)) (node (node (lf 96216999387275) (lf 7895981161854204739600) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730988573316399126) (lf 137998776467478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101305045) (lf 3309863)) (node (node (lf 14429642887) (lf 7084360459103108497438) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 140746615619592) (lf 516151) (lf 516151)) (lf 7986798663) (lf 3359067)) (node (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 114359142055956) (lf 1679437) (lf 1679437)) (lf 140753462198480) (lf 864770297789153296)))) (node (node (node (node (lf 1335435) (lf 810737553727979550) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 8265105209906579554348) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 134150485868566) (lf 130305886822541) (lf 130305886822541)) (lf 16980549875)) (node (node (lf 1384585) (lf 954870336271843392) (lf 1384585) (lf 1384585)) (node (lf 92487031301390908245950482) (lf 8265105220901695832128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653250196) (lf 17181818990) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227907)) (node (node (lf 1225023080250834952) (lf 7822239221555506102288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 499763) (lf 16846258284) (lf 499763) (lf 499763)) (lf 15101305041) (lf 3178809)) (node (node (lf 19059408908) (lf 7896161313535881281566) (lf 19059408908) (lf 19059408908)) (node (lf 565315) (lf 140746884055052) (lf 565315) (lf 565315)) (lf 15906726091) (lf 3309929))) (node (node (node (lf 9463472261) (lf 1134996726899245086) (lf 9463472261) (lf 9463472261)) (node (lf 11342758024) (lf 7822284274044454305838) (lf 11342758024) (lf 11342758024)) (node (lf 1504246260973486094) (lf 90165859516452) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 7986896951)) (node (node (lf 42334217707533) (lf 1008923970718318627) (lf 42334217707533) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 140754333794312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 122609976533143) (lf 3293449)) (node (node (lf 14161436819) (lf 9298122862643030704144) (lf 14161436819) (lf 14161436819)) (node (lf 1400987) (lf 1130537660042870852) (lf 1400987) (lf 1400987)) (lf 1925283) (lf 3522881)) (node (node (lf 1843359) (lf 8264925063722461151272) (lf 1843359) (lf 1843359)) (node (lf 13758931077) (lf 8781388847497343172622) (lf 13758931077) (lf 13758931077)) (lf 130307900154029) (lf 3375485))) (node (node (node (lf 2617368583) (lf 963877533915988008) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 7527136372163099492404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712273) (lf 720952) (lf 1712273) (lf 1712273)) (lf 2097398)) (node (node (lf 918828891648401540) (lf 6715371526736136437776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675319459988) (lf 1130511268542185492) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2056413) (lf 3522845)) (node (node (lf 47830836371475) (lf 7822194193255813709854) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 76974940848136) (lf 12953559213) (lf 12953559213)) (lf 16443547845) (lf 3162451)) (node (node (lf 88255274378863047984037892) (lf 8265096200508301541416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13960265924) (lf 17181032462) (lf 13960265924) (lf 13960265924)) (lf 7449927727) (lf 878288798419763216))) (node (node (node (lf 22541129293831) (lf 1008901980485435427) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594852390) (lf 9298023804341949300790) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158293) (lf 130855172161606) (lf 64327135158293) (lf 64327135158293)) (lf 210014640652350)) (node (node (lf 96217938911367) (lf 6715398548333900709904) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 11141341222) (lf 135802505322663) (lf 135802505322663)) (lf 16980353237) (lf 3326251)) (node (node (lf 118209782145171) (lf 9297969747952281223198) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 666609714423037964) (lf 12953575607) (lf 12953575607)) (lf 16040911047) (lf 3539291)) (node (node (lf 88859811084653856798556166) (lf 9297969755648862617644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 130851816718356) (lf 44535388872717) (lf 44535388872717)) (lf 7852679219) (lf 918841536031588368))))))
set_option maxRecDepth 524288 in
private def p25824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f725d6c3a900a62eb25e2c3a9175b05e41ea44bb80aa12ec5e380550976161c1d4805307aa2f64250818918462eb225dc5870752069403f810d00aa014c0d68d2f1ac234441ea828d07ae12fc26184b9097631cc6388b0b09ea147c6368571035a2f1462c4bc986320e2c0e34bc5838e0e2c2c883190f3a1a9e3d587228977014c2c383a907aa0434697828d0986128403f81890d4e12ec64a8c2317fd1a9e5fd8c23192112ee2b484bb1a2e100c64985ef193112ee25d8d490806308c5fe85ef180512ee6a58c00834b045402b805b034a12ec6098057182a015c1eb8c108977045402d86a718ee016402d86a70976312a3c6c3a703a2014401344bb8d4e043402d8055097634bc5ea44bb8d4e016c02a84bb17a9001615b800489770a3425d4415882a1692002c005000215a42a68bcc8977016c35381a518d231fc0d682e100fe043402981031ac2003400e81870942016c63c83a7161e2c34170807d00a631ec2b484bb08261304640878d18fa156c20a83c908ee16446ad84d08827104c27a44bb874e12ec2348c810f1a31f42ad84150791104e25083a703a6136c20984c50b0a08642c882410f3a158c35183c90ee211dc26846a7834a0b8408a810d00b2015402986a71a6e2f146978bc8978b0b8469b810d1a5e0f5c5e246a78d4e069408a8059179631325e7c55b08360f225e5c059175f0f5c62447b39796163a353c1a5022a01fc086805500fa06245d78bd718d62fdc6428c87051a322c62e81ad05c2014c0e98587043209042b1805116222c4c1d4805307aa358425084bf098612e464784f50f1a322420d83c908ee123c2688c8d0ee60aec2a485fd0c3a1a9c3d94baf834a01fc5d74bcd8b1e07845e5c6ef0f352ebe02a8baf178f0f5c5e94baf80a6161c1d4828d07aa0f5c2618c7118da31cc3c68c6f0bde31d23c6c571000e00142a385950b1e1e6434c878d0c7e14aa3a3c7810e8d2eae2bf83d4834b0694170805700b62eac60982e1034a2eac02b805900a634dc6074bab821a06245d58d2f175d1bbe3de86ee975f01fc02c805b00aa014c5e38be3175e074c10d84830b022f9c69a8be49757014c69b83a900fe043402c805500a6001c0008d2f17962eac5e684830a9634d41dc8bcf0e8615fc34e83d50eda12842684d2f835a041a379c5690a9600140008d2f0b1e02fc3d081df0d571aac37940af832e02ba6a5c4831a6b001c000854b0ad2358a0d2cbdd034a0e2403f805700b2016c02a8053000e00140008d5f1826303c5d983a903a60a3469a8c19183a152c2b4858d0f361a743778743076e0ee420180bf0906120460d81df17da307c604804d0ab20b4c0fc82671a9535962a58d638b1e344c1dc4c23890602f41da4bdd875e01f41f441a5821a069402b8bdd038e148c6114d5b8f3a35663d587709aaf18241564bdd85c2016c0c48d5b0a46147c28d8c8300fe043402c805500a60ea45ee818707aa00742c3810317852f7608684a1098612e405e80531a2235646ab84f517ba358605581029ab32fec6ac8c909abf06b40b98bd51a722f0a6aec57f0b0e0a426adc1a519c304340e341a5837a02c408a8377017602f402a80571ab6357467081a49abb114c6adc05700b2016c0298c77182a31341d4858707aa06242508bf7190a356624183b49aaf35245954d119a222b4a6aac2c90ac2182431c4d5383ca009a0d2c1c512ba069450b4d5186be172c6814d43803a061a370cd430dc1353e2eb82949a9b1ac43734ce187020d7c68185ef073906960d286b78d6e1b823adcce10eb52f766a48bdc9a9709240c981ad01fa304c6078af1004e161c1a285b90556150a6a4c56b1a2d351e2c282189a8b074c10d4d438f9e1e0a6a0c15302ae009a69fc249052934f627e84969a770ea41ea4d398752161c1ea4d3783a6161c10d4d35982e06b45ec4d278b96349a699c35f073934c60de8aa29a43171c6904d2f8ad2345a3abc7cf0ead1b2e3d586ca8f4b1edc3d24d2d8cc619e2695c7bd0e8534a62c382188ecf1f3c3b34d2788a61092692ccfb0f091ac6358875a8e071f0c38146b78d6e1e0c28a476999b61e12357c6af0ed1348e3a387810de1348628084289a3f0d7c68143b5800e00041da8d1d89a21d0c3de876c9a371c643dc86d89a331e1436bc6ad0dae067268bc0070002152c1db8d158b1e344e3a187bd0f3534460c981970205343e38c87b90f89343612482909a171acc3e44d098162169c6814d078f9a1efa682c1d503ae0d12681c24904e1340633183670ba619ea673c36b19cd33fe35886c7023533f639b8cfb8f861b5a67ccce9071d33de0f1836304d51c5e3e1871699eb0eac1d684f499e703540f6827299e3050c309849899df0a846754ced81da3362675c24906c60d12674ccdb0e6d339e14e82f48deb1eec37a4107820e00540844ce58fb21cfe1c786b58d6a1cfa388c6b50e21338e34c878d0a5533863d687d499bf1f54386c7ad0e191c263e78708827304e40134cdd88d2126266dc7c30f8133661b783930352335e39a8cd58f9e1b82669c1a919a31f5c374c7890dd11f363e787cc999f0d8c1364ccd8726332e3e687cf0e6933261a68cc7872602ec39e819f0d671acc36e4cc58176067c661c11b072f1b5c3e186c4872b0e5c18e839499830d340ce4cbf86de069a65ec3ef084132ee2d2833f09e9) (q (ReplayFast.packedGroup 6 0x7440fc41f783a207da0f9c1d103e507d60e881f48427074c10943c9874e0f222d2c6670b4919de33186768ceb198c33a46738cc619ca156c1d7055907c60e881f08373064c0dc467b8cc619ea6bdc35b0cd90c0603a83009a6f01e469b4d018a0234026bcc339066a0c126bbc169004d1be62c286f89a5f049469746f98c0a1952100c56f03961be4100427585960d12137c26f065a09d26bac6510cb935ce01d8c8a99df0e1467746dd8dba0c9c3c4872e8f1f089c3c74d718b3a150a6a3c03b179a344c6454087844e1be4043430183a60c046a346d38da6059a645c39f0a96322a6b4ccfd071911d61d08d68827b181c27a813d08e9316e2488c5a87730e7c1dc4d6f839608023c7c1cb0ade1e3a6b6c10f0105308e03a81d30602308a635c54918d535ae01680849ad312a41e64d6780e634ea2bcc0791a7112f625e85789acb13f424c4d63892206426afc01d02151ca63e78729064d356e09784830076053a5fec4a907422ff26abc36505a92ff6112857b17fa0b9c6884c7f83a631fa24fc6510611126e24d84db093d1db6032876c9a970d7c13546d38da61ccc3ba4d498ca2132a5fec41d07991ef619c828e8d9b1eec366478f85ce08023b6cc95083a021e0e580868e871d0c24187bd0eda13523a7c5950b651bde0978166883b1bdc3a7440f883a103c27a4579896e13d217fc7bd0e86133217dc2fb05fe0d1210cc7bd0f1e14aa044c1d30431021e2bc8bfc8003021c00080889a6b33ec3714d2984a20d125f9cbf30e85345e01884cc9a23072c2bd8200993304140dd810a992b0e842bb84a707991e863a787810f3e162237cc7a10df11bde3c086f6992715f432a853d0bcd13361cf855509020ee2265c4cb09c61332647c46909913236302855f0a85322e24183b88d9f0bbc36747a18e661e842c54be78aee12c41e646bf98d6016c3cf808506171e0435f430986120ccc1854039839200e2367c1cb0d9d0ba60e582e9044e08045f385908d9f15bc030820085bf1eac36742db85be0cac16d4c8986fa1a04641ccd1034d31fe03c8d2898fb05cc28484c898eb31d4533835913ed31d61a78349069627fa638c1d1009207c2637c36f0e4531b605f86a30b6209843e387058f5a1c12635c56d0b1d31a62b181f898b7123427a4c53814a035a627c5e70be9086e1c383890435312e1c2830283bf072401a825b03bd31260e98c238b0a086a60fc3811a7d3076082824b014a09ca60dc3a709ee13e41e44731864e1d043984c1985ea1f4e3e9871d8f721c72607c0a501b1300e0cb80d8980302940814bff83aa092c0134bfd85d208023d8c7ab0f612fee0e985810a852fde37a86b897e71ef435d4be78dea1e623a5c74b0f761ae23b1c7b90ec5182e2a186650c1613d23e0c36d071d1ab63e086ad17cb1e1428943b7873e0eda5eac7bb0e952f4e0e481de8c0f19943034bcf873e152c1db46078c0e13d201cc2b70a9a00e40f04bcd8a96163a5e4c6370ced1ed61f5840681bf05cc28481b881b7036c00680de8e471a64289471f89fa0eec21146f386f203d40d446af88a617ea31ac36d1759189631a86250a851a8e1ac85b10cdd1a761a7869b8a2a1a661c986798f0e1e2439e46478cc613fc315867a8a5312d435786e48983144c242819c8977140433c448f8cc619dc33c86050ab2150a245c01d002e142408144158d76002434e869a87ab16841fa407f80ee01fa1dac51502771a0c084c7cd0f0501fe1d484c30b060f52003c54d03bd00160028057000e016c6094007800a045402b8c1500b2001c0028057181d001e003858703a60ea4002805700aa014c5d98c1d07aa0f5c1468c111a6e085c0028057182e12846118bed00aa2ecc029810d051a0414054801d001a04240da81b300fa090460b84a115e22bbc03f82fb068a0b342f5815b183611dc20183b480ff0c1c26482a108d2056a003c58707520014086805700aa014c5d983d507ae30642508c17182204ec082800d003a001402b807f1832352c5f68569000e1bcc23b84811812307c169815a8277001402b8055176601fc14282890ad22bc457781d31a2e001c3798c23080612046048bed1836307c02682d30ab207dc0fc820304ce0d1409d8d56800b045402d84bb18ee12ec02c805b000a312a209c48b091e13d20d2c50d038d001625d805b00aa2f5402d84bb000a2c3c5868053021a06b40d28d2f02060a2400e818705f20d140868413038e148c64144138736320a0d2c0a9050a0402002c4a10976069403f810d00b606240bc8bf518f2308c6348d2f05120a1414681ad00a6040c6b0800d00b631fc62d8bf5161e2c340e9807d00a631ec0028c2b0ac6104c10c81f503ee161467582c90cb9104e2b18c7f18f615a463c8c5b161e2c3425081d3040e1054209851b098232045e4871f0e461a6435187b50f3a191c294858e882b0e9c23784690a8610541e44007800e00046b24bc785520d125d7c4fd084d2eae319865c8977062425d83a9022a01fc02c8053189a2fcc6278baf0906314469a8c2318a612845d54bad869e0e4a390c6ef0e4112ee2c38bad097604545e38c6b00aa2f5c2c381d300fe043403e80531a6e0864146824100a232146438c8b0ad206b45888b1307520f546b084a1097e12e427a85f50b222f3c3ce84770ee31a8c3b884d097970ebc1f44bc78976) (ReplayFast.packedGroup 6 0x93c14a4e33874e0eac2104e318b8216d42a14e2f9c4238b669285129c571134714ce211c4f349428a46c98d921e2a712c3cf07bd388e27584e509910c860d482638dc2144a12fc2630642097a710c3570176067a70fc59f07e9387604c82409bfb0d2c6fe4e1b865a0ca41028dce8a7b14f431c42978ac207e2149c297066a0a4a70cc5c70841385e231872e9c2b080c1844e139af20a42140c5e1050138461c78e0f99961a02706cda5184d1dfe122877e9c1711c40a04e0986c234b2703c071042538161be86829c070a0438884409b8b050c6e247d38fa61a126a7c0e11a9d1c3e38782809c0315740f9470f8dd21c3a6ffc3770d0137f612282609a1f16c4335461b8c36343a6fdc3eb081137e63448df78c5a19da6fac5d70d0537ce1068c4a9be317142dc85429bdf184c6bd4ded86e21a026f5c3130f8137a61aa861b0cd937360f182a305a9033e1b38dcc8193033c0644de786260e3a064c0c9004d379615082d89bc713942134de199f219b26efc63b02ba0c22674c38f19d219ba6eec4eb084d101639984049bb70fac2024dd982b21262687c3551a1e19b2372c71d0dc9373627d8dcc9baf160410a4dd58f9a1a0a6e9c46d028137461108c509b9f03e414747658dbe1d926e6c68d1b7906ae07a81aa9b970d6c2d3866e9b93078c16b4dc788d2131a6e2c61305b1370e0fe82f29b8301c40134dbf811a09026dec5c91a5936ee3e487550a1d36e62e580d304e135366a6844084ff1c3413f4cd386fa334c3404db587d636d26dbc5e10d05343e68782c29b6b1a0c3ad84409b670ce41364db187020a526d7c6450d0136b614e87289b5336a42034dab86a203140a681a08e231c443ae4da98ea61b6a6d3c63b0d011cce39987c89b4b15840f94da3809a07c26d0c15d0c760c1a68ec203051d1d2e02c857b010a1d2c0ff43b9890600ec68e83b89b3f010c0fa413980de04e25dbc071176d357e0d6806f1abe061a6b5c6f106160016002808499170294091810497e700b46b58bf319151f3e24387ce8f2301c43c84d9d8ade2f32380c7290e020982390c02d0e41366e39a83929b33002c0fb4d978ac6014461e4d95809a158416981f69b2712fc69d4d918ac601441e443d5814e0f526c7c737072135b601580551ad9001600280009b1b00341fa475f8a960ee41db846308121d4c3af4bf7894234ea2bac5750056043c5fb4d8b82b20b626c4c3ef0b49361e15083069b0b15d402c811317ef09f40418bf70395360e2c382169adf01841738d6e9b0315840fb4d7f85420e141834d7d89b213226a2c3631a0534460ac8cdc99cf05b40a041e1807a155c39082b70e921aac0f0472189060ee218dc2b700721c8418d4c3d8112085c0fb8cef03e930362b181f697830cd41384bbf8ac607d25dec54b18791dc623a84a90ee21d325ddc04303e110ae02c82291ad5109621284dd08552ee62e585f4976f0a342c08d448f230a343c84bb18caa11cc306814097531e6c695844b179d017e02f806b181a2ea469c8bb89753303402f809f17762ef45df8573031a2ec403184a908ea1d3416f806b031e2ea45db86f705c20bac044858517812ef65dd809f00d6160404482e1031e06345d48bb100c612a437b82df0e9a11d42b68bbc88eb018c23a4cc58f06144a65dc37f07391c4e3828712992b144c3958784988312a40c68c08981b30346208c2a991b09442a14c6d8f361622620c05f00d634e261ecd730f6f344c2c4405f976a30b40c68433184a1e4c02f8c2f18560f643db8c30981b10cc6164bfd9ab21d325f8cc95094e1d346ac84d297d715fc69d478f80c21e3a5f3c72f0da91d0e3a18d728f6f16443cc86f5031e15bc3db878f181a351c5f547b7988215bc3db4bc98a92163a3cbc0370f2d1f3e2aa83b88f8730bc2558c388f771a9c00447b9814e03623dbcc3d17e231046a38c3e8f271e4c61347b5892e13ac21145938dd6135a2c8c5930a4e16423d6c7990b111eae1f880ae8f2f0ffc5e747958cc2181432f47939862089c61247918b02085a3c4c6cb001104f667a813c85d315bc174478786ae3312043c56f010d1e060328bfc8eff0d64636477d8cce32ea3bdc3a7191907261d08be6800f072400347418cc62f221d9c4490f6907860e481e0873f0e7c1d943cd861a339a0ffc3a10799072e0e581fe8dd71d0437546df8e821b7a364c7410d911cb63c4872c8eab1e243c347338f121d5214fc733053d1a8639986a08d531ccc35447278e661c9a360c7330d811c563c087148d4b1e0435247738f021dca368c7810da11d4e3d687528df71eb437d46c78f5a1b1a38cc7b90e311cae3e1872a8dff1f0c37f47518f861d42397c7cf0e5d1c6e3e7871a8dfb1eac37e42478f6e091a233c7bb08cd1a5e3dd86968a571e5c29547798f2a14aa3bbc7930a551d863c8852a89af1dfc26b475f8ef6135a397c77709ad1cb63be84d68e571de426b44678ebe119a38ac76108cd0c9e39783268e271cb419346ff8e560c9a14fc715053d1bf6389829e848f1bf412346a18dfe091a004c6a100111a7e34f80088d2f1a5c00446a58d4a0022354c6a9001131a60328d108437074c10d455383a231a20efc55303bd037e0c980de87ab0eac1ea44bb8cc612ea01cc22d007105060ca81408c231994308421783a6085a10ac1d304290fd61d583f483f3))) (q (q (ReplayFast.packedGroup 6 0x1a023a4c3851a391d1e1f584d68de3136427186ef8c663762376c171070e0c0a367c62d0ce91afe19c832b03c609b235dc291052a02946e046ab86c6078c6d98dc88cef0cd419485758b9609c22abc071189113362e984ba883b0d6c20cc0bd033d0ede024826903f10cee206841b09e908ee2ac8034840300c42a586be83bf152c3db8d16821711d420e8d6e80ab0c2c3cf8590805306540cb802880a70b9c100403d8c5619da003c007156e1e043a58b1d011e00146018053083e00f2029c19704d2035a01ecafd161200f40858b1d032e036406b83f704aa09a457e8557076e348c5e9402f82463002003c007163100a60e88049004d001e19d80070016012c023810b16122b640148ad300aa2fcc58a40298246064c6004007805e00a41d4833b02162c742a880070832077c02985750105014e0ca819700a6016401381d115f5077e19d802f000e106401483a90aa201f408581d904761aac041805503bd106658e8197021a035c20c8d230999077e0ef80828d572c742bac6bb1a5613320efc195032e014c02c802715a2048c3f0400780520ea42a8802f0676042c0cb80dd1806095408681df000e1bc4185808300b201540918ad083bf2c740cb80dd04d22bf2017c33b005e2c72014c33b02162c740cb8b0d00b615b4014802f01061aec1858d2b0dde1e7c20c84cd01ba077c2c644cd87ee107c5e78b088833042c58e825504d2001c57e402f832e00ba014c05b163a065c0868419005200c406c841f16111066086810b163a065c20c80d901ae0fdc20f825504d22c245e78afd0e921aac0034419821a15b4058810b009601240ef8b0915fa106406d8255000e1bb43788bd50e8e07fc1db83eb08961d7a20cc04b161215b40858b1d08322c445d48bcc805f00a4018802f16122bf420f826901b90cee002857500e22bfc2ba84cd0d9e0014037810b161a2bbc19d8b148aeb13342ba8b0c8d9f00ac561457595a626bc58e44cd800a01cc03c805302162c7426685eb16422bfc569857515851336002807300f201dc00c810b163a2bfc5698b1915862bbc588856f005636146b68b210d761ae4185859d0afe34ac37a879f0f2e1b3c5848b290ef62f24592410b963a087408584cd10ea1e2400280790216133410e88750f1200140388b0d15a626be21d8433164217ac5884875963208bc57e410b82162ada3c4c0490aba09a40fa4781824e022c002410b82161d2e005803f0009042e58c810b15fe089c582410b832a065c0e9806b0216009c00283a9024e0f7c20c8c028e430f2c1f2456b867e0cbc0cb80d901b601241364551832a065c0e98079004d14ce03983e689e71624689879689df0d6c33744e980f2360a270c193038d133657f82291631053e3c4814e867712a43a54069800a0cfc274833709de2b0c2668ad3021e2adc034806b00da2bbc1478b0d162a131c2548aff15de0cdc19d8193160a0c0c173898701d628da266c06700e601c40378ab7161a2bfc5778b150f022c120f0c1790ca20c1a085c195032e0e9c0228026809f06241834041809a38da01bc05b03fd00d62ce8bfa800b00dc5618b19162a2c1401a8ab7005608c400286bb061634ac377879f00820e9c1d48b09161a15b45e6404180822c242a584cd1b3a2f342708b2515fe159c2b48b290ab218140e98d71164101060ca81970f1a013c57e80270a9a074c2c7856f15fd00d658c8b15160a2b0c19f832f008207440e9826b15fa2bfc11c80350a9a08b42b7858f108a1e6c3cc80c51a56042c1db8b0d07b22c22020cb19162a2c140208195032e009c1d383a916122c342a5818f031a2b6457784a907710106022804300822c2457e8ad9045a0782270c56b0b1d077e2a5854d1612014457e404f80a2013c57e803915b1072e11280848217074c57f80650af6074457e819503261bd45ea847503fe2bbc250818705c22c1410f8c68806f00dc58e8ac302162c240228ab700a22bf401481cb1ad6077a0e5c22b1609042e5618b1d006e00a42a8810b04b62bf4021804d156e2b6458a87210e921b0405d80050102087402d805900ae2c3457f8aef1a720f3c0bc80888217138427983af08522b0c58e8403006e0cbc19f82710396013456c83af09c213bc0858b148397138427983af08522b0c58e8403006e0cbc19f827103962adc57e8403160a08ac12089ae83972bf40208ad903960adc58241cb865e0cec16a89f88217125c2418a12806f0cbc19f827109e60654270819703262c74561803715fa096c2998429074e009c0e9881515fe21d410e8e4503be2c34376857b00ca1bd40e58277021603d4569487583a62bfc4228223163114ce57e825b032a065c723840108062c4458483a7004e074c57f83dd156e08ec1108844806f2b0c58e832f067e09c4279819509c2065c0e8878d0a66009c2148b09043a0ea42018551006e2c3443a80bb0ffe0edc04e8749156e1b047214533832a065c0fa81d10a66009a724c36f0721391e0ca819710e621d40134e4587b208ea721c05b01051d0627f83650e81365e2c380791b2d390610282071a7538fe062819e9c7b05640c84e3b832201341204e398b6e170c2a147398a1219440c184c88e3b1c7439c45a18cce168427a4cbd83aa074c14743bf88a60efc1f4462588a6171c28084690776389424a8cbd0c4938de16982969c6b) (ReplayFast.packedGroup 6 0xb547818aa306fe1e044d48ef514b203ac669863b009d3c360c782d49a631e044d48f0315462a3c1ba86931a613c2e3328e629e131b9417b4d319352078c7818aa306c60e74199833507020b5467b8a59028602c472686e319f6066a3c0cf031a6116e658c85b90f013c1e12082391e0b01ac6244f0387160b72780ccd11c093bfe242866c99d70e246754b198b8a2c62141c5e105053bf63288183060d3bee1c987350f9a36da77cc4010cdd1eb631f864319c61eb277bc18d098d0a0e0778282964b0a8475c8cef0cca2c9277ac1e3040608e276ec7370c693b6676c8a8e9adb0d3c33642dd9ada0b74767834d06e20e4c76e87369d9f0d94762c68709753af631d8acc9adb0b74632c5c90d0e1b3a36bc6d70e6d315e5ce810f17bd2ea669a8e4c97030d346b64b25854233bc1c28667177d230e23e8b8085bb3b3c16e83711992288a35dc63302b20b6a16ececf118a230c086836317520b747678a8f069a23144618371021a1aec2d385cb0b72001c557841919f61cdc1c6831113ce3aa41038b248d772a3c1248363118a230c1368d0303c607b44f3831109c22c1c76281c7156a0e243228ceb18ca0a9435d8be18afa1952592c5c51be2188c59242dd86c63b3c46288c3021a0b745d4c2a11d792dde31d85d70d090b761a6837107263b3c54782dd069a1cdc67d8419155e172c0cf80b118ae2a3c4f383111db22ea45f0810f16ed315e0f1826e97532a3c4f38ed90622376462b42dd9d9e29641a6837107261cd439b873b19aa1f3467d86fb1c9a2bfc5d4841913522ad455781730b96064403e82dd0cae31f42658e2309b60f64771842885bb0b6c16e81d913ce3b6418882329de705c40e34ef18b9609ba5f0cbe11c0e315a777c34d06da3bb674384189dd734d420c4ee99caa16141484ee79a6a3722772c1e905b53b7667d8edc9dc702c40cf4ee19cf61cd276fc2030dd92b4e1a68ad29dbb0d3420c8e21142d12ee2e384ba9db70d3420c4ed993ce07f452c4ed78712071a76ac34f19d92bee63f84ca82ef05dc1e884ca8f8f1f1c57d4ed38e6a33546e446bb86660ce435d4da1959a36840d34ed189b613ac2144ecf86e23b361a783930e6e336c6f78371069e0e4c39a87cd0d023b2e31d865c9d931bb40e34ec783ae399275eceb91d7a071a75ac3711d69353e7028d4f03513b1658381c707123a8c73780de9d8702c4760c66f1a161f3a75fc4d91bc53af60c9838702e20c1c5948ebb8cce09341a24eb986c607bc31882d69d6f392c0d44eb58f7e1f2c759c8750e7d35de1a78e8282df05bc6bb4eb19d0e067267fc1ef0c620b6a373ccff0dcd05a60b48dd29d5f058c756c38d1d57335c0d34ea983c608e2753c0b1175d1ea62cc86a10f5216ca752c32504f20bca751c195054633aa750c35b1d320672737c0ff1cdd3a7e0f6815505b53a765e88e07188d3a6e075837903513a666858d7a9bfb37f474bc7050db53a5622985cb0be13a4e20c8a829d2310645254e8f88a62ee2746c1ed181d3a2e1b185c503de09ca744cacb0dc53a1e67e83929d0b13f42104e8399aa366a740c3bb084939fe577849a9cfb118c3a34e7b99aa1bca73cce7906722b2a73ccd7104e139de1508aca9ceb090c1a24e7383fa0c4462343bd877a37ea646c339065a0cfc6464e7186720cb416b4e6f81fa009a736c151004d39ae15286109cd30b5c16c804d03e9399e3378d399a721f2a732c2a3004d398e1b18ceb1a0a0a942a14e61831206e2687c4fd0776343c24a470f8de60de43874e5f8b6202fc35187c70ea636ca71fc3590b6219bc3e486b31c7d397669d83e69cab0a4472a82949cb7012c1f44c8d9a0a32341a24e598092314a72bc36b1ad9395603880889ca733f41ca4e51854a0d12727c3a707520f7a726c0eb0351392e07780ed12e5391e20c89d89c8b07bc1374533983a14cc0338c1c9c87012c1e44e378ab637ee1f483df00da34ea6ecc06b042510861dd84209b9303b40d44dc58406370604f823e9b67112c6fd4daf8c261972130c5b104c136761268d8899f30dac67c4d859af6360e0a18613093535c605887ce9adf0dbc0d44d6d87221cdc6b5ccfb083134e635a83929a4709342d24d1d85421bb2689c163034d0b761b181e30d7e0b72687c4eb084133a60a1849a98d3056424d4c0399f638820f5c1eb04812fce1508bd382e20c1a2b2c3bd0ac92f3e1dd849a977f150c594820f06092ea60a1819c9653192c3278542964b2c24199878084c302fc1304b218af617ca58ec09f03c6090258cc36303de2c56124826c8af7178c2f28542821715ec0854b11869e33a20e5c05903952c362248dfa96130d8c6e44715874a1c52233c3a508cd0a7e0e7829e8dfb073c37e46a1839a1a82123c1cd048d2c161ab8e3e95ff0ddc6d746cf86ca1b3a3e7c35b033d00ee01d87ce95fb15fc6c94afb86b2343a0e4c06303910ede2ae83b68aa30ea42a84aef80a22efa2a9c0510aa52b661be8cd50f9a2b340d3863b02ba1322569c39119fa38fa568c7cb0d6a18d2566c37d0d012b2e1ad8cfb19b606746e28d7a9587080c6254ab78c96193c71c4a1389f2115c29249af86960e3243accd50f9a069c3dbc2eb0d011e063bd85430cca0a9467546bb85461aea3bdc2070bca34323afcacd159613d2294c529034d053e0508033029d1d2e28981098212)) (q (ReplayFast.packedGroup 6 0xaf46bd4f5f8c5e19827aec353029a067230dc14d0c3534261ad8cfb19b634227adc1db171a31c46134d4f86fa353a689c3751a2534263e78d090cdd3d6631d8dec9eaf01446064f558db21c6415f4f5399f6336c0ce86e5857635ea17ac16305ea1b940d34de1869e37827a8cf5114ba0c4c53e4f51861e0c445324f4f817a2da268dc38107390b0e68d82c29e9b18bc2a14b6986b62da43e74f4b84e209b40248d809e93007c00880d89e8f0eb41d384949e8b012402382d49e873c2c39a4ba9971a2ea45e8404f809e1a1c0278f418c5a198279fc0bb17393cf616c804d05ad3cee5c582e7170939a673486749e73008400980d690eb0ddc43a86d49e6f0df40d34f3586ca18dc27f867a9e670df443a42dd831e0b72798c37d0351127627e842909d6127216ec2dd00860b52797c36b07193cb62eb80e105253c5e2348e5f877634f2728ce5f1529392e67286829b4f07540e9829097a7318c613825b17190e5e0818cbc85bb0b5478b81f4809f394408682dd1546013c5078e211c96071c6d38389054205c4183863b0dda083c10686df0f961b543e680bb116e34ec6f7839701c22f4c19682951e57175c33e439781760e5c3c38f2980fa111c1f34da79ca20b7453e8f291b4d39861bb86450d092f4e0c98bd305b2139c7304da7809e0b745078e210daa1f3432e83771b4d3ca6728804f05ba283c74c8aa29e4f0a843188623177d34a63338d289e4311a427e83bb09293c7e22385f4830306040bd802680eb2d8403a828e9ca30d747888e4a85db0ddc56682ed034d37566ea86d4972319947284b61852a0a3c2c08088821f3c845b0810f02262e4278ec47109e93c666658efd86960e4a45bc3871df922d645a88b7004d36861be8cd50f9a368278bc2d50ac20b6214fc29f0a55380e1bd80ef0bc2112c1f58e02864f1ba41934f1584b21bfa734c2d70aba39a2789c0bf0b62097a786c7d70d0939d628085c70cf52f4e73a8bd29e171f345664ee582aa3b92781c37107252f4e1ab82d705b207640a18bd29b6f0dec6db4bd397a60662663c34d06e2331a725ce4b009e0b745078e210daa1c245078a431e030914140c37b01de0a02761c509030606e273dce7b0da9392e0de8e4a9d6f1acc3eb4e998c263a6220ac41501093a6674c8e209c970d74787810d020e392c1cc8bde97a73a5c12e4b6b845a31425b4c6df17a52d8e5b48b63045a2daa749c3751dcd3a4627684df092d393636a837b19aa3932744c44b1cd514a623185289cd703bc08d4b7996f237466188dd116e52de65bc8229045e3092703c5e1089636d26f9c1751be534c619c82c904d92ea60878b6c96eb2dd462a822118752de65b2822316cd012e1e48d91009609aa584c3810e1b1a3c1ce45b986c607b478545758d1e17242f9404f98ca013a0cdc0bd0335013e2dc804f07020e2467041af8bae3812027c5b90666013c1b181af03c62c2416a82ef8e1a1b7c3e58dee835f0bbc7818a43035e07ec2dc804f0aea0e1c53e8dd91e2d1c360a1867f86b606720d7c2ef1e0616e42ba838714fa06bc0d98b79148515d667082ef8b720ccc1b182ef03c60b540c7824085df16e41bf82ef03f6013c1b18e071bb20dfc1c18369066a34c47258f1f12a22ea438642ef8b720ccc1b1867f0b720e0c1bf8369066a013c1b182ef1472262472686e319f60d6c3e785751d2534c64b98d310daa335475b4e4788de19243118e6a9a630d6c3e785751d211c361ad87cf1c8e15d6058857485df16e41c183690666013c1b18d310b720e6462a85b907060da4199804f06c607f44b9870d15960bbc7934d31937e25447448e4c8cff078c78682368b733c746708f1d1e062294454867f03262c940c98f1d1e063b0c45288a90cfe09240278a7d0b7234c463f8e550b0a3c543e68aff153e05cc2654ec39e3a04340e38f031e3a22a4452867f1a1a064c6984c8386fa320c70245b984920d8c0f1826d0b4e001c2dc4ec183220b4c32e4d1d86fa3c0266fc2a10605315e0588f1297af0d6c7604bd38f9619aa5d9cc5716e91afe3df87cd15fd19fe7818f1d176619fc0f186bf048119fe0868f1917ae071c1508a4303f62f4c03a83070c7619fa5e9c2a1042e16145e94bd79486274c70380ef1d852ece7818f1d176629f40868d1d038d2ece5d981e3046e1afe0f1804f06c6063c35f82d497673c0c78e8a431e06274c0fe837319bd2de60778bb296c32d845bc811517ad3b0e5b08ec317a13c9e37181a69e4b2ae4791cb0704622c6a78ccdd900d60a8478c4f2196c22d7c0888b6e9e3f2d8474e8ec384622f6a35fc35b06721afc67b85a71d853c561ad83630daa1efc0ce87cf1bde19bc0a180b105b2169c19c82709787057478a4bb397a22ecc1738bc29e3b0d8c78743978f9e0e5c08b4f1b86fa2bfc0b18c82858f0b1c1a24f19842e16140c683068cff0dec33f4f1786b60dcc141867f0e16191467d8a9f033a05cc78ac143032119fe2f0867e99bf0a0c66f8db69e271acc3e7470d8d022b2c3e8467f8cfe1f5438682829e1700fc135404f9e062a8c1b1804f0f030dfc787404f8f0226a40278f0315460d8c7858f1187023c3e349839c9e0309241478d0d01c2175c78081a89e17296476c80eb0d2631547038bde9deb0a54147858100d60222698cb190bc61794785857a809f078c1b18d310542) (ReplayFast.packedGroup 6 0x42060c68af6a0ff41fc11a9080a10715fc2f3508196021bd4583878f031a2bc283fc21d0f32164458d507d8afe2c8a83dc6670cca07441d385630a8541e62a7848107fa0e7a2a4c54b0a922cfa83bc01507e93c361bd86f30bc21ba4786507586de1a6a7ffc0ed089a3ffa6fcc36509f637e2839c7370e7a41c667d8cdb0eaa41be2608d7aa0db0fbc2134c55843e3152835c14306e20d3c7585069899e144a707c3711c1e405a833ccfb0cfd400e8018deca0cb13dc24a44dd89d6137424a5063831e126a830c4fd0929417e0358216a0bb3494288505b89ee337282cc6930cc134d669a81a69f273e4c1ca5057869e14543c187850f9a336c6f6866d20ab18ec6d750538542362a828c68b1c11413e2e3904aa09b0d8434784ba9f9f1a2c7e74e1186e23842825c6871c0116ee2dd8d88a03f0d4c0ce4d9986f61d2a10ac215042614b46cc41f383e207cc005852d01113f9e1a6901e95fb0d9c7f3416982a605a203bc07715f90cfe19f80070b4e0cbc1384e3b812a38ea824c3771461339e1a68ce69f6706547d9413b8276144a823c3590cd941161ab819ea08705e46a44e7f82b218cc73f86baa03f0d5c80f5041802a002c06e4ce79ad2067a626c15119cd2dbe5b78221189940fe2af83c8a07b1a8c478503b94623c6c5205039802a002c06b50378b0e150a81aca53099e295a819ca9d099e2a82818c37d0769390e20f8e42a05f094c2d24c9199222dc41188c5ea05b0d3434d502b89d6137424c502986ae0672801d0030fad409e0848514a04b0ccc19482d6a0470dc434d501983a24062746c36304da3a34138502186e20ed280fc35b142140762e48f349a630d8c0f68e9f1a620b5280dc34d033d40660ea826ca02f0d3c7814ce788e2339a80ac6b31609335e66b8efca0270dc469c4d3186c634c2808c34d1c91403e80788c8a00f0744803500f960a234a806c98d160a256a068c0d1004d14fe29a853f0ba9402e2ae8d9e99cf0a8c673500986de0e4a736c0471cd9401e0e98236a00b33ec5824e438ab6390a131c263034d374605d80c511a52d8e6e88231044e2d8a628c1ad032108a61148c4718a208c45b3422984522dcc1138b6c845308a41128c609e770a8c0a8814099bf3cec5c6406f80de01c466f4e659a0a39941a250038eaa1452800c6131a730d3c69c8d6c9fff0dbc7fec5150dc206a2179c36b05e53fee4a2831112d11dfe3bf895a9ff30db431a8efd12c9370e1b98dc29fef0dbc1904ff586960d3c47d4fed81323fb27a6cd351a25005e00b800b02b518863108f4c9f0b2c1467e8efc9c0313fc7c24c7195de380463884249fe7076c61d4ff1829a3d547ae4fb986b633ec66d87cf0cde02c47dc4fef9a0e19ba0bac175041a0c227f2c3131fc93fb6105823e9af3080c6bc87489fd70d2466c4f519ea2272c4e3830d13a53e9e7d38a769fd336040fb855d0ce93b0e0068ec29fcf173c31486749fcb076c6134fe397162d7c1148b949fc307a404a82368c1b183415642f5853a0dd417a444181de11027efc1db13a53f762ac86389fb705ac7bf4ce599ca2bfa7bdc6331b151aa60b186a885673dec15981a09fb30dc47764f6f870a3dba7ebcda51c0231c42a98da309393f566d28e010ce93f4e1b0837f0e193f4614e82c29f9f0d8401e4fcd84fa31527e5c349069627f27e4ca2d061a28e23bec5a10ef93f1e1a7866e9f8719247e14fc58c9219346f84fc38c9a38e2305c5830c153f0612283510dfd11062f084408cd70d543354ced869a33b2266c36709993efe14e836b1e5e1c741794eeb9dd637221cbc01f00320e5a7dec36706890af615e819c85870d4c1618f5c8203007c00c81009f77007400b81049d273a4c20c4fb98b4e09ba6d6c3731b591b761b9829d0db93ede76983909f6b17247a586749edb0e041af8f6c860b0aa418242c1853a0b02725c203070a34323e9c3711c950bde1bb87d305ed3ece33282ab06893ec67d186829f5f007400780d89a9f33543e68d4e9f5b0d341c94eed869a3bb27d5c62b1a012b0e0ce8d7b02862b0a7d4ccfb1eb93e9e1868a8e9ecb35ec31d8f649a173d746858de89f0333ec7c04fa386b63e8a7d2c1e5012a09027d1c7d10fb21cfe7a9873e9f430d4c1c94f9f83a2074c11c4f9d8ca2197a01ec4ff007911061f5844b08810b0e0a682c29f37079406a826e9f3300fc06c4f97854e0c1a7cac7bf0daa0d4c0ce82b51af53e4e7b887349f23171c3394f8f8c8a0f327c6c509191d3ce612c87289a430e9c1d58f391a41173628085cc852f08e414b823e9f1718ac32d45cd8b9a18a43394f899eba286a7c3c62b0cc13e1631586729d87002c0824713870e3b0a159c2b705661c4c12e4f7b86a23dea7c1c38504063e0c37487d7159a381431d85d71c253e0e1be8f31034e03840ae870b8e161d22561c61319b91c2e19c8ac285031c2c1404f818e6e3c0a7a9c35b1ea53dfe1538ac29efb184c3304f7b8daa1b6c394870505610a5e021829685630c94158825c8d530ddc3228c1915fd05260a281490d513de61be8dc89eef08341474f75854e0d127b9c18f07d13dc666a8f309eb702ec7ad4f6f99aa1f346d083391a9d3db61248d090fa21b8c6a74f6b86fa3b9a7b4c65102f2127c27484ca9d03114c7404f679cbe13ac38f4f658c26196a7b1c04303213d860ce8c43057b)))) (q (q (ReplayFast.packedGroup 6 0x145408583a70f0a0ba4211410b9c9e1204085835b004a006c00983a70042021c10083b90f0a145422f88b510160fac20c80bd1b51080604382011c9e1204085835b117a22c428a878508be33ec20c880488530ea41d3809f07c90806727845308ee10a4240810b0cd20e9c28182010a2a1e1467d8cdb0cfe35ec2428b39166e33d2214ce4f0902136410085150f061e1467d8cdb0cfe35ec214847f090a1cbc1d483a7195a329c21b85ed195510a61d583a70902136410085150f0a336c27785a719f61f3c05884290772393c45880bd08be2012100ce4f0902042c1d383ad08be10ec68588bd04023d1a211c3b91161042e21185230a3e042a211c3a719522cd45998422839711440e54481888e393a23ac3710721072e27c81ca8877202c027888c884714742908cf487fb0d6c67d8cdb1df21f3a1dcccfb19b6361433f439f81360f8217fc20109290ba667d8cdb0cfe121c6bd41df874e0eb427b81df04030bbc24b41f782863a820efc3a7075a41920e5c3ab074e38cc21185a7039302c45eb41218902120c750410b874e2d0c5a2851b19e9021e2298e4e807f00fc72d4083992e12c460b406d8c6e414a02acc87045a317201dc051006e15446cb403780aa2c4c01b803b1eae01b4319808280db00ec036808388a63642036c03700763d5c198833d1b15015601d85630106199c1d3866517f62c8c01d805507b201b2041c03b00aa0f640438b17007601541ec907b0afa2c6c5878b071602072459540559572015401d907b0106161c587408396360154587803b0ac60e9c33384f10686139c26f81d10c162c1c580805905d22caa02acb1b1572042c01b805b1e460154090808300560802090c10b006e0454100410b82162ae40e58b0f006e00ec57785a706820cc41388475006e00ec7ab8051074e0cf427681d10241072e1ec803a8243019c09080a518021e340b78e6d02810726113876c8217169c223803b20f63ca42bf85f4810f2c8c036c431161d00ee01d807d03bd00ee2a4806d16362ae401d8b1f0752199c33281d10aba41f42a1403b961615a404380370a9616243cd8d2b0f2e07246b9803b0772365408541c9806e13c427384df09da0ff201dc569010e152c2c4879b1a5600ec240839f031e07da036c3a9010e199c33281d10392077c0368b3b16ae15fc2a1856116b22d3c83c87450d9606340c78af715c22cc415d8d5a80db2c2c0e5806d03a210ec2b0803718fe161c6ba8d3a8397021c1d486670cca0744591857f0a861584580856f164e2c5c0e5907883bf021c22383e8839734ac2aa41c9810e175c2d38f1e810f2c6c58981cb010e2cf42f68b44810f072c58981df010e0bfc1ed81c91575077e0e58b1303be021c17fcabf168d077e1d481cb1626199c33281d103be159c2a1856100fa3c9417f41df80fa3c9425185471a2a0ea4333866503a22c8c58b857f1a2e150c2b08b2683972c4c25185470ad2149c2a48b0b15722c1c79280310b1e1634695879f06162c5c0ef8d7303962c9c01b81d10ac23654279458f8ad215562a38c6c8a93021c5874527810e0f6c58744f388762b5a251cb1f0bde2cb223ac43315a90ffe2a584f287fb2d443c4875e877300dc5ad8789159d08065628789163d07de01b83fd07fe042e57187891581021e01b86650cc62c5c29383b90ada07dc2b08d951d2218e4157810b0a962f346a3879d15ba1a9c0438ae90cae2baa043c3cb0742199c33284e709da18ec2538087098a217c42e8ad717f62b942ec87ad062d042e0fb85610cca2c5c01b8d95077215b429383cb0cce139c27681d115be2cbc10084c715ea018c25484750216217c3a68b030a860b7c2c286f705d62d02100c18d0e4107de1dc856d0a4e2c5c1e5854903ee2cfc2c7879917aa11d457a8201090a2b7c0c583e484032cfc27684df092a00dc198833d07ca062c56f8555165d07de1dc8527162e08042b681f70902120c55e8ae703162f3457c879917aa11d20fbc3b90a922c5c27684df092a15b429383cb006e0cc4331833d10b227841f280430946062c16c81f7138a15743b88d4715cd1dc62b683a118d6185c3cd87991a8e338c695908d15c5128e2b683cb09ce13b426389dd094e12a42518af917921e6c3308d2b073e0fac39587d11bda1a4c4e743b98a4e2c5c1e5803709ce137c2768b3b077212545ac848107ca1dc40c584c715ee12a44ee477196622d64198833d15c2155616c82bb13890ee658b83cb006e36541dc83e48a4f3c9401b85551b2a2c2c56d8037162e15546ca83b90ada2ef21dccb3b15c2120c0c68af709521dc429383b88aab2c5c3d08b3b16b242042aa84a90772063c57047a1964e1e845768b170ada2bc41138b0695e32c0c240877095db1e840c68aed044e2bca3d0c5490cba15b458b803706021e8423a8af08f4315b43d04b49886e1cba043c065010d2afe2f68b48806f00dc5878abf2112422c10e81d10876158458d82ff80622c9c2c88b1705fe1e6a55fcb0b006e422c0e88563161e10ee3338665075240da0e4c5ed157d00de83f8ab9163608742c8908b210a41ec2c2820b040e199c3328563074e2fec2b6879917aa00dc2508b2b1646072421d8af11abe2b52842d085161542362d4839ea11741fc11f4b4d8a462d32844d07f1571421e1d4860aa10b0874100458b8a8e162a83fd07f1635) (q (ReplayFast.packedGroup 6 0x2fb42548bf48b770dbc1a68ccc84a309442dd411987d6112c36387530d620464203843f00fa0ebc39046e19ef21b843ef417d88e205f4264442d885a10c439587d10cf922f61a78e668a1f092469f828f1a06143c13546d7869a1b5c1ca48b599f6336c56148b18286419a457ccfb19b619fc678866c8a3f053428f4047812e023c0134013814a011c00948a98c6e337229cc3650c5a39a229bc537054214e429688289143394c710448f8afa34b42ce848e913f181c209863891330d3c804488d8fa21f5c67d86e90352053e33f814f0f9d220e34885f8867b0cf43318331006e0b5431c41398b3e029c1fa4013802604e2440c0131d8d21ee0098e648c43004c3104181802606020b7c01302dd21c60098fc290d3004c7e2486380263c9a42fc0131cdd21760098e6290b3004c646484380262c9241ec013156d00d600980348477004c11d4831802637c2414c013177d15ee009857a9033004c590481180262ca2405c0131a8120160098e308c4b004c31247ff802638e2064c01301911fe60098bfe8f67004c5fd448f8026123a2a1c0130a85009e00980268a9b15345f48433195d1536218843517c500e62a687b300711fae6838acc8fcf016c5f8421780d614b410b47df889a14523d0c34d0f333a1c0cf4793802609c413680a51aa501be009838504920a846778ea3032e0cfc7a2802700de3dda3afc339065a0b522c6c05115de3514606425f83b6097a068c01301960342287c0130aba00d2014c01300520012251cf5d12bd04a61a68722803736dc66886f28027128c009801b0252071a202c3491bcd0ee621c872e87570d34090c44d0d35004e00981bf02420dc41dc878b0d6a3eb21d3c3711f59004e0948012836f118c28787830f9a1d9c33e8b490965004e00d87f90756101433184a302420e9c28a81c70f061e140c987cd19f63884438801319ea06d40db8db71a7e21ea1d3c01b088e113c1d38898880b006c202456f86e21a9a29dc5130cf20e52293c6511c2900961a78c6e80432f7c7e68c9e8037006c0e0853b037a149c2b7858d1d361ba43eb8db68037070401283ab003600843cc8c1e8a7700941d585748853117c2fc40258382393c22381c5024210a401288110fce34843af87fe885310a40e28121037a38ac40c44299c9e111c0e281210a2a1e1467d878319aa10a40e08e9b0f420e0466a8f3101c20eac29d801b1a9e0a4c19c8da10111088e3c98223043e2daa3d6c6930cbd1e863f58e2110d11e660de81028d5b1ab4337476d86821db23a6cb6f18591bde01b826a8447311c1118c6087570eac25181208757175c3cc90210bae0eac3cc87a10dee1eb444c83b50a2a0c743a647ada0421fe237bc7990756175c37b47a18f32175c0e081bb204240c4414479982520eac22684490ffd1bde0de81c10ded1d161bb83b48903076c5c343ab89020e9c2f683aa890312042eb8025076a1d141be81bd0a4d1e5e7f78e048247048c002478d86de3bf23c4c0e10ee302c4095476d806e09b23b2c3651bed1d7e7138b048e9b35ac3c24745a04222ba387c03706820cc413646f7876a145418e837d0f0a1f7c6b588308d970dbc7d646a7869e1c8a305c35d073914a60b185288b1f0d3483a458d804a220a2b7c0251021155633c839087570eac2668d208a97112428a454981de1e1a293c0251085148e01b8c3c8a430e1c5f9451d86ce172433a43f986ce36f21d5c459074f14041d5412182420fe428e862b117a10a443183a706a63d744548cfb06e20c4c6c7451f9eba1d94244451d87f21466343866089e3091407a870e887713fc1d6c68f0b9238221d3c519118a0d8421d8881075a22341a983a7033a1b5466a8693073a0e0c41e8e9b09e1146633483f888770fe41b0843b1a35145e2e48b148877009434788c4875b0abc21d43a787f2050c1d388bd029a04821d3c3a7075a13fc24b451186fe0c0a279c3710e9513c60e0880a8877070421d44ed8f0a336c6f444df86260e52211c3111e5d0ea62278514840318cc634408787d61caa009c4a311520ea400983a700420f941ef8087088e117c44c87f901b20fac05e842309fe0804457442389b2128c45483a9075a227c26f84cf0845137e1d3851117421e0c0c788c30e5d12c636f874687570eac1d38e1889470ea41d3845b07bd121e31c86608107020c63c44239dee2282202c025115d0fe601288c4873f07340e786fe85ff0d7478842e98a2e077e3c181cb8f9a36da085c40509dd00961008025021622f46858121825210ea085c10b07520e9c22e839e8217072c012810b0902004c01080d903be0ba409088b1100a02f422d852117490ba628f8521196d077e009802103960364085848105fe0ba409086e303be0fe43ff8423090e33d42838f791061121e5a5852316a5108e5a68b5487f3042c20183f909de1efc3e486b30cfe0f8623e872e85ff004c01081cb01b2009424088b1100a02f422d8ac7174a2b2428e8cf483bf0eac1d6875f174614645d3402583be0bfc100812910160ea4012801b00260e9c01084fd116a107436f83e50f9635ec309906282530f841d483a702520f7a1f0c3a9074e117c1f042ff874e0eb417f4201890214542118201074e1e1467d8cdb0f9e13bc05885a7086f114c212442382160ee43c28cfb19b61f3c20184ee8773120428a42018902) (ReplayFast.packedGroup 6 0xaf61868fbe844f0d4c15e4053844e014a354c38510c50c7e0aa8d3085630c7c158426186b20982141c37b050518e61b98ea486830d0442c4611855218422aacf6f0e69145e2aa851281af0d9c06b42b781a63bc2139c6631f79088631c8e48843f0a7435440d78b924062011c34d029a3ac200fc3670a2d00461a68eb0800b00141b3810d03aa07442e482730d0e224a002c10d0022007c06b82210d0e087c002850100460adc02785c70ce6413c309888b117618dc3ed8894856f1134110834d2045088611082b685730dc41d542b780462294715886e843f087c110d04d0009087e0118ce080330d4c20c40059f3e00140c7801904421f040e981d1170e2e2c10f8b8c844307444228857109602fc5c38b7d056e2e3200cc1d703a2355a002cf9f0042006400280230cc6074c0ea81d1102a1f045be8b8704422184429884510ae113c3c380e1103a0ca41b2828f1096211c15b82b8903b34141b4881e902b205440e481f90c2214c422834b0d3520767cf81d303122074427884510ae02fc66f481d8f82088240ac021004604340e981d71d91203639a8fac804737e4011461b8326198c30d480186b60e4c7588d390d361cdc83981430c2633ec66d885b09361f3c1dd8ef910ad14ae30c86170a551fee1ad87f586220e423f8c5130fdb12ac56647e9869a0dbc3f1d07307251f6e0e981d70dd91a2601181d303a23e7c11181d10d1221923e0c0bb017a21ca3a6c34d1d05147e231851e8d13404c309906b05b5095e39a87370e5233ec12b90448c731cd466a87cd070514fe3488a128a6b0c34210c34f19f219b21cdc4cf0e450e661a682d487073cc47968e0486ff1b5458242d58722339c39a873d016233543aa81a90a2a0384223812a85730db456940fb83a607541c480fa83ef1cd477e41279e860e52010c12700420ca40eb81d105ae0b54316861303a63e7c11181f710c9096e0e88222820330ec62a8c6680430e6409383810022007c010886703821fa406b8f3e80430ae41cc812707020e0c0e9825b1c0a00840e081008043175c010425b85721f5c3748e9b0a7e1f5c3748e9b024e0dfc12d81c10fe1096e3eb86e91d361f440938369053a3f0412d42b9824e0e041bf838306d2205440f8821103a0a7415c43998732049a15ccfc10fa236da12dc1c10fc508f62298420824f049c1988f0e824f07540eb812706c20ae2112c3dd0935049e09381d303a22712093c225047a075400c81d7068a049c002423d8736089411e8127173a074412d8c3a872f2e6c12d8c36824f004400f812701ad089611e8535200e074c0e8822516ea2112112d0070022007c1cb82250442070406b422583a6074412d82248443074c0e88b8b16be08845c3439783821f8471086d519aa06f44098e9b072e211a29ac1d503ae0e6c15cc34503821a2211ec0071a0a0ae411e40fb81f60a3a11ec35d0a6a0e6c29f8639038207443f1818d03b608f43f8830f188518e61ae85350a7e07440e981c10fc6076c112cb65184e08946124541984e2db41108c468a7f07043f645359f3e07043f042b9800e34143e0853f08a61f04008801f021a035c1ae81d303a214d48038541170e2e2c5c6821f1096219415c8b688a83401c0e981d1156e1d3408a8b6d16ca087c5b345358a7e0434008801f01ae0d7429a8541031e3d9c31c90588f830e6c64e46898022006400f80d70009186e1c183611a09146e6db8ccb0f81144604d8b6c88130c341ca4023838a10240e180230a2222ac40681bf107e0dbc7698fa08a2310241aa81c30d2214443fa81bf104a0df430d84d909ca146c6e48eeb0dc6225c67d87cf1c4202c443785cb084d186e5098eeb112d1446348840903a20d5480b873719f6336c7a98f608813070c01187ed111e07140df88851daa207a181c45b0bf108f60e981d70a21036614e861a804721ac34481bf01b2070c3ed81c5104a224c11e8023060620b2011c011004602f476d83eb08961b6c3a984090b4e3804419815b029a2dfa06cc6890386224c0df823d01b220043fd48938022007c06b84cd1e911fee3fd80cf0fc51fee1b7868906062b4c3fd4801837e21ac11e880101b121f61b78ed290030dbc1a48fb6860713ec50984570b8e378a06cc1c3038a06fc34487f50022006400f810301da0c0c26680d9112e02f45bd43038fea004400f80d710de02ec5bd423d90d6074c0e88303038a20941898813013e08f2181c801038621ac067887d038a0c0c7b58ab911250c0e43e81c503a6075c181815d031a401c0e981d116c6214c422836f1a6a388243ec1c503a6075c3fa830d06de1fc4181815d034e2ae455d480190d61a24194803d06d207140e188010fea3b9c44e480190d60d243448329007a0da455d8e8711260e147ae88011d3621f255dc6e319aa33ec39a8fa11139224e44e830d1eba224a44ecf5d1139127e0bc849e90d71a240e281bf0386221440f87ed06de3b9c0e187ed1c423b6c43548878c563372435c86b099a221a55cc6891f0d2ade05d884485eb0c3417a4637861a3f4211bc09503ca08da0cbc6371a21048e0ca8197004e048c65e4035852a00d414746c9802a2d8208ec11d0d9214524eec44911a5273e14a8da710bd271611c822310891db6150806f0cca00dc3b6823b05ad005600a800b01b123160ac905a91870db47c2472197f2))) (q (q (ReplayFast.packedGroup 6 0x444407431d874e3f3c1d283a30e561f4418e835306b61a04448863b0c661a4c32d43a7874a0e8c39587370fee0e9c1d083a507461cac3c285150dc61f443ae88268fef06ec1d083a507461cac3c2880d0fbe1fda437c3a50746135a407c1c1101d217e72386cf0c5a150c326865a907720b42e085b50c93193432481d29013093c0c043a187422024453880d87460e943978371101920260e083a110120e841d183a509ae1bac0de8f79107520de1a68eae906b1b7c7ae48238b9e19ea40bc4551ecd200e32f88110d5d1ff61dd87988fcb20dc26788348fbb141c34147b5874a0e8c395872d0fa21f247b286808ebb3814283c4351e61125e30d8027078e125a22ec5f70c3e15ea21fc65110450e860e1845d087e0e841b88cc90a0e3bb40df882e8a0f1a4421f837107420e941d1853f0a0e1cac40b87d11bea3a5238fccfb1ae1137615088b683930eec3da86131a1e13742d381c90e3d164e0a180b11ecd11761d081bf0fb91146309866f0b4e343a21fc1c5074206fc41343a190be1a343ae83a10746164c223845108ba10fc3fe45938b261f923f7ccd71b911f960e1885f09f61494272875d074a0e8c3fe84bb0b8e0d9474287ef10062f9c7ae475d90be164c1d283a30386033c3f28be7160910fe076843f0eba1bac7984869869e392242fc85f10d221ba438c4ab1c1d21be0e181c50fee164e1d283a306fa164c6e44111874a0e8c26b86eb0dbe06a4088819e90d30e941d184d70d6a2262433c14310cb026c0c8486187e2186a42fc1c3038a203c67688ac90ab14246e341e783ce0902429c8050371213e2248934908f013c4a0484584920cac153826d1a06012401348438752349400c47b589fa3a846bd81430f92315c3da479988a60fa2191c32304b21e6241ec37b089a20c62f083b490330d2c81140ff848a380a002c00501fd143e002850e802700140094047800a011a247c005091d14de002853680df00140374793800a1e4a068c00501a118860028620902700148434181800a06020b7c00502dd204600288709017001443446a9800a1aa2402c00510bd200600288428fff001441e47e1800a20c23e0c0050f8115ee002857a8d13001440c4625800a204230dc0051015150e00288048a0b0014312425b800a1ffa064c0050191074e0028542804f009c002c1d304b60012278c15903af08f42758e5e83ab178427841d18a023e4207dc3492045035e2828d3a800b3e7c002402184ae0e32002c02110a6035c00288650d1221840e880fb108e0db440041d18042214c00280d710ca074c0eb81d110de0dac376884e83a3008442980050d12218442a8844800b035c00281bb0fc100860e8802106be075413685a701ae186c43281c910cd035e439881310a6035c010481390260d341b781d307261cd466a87cd0706006c4234873902621cc429836f10ca1a24400886090e721940ea81d10042219c1af80b104da169c5eb486f869e07441c9886b9f721cda433c1d503a2352c010413382661c5231acee10c69218e1898ad290b703146fe8b0490b316c445e48559c561f82428c36d0241213631a81cb83961cd2414c7cd19aa20a40d3484b9b7637a2424c29d0dfd20a66ef8acc809b2bbc026849a8f5f10647108a188a4717e42ce85fa85fb07b444040ff81fe03f401381811efd08e611f8043047101ae03580430ac2148a17cc2fd05f20d1234bc12f00ba1a5a01cc22d00711db63d287ae8ccb192c15483068a1f0654064833e82f706ec1c28cbd04920a3c106850f0cca05ec19f834506be34fc2eb88290e9209543b6894b190627540f089d106fa2154428810d02ba05840af83070c761a143e887d719f61ba43aa87cf0cfe3cc405080330d2e1b0c0e180c70a96274a3b6c385197a09240bd8d3f0bae20a43a488590eda212c81084470f77026c095476d870a32f4124828f1a7e1db4106850f0bae1d241b782e1190638146d087d71f461b5439a86e9109221343e7867f072a3cc4050812f00660c5c02e87ba90b30e1465e8249051e34fc3b682490e92251c1c28cbd1052254c69f85d710af0dc47d8484b8386279a41fc26f0f673d5c212417b84921d241c28cbd105234fc2eb828f041a1994058850f019206541a2834706be1ecc13287cf1f721b543e883851ede19f4341863b06e20c1c0bd894a8f6727540cf83711ba9015602a8c2c8ccb0e143328d3f0cce092414787b30b8a1c3a287c38506560a9c15480c90a1d20a61c28249051e08343318367105203240ca8f7490530d9c331838504920cfc5e3850e8edb0d8c3b648259052276c41287cd1bda20ce31d882d8d0e3e2a412c36f1052276c41289c900da270c1a48d9a90530dbc1a7882913ae366c66a87cd197e37b42558c6e905320944e48f690ca219747b786130f7e35b2412cf1b13ae20a441289da905311a427f881d0dde050c4e1830d0dad209678d89d7069a3ad47e385a7104a39241868f3313861b5410086bb033e2bbc0588d45003626ea412c4690e6a1cdc56c84d9116919e633c8efc857b0d2415e405380c2014a2a4c44d0a9108f627e823c86071a44181433d8cca0cf2410c4ff1151207e0c98cea8b1715a42c5481d89fe221a0bec50902f910461af8d1a80db0d940364341866a0d0209cc411027120562df8d9c85670d5c15947db86b62b0a3e0c3851051) (ReplayFast.packedGroup 6 0x20f452b453f81c62ad409a82b91541098667d87850fbd038e13081c501c512762d38ed081cf0f1c24d40e384c204d424e80e3069e0dc445e83930b4e1cdc67d87cf016214fc22b8ebe81c70d3c09a81bf06e23bb445e8d3907262664459854f0e6a1cdc2dd8cd519f62b3434181a9034e1f3c33f85fd0ae2165407380e3017223da24ec49d0d2206fc22b899106fa372437487d7113912760df899106fa21745494261893a0e2c130449d893a0984483813506e222fc1a78277009e405c53987350e6e1f3467d8cdb0d0617742ec8cc90f9e19fc6bd80b3056a14ac3508728893b225c24e4907920e04d40278a7304c2295448ac36d1f4636da483c261112f04d4090c37102411d3e3b987788d2f1a5c3a74121869e0482130c13504c2127444b8907143e388436a8cd5026a06f47bc89a4920f225c0de8f6d1349225e09a8907089a06f409a85150f0633547148896920f04d4226835f10de145247bc12f115b1a943bc48759c56283224ec26110ea04d454f81c7089a1f7c3c2849d1c52283224eccdb19f60e242e5888b1f723424531867f1af609941958d0b0286184c54c849d02d235941e283c7100a11ac2bd8d3e90eb2a7c09a88ab1525098613088ad10e9235e67d8e78915b04d40de880d115a229c4f848ad86b622b474d86e319b619b445dc61320b122b64b088a79d324162406c693101921d609a8a9f107a29023b0c2470ec1098613088a690bb0d6c7754261826a06f4456885d14aa2aac50f88751d2e098242ec8a910ba03b42268886915b1a4c09a835f073a0ccc4568a551556269445ace4d083922b64558a4913323a6c3718c6715963d4c53548ab87521e1467d841c915302f405d8a14914f229c54946b78d6e3a6a453c135153e290422780bd01de221a452c6910bf5227670285d70bf1226622580ed0dcd225e7bc8960912b18743d88776912716cc34bc7a50ec1044608886968a570444295488d822222320a7c111029d10560888414829304440a4469f82221a7a004c11100111d8608887608ef304443bc4219822208623bbc1110eed22460888ce28d4b0444352488f89c635923c0c35f0f010986122826091170e240c985cb06c6092458c8d4517221c3c06a857b1d46273a443ccc30f9d1b9e3738f30910b0f7c2c18dfa8aef177433e85770879220614e8dc28eb711043ad8db690eb388420e8a148c171a4c3054873852e161410186548edb1d3c3b6861c88a31144336486f9a121e1242ec9710a92258242dc7cd1d791cce3998b0c908b0e240b88665041e0c1c413c7e11089201e2f084491b69196e2d3885a87f311241f586f301ea17846a6413587f224f409a865a89830dc41a58efa87f3130434383f88983201c47b893f098224c42a587830f0a1f3467d8cdb1b6e1f3c27789070162169c68f88271251130640388f7127e0d6c1fc813511ae064c2e584c10d26241c49483890e1e209c28a8447039224dc5dc8d0b0bca178c48a8b1910b9209e3c2886f0f15201e403893e8fef3ea43c246958af60a521fcc7f7127e1a54266893108921fdc49f869507f213fc49b85c90a2a1e1467d8f5d0d9e24523fbc35b0fee24a4413902290df33ec66d86b51a1219fc6bd839506c60aec48a48278fee24a4413893107fa1f446f688418c76197a417c4490bc24082413c695101b172c35746958fee24a447b83710d2a3e1449846958fee24a41b888f7100e24fc25d8365122a1a543e68ded0c7600440a6882d126d201e71f89310fee24a41b89013002222f42b784850286169c0eb89368fef04d40de88d689830dec6db85e10fa21f5c1da8cfb19b61d542238d7b098220323f2c73711311da63b4854a8e1b2c14176cd250a9504d609a801b120d07c61be8cd50f9a0bb4394404d83e2369402646e584920e146778d1d17221c3c10787e08d2b1b547ae904f126d0a7e1b0870c826b04d448a837d100e0d4c14f893d0d2a24a41c9873519aa1f3479b8f310d021a0c02e85710dca24fc1be87cd0d06175c067868d11ee3e1449885c708ae17c2372c11106a60e4c39b8cfb1a7222f43e7867f0b2a02840a4852a8d2b0a7c0e2893c853f04d448a835306fa0a7c49483930bff1cd466a87cd1e621f94341429f826a245414f893f0b570d84584429f86fa0a7c49480111a72215c15d87e51f250a7e1c086931a36319c1968d4f0daa1efc372901e826b209c49e8135127e0d943fb88f706fa0a7c34684bb105d04d63fb88f7055e201c09a8929053f0d7434a8d1a826b04441ab837d1dfa22f469c87350b5e16ac1918cd50f9a1ca479b86810d0604d417685ff0ae20a7a417c9311f0a24a2413c50d0346203e17f81c6901b072449b47f786fa0d8c17f8929069a0e4c39a873719aa1f3479886830fca24f40678d09127d1f9621a858e8f6b0df467388752035196e0df88d6887f1b543c187bf0f9e3be428a43a783c638721d2c09902550e8e3c2854a874305744334111874e06f432d8111074a0e8c1d0872b0fa2325431d8acd0d021f941bb843e8cb71eb41d3431d8d0218ec3d64111874e0e841d283a30e561e1428a84470e5a1f2443786df1f9e0c740ce819f028602c40888d7b0cde3be430985a72056196c5d781bd105d196e18e83a71f9e04441be86930f69044632d884106fa044232dc1bd074d04461d083a7074a0e8c39587850a2a)) (q (ReplayFast.packedGroup 6 0x3542298177084e0ecc2ad40d586c607b406a81550f0d0ece066810483df14340e383b303dd110e2c183e683df14340e381730146313428481ef04920e2437780df02aa16e462841ef8146319415c81ef088e415c22141ef81460dc463282b903de19843098d39088723dc49a41ef814614340e3817318ca140c72384e105720d8c0f784cb0cba110c1e786130c62213c3f081d3069e35b412687c904e21acc77141ef989a14241b186571d3e133406f8c0f0a6607bc32383df0c92009c25b8667015613d2266c6570666409444c8d911ee5110e28680a3038e391c0b984cb0cba388c1e786310fc2074c12689bb0b49105e2e590611a8a105c2fa43b381460aae0ac820102e62154123c3d90321028e1d980a3121e091c49382ab0f061e1467d8cdb203e050c78b892508920fac487814502861d5c3e689270fe6128440e892d120e13bc30b86190e5e16a438a85770ef10aae2a589250e26141449642479a163d744968cfb0f0a152c4e28924814714340e382ab0b7a110c155846907661ce405187850f161ad420489d68147152c28a84470146168449a40a38a26152c2348739069211dc12a84a10e2624741b5829d061a10247d18ce70e6a134439488571b6e1dbc051859b048d110e28681c707660aac2de89190e2624442249056855714340e385dd07660aac41187830f0a1e2c3ab8cfb0d6a406c6608f5d081202c40a1891f099a22a4221482385560ecc2ee854b10463d7467d873708121a1c4e28f9d1239208e4e2892e85570ecc2ee88230f0a1e2c67d86b51eba0aac1ca482386e2152c28a8447004624ec49788570bae2ee22eec3b30bba246444e89c511fa182641789108bbb0ecc48983e1869a41cc80b43b385720ecc1f085dd0fbe1e1467d8019203e050c78b86e1131917761f0846907660ae43ef87830f0a1f3467d8019203e050c78b8c7d0c761ce46ff8a7887c30ecc15c83e10fbe1e1467d8f5d13910f8615c83b3089a09541a987df0f061e1467d8cdb203e3d7449f819f0286226c05880b3099a2a7441e866d0c26185c30c82b507c235d453d43e186ee1d1439485d90bba1d821d9c2b9089a14543c28cfb07660f843f78a6687c31c4c20e8a5e87670ae422685150f06335453083b31ef225da1d9c2b9089a14543c1878519f61d440cd8a5f19b620f451386090a12299c277867f0f9e169c0a180b102e6114c681883f0656382c377419b817a0fac0cd83e1076516862e58509032611a468783bb09fa168471286208e273c841778f168b7b0d9c0b985bc8ba7184c29a44438ca20e1c38981830e7235240708e230ba211bc1e583cf03c2208c221887303a60ce42eb85a4899b05cc2e984cd1a02195c63e84cb03220f647684a0d88d21ce24ebc9231ea60e524eac98f1eba25da4e8c5150f0a1b8466d8cfb132a22ac3ed84fd13192726370898e878b3e3432683c4938b1a1c26649bb8bae40824a3c1ad099524fe00c901f029a2a423f7c5c920951ade22786b68a7f1e143c586b50a7d042628a87ef021120fe06a8f9b107d24f67ae890e832b065478e482386ce18a441140d9861a03622adc55b019a009a155cf53127506161558e0a82ff06140bf8026926f078c667493181620eca494c3710f063acc3c54907925a243c49283550ed219b247bc82f121522fe49287ef120220c622488309153112449745d189b635f22e7c5a503a507be0f78e711d1516fe2e885bf03a5156e2e780268a670f246c8855b0a65226632b82d8858f00dc1634853815e388c1f98648900f0dc43f7c37b20911e1e3af826a8ddf0e24429464787a20f7a2decf8d0b7a191a2d0c5a110290f1623486210c920f1483045cf8ff21eaa2dec5cf0b7a1922346c1791afd15d62e48d02897711a427e86ee88cb1fe41a2441592020de407a8901100e2492074c0e901c6147406787810c3e15d45f0865e87630dd416fc3531dd509460de80ce81d3038c34780ce81cb18ec7958292819f038c07280cf0d1a171c35740cf81d204d407180e5019e22a416f837104a23bb43f7899885bf2a4c44c899084a3285444c8960837f0d9c01e40e9837e039616f8a9f01c604d4072804f14e603a452a85c70a021a1c2e6904f097619cc558832b0c26187c31b857b151609443e040e9809e29cc1a4836d1df5039616f8a9f01c604d455580bd1db61b6c3a98db30b4e112c3638e6b14aa0fac20386df009e29cc45f837109ae1a1c44e8e01143e2ac456987870762119408f831301d2039420a489d8d0e172428e8afd112f187c34448759d0208f40eb903910c11826680801f0ac20d9c2e38d03009209240c9888b07123604139877b0c1215ec23ec81503a50b7e16f82b902690b7e071813505be2a4c43a85c706ce20f43ef8a410f061e146818cd519f602c47bc819f13220d4c4458a6285bf04d407187df0f061e1467d8751017a00640cd8b0d07660fac53185a70e5e3cd423e8a9882cf059c16f800890e7173c2de81d290bb1e5433088730cbd1a5e2c286548b770814046823e8a7f0d3c7a98e488753153c34b40e3875207140718135154216ec0df83a981c60ea409a8ab51c5628821d4c3a9038a038c55080e3026a14fc2ddcced134d14fe0df83a981c604d455a853f0b760e0412482ff14ea06f44d38d4f0daa1e0c1d48aad1aa202c4350c353033d16ee0718ab5026a) (ReplayFast.packedGroup 6 0x9ec7a085de84f71a1c58286d519aa3cc407086fd04f63d4436785390b8200d61998339054a00d213dcb050daa335479b815d0d0e38747c3827b10b222b213dcb050dbe03143da8a871cfa2a2a123c85b048e09f450283710d49091e119827b06e2091c47b49b79b5605347aa48f78376218c4a842478d0e387447b82470f2a14bc2da868891ef0abc42e427b8466216c1578687018a411436a8cd51e6e057437e827b1ea22174456c2471c7614bc0fc485b84661a1c400860310b629c44fe80c520361b541f58e171f3a29ca42dc6871002216c50d8f5d0daa0fac70b8f9d143d216e43981bb0dfa0c4c4dd89508dfb0dc456945558aaa0e42119c23313e60dc47c246fb86e227cc157868710c626fc22f823a8d4b0c341a4821f071a287c39b871319f63e22119c01b0465180e34388f68bbf06ec4be427d8376258a13dce1d1ea108ce0dd88c312c507761b88ce48187216c4564081869a26da004c34d06e20e4c7c087350e6e1cec80d8cc119aa1f3437d80b701863cdc0d48e05159a04bc02e81110bbe176c13d827d0d4a002435c86ff03e2180c3bc86fd03ba0c4c040823290ab0c34160423784063f6c11b8854937b254418889888117022c013423781f203dc11b8026895b05440aa8026839f031450741cd839a073c3944445895a1112388ce170f7d0a0e2208711050522be6d584b188c612c2293c52715b120264048d128dcb0d8c37247f586da1fd220bc35b115d0bbe0f18cf7082e0bbc3af49bb960a3dbc36a49b79eba0c4c6b4494786be2c22390cf9304f607c233dc5dd0fa115fe73d8b048a1f0d9c33d8f351e95120e0068822866f143c0058249066e143c2a88dce8527020c3908483182212ac639402f8afe0f4c2c3802f052521261aa8848829f04bc0a7493f9b6e28f2398c37b1b321cc431e8641057d24d650c8e21126908ee2fc85fb0a46170431286590c3e08ec14b48f78c5a1b3c2e085b50c4a1962400c8011c01207e2e485fa90131ba43eb8e608eef2c1447a470b960a27d237bc36304921bdc40f427385420e1c0c9827304960d8c75d88f6864b0ce419682d8857f1bf43bb4239864a0afa002c203047200143a488090e15241e58288f081cb080c0728d7891ef18b475c8f3d0c4a06046c34801905a17042da862486470dc40fb834f1d6a07c419184ee86872004037c34300dd23761b5836f13051d9634587648a4f118439741838306149a46bc1e9048122fe81e892c915b1f3466a8f370706227e0ae8afa913303dc07c802690e7080c04ec09d047d0f561ea84bc887f0d6c21f4837889241722e2c6510f59131e2e28e4484e30c1c1848339054e0aa410582090fc209c2262c4c7098918462268610859b0dd441b42c7859a0b1a42fc3631b99039e0ab80e690b31a1c42f406b846a01aa2bac3670ae903a605180e890ab09243a44537870a14da034c10d00d1095e1ab8256907f157c44f483b86de3ab20dbc4cf036d209e1ad90728ff70dac3fd4123866e048a411c389139d01be1b1806e863708b418d481d869a145a3f9cd7b0bfa1f3c27780c3016e16a42d688ac8f0f006c4c6476f86da216239cc3630bb91c561b68efc8e2720ec825464788be17ea138c0c904e11846224892487e70fcc81745bd86a631d22b5cfe7033d0cfe2de88d4800f001c2b5833e8bbb336c2ee460d91ba006c46345dd9b96235a232c60d08c916f67ae88cc8b732f640898b708b43375c2f94069800e01a42b5c5a70ad5166e154820f104d156e11484e907cd14ce32981d2899b11bc26644c79846131a266c6530c210e763fc87928147028c266835f073a0da432f880b0be6175c2fd8447076914161ef804507cd091e32f82470cc10116022903e89c32054310406780e2019c11f44cd8d26028a243c6e319aa33ec66d878320dd105e0f18e7119ed105669b8c4909950e8e4de89c11bd226da155c795090d091e2b0864882133ecc2df40d59cf63d72051c50d038e028c15581090146143406a8e47163215ec0e3838909ba17cc62681ed02e6037c686880b1c7631fc4a341ef9b6e066e1ad84cc821304240518b19033611a472386330af6105c051819b203a04240f783630556091c49689251a120e8a123c44d13a1066e08480a3163207bc0cd83631c8e31942bd892d1a121e1428a854b088e2ee4492419b8212028c286819b1116071a0cdc1090492028c58c8363009607bc723857b089a091c6a289371d1a1c3c00a856b052a0a4c6778389011231fc32684cb0a2a05743c1878519aa33ec3a88f37131e066c4c642478bde38943f041ed8a1205cc377410983de028c1b180d502b2042425d86331bca22fa084c0a301aa05640f783630c6611346f2865d0c76042206ac1ef0146105406a89010036091c46840d58146105406a81ef163a3da40f6863b09c107b662681ed02ee041c2ad44e1889a0422266c7d120e21f5a20ac0a303de10540f7844d0a2a1e0c3c28cfb0ea220f42664415882a22fc26e88d0899b28fc0cd8a3c832f13fc0cb43b386d60db447f41ef8a1a071c1d980a3111607ba1d9c1ef0a1a028c0e382478b9605cc6268509048e131c26d84eb08a60f9c21380cd008d091e2e5850d01aa31340b984e106c60f441d987f9004e06cc60e80cd07e20b1c1238d26876731341b180df0ab60cd467941ed82e6388c2e885cb189a))))) (q (q (q (ReplayFast.packedGroup 6 0x22fe1b79057033607dc283ce0519aa141a3f1c34f0fc51f964f687e5147e05643198e3f179e28f23f2c37d0fca2904267906908c604ec19083b90f051f963f288e10136177c69b809d045226e20f8c6ad0a261e0c3c281f119f609643e747e58dc224023b2c22500da25ac4aa83710eca11444b787dd8d7608045778bab0f8f027404c8c231c791d964b5874d8242232a385c4cf18dd11464138efc80db11440368c65148a0d34112897506de0d8c38586bb0c66414c0f18a3b138224a418885150fba0e52385c34d06de294c1d388bf1ed2295c81a84631fee04ec0cbc439192901b622882250f8e056435d82010c662bbc04c8e3d02ba01b44ba8a45197e1b8c67d8bcf0e1501b610086bb15de026471e815d032e01b43b2903b06de1d323b2c96b0eca25523e3c2250f8e11443f28a4506de0d3445f88e1206a04a2470c65102f23da404c8ec11c3922fe1b78a3b125214543208d9a8fcb18b41b28e7510b2180c81d87e51e3622b44f5900514651f9652489f1146e1ed606287b48bff17fc3c647dd8c821cd23a6c74d197d1f1e4ba862d06ca255473a88590c0625b44b88b0519f622b23b2c37112e225a4398cf1915fd1aae02e81a8829f33ec3f2405d80ba053c0ce464199aa1f343ee463d9ffe2412228c2250349113e1998f0e876711344804225837608941d9844f037a289a227c1bd08a2240451e844f0c7a028c40080cf1462201c3e3463d9202114451e844f1c5227b2228c1bd12023b3c522835b1c5627b440080e91462201c3228aff204e1f440cd844719b6114451f460f8a021d92112c1bb044a0ecc41e81bd121d0ab630782ac8bb730b465a8ca1196630142b48038893b1f3c27780b1093908960dd8224885b2edc2fa41b788c6133c0db842d096508960de83b304490bde1bd874b027618f432085db0e61089647b80cf117e0d8c4008c65107a246c49685e11b6e19143e887d719b61d542778d7b0b4e184c355906911c2249c0fe81591ef60a6c17b815d032208942a581c9124922fe41e8db70fa21f5c66d8755136e1a1c49688bf09de24942d3906909e2249a4dbd06910b6249a47bc0a310b220f449688f11b6e1f4466d86a3124a12ec0cd892691bb0d8c73b48af889e38a2398c5130f0a33ec717841d075116be22981c88753144c3c28cdb02760d6c356866d073e0ea2098c37b048a0d5c289813b1b321ab43c187850f16176c32285af0e5233ec1cf873102620672449c54f11250ece0dd83b290bb117c42e470b8e162932456c7d10f0a2bfc8348a3490bb026c1f3476d8b4e3f1a34dc42f0d0510061a687a1117a100434d467b84961eaa304c3630c12175c33d86828c1311645dc43e1898223d21d9c3e107661db43048c6511f918261f083b30eda31944e286088edb0ecc07483e10eda31943f789c5145628a42678e2d1db51db60748c650fde27141b68eef0252133c53443b387c20e2c3b6885d11fa180c3438859076623fc3a080cf0c8a2414267874a90bb1db41f0885d098223b241bc837160921761a6838b0c061a1c42c8741019e0db442847c78c8a409a3b6c3e10f8e058c66389e887c31db41f08a2f10ba27a407488fd0d3b0dc434e485d8eda0f8466388fc87c30f84400885d12160ecc766485d87c203a4391c1210e4520061b18193070e0a842908eb91d761892391c371069a3bb43918011149a133c0a185cb03ae294a1f0c80111d6242c1f080e310ba37b457f863b0a4223fa42ec3711e310f864758e3f120612ec1f089049003048466389f48edb200441e884d12311a761a7869d0e46113c267876c90031f1c400884d10b91db61a783931a7222f43b6873490bb03a41b6834d10ba33346f6485d8c761914290892290b718cc330476d8f9a153c70786830c7a1db2400c7c7100121461c987230e6a133c3e68aff123d20061b68ff51df51f1e1a688508f6736bc69c470188b2034c2e587b3056d06ae1bc81aa8df7117c1f446a583ee2c4479c8ce68bbf117c1f3449789fa125a2bec45918e114f60b58f968a1f0e146d042f58b4e3a9a0c3c7050f8d002e007800b030d09ee4b1827b12f908ce2ac853d0ba9073e2be81d2804300840b3c5c90d0e191a060c4ff0a1d02d61ab82450e2a1cd40f883570e6a1cdc66a8cfb1e623cdc80d819d00ba030405a8166804300840b1c6871e81008634386a5038200845078233142d0086010816308ba28b40ea85de82c70704532823314d900860dd8021105a18ec82585a7209e1a1c01e832d0652200438981c105ea264c54a8a9f14fa0a740e78a4310ba3d440b185d71dd1073e14e837d06a209140e742f5838208cc4cd8aab05ea2a0a010c1bb0d0e0084352c5c708b217ea010c3510d0e0704352802115362a5453e829d1b56053436c87190e02274c7a886fa8e0338740ec8f7d058900863528351038208cc46e8a83154e0c3414e80211fe11a960e086a515362a540e086871f3a22bc54f46a5838208cc1b88aa71336035435288730102276237ec0f71c690a9e15381531ba51bee0ed89b68d4b290c37d8a4a8ce7390c095445d8d0e14042e384590b9a1174339453981a2091a0b1c37d02c6191460c8e60839f283c0e7870084ff058c7848d1284fb09fc3ea427b83b62542123c425084e0f1c1f8802682cf051c0b342338466216c343824704f63d044fe427b8d0e) (q (ReplayFast.packedGroup 6 0x340aa853107120644628807485a71e1467d87830f9a11e47108aff13550036006809f001a011e3198163008e09041c48193006e0b3c6aa82d30c11011e311863107120554353400d82c618cc30981bd0c7a033c00684cf008e1f7c3c187850f9a336c6bd854d95fe2a22023c93b2026249a007c8e50d521f7a006c1bd02c618f4067800d0c26144c0078c91031e06f40b186310c4618cc30980cf0a26003c648808f03ea1d7c19e878519b61e0c3e683890326114c2bd85db008e03f443d83470cda113457f8922808f0e2414c8c7f0a99003e3c28cdb19f61e0c3e684791c4226b46b689b4801b0554007800d0d76011c62846bb82aa0e241df80430ebe3bd2355c75f00e91aa63c28cfb0f061f3423c8e21136118f60b986a902aa18f2354cc4d03d91a9e0f48c510ebe1a5233ac3bb1cbe138c1f4818d012e1bba31ec0970321183e28a878519f6183c31e465b95fe29e231ec777125d183e28a87830f0a1f3467d8aff0c1d18d62848173189a1bbc0aa8f6305b502561c4850902e6037c62686ef02aa0254628460f95023b6c53d460b920e2492304c345049e05bc0c8407b831e01ec25644c78af60a8429b87c104b60d046c442bf88a6197432587ff098e17d20cbc5130f0633541be813b0e963cc479b84af032d08462b88cdb1af617f466d835b09de35ec1cf87290a9e165415f407b842201ea065c24f01ee0fc406580ae8b0b161426545ff8a6e18c431186a90682096c2bd8d888bbb081c11f45b98af208a22d2c5b91909152626d8ddc8127024c46b453186720cb479e45298d2e197a08ec11d124d131e1de857a88f32bfc46f4435849e1eaa1b6c5310a5a1952100cf1b151105de75b805c816b02d41008177016a021c112836d0382413409a84351d361adc3718c03142910d64b088af13310db60e080e282ef02d40bb8225010e0fe40e0885901460db446488ab12c90db671f88af11b505de043801b02ed0d762628dc082ef02d40438225038205da045c091011505de051836d0c1e028c1ae81770d26416422987ad0c2618ec40890470be21efc2eb87cd0cf90db6469854912b905de41e88c8816b021c1128177086a11e405a83f906da269c3b784c712c10db61b2862d18ca1a1c33a865b12c102d6112808702ee10d423c8999116602d4556836d142a131e1b185dd1db90db61a6836d0e2a07dc39b882719aa33ec3558cbe816b22cc63286870e82285405a8aa488f326441fc8a92886b05dc0438225086a072e1b681cb1f5910d626383f910b2265421a84c305d3263c22483eb1b6e0ba43e88cdb0e5611e46bd44c78036131a261c63302b2026c22f88650cba130c1f344c790b226743c384c11b6e257439c87d0898b34dc26244bb8c6a2aa2243c3f9010d113e051892d1c7e23c221ac0a30efe234218fc35b090d07be00d808682ef021c00d8087044a05dc4c88ecf109a269a0bbc4bb044a021c0f78ecf086a31340e581770e2a36dc4b2819b12bd05de1b185cb1b72034c263831f0ff209343248176886b028c0e58ff883df263c76781ef13290d7641e88da863b219c008415f8f7e1f2466a86b3034e2f0c33f4087844a00944b3831d010e289c0af87811e3628920afc025010e289c100831c810f0894012896710f20dbc1ae834d089e28bc0af8a29087e33543e68cbf0352021c02e8cfb0f0a1fc20afc025089e28bc21a831d06ba08944b3836f10f211645dc85d7190638140b0815f03362232227c02506ba0c743f789c5145628a4043d06908c6021c3c24435844a00944b38fff11f909c606984590e02026404e8677177204ac5db865102f20784195827086bb00941ae8a2f069a08944b3836f10f235dc65f81a9086a1cdc4138cfb00b910d601282250d96259a1aec31d02ce03a218ec025063a289c4f48e2b038223f218ec02513d20094112896702430dbc2ff4025844a00941ae81210d26070463287810c16028c074836910b60c742ee88ac863b25d451d903514a619142944201838203a2090c121038208041778905114e27ba177c35d089e3dea100c12104020df40cd831c840307044aa88a71195048609081c100da27d44858f6b1c4104864ba806d8c5a4162012c22500da04841b1820106e20bbc3f185a50c7a10d430482a11ef6293c01285dd0fa21b8c56684ab197d18261b18a350bba18cc3e88ebd0cb910d64708a350c121bc42348435146518f6112806d024208041b882ef06c617743e886e30e6e32fc3db88688b4b1f8c1b186690b4a1a9c1508f7b0c791a9e074872311fd169678d80e885df0894036812104020dc41a7836310360bbc4b781590d7618cc7bd902b19fe078c8298339054a25a47fd8b11084211d43e985a70b2a153c39a85d70b4a1f340e98ded0ace18fc44a42ef869e1d34353819b104e133c6f6847512e218ec626817701920bbc7b48ffa84030d8c4b58201147e1bc43199053207612ec2348a3d086b2b6421f4201833638141b185dd0dc61e1479884350a29048611281210d7608045778bab0f8e0692090c76500da1f941b781210fd21c2c4f78a4f1e3628d415081f719aa1f346d08cbf159a0ca42558e7717c91c2e1a788290e1627c2414c36f117e026c2ef81f7064628dc2bc8828917f0d3c38547e991c21fa44f783231469048603687650fca22fc0908904917f1f9445f812111d5) (ReplayFast.packedGroup 6 0x26520a8c98f109a268a03dc2af001a08940d2806d83820bbc157800d016a01ec267806d0072003c11288d5114e268a03dc2af001a02d40368039001e089401281311c5e236a01cc039001e0abc00680b5044a009403d87dd12bd01ee0ef906880730abc00682250a1a071c00782af001a0894464800f055e003405a8225004a0bbc4af84cf05ee36644b2863b00f5003e157800d00360092006c0391cfe00342868155001e02640a885dd1a76177a0aac4c3101d05460ac8633064a03e41028e1b051e0ccc7bd414b813238f20a0c7830f0a1f3467d8b050cb62a4a02ec7bf0f92335435981a719aa06a40e6805c81ef0a841018fdb1be63f8401380f7049e1d2209eca1111e21074504411d93162bfc4d3403982c600e203dc6870c5a1962035c3651611011e494851506de190201cc00d008e00e4035896512be23240e0895b06e2066c3418ded0ae201ec26780a10f0a152c0a8407b83361a0c1ad85130d5a1e142ca8cfb19b606740cf8d7b08fe185439583fb075101ae0358039008e0abc1ad813d06de01ec0a088770239050603d8047007201ac09e836f025d01ee1578047007201ac09e807b11ea066c18f8827099e2b3465f9011026a0bac02288ee827b04f40e08a0b06fa04be0cd812e827b0bfc478412f827a2b32050c35b19f6336c77f819c80f70dbc1ad85131fee098c3c28cfb19b60e7c0ce819f00ba19b4337814b0142153c23f81110e561e8c1f683eb0b6501ae01c804711f628740e08a111fce01ac2678a21189a011404d845f140e0f9c49483d10a2a01ec2248a1880d7144c3c189291ede281a01cc039025e15bc00781c1025e38fc1ab806b007200344c7898d08b21ab428985a70f0a33ec66d9045205235ec05881430c26109416d8aef013608fc0a0857907cd04be0358039008e003446d81c1132a04a61b8812880d700e4289878519b633ec3c18cd5055e0d5c822902900d619bc12c815506fa1d2c09d8f37025e08420aac35703e101ae01c8357001e31bc0e085130f063dbc53f8f3318bd00e601c8047001a01ac46d89a30382133c4ca89a7189a026c22f837107ce0f4403d8f85133901ae01c8047001a38fc03588d5132e07044c7837103ee1f3434186810bae18ec22c809b0cba0f9c2fa85ff0c46096c4c283cf0c8a267a035ce3f099e01ac0a8c1c10136117c1f38141132226640bb8827130e1fec0a8894e8283026c22f83e907ce0704626804507a201ec4c689831b22209c3fd8241129901ae17f88d106e2114201cc047001a00e4035893b05fe2a740aa8141040226ec0bb8aa880d700340238039099e003c0aa806a831b16ec70e81e9004d05561b783570136177c16a814102aa05dc4dd8aac82ef14dc2ff82be82ab2a3418889e502a316ec2ee8d3a8283026c2ef86fb189a01141e8807b1b2209040618c7f0daa088c58289da80d70bfc5508c4d0136177c1e8807b0e1a2a5a01cc2ff007201ac0a0836f03ee335465f815d0639050617f82af06ae226c1be811d823a04f631d812d813619740af8dee823b32246698177159901ae493836f03ee0c8c035891e807338fc267819b063e209c03a878d05fe026c2ef803915263cdc1c180cb02ba01e425681908073026c2ef86fb189a01141e8807b1b223cdc1c1824102ba00e203dc0cb077e009a03ac2ff034901ae150850e808f043400740458ca21a32007c2ff001d010e6839046807331fc2c28088801f14340e3800d8376003415082af02e2312c10785210c763b7c17081bd0712068c007807d031e0b7419688b71cfe033c01c82db15de010c6cf8dfb0cc2151422385ed0a2a208c14a8783025a050407087cd0ece118402284cf20060472022c4b3096a018c0b286d10f3e1c9433e8ded0ae60c542c48ca28073058c00682a11dbe06f40078e7f02e2312c45b8579019e0b741a3818f041e14840c986130cae01ac01c84cf0bfe141422385150f0a33ec66d866d0f5e24ea01ccca51962311465c8c070ada00e2007c00d0a420a840b88df30712064c332819102a2055425686ef100a093c27284e7058e02bc00780db098e1ffc2b2400f85a209d2006c00d013e00343048047001b18f40078479001e1984007800d0c7a39fc06d804502a205540c488050dde14c42728e71015e12b41c4865d06da0f241f483e50bda0f4c72a4045871231440c8832500e9003e006863d037a39fc3188623001e01146cf807b019e197c34b88850202111c169851480f7003c0c786311b3e1d7c73f833d001a01140c681bd0c7a033c31183890326195c2bd8097011e2d8407e887b068e01ec0fa861106e21134428407b888e0f6c149860e801f188c31883890326003c0a8815503120b4416588050dde34a427381d3068a093c25683d300f5003e318850d02c6003473f863d0a060e240c98c5103220cf40d8813d001e1aaa0fac60f099e176a007c38903260b3c16481f51a523632006c389001a18d40078ee50c1206340c782db046a19741928291051e17945d888048c13198477286350712064c11f85bb1c82090430482c7049e12b2304c389032231440b78e350bda0f9a007c00d0c6a003c23cc18f05b6010c298400f9cfe06f40068635019e11e430484cf001e14c42298b7918fe0f9a304c47902c6003431a81bd0a261e1467d853105b6050c7f3819c8a6307d41b6865c88f3))) (q (q (ReplayFast.packedGroup 6 0x7bc28a8ffd076a1e0c3c28141087233ec66d8527160a13643ed8a9683df111c0f786d5042105063c18f6f028100f604d845f00790a4e09080e7005e09d64ad870d131909462d887330d4507c600d89ec82471c344aa402f805e039c1b8812100460034286809b08be1bec01e85531c3a07c4091848707f2152c29f867913e9048e091882509be1cd466a87cd0eba163a0f8c0e703be029c0f8854a8247003404384c113f100f627f882d0d0e412c38983e7088600f42e085b50a1634ec19790771025029e4b684c112b900fe4ae882f12a900be011812104ea117c04d812b208202c4073800d07ce1bec01f802f0aa60f0406e81231a763874053825120361b5466a8cbf02ba219424884930cba192433384bc84a30034128901b19f61cdc3c284df0a2a11244a6427588be026c095904104b109862a5897884b3117c04d83e70d0e1c4c5f5842884a3255c4bc8e3f12fd08d64ab8b0512f107c63c2878b0d6a3fe41ca8f5312e9077e00689570982021a090c177004503961a6883b0956049a011c00d004602240728a0b02422a4417681f08243003422c8a61013604ac05881df0d4103960118089001a04840ef80e484031bcc2a58a3c83df1f3428341af8a96297a090c00d08b204840f78f5d1a161b5466a81af0de629120d7c7cd0b8e1a1c0d785f0824304847ae81df8daa33ec66a87cd0f0a04be3ae85148243116404d845d0f3204ac5338e43033606bc2fa408981ce00344bb898f13aa342c67d89950f0a1a1c83489910a2a111c04d83e70df63e741e783d10aa638744a5808916e903960f88200808f33543e687ed1e6d008e0728121025e008c023801b13dd011e011834d008e280c1b788730aaa0c4c4d8412f801a27ec1b7809b04a2003409789fe808f0d3420480470e69008e1b7802281cb08d4094825901ce077c4af89971c7e2c1446183710daa33ec56988630f9a1e1418680e483bf09640738f5d1a16133c67d87370812077c4b2896112b21a1c7ce41df9eba33ec39b84090f0a1b543e68d0b0e2a137c072c00d0a2a111c072896912ea077c4a240e58a96260c072894c84b3039c006895712f238fc4bf809b04a3117c34386fb0ce6191a11dce2d1eb908d6094813106921164073801112be0dc41c9873719f6084604d8771208904c6073800d12f604c44ab420583e2282c100cf5d13ed07c658290291522053452f41df8d0e08ea0d8ced11a79055e27e8499093611b41e386ee82a306240ab81530ddd04f627e84f507e2125a073c1bd02a2039c0dd80cf0a1205cc64781b103be07c4226863b0a2a400c3c28cfb1c5204f20f8c1b102a2039c0dd80cf03be00342de850902e6323c31d81f1109e18441b88ded0fa21f3422488f312223d4c7ca86a483e306c40a880e70376033c0ef850902e6323c31d9003089e24920efc15101ce06ec38980ce836305440dd80e704a206960b9819309fa11a428483c50b6e0fbc3be40e781ce06940d8844d0376112447941b19c5606f40d280e7089206ec0068911124a01b448e83570982240c6e288e30626137c29d87d30e6a1cdc21787cd0e5612946f641a5837a06c407381bb02a200340f8835303be408c0d241df86a623c480185150c761e143c5882d03bd07c64fc88ed13ee22ac801883313fd06c60de8e2901ce06ec28a878519f6206430540e7836211340de81b10a2a1e2c35a878519b61e0c3e681f102a213f41fb8477001a413c2de820109de19b420b854f0c261184271846d01ce1cbc2cb85b30f4e1ec41028f5315fe20f41ca8a0113da05c4377420593ee18742fe9002840300344ff80fb142107c60d8844d1c5206c60d881f1088e06ec0a8904f039223ea0f8c1bb02a207c40de88f083e3003447683530a2a1e143c5904f03bf1ad447d8f5308e906c60dd8151037a077c0d8820102a205c41538447039206f40a8904f037624b422384c103e2242a100c447209e07240fac92d00da248a0f8c7fd031e19d20d8c1bb02a2003443a85c70361077e0de81bb02a214543c187850f9a2bfc40c891b02e20a9c66d8cfb09fa413c496841709c612741e38db70dde24020d8c447039224620d2c00d1412210c4fb4183982a32142548c7682ef026c3fe415584c23d720a8c151037a05540bb81a5036105de0aa81bd02a206ec48283e1124d05560de815102aa0ae40d8415582aa06f40dd8151001a23d4489892702ee247c0de8927122623d4328818311ca19740ed83131c1905de1b88357053a1024186873704ae2b4c3528717058224bc49d86130a021a1c7c8415582aa05440bb81bd036338ac505417782aa05440dd81bd124d05560a881bb0716033c0aa8177034b331c41e89ee82ef05540a881bb07c224120aac2b9069a05440dd800d12260dc4036891f000a239426f83130e6a1cf440e87d3205a1f342178ded094a1cb20a8c1bb02a205547ae8d0b19f61e1428a8447037a18443ef892d0d0e171c2fd4155801a06f44878e2b13ed00460a68371002105460dd837100460dc41d5800d11da04a4098c1310a2a0dc41a68011072611ec39a872f0f9a1a6a098c3710cf101ee22680fa80db2bfc66584088073133c425400b801641046a180dc801f1e143c58cfb0d6a1c54806400d80f601b401c800f055e003405a8225004a058c09887dd099e0542098c2af0a261e2c35a87150262) (ReplayFast.packedGroup 6 0x177a090c2bf02ce048440381bb12d620c44c64121801e0dc404d86fb0bbe34dc04e8f57037609d41a682c1024214541c8886b014d09d613a808685871e143c5829319f61ad47ae840915110b061a6878b05261ad420483910626273215fc2c10136117c15f81bb01ce252a160c09b08be06ec07382bf128a20bc4a642bf8136177c37d809d1c3a15e40bc86510cba364415bc49303210ace1b8878305261f346db897482cf059c00742ab88be0a9e1c28249013605ac15382aa84a3007412842ad9eae360a155c12b051e083406442a7813605ac44c83c307d10a4e1a987850e7e1e2a131c70107f2270a0d7c1af1786098a0d4c7bf0f92335435981a90f121a8213ac82f12f10976224854b1ffa1e140708751126204aa12ccc7f04510946256885e818317240604247869237aa11dc5cb056e04fc0698d44847313f4123423589fa14e2108c3531fe108161c28e1283e3113445441df841a166a0aac34910a905062e186ae827f1c042be4137810e28b2021c255008502d615780b4825f04fc15640cd819a19ea012c2af0049039e10e855a81430d9c7da400f8086003c09781df0142039c3b488bb1af5039e00688fb108627fa050c0430142039c4ae812f1432003c82c87ad0c2618ec3f58d7a820307241dd84470a2a1e1467d8cdb026d02860a086e10142077c08080430b5e23ea0a0c0a10202039c02185af12c90286826800e8087028400790590f5a184c31d8043001e1eb431d81c1014204047e7837d159a409c3e887cd088e33ec1bf9029208a164c49a4137893a105a021c043159904be0078fcf020102860ef80e7001a0504050809f0482154c1f4844708a604dc6e88e2904a2234a050c14101ce003c08081df025e003402680a10d2641643098d7b0f921acc7108ff3118d028634980a0826f38a446d412f81ce04da050c0a118750406097810103be23d407386e112bd04be080812f03be05540f886e11a1623ea0f8c00f001a23b44ff831f1d36021c1c08f11065a1f7c6a7878282ab040409781df02aa040409781df001e4134347823b099e07c437085c511de3d74330829d0daa184c79982c283e304d44218a1482ab003c8268361001a23b44fc8f11042104be08080e7001e0704464800d02aa255a080c10103be003c07381f11c56235449d812f1176411a097c7bf0f9233543e68755025d07c6715800f0d160d8408081df01ce003446a8913209a3c4406d892f120a03141024101801e41640808693001a0aac2b0861303be0e2c073823506b219b43e287c90ec61acc12c80e30472036c710835920b2184c33687c90d661a4c7ae81f1119909662678463194a32e4622831b091108d6007905902021a4c00682ab0ab21eb431d81df01ce08d42fd84471c5108e63498802846b236c48c8f5d1e161b52080ce2b03be08d42678135001e1a3c1b080e7001a1eb482c8f110b8a1814326854320a2136c26c84c51b823f54080860c846b08d411c41419c56077c073800f209a050211cc00f209a036c34780e7001a04dc0f8800f06c21eb4788863b010e03ac66941f183e2244426780c5160a04d436a85c5173e3ccc4864137801a04dc466423586a205340d742118d6e021a102cb9f048a0de415941f1906e24420f7c7f720d1077e0e0800e835f346428941319a9e3312091c09b0df500f61a881db00790486189830d129103e611c825c814f11244ce40a192fe076c4a9408989da41a201fc3710a2d00f618782c0801f00fc00780e101ce0284044803d0c220df47fe408981ce00fc0508275011211dc00780e1001a0df47988cd31ffa0c843718cd50dd21bac67d87830fae06bc702901f085e051426b84a50c02119c3b584d08113028401f800f01c2003404482051ee21b52050c0e70a1a071c0bb80f9007e003c053800d007e003c07085bd001a0df479883210dc6335467d8cdb0ad602847ae8a0b153a3e5478a866e814329840508a66814f038422e837d03521b8c67d801b014d03e601f80e7007a022422c904f03922652053c0871eba28fa01fc0e70a1a071c1a6800f01c23364007812101f2029c073803e814f039c090800f01f2029c461812281f3039c07c81df12ba152c3c586b50261077e07381df1032111c0f787350e6e1f3467d8cdb1eba2c144cb83710d0609642eb85f50eda26720f7c40909be11244c188731299077e00682351a4a0982090c12103be039c4aa800d12ae36dc3e88cfb02ee128a0efc0e70242077c0f7873719f63d740bb84c112dd07be073800d09be1c544a280991c3a154c37d412181ce0034090895702621cdc67d8cc120363d740a180b1102e257a098c0e7001a255c1a6840908ea256418988731285048609880e703e21cdc22e817719f63d746608cdb069a268c0f78371024235ea0b5c16b054d07c626f840901ce117480b898b10e6254a0f7ccfb1ea63d744d14131869a3c0c39b873d19f61d54660901b0a26050c05888170261003e073850d001e071a0a0c9dd1c4e403a09bc00d1c56255a090c2b50d4900f64ad8e2b11a100be54b83f91489008e14e83271a25003e01780e70242008c00781f100361c3451e400f92b625ac4c6800f0a95008e149802f02420df407380230a1a00f40a0886d141228442a5844907d610fc3c28ffd204e0ed43978cd519f6336c07985711e6e04dc3f9414186fa)) (q (ReplayFast.packedGroup 6 0x407c0a186a1016200e41248385152e172c681813104de06c419589951dbe3d5a09dc5130f0a003c04481291259047607e8844811300e467d901f19b614347a98d7b1f72184c15a804b000a071a01fc03901ce00fc28987830f0a1e2c3e68cfb0d6a0d4c03d86a11eba2bfc058854d001e1ab47a985a7072a347c53d403f81ce144c3c28cfb1eba0d4c01c800f023a02241b8803f02760a4c18985d71c96278208ec039001e09242898785070a0d7c0988d09037a268a044c00f01ce144c3c28cfb0d4202c403d8f5d06a600e41708089153a1ab42d38197033600147dc8f57086d039e01c800f0a261e1467d86a1016215d2044c03904ba021c0718513001e02241a48371007e04ec18985d701ce392c16140e783de0a4c4f040898072021c12e85130f0a33ec00782490f061f34044838101ce0d7c6a78d0901d306f408e408984ba022407140e784ba038c67d8039001e0d7c7b781bd067e342442181ef1551022612c81ef0565021e0738039807201ee007801701d100e604381bd0072005c100837104c60224043807b044902260078089010e08943f7890b0526145422381c884c7021c1128371001e022413187ef108609d452642638112021c11289030fde152c149890a8403003c01c8087002e0224112890104fe1f7c2e5878519f6098a01cc087002e02241128201001e0a9c4e2803903de0dc413a8a52854f0224043822504fe0a9c4218a46854f0dc4043822506920e6a13fc843147900e61d98a45007228fa100c089010e089400b81ef12090226044883d010e08941558087044a24540438225054e005c00785cb040203a44e2827e854f005c00780e9054e07bc28a81f10fde245405a42ab86f6005c0b785e1076a111c30881c905550ace4218a90855f05c418442ab802e003c4968fab02dd0a9e1a4837b0d3109fe0f7893a82df005c00780e903de249a044c1bd010f005c044827f02de021c00780e9054e1e0c3e68aff056625a43c0896a854f09fc04487df119505be007827f0112232c04389c502dd022641e827f0556022400782a7055e203446842af801e172c48a84f111990a9e13f82ab06f6003c07488d3087e1f3457f88cf0f0210044684089801e20f4044419b854e23744c0408981d22354834808903361e144668aff06c639dc46742ab801e09fc41e802f81d2236c63287ef0d0e233446a802f0a390a9e4bb8089131d09fe370800f01d2143400d8f1b11fe1e040e34279a09a071a0b7c84312d9052667d8353203e0e7c0a440cd900a03340b7427585261f7a138c92d0112249a131d01f0d420eec0a180b10361098600c8a7884bb028c0074259927a249a126c019150908f60708118846f198432f87950c5e204434442018ffa08f40eb808f10c107967618c5320d9072e3c08d33066a072c05040418cc2197c14b8f071e0a308c020819083971eb482c86f91b81048613c8120835f189432f41a98ffe197a0bbc07d0ff904b666186a0824b107c3d5404b86a60abc0ec8f5719d2012a090c29d06ea09fa017c613005d042e2968453077902d6226884e814f0d24797407f824a017a025cf55203d00be267851e804b171c34386ae802f07040078025039600bc04d800f004a005c053889d08be1bec54b83af06fa0972012c025001e115405a402f814e0df4096863b19122b340ae87d111622192012c0250136005c053800f08be1bec0bb8d91005e3ee437187850401009604d8017014e003c3f7845f005e00940258449127d012e3eb86e90eaa0802012c00f06fa14541da8ffd0f0a175c0708fb90bea09a40954017801e00940e5800f004a0924085809b0df6012c00780250136029c1b7839902421454085844703ca177c19b86fb1b22143444e8503035204b40af858300fe3f1c43285a7002e1c3c2fa826f07aa34ea0d4c1a90626112453741a98892276a073c89d001d009608580a7001e00942c78447016b026c06985cb0bbe04ac2fa807317d6128405a8270804b0dbc1a6800f0b1e111c0bb809b035e079407381a9016a00942678449097506a600781770352098c04341a986de06a400d83a283cb079c12083e903ca0f220bbc687103d042e126810b014e08dc223800f094211dc1b7834d021a026c15385df035e13443ba87730d821e7c0bb821d04b10936053810b08ee12841b7809b069a163c22381af09a21dcc3cf87750d8204340738177800216445b9410b82ee029c11b809b0bbe15e404e8229021508de28a81218f061e1466a8cfb197e0e84660410b88922092053c00f024206ec44e81cb014e26544c683eb0892026c37d85df08be0ebc1e5810b0b4e17d42eb843d0eae10fa0e5c5cb01a6116411d8237013a10b41d240a7801e04840dd889d0492026c37d845f075e029c0e58d911f721e1428a824d1a160984025c3631632012a126c449132d072e00781210376227422f809b0df60ebc05390570396112400781bb12f20d8c1d383431a1225344c187370ff5072e23b800f03760aac1b882931f46144c1b884491056260c341868100da14d4321863f0bb2134430c874e814f029c4ce851520421e142eb87510bea169c6ed4121801e04841b181cb1b72093404d85df21063a3a0e5c00f0376319401281cb02b218cc04d85df10ca01fc32e41cb8396263417489948243003c09082710e02059e04c809d0af2) (ReplayFast.packedGroup 6 0x4560068a4a821700345214101801a26a207ac37119cd03ce2bd8341052902de00681c3154502467a6841c80ff3a1c3e7405d801a24ac490830d122d011e1b3889d1f760e72014c3291781005e00680171471008e00481bb00e100463228379004604844044009801a070c0108009005229dc0088ab2805306ec0e180290012011c0b38d0b001a2ac44d08aa70e0203fc50d4047801a25f400d805d022a042a014c009038600a4006802114ee00340108ab51566118c41a87468053070c0048029037600341b8807f008e3e8c6858e3f0d0637b455885e10c8a03d40808a86808f00344d28047134101fe006834f111229cc4be8a7107d6118c70b872b0daa1efc3e886e30eb219fc3e78ef91bda35bc2bb814701e61fca023c3eb0e2237a2014c09907ee38746c886fa801300340e18021001206ec0238ab5155e26a4048807f0a1600a203fc00d004229dc4f38701027e3f9451140478012070c0b3800d069e06ec1b8805d023a1164380813f008e278c7f28a1e808f00340dd806d008e281407f8988808f00340dd8047016e2542023c00d06e2011c07f810113e5011e1a78ad11f02011c113807e823b003455589d9133601b400d831315061554525405d801a29cc536897d0e020172014c4591c3a00dc0b58fed001e08d4014825b08d604f208ac873026d02de7f2896280bb03fc4fe4009801a070c010837100ba002453b4091801a29dc044821f151d00260068021037626a455a810d02ce279c189821f151e0034460834d0012155452c4047869a057c7c090171af619fc39a82bb008e317a02ec00d03760dc40b3805d1ea20d3471f810b1f46339c36b83910fa62c446f08ded016e0ad439a85710bc216b42d486170e5207343b0405d801a05ac0dd8371069a01747d186830bc2024407a8a5481230dc47d18ded0c761a0c2eb8385040a05d437e8579004e02442ef4101869a04042aa40f5801a3e8c6f686830ae20d344b989bf10fe0c4c2ec8ce70722378441d80b70e6e14ac0b0814880bb003471f816b08ee29cc4be89fd00ba03d42778d7b026e169c30983851ede347436a820d0cfe03240a1826f0b1a126a085c00d14e625f478d8a5c820300347a983130dc626cc0bd80e11add03fe1b881f719aa1f3479b8f31159a381425783b881eb0fac6db87d10faa1f5c39586b10dd206ac2f080f5088903ee0068aaf01fe2962073c00d141e394455140e596da317408a8b8c819b044c5e840b5801a283c7ef8a648147003413d4097801a3f2a046c00d14b2381c5574089801a3e9a043c00d12123c3446c407b9a46074a03ac00d14ee2a3c43e80a680e30034521801b132501be33082970f2a14a2027c385041a1ef46f940438d7e19b201fc00d108d00e6006804e802f00343ad8a82801f0234104823e801b00e4007800d06c6092400b803f03260e245c88b19111615ec686829500e23a3407e85a70b92010c03780b117ae406c05a8e2680df09241b186f705fa09aa021c00f007e00e4006888b0492005c1c4819306c62e4458c857b052a3a342e4880100f60bfc30885150f061f3457f865b14fe22ac48d403f801e005c03a8038805f01bc372400f802e00e400780cd00f6010c017803f010e1a74007803900f602241c4835b005e1f7c3c187850f9a1d9c67d8cdb1f72342457f819d1af60cac52d81430c2600140b88f57060e126c31d81b714c1022603d8043005e1a7401786e112ed021e01f807b005e021c3c1843f20d224440738912810f00bc487837100f600e400782490f9a2bfc6f68683121a18ec2eb83851ede081414a8175023a233201fc02f007e021c15c8a66807f003c0178039113a2462017c0170072003c066803f010e00bc044800f0146025c072803f010e025c073800f007201ec26784531772175c2f185e50216074c22686e10e8a0ed44c78a7b06d205c433240e98c26055a04bc2b9001e023c819408980f6133c0078039019a003c044809701cb0dc442b82930bae14542238bb8812f039c0b74089801e028c047893a805f003c01c80cd012e00fc043802f0112003c01c803f010e025c421802f06a601ec26782b3089a14543c187850f9a33ec66d8fb90cb6407c3368dc50559025e0078039019a00fc043802f00f6025c1b8885720ae3e8c34085d7088e12942fa85a709de1efc217872e812f00fc043807b099e00bc04b800f00720d4c492843f0f9a2bfc48d8dc50a961e1467d8cdb1f72407c156866c812f01ec13881f120ad00be0078039019a00bc4218a97016a03ea017c07b099e03a41a98039001e092449681f502d63714474831301ca1b5c3e9802f0286175c0b88191012e208a074c93b10862aa2073c4fd0201023e1dd87fd08a6023c5dc8beb07bd03361af8f1081130dc413a403f802e00fc07380890072003c05182490a261e0c3e680cd070204a46a780e8819b01ec28987830f9a2bfc3c28cfb203e050c66d800f007214340988f531af614ec309891b093609841e381c71aca138c23680cc826301ec28987830f9a2bfc3c28cfb0d4202c4007803903ea093453f837109e60b04341863b0cee175c32e877b09c103360668156825300e41af886f0a2502260448039070a039c007824906be06f4289878519f6342435080b11a3e04c446d88430b962672044c129007e039c00785130f0a022409d884319f6)))) (q (q (q (ReplayFast.packedGroup 6 0x17c2074c315026203e419981fd0b42311a03ac039209e41340d582b3053a0c541498211138a02d2020c03d00d6010403a80e8812f025c1a981aa80eb043403a845301d503e6160813705d2095c13f40eb8d0e3b1419485cd138a171c28085f70cbe324c06f81e50c9103a6035810d007a09e402040758b8e1a1c2e6889703a10106035803d00ea00e408681c70d1e16ac02083ad09b2136c2d5868f06ba072a044c10d069501d6035803d037a1a1c03a81f5017a0cdc36d87531b66169c33081190f2a18a4344836480eb01d40de80390d0e3e1c04482b9061a0a9c0ce836b0c6e33ec30987370a3a26bc0b7408980ea1a1c7c3801919f61cdc04484090529022603a80bd00321b6c3a98db30b4e1b543ab86870cc21e5430986290c6e1a2422082c080eb06f401c8687039206ac05e8edb0daa1b6c3ab87530cc236cc3ca86290b4e1a242208136807b01ac01e8075037a00fe03a803f03360ab41008089069203a416d84090e6a1cdc3e6871b19f63b6c7ae82d304f606941318dad0c8a18e473040e9807e080404482ad06d601d40cd80e902f62b4c12b82d304f60694036826281d30ab47d282490692384403680f90c76098c0be882280eb043408081c70d2601d416d865f0c763c3203ac693055a0dd401f841100de1a4c01f841102f6066c330865f0f2a18ec03a8fdd1c4203562f986d50bae1f3434240758d2608dc16f82d2807b0ab4035813b007e066c18780d5007a1a4c1c08d331eb605ea01ec2ad007a040401f819b061e01d4100403d807e066c187829d07120ddc0de82010692108c39a873701021f3438d872919f61c5c13d82431db60b4c0d282630c8a39847c782f30bae05740fd8d0d053205ec0da803d02a203a206ac06b02760b6c17e80d501d606f408040eb82760b6c17e82ad007e066c18780eb1d3903561568373007e066c187829d04020d240408423064e09ec39a871b05e2057406a80750201035631d8f8d0c8a098a01fc10d007d01ae03580d50402047415681bf1c3a049c1d381e902f606ec08081631e3616ec1318c4d004e032c3da82d2824f01ac08e81bf1c3a076406a8201055a02240cd82010342049c808863b0e6e197438b861302a906fe03580d5023a0804156813b062206fc16d82ad04020dac1a681bb071e040439a87210fa506fe10082ad02760c440dd8101069a0b34093883b0442098c31d889e82c70b6c1d381d502f5035603581c1023901ae006816300d606f421d8947044e0aac1758c6501aa06da035c00d032e06fc03581bd044e0034175904d0afe0b3a0dfc00d032e0bb40db8351001a413416783610d1e346c17582450dba2c120b1c00d05da00341688687001a058c0db836f0a3a06fc309863705550dbe00681970d0e0dac12b8f8705550d96077810a869702f41b2816e866f00e400c81aa863f0fac2258406858b08041ad84d905a2071c15884fd03ea02f420c86d50db61b7c3e687530f9619b430983eb0896101c1d7849b02a236dc08542b180720cda12fc19b03de38fc0e441a1837604020c3c10d038e043401c819b0402001409d8371080a020439b827b19f61c0c5068edb05a6023c0bd80bb04be05362d3887481f3175c3e940bf830e02fc45081aa817f061c45080bf202a1c1a05fc255016a02fc0c380f9029a0a4c09e825f1e26169c825820081f30d4407c81a0830f02fc1fb8255021a00e406d834b06a23f6405a831f030e068436d86d90e0a1c641588f13058a08043098518830f02fc15d814d17120a4c3158201030e3c4a18fc13d15de368c6d28bbb09360c7c0a68292869700e40d5834b160a33ec39b8f0303550db60af81370626042a1b2c0bb018a0b3a1a3c37106f6042a19fc2d106e20aac0908081036d06761a68edb033a07240a682a6867b07d408a8e7305710c360fa81c9061a0ae219bc1ab0526342c1004131827a04fc0b081311eba029e67e80a686670afc0408294864f0d243fa871d11010b5e05e8128854b0d8c152862305ad095e186829d0422095c20443259f461a042b8835b20260e4c45e86190e6e16544488cfb082e1e8c3e784610b660fec395418183023e5c013432182f600340cb431f97062dfc1188b5c81f31b6c36c87050e3203e20a7c09b0b72177a010c14f0cfd00360068020863b00344de431b801a1f9a18ac00d1ea10c260068fc885fb003476c42f7801a1d0a177c00d15150bb6006892085d7003448442e9801a27ca16ec00d12e50b6e0068a5885ab003443f42d3801a2aba168c00d12550b3e00689328597003426942c9801a22e2161c00d09a90b060068a38857f003452e42b9801a2a0a159c00d14f90ab60068a8e8557003449c42a7801a2a9a14bc00d13410a560068a868527003454d427f801a294213dc00d156509d60068a1e84e300344d2426b801a2a7a131c00d15690986006883884bb00344cd4259801a2622126c00d12f908d60068992844f003446c4225801a228a100c00d154507d60068a9483e3003444441ef801a27f20e4c00d14d906de006891683570034532419b801a29da0cbc00d11f1064e0068a0482f700345114175801a258a0b7c00d142d059e0068a0e82c300344e3415f801a26fa0a4c00d1365051e0068950827f00344e5413d801a274a09dc00d13cd04c600689de825300344ec4121801a239a08ec00d1281) (ReplayFast.packedGroup 6 0x33206bc051003a158c1e4858707b20f5c04a80a7021d035613382f8819b13d40da8106815315442c38079014e03140c881530c3620140558c5b012e02a2062c189035a029427b80a98022071a052c4991b260292053c4691acd028600e856300a20f2401b85510b0e0f641eb8095021e043403c85531c7a00e40d68097014202966b08412814323146b3401d806e158c02885510b0e0f641eb8095021e043403c801d0aa600e460d8097014213d469d83ef07e235840e98027020a06cc0d68185050a0b1a050c03700a20f5c2b1858707b2025400e85530072306c04b810f09d602840ca8d66814300742a980510b0e0f641eb8095021e01e401380a1036606b407e8d3b1a6e12dc6c340a180a215442c383d907ae02540878079004e02a400e8553021a02841638289020d028608781910972359a00ec03700a215441dd856307b20f5c01d8095021e078c052801d015202ac0ad80a10b961522050c3d7021e04342c380790142029c25f8190814f0cec27a879309f20d7c62881c6814b161c1ec83d7021e043403c80270142040c082817d051a205432440a187ae359c0874095821a01442a8858700f2158c01b8095014a009c0508e59014e103c2458d3a814f11c4239804108f902860868c0e812b00ec2c383d907ae1694050821d00f20252050cbdb16e6044c64340978b0e01e406b40958b221e746ac8bf70595024e62e80cd16d902060408091837605d2040c09907160434190803d012202040f585dd0b763c6c75a809304ea3f1c7238c4d0b4e15ec0e983f3004d02460c980f70103006c1744075808a3da2037c5791ace0a3a035cbeb07cd01a627e835b19f6336c20b819f09de13ac17a40258cd201a400f8025060501a603485b50b821a1c0d740698d0e17cc012c66900d2007c34380250b8216d40d74069804a1a1c03486710cc101a634384fb091e197a012c0250d0e17ea012c669004a116c00f402588b6009400685190c5217ac00780691fa61a1c3678f9d035e197c2d1806f1de601aa037c6870cc602841b3809f05f608fa035c0cf001e022406d8b95172e2e345c28b930a8e014c2548b8b0af22e3a008c6930021011e01c800e805336dc16e401180ba0044023835f1976007c0de8f111a660b741b4865f0c7600a408686690b96202c08a809101c5011e1af8cbb1e220b02008c35f1976007c0de801104b23a6c45a8d330dc601ac15c401180720d7c65d801f037a34cc008824d1d36011c371806b8e3e19da008c35f197604340de801080bb07040074047849a22d40e44011803e0d6c1bd86690cbe011c0718011003e19843ca861317c217cc74a85a71e9e0972023c63b101600a601480b101aa1f3a007c06f037a01d400782d1069a0bb4035808100ba0c440908fa51d52078c1528dbf04a21fe449b85a70fc219bc10380470f7d020600782d100d60bb404081b70ba60d34043cecb1c21020603a800f00d60bb41b182d106d60d3407a8391162202c439a85a71a06011e3e68094801f01bc0b8808700ea09cc1b38081070e172434387ef1a5a13640dc833f1f4a003c0234087823a020403a806f05a20dc440081b702e20e1c6858fa3055637b4341816b0c76175c18382af010e02566db82ea810f0ce424181de810306f4037407580de01d40de82d106e2021c0028121012a04d40b880810a42180c31d8e0f023902060cb812106e206dc189808103b6218c15582cf209e3f5c08e8c3f10e2302a04ac4dd141a06dc04082aa810f01bc03a81bd05a20bb41b88197010e01741888121012a1cc409a408780de06f4168806b06e2065c1ab8e1120aa378203ac19706ae01bc03a82cf037a0bac1bd8197048a0b4404b82ed1b6e1f443ec86ff0d6a0e3c17282e3010d025e1bd8245012e0a6c19587291d8a1cd480b811c812f05c41c382450dda0c1c0fd863b010f17841bd827d0d0901d603783f705d606f4043406f838e01bc13b807480df071c03782cf05d60e0414f811d0d2610440cb80c50b623df45b4408785a20b3c461819680df01bc0e380758d262104043406f838e0bfc0e3806f1fa604741138f83036e0e0478886930f020cac1978331032e07846f980750daa1efc33f87cf1eba050c05882ab09fa05ac7eb81a917a606c411c82bb0a16102c335883f072d01d6196832b07020df466a87cd034e3cc40ae80e1060e2ddc6d8406f838e089c176904d0d2601bc66a8d131006038a037cf1106be1a4c17681b70daa3d741558075026a01bc10f830f024101d6349823680e703b4051404180e62faa01ec34f06b2059a00fc03d00d6010403a8039012e007c34780a1066a34ca00fc06b0072007c024c353069a06aa00fc06b008201d401c801f062a058409f8129027a029c20c401f808201ac01e807500720c5408680970b92007c1378575171a3d5c10a8c6318b2100c19e401f862a17241b380150092007c136821304963e642a0404986ce01243438fe8812f00e408680eb01f20c5404b80e901b6022408c8481177607cc7f1411982ce064c72b816e81f300e407c816f03de064c0de83b102e903e601c8089021a036c34783611faa03ac24082bf03920d5c0de8e93049903ae01c8149025202fc09f8161037a0ec40a340e9839202fc0f7407580d600f402085c7209a00e403a904f0d0e27142e681d106e2187c074857b08a6)) (q (ReplayFast.packedGroup 6 0xe1c0b881e7047e3e940dc834703f6082c10484e5007e0e4c39a87cd0d061a042eb863b00a2199412587e10b9d001e22d845f001e027c0188453000e005c2f585ed0e1e2ecc00a8faf013e08fc1208fa50b02099432f821b08c9005e22d801f0cd2117c0078049013e00c42298053002e08fc0fd803f00ae07745d480e3002a05cc20a4057909a0c22029c3891a7d00fe0fa8283021500c622f845b038d00b608683d707860eec60780e48057036c12486c8803b00941584013821a011c0028025007e007418680bd20361b5436f87cd0f9635b43098012803b04340238005004a00fc1b8839501ea2e0439b80890572072467d8d091f4a01b40ce832b019e05a40f640139eb21972001c10d008e009410082c500920e240fa80bd08321b6c36f87530f961d1c18f800308c20ebc6f78494800707d401280bd021a011c02484190db6007411e80de8003004c5b2802d1812309c120800105c20b9c6128c7f00b100060098b65184e30c41188c2f005a302402b8001010a1ae435e86f51ab21e3c1658c25094212a42bc8c2a8003004c5b28c27186230bc0168c0900ae000c0158031170e30a402d84a1095230ac1eb8c2d00020b0c23b8e431866151c02985791849000602b82310ed61dd436686c10e4e05940008319062e044c7f5405b8da60b2a016c02d186101660548c2a805b004c5b2802d0462309a016c5910f3e01640098b65005a032202cc7730616004c5b28c2f00b230941658085094215e402d8c2a80b3004c5b280590109004e02f83d9185630c42b68013185e018c60482cb0ed62f54032406380be0f646158c310ada004c0318c2e80cb004c0568c2d03fe10cc2188065176a30d4612828d1a5d017e6148c31185e063c17b8bee802702b4250805f185a30bc0578c2b07b201046188c29186a0bdc2b483ff17de2e1c0098c09110a1f0a057cc41185d02b661783db07ba30c46158c2905ee2fbc0578c2f18620f7461483db185615b417b8bef03163024031c2cb00c602b2057cc2f0952062c60440a9985e02bc2548c09015201f46188c27048208c41808c25018a1e7c185842b019306245f740c598d630dc32b8c3a815f016c6178c310ada0b2c056cbfd03fd02a6617831b1871029e0dd825c814b198432f80790bf1028601280a50142263a052c1c5052d02864d1834f06e20a5c05088d51dda0e4c4cb873508ae1f3434185d7110502860e18296812f064c1888148812b36dc1604083813608a203cc605039d01be6ae806e80ef3b6c19b4051870e0602004c38b001100ee0678fcf01c500de04184a9094e308201acc13010612ac640401d840207d4135829309621f3a005c0510ac601e41ec83d7012a002c69b801d025600d41e4803702d6032201bc00b1a6e154c2b18051006a0f242c3801d007601e45e2814a806b00dc028855107ae02542c383d9003a04ac03c80d301a2107c2a985f5006a11c469d4035881e01dc79d401d8b0e158c0288551006e0f5c00e80a10bea01e404a800f1836025c0058d37014a0f2401a859f03a634ec1fa84cd0ca602b43138e2301aa07e201ac03509e9029660d8d3b014a074c1f78195004e094c09283f2814b133432986071c460fc40bf40a18b0e028400585e68143007400783d70b3a229201ac4691a75002e04a801d006e01441eb803b0ac60f6410180a1014a00d42ce800b001e306c04b85e90a49002e2b18051079206ec09583b704d2052c0ac85d51042002a01ac56300a200dc1eb801d012a028405283c900760f64053812b076e09a401a80a907ae0f6409581bb0792080c0058e3c81530f5c09585510272037437e83290152316c20982d8815312fc71e40a7806e01441eb801d012a028405280a704d2036a053c01d00a200dc1eb8095014202942c38079014e34ec12780af0b3e13ac0288563001e306c1e480a90312214a054c6210931029e00e800f012e158c0288c1b006e15441eb8095014202941e48079004e11b470f84f4814b161c1ec8079083e103420d812b086a003c0548026814302942b1809501420a2c143858700f2029c34a8e471a75029e14582870076080c04a801d006e01442a880790ac607e41328345025e029c00780c91f661a52053c5511836025c0e1840f0f7213d2052c01d012a0f5c1ec812b114a003a050c3d70be902561eb80a5051a17d42c38d67012a364420d80a5050a0a2400e803700a215442b1858707b2028406284e3014e03340fc82670211033615182c71c15031620d840d006e13d423785bf0aa60b1c0c840a99a76025c0ca40a5815202546c880a50b9636442a985871c8e096a054c5871acd02962b180951b22029405483d70b0e359c69b858700f2322c2a48ebf084e13241f78532815334dc2c38d670ca21742052cd370b0e01e45e240a1897212fc19d4095812a1234050803700a200740528153014f154403c8027113202ac007809709e9029603c803700a215440508095092632642c380791a7602ac25e865c812b0f640c8803700a215442c380a100f206b404a80a701490256028858700f2025469b889902da34ea050c051003a161c03c84f70922003c05088991a7605b443240a18b0e124400e84f7001e34dc04ac86502f2359a00ec03700a215441eb85630b0e0f6403c810d012a043c00e83c9014202a469b816b004e02ac06b80c51ac6) (ReplayFast.packedGroup 6 0x3400f80110202006c19081d505b60014006800f01ee04ec022814e80370014006801f002204041a1801b05b5005e0088016802734dc6ec83e6802300fc002c005002200e4009401180220012003c0030bf500160038ce1000a0dc400f8cc9007201241c98eed117a34e439a87370a9e184c3e6871b039a33ec32e87cf0c7602e4059801d012a009c67d867f028a212415e83cd0b3201842d987a50d3d0076002801f19f61f3c059867f0a9e09dc01682b50f521bfa003c03919c2043400e8025034a001a012c0250402043400e800505660ddc0d58355044a0b140718aff00861f44309861719f6336c424865d09de166420b841908d600ac2b386548017000c821849f0b8a3da4348809f000a0fa40058e1d038d00c629180a4804f36dc09b4019871e1cdc66d86a3014d005e1be83710469005600d82c0800b06f40188a0d070e05c40dd803b000a0054124806f006a18ec00b808f001e009c0018182802f00940078e0f030d005600280310376003c0128017016202f400a801905a50056023804d002a0d1c12a84fd109a04dc16a90131f461a0c30b8324809b07d400cc5cb1d01005e1a380310376011c024800f002e1f3c36d86c700fe042c1b28e89022e05dc0fa4017868e001401881bb008e012400780250336080416d801705a6172c1c9873719f606640a181d6802f006436a87570881001600281bb001e013400b80bb02ce2134174404d800a06ec007802502f60b6c1228c030501005e3e786d519f61c2439b901702163c040b34005806206ec0078171004a00140c3800f008e0134309901302ce005c05d814d16d10136026805719f61cdc80b80b50001015e3e7867f0112050c4478156806300fc08681bd003900a61b8803100ae024401481bb04b100a600f837103ee1f3457f805f0376313405080290196063418e842118be121436b405f837609c202bc01f069e017c22c801f064607dc66a87cd00363cdc7988acd058203fc0ae80e10c760bbc2658c4d01860f4402b4031803e00c40318e3f06460ae2031c01f069e017e0c98eb51ada184c0438081012d00c60488e3f014d0076007801d003e19a4158800f008e00740168371006100b600f81f103560afc1b8802d202d00c600e801f001e342c80b82c9052a00b67768030803b00b4023802500be00740cd81ab109a04da02fc27b0526213413f401d805a0d1c02380491eba33ec39b8393003900b600e8047001e01240128371030e404c80b8eed0e6a1cdc3e681cd19f6336c6f686830bfa00b200ec01d001d00de0508f5d049900d601b803480b70d3c28d40599d563c0a02bc0d10749014e0a3801b02bd01466b78028801b0034007404b813a38741f3800b07d100fe0dd800e80630dc439a87370f9a33ec66d8ded0d0618fc016c5710bb200ae6bd84ef1c42224a009c693004a000c00990590f5a17e4291814100f1009e22581f4800f009c003809f001e01dc36d8753017a000c5e5831e804f003c0038047005607d46e28027022900ae0e481f50006007c18682b901b20a9c04f83e707d200b40494015909a0452003c031001e005409e82d7000d0056018800f008e009401f802b0896003c0fa82d30626405c42680f50e6e005408a403f8062000c0238049007e07d40e4831318b900fe00783eb017a106436d86c70ea6047c5ee8406806300c400f800f002200e47e980128063003c33480110072004a015c44b0391004e001869320b217ec29180a51ebe08ca001c45b08be011c0098003001e114c223801120b202240de8da5000201cc37380a2802b33ec0ce81c9016202242ba82d31982404c7dc8613056a012a009c45f08b6003c2298013002a02f40fa401588b6114c22f800f0006004c16b8047009200540e48313004a0b4c80990551c21009e012884d05a5005622d845f001e02f4009c45b08be011c001800f08a6004c00b8015025202fc0a4401782ce02fc0fa401588b6117c02384530006003c00980e901b60c4c5c6401388b6117c0018453088e004c00a8047001e005c0d583650259005e0238049001e009c363811b068e005c39b8cfb00ee03bc08a4017802e0e34744836c804f1b6c39d8077002f07241238114802b117c22d84530006011c00784470492005408d86c519f6221c03b801f030e07d4060819c802b117c22d84530006004c023801503ea072418980f4802b038422d845f008e0124001800f08a6111c20c86db0d8e047c03e8015062a2ea476b802a802b111c22f845b001e011c02484190db61b1c08f807d0ea6092407083851a7e17b41c2831f1f3a0ebc03783e4802704f4003c3710f41000e22d845f008e0094001845308b6117c00780db000e08740e381a3002a004c309866101ce16f404485ed0bde2e645cb8b950b2a15a42a3858b0f360dc412f90170c2e1cd40e68218802b117c22d800f0006114c00380e70346404c009c025003e05ec080800501f5001e349800308be114c06d845b001e02245ce400388b6004422f845b008e001c00a809f047e07ec229845b08be003c00f80310006155c40387b3007d000e0098002802b001c070845b08be003c04f803108a637141c381711f763b0c0f38067047e009c0fd820b015600542f585ed073a0d1c01f8367011a400433040158cca1f8403d400788b6117c0078049013e00c422980071b8a))) (q (q (ReplayFast.packedGroup 4 0x3dbc12e4027804e193c2f28204804f0e14014802700561944102402b870a00a40018027052238dc1a040298c960c12013c5d7000a003c0e0800b0b4e006c00887e10af600f42ae82230f2e051a010ce3f02e90076002805c8033001400781c1002208d40178070802f002c002800f004233ec39b8371175a002a00ac0150006002c00e834f002e0e4c002800f0e6a1cdc66a8cfb1ade1f3c070801880431f3c00cc0b10f750056008801d00360c74002825904c2004c007800b002e005411d825d07d60d3c1c88e110fa6378458886d70e6a190c31f86450bb2153c397877908fe04ca00ac011000a003c001834f02ea00641c7873719f601a401480368027002c00e801300220b7400d8011063a016a009c005001e000c005801d069e005c008801304aa008402c9009002a1cd439b8cd5039a33ec6b7901b01c203c4058803302220e943618053018e0c441fe8c5c802700140078003002602646ec801f044600966cf900b0a5a14bc62740138006006c009801f07d22bbc5bc401f829207540af401b800a006c007401d800a003c00d8005001e04f442e8c7f0105006e04c80030095002e002800f0036003405b8009003e007409d8005001e21cc0058f9c803b0014006800f016e007c00d800902f2026c0c8814303360c4c36b401b800a) (ReplayFast.packedGroup 3 0x3c00085110012006c0088c61045e005600f8146801b0014007801d00460026002800f038200240068005001e000c00a809b10ba01ac020804e8013000c00485f4801b000c00485f5000a003c00a801b0bca19441c2849f03c21e4432e82a90246157c0794009800a003c00481c10029002600d8005001a003c1c280090ca201d40f081790cba0aa404d8123056e3f72004c009000a003c0e0801b029e04f2004c005001e009c107820d00120e1400187ff04b6032c29e82a90116078472e4009804e083c1c28005001e00841a187e100120aa40f04021800a003c0e0800b0b4e13bc3df802900223dbc01040298022)) (q (ReplayFast.packedGroup 2 0x7400480130542002c00083630006004400c8acb002e1f4437180e100a1001600d8009003a3da40094001801e002400d8003000200140128228800b2bbc27483e3042e367a000c00f0012006c0018001000a08b4115801509d22dcc02a8c7b20be16042188c9a802b088c007c0090036004400a4005800a) (ReplayFast.packedGroup 0 0x600140008006800b00043308559006100063488005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25824 : (runProg 6 (evenMask 217) (s25824,get4 s25824 0) p25824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h63 h64 h76 h80 h88 h92 h100 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u127 := (R u63 Z3211 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5443,Z960,Z960⟩,⟨Z1940,(R (R Z7236 u24 24) u88 88),Z1940,Z1940⟩,(R u49 Z2907 49)⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z4404,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1172 u24 24),Z5673,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2150,(R (R Z7658 u24 24) u88 88),Z2150,Z2150⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z347,Z4815,Z347,Z347⟩,⟨Z1406,(R (R Z6404 u24 24) u88 88),Z1406,Z1406⟩,(R u109 Z2363 109),Z3527⟩,⟨⟨Z555,Z5247,Z555,Z555⟩,⟨(R u93 Z1581 93),(R Z6910 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2614 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5497,Z992,Z992⟩,⟨Z1971,(R (R Z7341 u24 24) u88 88),Z1971,Z1971⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z195 1),Z4532,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5741,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R Z7705 u92 92) u108 108),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z380,Z4844,Z380,Z380⟩,⟨(R u29 Z1470 29),(R (R Z6478 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u80 Z2477 80),Z3582⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5293,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6994 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z5536,(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7516 u92 92) u116 116),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u14 Z264 14),Z4701,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1329,Z6036,Z1329,Z1329⟩,Z2234,Z3359⟩,⟨⟨Z455,Z4896,Z455,Z455⟩,⟨(R u93 Z1497 93),Z6564,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2519 113),Z3620⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5338,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u100 Z1752 100),Z7093,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u120 Z2771 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4294,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z5601,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2083,(R (R (R (R Z7637 u24 24) u88 88) u92 92) u116 116),Z2083,Z2083⟩,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z300,Z4788,Z300,Z300⟩,⟨Z1360,(R Z6212 u116 116),Z1360,Z1360⟩,(R u109 Z2317 109),Z3460⟩,⟨⟨Z530,Z5216,Z530,Z530⟩,⟨(R u93 Z1530 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2557 113),Z3704⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7127 u64 64) u92 92),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u63 (R u39 Z2807 39) 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4031,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5455,Z970,Z970⟩,⟨(R Z1948 u46 46),(R (R Z7308 u24 24) u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z4449,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1191,Z5691,Z1191,Z1191⟩,⟨(R Z2159 u46 46),(R (R Z7662 u24 24) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z351 u103 103),Z4821,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1410 u92 92),(R (R Z6454 u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2421 109),Z3536⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5253,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1593 93),Z6956,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3763⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨Z999,Z5512,Z999,Z999⟩,⟨Z1975,(R (R Z7502 u24 24) u88 88),Z1975,Z1975⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z232 65),Z4536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5800,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z7747 u64 64),Z2198,Z2198⟩,Z3327⟩,⟨⟨(R u80 Z397 80),Z4853,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1484 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2492 49),Z3589⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5305,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7039,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2742,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4261,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5553,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2032 39),(R (R Z7568 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z276,Z4769,Z276,Z276⟩,⟨Z1342,Z6072,Z1342,Z1342⟩,(R Z2238 u108 108),Z3399⟩,⟨⟨(R u14 Z476 14),Z5196,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1501 29),(R Z6600 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2524 49),Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z7099,Z1763,Z1763⟩,(R u120 Z2775 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5618,Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R (R Z7643 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3158⟩,⟨⟨(R u39 Z307 39),Z4797,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1369,Z6228,Z1369,Z1369⟩,(R u109 Z2321 109),Z3465⟩,⟨⟨(R u76 Z539 76),Z5223,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1553,(R Z6807 u92 92),Z1553,Z1553⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨Z923,Z5418,Z923,Z923⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7154 u108 108),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R u120 Z2868 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z5462,Z981,Z981⟩,⟨Z1960,(R (R Z7333 u24 24) u88 88),Z1960,Z1960⟩,Z2942⟩,⟨⟨(R u76 Z178 76),Z4463,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1196 u88 88),Z5718,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2180,(R (R (R (R Z7667 u24 24) u88 88) u108 108) u116 116),Z2180,Z2180⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z357,Z4829,Z357,Z357⟩,⟨Z1418,(R (R Z6462 u24 24) u88 88),Z1418,Z1418⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3543⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5262,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6974 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R Z2653 u36 36) u56 56) u60 60),Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z5521,Z1009,Z1009⟩,⟨(R u39 Z1983 39),(R (R (R Z7506 u24 24) u88 88) u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2987 124)⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨Z1309,Z5838,Z1309,Z1309⟩,⟨Z2209,(R (R Z7781 u64 64) u108 108),Z2209,Z2209⟩,Z3335⟩,⟨⟨(R u1 Z414 1),Z4870,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1488 93),(R (R Z6512 u92 92) u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2508 113),Z3596⟩,⟨⟨(R u80 Z757 80),Z5320,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1730,Z7054,Z1730,Z1730⟩,Z2754,Z3847⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4269,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5567,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z2067 100),(R (R (R Z7572 u24 24) u88 88) u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 Z3035 124)⟩,⟨⟨Z286,Z4773,Z286,Z286⟩,⟨Z1352,Z6118,Z1352,Z1352⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3428⟩,⟨⟨(R u76 Z488 76),Z5203,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),(R Z6636 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2528 49),Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5367,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1800 100),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2779,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4328,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5633,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7648 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3202⟩,⟨⟨(R u39 Z315 39),Z4802,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1381,(R (R Z6248 u24 24) u88 88),Z1381,Z1381⟩,(R u109 Z2325 109),Z3495⟩,⟨⟨(R u76 Z544 76),Z5229,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2586 49),Z3729⟩,⟨⟨Z930,Z5425,Z930,Z930⟩,⟨(R u109 Z1906 109),(R Z7204 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 (R Z2887 u116 116) 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z5479,Z986,Z986⟩,⟨Z1966,(R (R (R Z7337 u24 24) u88 88) u116 116),Z1966,Z1966⟩,Z2964⟩,⟨⟨(R u76 Z184 76),Z4520,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1200,Z5732,Z1200,Z1200⟩,⟨(R Z2185 u108 108),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3318⟩,⟨⟨(R Z375 u16 16),Z4836,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R (R Z6470 u24 24) u88 88) u116 116),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,Z2469,Z3566⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5279,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z6978 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2688 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4233,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),Z5527,(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨(R u39 Z1993 39),(R (R Z7510 u24 24) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2997⟩,⟨⟨(R u14 Z258 14),Z4653,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1322,(R (R Z5984 u24 24) u88 88),Z1322,Z1322⟩,⟨Z2230,(R (R (R Z7822 u64 64) u108 108) u116 116),Z2230,Z2230⟩,Z3351⟩,⟨⟨(R u65 Z434 65),Z4884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z6544 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2512 113),Z3616⟩,⟨⟨Z776,Z5329,Z776,Z776⟩,⟨(R Z1736 u36 36),Z7086,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u120 Z2764 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4285,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,Z5579,Z1105,Z1105⟩,⟨(R u120 Z2072 120),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩,⟨⟨(R Z295 u78 78),Z4779,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1356 u92 92),(R (R Z6186 u24 24) u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2313 109),Z3454⟩,⟨⟨(R u76 Z501 76),Z5210,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),(R Z6664 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2553 113),Z3682⟩,⟨⟨Z883,Z5385,Z883,Z883⟩,⟨(R u100 Z1848 100),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 (R u39 Z2801 39) 63),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4369,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5654,Z1161,Z1161⟩,⟨Z2139,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2139,Z2139⟩,Z3208⟩,⟨⟨Z332,Z4808,Z332,Z332⟩,⟨Z1400,Z6284,Z1400,Z1400⟩,(R u109 Z2357 109),Z3506⟩,⟨⟨(R u76 Z548 76),Z5238,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),(R (R Z6889 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2590 49),Z3735⟩,⟨⟨Z934,Z5434,Z934,Z934⟩,⟨Z1931,(R (R (R Z7231 u24 24) u88 88) u108 108),Z1931,Z1931⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,Z5447,Z967,Z967⟩,⟨Z1943,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1943,Z1943⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z164 u36 36),Z4416,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1173 u24 24),Z5675,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2151,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2151,Z2151⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4817,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1407 u92 92),Z6412,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2381 u78 78),Z3528⟩,⟨⟨Z557,Z5249,Z557,Z557⟩,⟨(R u93 Z1582 93),(R Z6911 u116 116),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2615 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4207,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z5501,Z993,Z993⟩,⟨Z1972,(R (R (R Z7342 u24 24) u64 64) u88 88),Z1972,Z1972⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z200 1),Z4533,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5745,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,(R (R (R Z7712 u92 92) u108 108) u116 116),Z2191,Z2191⟩,Z3324⟩,⟨⟨(R u80 Z381 80),Z4847,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1474 29),(R (R Z6480 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u80 Z2481 80),Z3585⟩,⟨⟨Z724,Z5296,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7009 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2720 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z5537,Z1042,Z1042⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7521 u64 64) u92 92),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u14 Z265 14),Z4702,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1330,(R (R Z6054 u24 24) u88 88),Z1330,Z1330⟩,Z2235,Z3372⟩,⟨⟨Z459,Z5193,Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z6566 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2521 113),Z3633⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5343,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u100 Z1753 100),(R (R Z7095 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u120 Z2772 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4296,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z5602,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z302,Z4790,Z302,Z302⟩,⟨Z1362,Z6216,Z1362,Z1362⟩,(R u109 Z2318 109),Z3462⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨(R u93 Z1531 93),Z6793,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2558 113),Z3710⟩,⟨⟨Z920,Z5403,Z920,Z920⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7138 u108 108),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u120 Z2817 120),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5457,Z971,Z971⟩,⟨Z1951,(R Z7309 u92 92),Z1951,Z1951⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z172 76),Z4450,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1192,Z5693,Z1192,Z1192⟩,⟨Z2170,(R (R Z7663 u24 24) u88 88),Z2170,Z2170⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z352 u103 103),Z4824,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1411 u92 92),(R (R Z6456 u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R Z2433 u103 103) u127 127),Z3538⟩,⟨⟨(R u76 Z593 76),Z5256,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,(R (R Z6959 u24 24) u88 88),Z1606,Z1606⟩,(R (R Z2650 u56 56) u60 60),Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4217,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z5514,Z1003,Z1003⟩,⟨Z1976,(R (R Z7503 u24 24) u88 88),Z1976,Z1976⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z233 65),Z4546,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5802,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z7750 u108 108),Z2199,Z2199⟩,Z3328⟩,⟨⟨(R Z402 u88 88),Z4854,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1485 93),(R (R Z6488 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2505 49),Z3591⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5315,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2743,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5554,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2034 39),(R (R Z7569 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z277,Z4770,Z277,Z277⟩,⟨Z1343,(R Z6074 u108 108),Z1343,Z1343⟩,(R Z2239 u108 108),Z3417⟩,⟨⟨(R u14 Z477 14),Z5197,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1502 29),(R Z6602 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5358,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z7100 u108 108),Z1765,Z1765⟩,(R u120 Z2776 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5619,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7644 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨Z1370,(R Z6232 u64 64),Z1370,Z1370⟩,(R u109 Z2322 109),Z3467⟩,⟨⟨(R u76 Z541 76),Z5224,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),(R Z6812 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2577 49),Z3725⟩,⟨⟨Z924,Z5419,Z924,Z924⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7174,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2869 120),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4190,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z5474,Z983,Z983⟩,⟨Z1961,(R (R Z7334 u24 24) u88 88),Z1961,Z1961⟩,Z2946⟩,⟨⟨Z179,Z4486,Z179,Z179⟩,⟨(R Z1197 u88 88),Z5719,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R (R (R Z7668 u24 24) u88 88) u108 108),Z2182,Z2182⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z360,Z4831,Z360,Z360⟩,⟨Z1424,(R (R Z6464 u24 24) u88 88),Z1424,Z1424⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3559⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5263,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z6975 u24 24) u88 88) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R (R (R Z2654 u36 36) u56 56) u60 60),Z3771⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1010 u24 24),Z5523,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z7507 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u14 Z249 14),Z4597,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1310,Z5845,Z1310,Z1310⟩,⟨(R Z2210 u47 47),(R (R Z7797 u108 108) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3337⟩,⟨⟨(R u1 Z415 1),Z4871,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1489 93),Z6538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2509 113),Z3613⟩,⟨⟨(R u80 Z758 80),Z5322,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1733 u36 36),(R (R Z7056 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2757 u56 56),Z3848⟩⟩,⟨⟨⟨Z88,Z4270,Z88,Z88⟩,⟨(R u93 Z1088 93),Z5570,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z7574 u24 24) u88 88),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3041⟩,⟨⟨Z289,Z4775,Z289,Z289⟩,⟨Z1353,(R (R Z6122 u24 24) u88 88),Z1353,Z1353⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3430⟩,⟨⟨(R u76 Z489 76),Z5206,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6650 u64 64) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2529 49),Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5368,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1801 100),(R (R Z7108 u24 24) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2780,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4334,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5638,Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R (R Z7650 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3205⟩,⟨⟨(R u39 Z318 39),Z4804,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1382,(R Z6252 u92 92),Z1382,Z1382⟩,(R u109 Z2326 109),Z3496⟩,⟨⟨(R u76 Z545 76),Z5230,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z6823 u24 24) u88 88) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),Z3730⟩,⟨⟨Z931,Z5426,Z931,Z931⟩,⟨(R u109 Z1917 109),(R (R Z7215 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4197,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5489,Z988,Z988⟩,⟨Z1967,(R (R Z7338 u24 24) u88 88),Z1967,Z1967⟩,Z2965⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4525,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1254,Z5733,Z1254,Z1254⟩,⟨(R Z2186 u108 108),(R (R (R Z7674 u24 24) u88 88) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3319⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4838,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R (R Z6472 u24 24) u88 88) u116 116),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u80 Z2470 80),Z3572⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5280,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u80 Z1648 80),(R (R Z6979 u24 24) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2694 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5530,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u39 Z1996 39),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2999⟩,⟨⟨(R u14 Z261 14),Z4654,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,Z6016,Z1323,Z1323⟩,Z2231,Z3352⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),(R Z6548 u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2513 113),Z3617⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5331,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u100 Z1749 100),(R Z7088 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2768,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4286,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R Z297 u78 78),Z4782,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z6188 u24 24) u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2314 109),Z3455⟩,⟨⟨(R Z510 u78 78),Z5211,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6680,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2554 113),Z3684⟩,⟨⟨Z894,Z5388,Z894,Z894⟩,⟨(R u100 Z1851 100),(R (R (R Z7112 u24 24) u88 88) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u63 Z2802 63),Z3982⟩⟩,⟨⟨⟨Z139,Z4380,Z139,Z139⟩,⟨Z1164,Z5656,Z1164,Z1164⟩,⟨Z2140,(R (R (R Z7654 u24 24) u88 88) u116 116),Z2140,Z2140⟩,Z3209⟩,⟨⟨Z334,Z4811,Z334,Z334⟩,⟨Z1401,Z6350,Z1401,Z1401⟩,(R u109 Z2358 109),Z3512⟩,⟨⟨Z550,Z5240,Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6890 u92 92),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2591 49),Z3738⟩,⟨⟨Z936,Z5436,Z936,Z936⟩,⟨Z1934,(R (R (R Z7232 u24 24) u88 88) u116 116),Z1934,Z1934⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4024,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z968,Z5449,Z968,Z968⟩,⟨(R Z1945 u46 46),(R Z7265 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z4426,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1186,Z5678,Z1186,Z1186⟩,⟨Z2152,(R (R (R Z7660 u24 24) u88 88) u108 108),Z2152,Z2152⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z349 u103 103),Z4819,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1408 u92 92),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2409 109),Z3531⟩,⟨⟨Z558,Z5251,Z558,Z558⟩,⟨(R u93 Z1590 93),(R (R Z6920 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2616 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5509,Z997,Z997⟩,⟨Z1973,(R (R Z7489 u24 24) u88 88),Z1973,Z1973⟩,Z2978⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5796,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2192,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2192,Z2192⟩,Z3325⟩,⟨⟨(R u80 Z384 80),Z4850,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1477 29),(R (R Z6482 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2482 u108 108),Z3586⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5298,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7015 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2731,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5540,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z7551 u64 64) u108 108),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u14 Z267 14),Z4704,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1332,(R (R Z6056 u24 24) u88 88),Z1332,Z1332⟩,(R Z2236 u108 108),Z3393⟩,⟨⟨(R u14 Z465 14),Z5194,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1499 93),(R Z6568 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2522,Z3637⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5345,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1755,Z7097,Z1755,Z1755⟩,(R u120 Z2773 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4306,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,Z5603,Z1138,Z1138⟩,⟨(R u45 Z2090 45),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u39 Z304 39),Z4792,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1364,Z6220,Z1364,Z1364⟩,(R u109 Z2319 109),Z3463⟩,⟨⟨(R Z533 u12 12),Z5220,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2574 u116 116),Z3715⟩,⟨⟨Z921,Z5406,Z921,Z921⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7139 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u120 Z2820 120),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5458,Z979,Z979⟩,⟨Z1956,Z7310,Z1956,Z1956⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z175 76),Z4452,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1193,Z5696,Z1193,Z1193⟩,⟨Z2171,(R (R Z7664 u24 24) u88 88),Z2171,Z2171⟩,(R u120 Z3304 120)⟩,⟨⟨Z353,Z4826,Z353,Z353⟩,⟨Z1414,(R (R Z6458 u24 24) u88 88),Z1414,Z1414⟩,Z2435,Z3540⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5259,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2651 u36 36) u56 56),Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4218,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z5516,Z1004,Z1004⟩,⟨(R u39 Z1978 39),(R (R Z7504 u24 24) u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u65 Z239 65),Z4547,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5805,Z1304,Z1304⟩,⟨Z2204,(R (R Z7753 u64 64) u108 108),Z2204,Z2204⟩,Z3331⟩,⟨⟨Z406,Z4857,Z406,Z406⟩,⟨(R u93 Z1486 93),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2506 113),Z3594⟩,⟨⟨(R u80 Z755 80),Z5316,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7041 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2751,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5557,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2039 39),(R (R Z7570 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z283,Z4771,Z283,Z283⟩,⟨Z1350,(R Z6076 u108 108),Z1350,Z1350⟩,(R Z2240 u108 108),Z3422⟩,⟨⟨(R u14 Z478 14),Z5199,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6604 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2526 49),Z3647⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5361,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1789 u36 36),(R Z7101 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2777,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z5620,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z7646 u24 24) u88 88) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u39 Z309 39),Z4800,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1376,Z6244,Z1376,Z1376⟩,(R u109 Z2323 109),Z3488⟩,⟨⟨(R u76 Z542 76),Z5226,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2578 49),Z3726⟩,⟨⟨Z926,Z5420,Z926,Z926⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7176 u24 24) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u120 Z2874 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5475,Z984,Z984⟩,⟨Z1962,(R (R Z7335 u24 24) u88 88),Z1962,Z1962⟩,Z2952⟩,⟨⟨(R u76 Z181 76),Z4494,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),Z5720,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u108 108),(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u120 Z3310 120)⟩,⟨⟨Z366,Z4832,Z366,Z366⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R (R Z6466 u24 24) u88 88) u108 108),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3561⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5266,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z6976 u24 24) u88 88) u116 116),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2682 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5525,Z1018,Z1018⟩,⟨(R u39 Z1987 39),(R (R Z7508 u24 24) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2989⟩,⟨⟨(R u14 Z255 14),Z4602,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,Z5855,Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R Z7799 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3339⟩,⟨⟨(R u1 Z420 1),Z4874,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1490 93),Z6540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2510 113),Z3614⟩,⟨⟨(R u80 Z759 80),Z5325,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1734 u36 36),(R (R Z7083 u24 24) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u120 Z2762 120),Z3850⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4271,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5572,Z1095,Z1095⟩,⟨(R u100 Z2069 100),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z3051 u127 127)⟩,⟨⟨Z292,Z4777,Z292,Z292⟩,⟨(R Z1354 u92 92),(R (R Z6124 u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3451⟩,⟨⟨(R u76 Z499 76),Z5208,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5371,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z7109 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2785,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4336,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z5641,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2133,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2133,Z2133⟩,Z3206⟩,⟨⟨(R u39 Z320 39),Z4806,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,Z6256,Z1383,Z1383⟩,(R u109 Z2328 109),Z3498⟩,⟨⟨(R u76 Z546 76),Z5233,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2588 49),Z3732⟩,⟨⟨Z932,Z5429,Z932,Z932⟩,⟨(R Z1920 u103 103),(R (R Z7229 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5492,Z989,Z989⟩,⟨Z1968,(R (R Z7339 u24 24) u88 88),Z1968,Z1968⟩,(R Z2970 u60 60)⟩,⟨⟨(R u100 Z186 100),Z4526,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u29 Z1255 29),Z5736,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2187,Z2187⟩,Z3320⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4840,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z6474 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u80 Z2471 80),Z3575⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5283,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2708 113),Z3797⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1039 u92 92) u116 116),Z5533,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7512 u92 92),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u14 Z262 14),Z4656,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,Z6020,Z1327,Z1327⟩,Z2232,Z3355⟩,⟨⟨(R u65 Z447 65),Z4889,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z6556,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z3618⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5333,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u100 Z1750 100),(R Z7089 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2769,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4289,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),Z5593,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z2074 100),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124)⟩,⟨⟨(R Z298 u78 78),Z4785,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1358,(R Z6192 u92 92),Z1358,Z1358⟩,(R u109 Z2315 109),Z3456⟩,⟨⟨Z512,Z5213,Z512,Z512⟩,⟨(R u93 Z1527 93),Z6714,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2555 113),Z3688⟩,⟨⟨Z898,Z5397,Z898,Z898⟩,⟨(R u100 Z1857 100),(R (R Z7116 u24 24) u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u63 (R u39 Z2804 39) 63),Z3983⟩⟩,⟨⟨⟨Z141,Z4394,Z141,Z141⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,⟨Z2145,(R (R Z7655 u24 24) u88 88),Z2145,Z2145⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z340,Z4813,Z340,Z340⟩,⟨Z1403,(R (R Z6354 u24 24) u88 88),Z1403,Z1403⟩,(R u109 Z2360 109),Z3521⟩,⟨⟨Z551,Z5242,Z551,Z551⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6905 u24 24) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2612 113),Z3739⟩,⟨⟨Z941,Z5438,Z941,Z941⟩,⟨Z1936,(R (R Z7233 u24 24) u88 88),Z1936,Z1936⟩,(R u49 Z2895 49),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4025,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,Z5452,Z969,Z969⟩,⟨(R Z1946 u46 46),(R (R Z7277 u64 64) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z4434,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1187,Z5688,Z1187,Z1187⟩,⟨Z2156,(R (R (R Z7661 u24 24) u88 88) u116 116),Z2156,Z2156⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R Z350 u103 103),Z4820,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1409 u92 92),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2412 109),Z3533⟩,⟨⟨Z564,Z5252,Z564,Z564⟩,⟨(R u93 Z1591 93),(R (R Z6947 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2617 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z5510,Z998,Z998⟩,⟨Z1974,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1974,Z1974⟩,Z2982⟩,⟨⟨(R u65 Z227 65),Z4535,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5797,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z7734 u108 108),Z2197,Z2197⟩,Z3326⟩,⟨⟨(R u80 Z390 80),Z4852,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6484 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2490 49),Z3587⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5301,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7021 u64 64) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2734,Z3814⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,Z5552,Z1065,Z1065⟩,⟨Z2030,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2030,Z2030⟩,(R Z3023 u60 60)⟩,⟨⟨Z270,Z4768,Z270,Z270⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,(R Z2237 u108 108),Z3395⟩,⟨⟨(R u14 Z466 14),Z5195,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1500,Z6588,Z1500,Z1500⟩,(R u49 Z2523 49),Z3639⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5347,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1756,Z7098,Z1756,Z1756⟩,(R u120 Z2774 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5606,Z1139,Z1139⟩,⟨Z2107,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2107,Z2107⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z305,Z4794,Z305,Z305⟩,⟨Z1368,Z6224,Z1368,Z1368⟩,(R u109 Z2320 109),Z3464⟩,⟨⟨(R Z536 u12 12),Z5222,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2575,Z3716⟩,⟨⟨Z922,Z5410,Z922,Z922⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z7141,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R (R Z2839 u103 103) u127 127),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5459,Z980,Z980⟩,⟨Z1957,(R (R Z7320 u24 24) u88 88),Z1957,Z1957⟩,(R u113 Z2939 113)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4462,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1195 u88 88),Z5700,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2179,(R (R Z7665 u24 24) u88 88),Z2179,Z2179⟩,(R u120 Z3305 120)⟩,⟨⟨Z354,Z4827,Z354,Z354⟩,⟨Z1415,(R (R Z6460 u24 24) u88 88),Z1415,Z1415⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3542⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5261,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6973 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R (R Z2652 u36 36) u60 60),Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5519,Z1005,Z1005⟩,⟨(R u39 Z1980 39),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 Z2986 124)⟩,⟨⟨Z244,Z4548,Z244,Z244⟩,⟨Z1307,Z5809,Z1307,Z1307⟩,⟨Z2205,(R Z7778 u108 108),Z2205,Z2205⟩,Z3333⟩,⟨⟨(R u1 Z408 1),Z4869,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R Z6496 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2507 113),Z3595⟩,⟨⟨(R u80 Z756 80),Z5318,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1712,Z7044,Z1712,Z1712⟩,Z2752,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5566,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2045,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2045,Z2045⟩,(R u124 Z3034 124)⟩,⟨⟨Z285,Z4772,Z285,Z285⟩,⟨Z1351,Z6092,Z1351,Z1351⟩,Z2243,Z3427⟩,⟨⟨(R Z483 u12 12),Z5202,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z6632 u108 108) u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2527 49),Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5366,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1799 100),Z7103,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2778,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5623,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7647 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u39 Z310 39),Z4801,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1380,(R (R Z6246 u24 24) u88 88),Z1380,Z1380⟩,(R u109 Z2324 109),Z3489⟩,⟨⟨(R u76 Z543 76),Z5228,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1556 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2579 49),Z3727⟩,⟨⟨Z927,Z5424,Z927,Z927⟩,⟨(R u109 Z1905 109),(R (R Z7203 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2880 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5476,Z985,Z985⟩,⟨Z1963,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1963,Z1963⟩,Z2953⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4518,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1199 u88 88),Z5723,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3317⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4833,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R (R Z6468 u24 24) u88 88) u108 108),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5278,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6977 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2687 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5526,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u39 Z1989 39),(R (R Z7509 u24 24) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2991⟩,⟨⟨(R u14 Z256 14),Z4604,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1321,(R (R Z5982 u24 24) u88 88),Z1321,Z1321⟩,⟨Z2229,(R (R Z7802 u64 64) u108 108),Z2229,Z2229⟩,Z3341⟩,⟨⟨(R u1 Z421 1),Z4883,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1491 93),(R Z6542 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2511 113),Z3615⟩,⟨⟨(R u80 Z760 80),Z5327,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1735 u36 36),(R Z7084 u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u120 Z2763 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4278,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z5575,Z1101,Z1101⟩,⟨(R u120 Z2070 120),(R (R Z7587 u64 64) u92 92),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z294 u78 78),Z4778,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1355 u92 92),Z6184,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3452⟩,⟨⟨(R u76 Z500 76),Z5209,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6660 u116 116),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2532 49),Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1845 100),(R (R Z7110 u24 24) u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2787,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4341,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5645,Z1148,Z1148⟩,⟨Z2136,(R (R Z7652 u24 24) u88 88),Z2136,Z2136⟩,Z3207⟩,⟨⟨Z329,Z4807,Z329,Z329⟩,⟨Z1386,(R Z6272 u116 116),Z1386,Z1386⟩,(R u109 Z2356 109),Z3505⟩,⟨⟨(R u76 Z547 76),Z5236,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6838 u64 64) u92 92),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2589 49),Z3733⟩,⟨⟨Z933,Z5432,Z933,Z933⟩,⟨Z1924,(R (R Z7230 u24 24) u88 88),Z1924,Z1924⟩,(R u120 (R Z2890 u88 88) 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4202,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z5494,Z991,Z991⟩,⟨Z1969,(R (R Z7340 u24 24) u88 88),Z1969,Z1969⟩,(R u124 Z2973 124)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4528,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1278,Z5738,Z1278,Z1278⟩,⟨(R Z2188 u108 108),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3321⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4842,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R (R Z6476 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u80 Z2476 80),Z3581⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5292,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6991 u64 64) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2713 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z5535,(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7515 u92 92) u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u63 Z3012 63)⟩,⟨⟨Z263,Z4673,Z263,Z263⟩,⟨Z1328,(R Z6028 u64 64),Z1328,Z1328⟩,Z2233,Z3357⟩,⟨⟨(R u65 Z452 65),Z4892,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),Z6560,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2517 113),Z3619⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5335,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u100 Z1751 100),Z7091,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2770,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4292,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z5599,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124)⟩,⟨⟨(R Z299 u78 78),Z4787,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1359 u92 92),Z6196,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2316 109),Z3458⟩,⟨⟨Z525,Z5215,Z525,Z525⟩,⟨(R u93 Z1528 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2556 113),Z3697⟩,⟨⟨Z906,Z5398,Z906,Z906⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R u63 Z2805 63),Z3984⟩⟩,⟨⟨⟨Z147,Z4401,Z147,Z147⟩,⟨(R Z1170 u24 24),Z5661,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2146,(R (R Z7656 u24 24) u88 88),Z2146,Z2146⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z343,Z4814,Z343,Z343⟩,⟨Z1404,(R (R Z6402 u24 24) u88 88),Z1404,Z1404⟩,(R u109 Z2361 109),Z3525⟩,⟨⟨Z554,Z5245,Z554,Z554⟩,⟨(R u93 Z1580 93),(R Z6906 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2613 113),Z3741⟩,⟨⟨Z959,Z5441,Z959,Z959⟩,⟨Z1937,(R (R Z7234 u24 24) u88 88),Z1937,Z1937⟩,(R u49 Z2902 49),Z4016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25824 ok25824)
