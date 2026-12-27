import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s18746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819738700300075032) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 1130534361642156102) (lf 11745452171) (lf 11745452171)) (node (lf 1089988771729391762) (lf 1153030368606601272) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3375389)) (node (node (lf 9740205143287027277828) (lf 10604118046) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101717107957911) (lf 81373255860236) (lf 101717107957911) (lf 101717107957911)) (lf 1826911) (lf 3162467)) (node (node (lf 46732801155093) (lf 12885590080) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 135249863294996) (lf 12685058221) (lf 12685058221)) (lf 7986798631) (lf 89620667564060)) (node (node (lf 221203) (lf 738668412469018638) (lf 221203) (lf 221203)) (node (lf 4899528713) (lf 14497136710) (lf 4899528713) (lf 4899528713)) (lf 138554908754148) (lf 1597518))) (node (node (node (lf 1335443) (lf 9297969746852769595420) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8707493781512778776584) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 8707908146763358076998) (lf 119311441649815) (lf 119311441649815)) (lf 3260711)) (node (node (lf 1155085) (lf 98967723868206) (lf 1155085) (lf 1155085)) (node (lf 35737953542169) (lf 6789140486433576091660) (lf 35737953542169) (lf 35737953542169)) (lf 140752589668572) (lf 3375485)) (node (node (lf 47832447000599) (lf 13691125836) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 90170020102166) (lf 12819292335) (lf 12819292335)) (lf 13282160193960349040712) (lf 864785697394393132)) (node (node (lf 10551816850382935736334) (lf 1130537656955863062) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1044953874296258756) (lf 135255768875116) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986913337) (lf 83568118398992))) (node (node (node (lf 11074117765) (lf 10469900316) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 130851011411976) (lf 7717969971) (lf 7717969971)) (node (lf 123159866687640) (lf 1153052362329145452) (lf 123159866687640) (lf 123159866687640)) (lf 3522875)) (node (node (lf 17043571204107) (lf 138550143057966) (lf 17043571204107) (lf 17043571204107)) (node (lf 516157) (lf 9076473702282449567758) (lf 516157) (lf 516157)) (lf 1990891) (lf 10939432976)) (node (node (lf 118209782210711) (lf 14362214486) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231151800) (lf 7305658333195195957270) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127393965) (lf 98966985932852)) (node (node (lf 12148121765) (lf 16375832692) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 7231952429390097743908) (lf 112713566560397) (lf 112713566560397)) (lf 114852565098911132447113276) (lf 1135001672419213328))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 1153029265873731592) (lf 134702322458773) (lf 134702322458773)) (lf 2056403) (lf 3342663)) (node (node (lf 1140973581) (lf 864791189248278582) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150015983770) (lf 9002749776382260445198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443580645) (lf 107212584894488)) (node (node (lf 84122774184073) (lf 1130533257969762312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026932878448541828) (lf 17181229094) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856946281) (lf 109964249923656)) (node (node (lf 1515687) (lf 1130511270958104632) (lf 1515687) (lf 1515687)) (node (lf 6510207053) (lf 1153030367264423972) (lf 6510207053) (lf 6510207053)) (lf 3449251) (lf 112157702848528)))) (node (node (node (node (lf 1106053) (lf 83568521494552) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 138005085618292) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 1108004267937939512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3522845)) (node (node (lf 10268778629) (lf 810742498443296812) (lf 10268778629) (lf 10268778629)) (node (lf 9076653869361651925158) (lf 91268860657676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054863) (lf 3309929)) (node (node (lf 99516339658901) (lf 109958679609416) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091053) (lf 8560036929110215540756) (lf 16980091053) (lf 16980091053)) (lf 15638257863) (lf 10940022812)) (node (node (lf 1269899) (lf 1130493676355878932) (lf 1269899) (lf 1269899)) (node (lf 57729259970569) (lf 135253218738246) (lf 57729259970569) (lf 57729259970569)) (lf 1135041812513980596) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 864776895597117468) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 9002677715489687502856) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 1153056757825585222) (lf 122609976533143) (lf 122609976533143)) (lf 3440941)) (node (node (lf 42334217805837) (lf 105564793733166) (lf 42334217805837) (lf 42334217805837)) (node (lf 11511056563710617616408) (lf 8781388846397831544844) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 876645) (lf 3473789)) (node (node (lf 84023517546404981246148614) (lf 117655261069390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581121) (lf 127553416003606) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 1135001675037114412)) (node (node (lf 86441664369572064459407374) (lf 12348489755) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044953874296258696) (lf 17181818990) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 206715971502136) (lf 810733698323546128))) (node (node (node (lf 13221798021) (lf 9297933719155262193694) (lf 13221798021) (lf 13221798021)) (node (lf 16308953267) (lf 7305649318299359805448) (lf 16308953267) (lf 16308953267)) (lf 761939) (lf 3440961)) (node (node (lf 43432789811215) (lf 9298023803242437673012) (lf 43432789811215) (lf 43432789811215)) (node (lf 94905178124558540946620442) (lf 14496677902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990819) (lf 138549404860432)) (node (node (lf 7896026202252887867526) (lf 16912449648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 1153052356557783062) (lf 1630403) (lf 1630403)) (lf 1135037413930401964) (lf 100066497560630)) (node (node (lf 8412526040113556504708) (lf 16509788278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 8707691955289546227748) (lf 130305886822541) (lf 130305886822541)) (lf 9445872513900345000124) (lf 918833285130780688))) (node (node (node (lf 11208351879) (lf 918821192918990878) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 1153030365385375752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241820749) (lf 3539285)) (node (node (lf 1204243) (lf 12214452278) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 972878684111699982) (lf 4362575901) (lf 4362575901)) (lf 15906676933) (lf 10939990040)) (node (node (lf 119309428007063) (lf 140747891343368) (lf 119309428007063) (lf 119309428007063)) (node (lf 98531217821735768159698950) (lf 129754720993336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 111830139851395719213236274) (lf 112163272949836)) (node (node (lf 1515685) (lf 1130533261190987832) (lf 1515685) (lf 1515685)) (node (lf 5302198289) (lf 1098997067341004836) (lf 5302198289) (lf 5302198289)) (lf 3211529) (lf 638992)))) (node (node (node (node (lf 1597573) (lf 6346391615862070296604) (lf 1597573) (lf 1597573)) (node (lf 11611234445) (lf 1130538761970434152) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 972886384317087812) (lf 1761367) (lf 1761367)) (lf 3473695)) (node (node (lf 1138699) (lf 8265060173910305767468) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 14496661516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3482023)) (node (node (lf 702645114753925252) (lf 112157702864972) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362592303) (lf 8560172037099036901396) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 864780749256523806)) (node (node (lf 103914386137229) (lf 1130537656821645332) (lf 103914386137229) (lf 103914386137229)) (node (lf 110514274869385) (lf 15973679214) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575) (lf 138551552344176))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 16040452239) (lf 9002686722688942260232) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061571222) (lf 140753059381352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391797)) (node (node (lf 112710479093893) (lf 95665028448302) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 1153049057351761932) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 107212584452112)) (node (node (lf 100615985504407) (lf 138546787516494) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926223028284) (lf 135249997512726) (lf 175926223028284) (lf 175926223028284)) (lf 15772246187) (lf 864786796906020910)) (node (node (lf 303139) (lf 16845930564) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 6789149506826970382372) (lf 13758980235) (lf 13758980235)) (lf 2072827) (lf 918821190502694928))) (node (node (node (lf 4764803079) (lf 783713204097630238) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 9002758780282980319240) (lf 64325255864357) (lf 64325255864357)) (lf 1810635) (lf 3178821)) (node (node (lf 81605370651179753903570950) (lf 9298077846437966217268) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1548443) (lf 17181032462) (lf 1548443) (lf 1548443)) (lf 7852597349) (lf 1597456)) (node (node (lf 13745439023113) (lf 10402988040) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 14496858148) (lf 46734412161093) (lf 46734412161093)) (lf 61030076637231) (lf 918839888039215168)) (node (node (lf 12282355879) (lf 1130504672546062372) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097464460) (lf 8560172045895129923620) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17249042656) (lf 1008906378532012048))) (node (node (node (lf 13356032135) (lf 86868935426078) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 140751984984072) (lf 31339772796967) (lf 31339772796967)) (lf 6241755165) (lf 3490135)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 1108004265119367182) (lf 8389107765) (lf 8389107765)) (lf 15369543845) (lf 810737553593761820)) (node (node (lf 119309428007049) (lf 1130494775330652172) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035937878814244998) (lf 17181376568) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577880275) (lf 13086916686)) (node (node (lf 1515657) (lf 1130512371275055172) (lf 1515657) (lf 1515657)) (node (lf 5167980561) (lf 9076861023945032040484) (lf 5167980561) (lf 5167980561)) (lf 3375377) (lf 14362001424)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (node (lf 12684992653) (lf 1130537662861443182) (lf 12684992653) (lf 12684992653)) (node (lf 119311441748119) (lf 140751985475652) (lf 119311441748119) (lf 119311441748119)) (lf 3309861)) (node (node (lf 13624254603) (lf 11543412780) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 134149814779916) (lf 3825655861) (lf 3825655861)) (lf 141302345474265) (lf 3449251)) (node (node (lf 810733705035423876) (lf 117661435084876) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243487) (lf 1098997066267262996) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266164902) (lf 89620801552414)) (node (node (lf 990895282651873428) (lf 1130494776001740822) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128107668906181) (lf 134155988795496) (lf 128107668906181) (lf 128107668906181)) (lf 1112522164304265398) (lf 16913031292))) (node (node (node (lf 9463472261) (lf 1134992876326518812) (lf 9463472261) (lf 9463472261)) (node (lf 1581231) (lf 108860778528776) (lf 1581231) (lf 1581231)) (node (lf 123709622509721) (lf 140753864687732) (lf 123709622509721) (lf 123709622509721)) (lf 3522871)) (node (node (lf 918828891447050372) (lf 11677630510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288703129) (lf 82472901722126) (lf 106115288703129) (lf 106115288703129)) (lf 1925351) (lf 109964249595920)) (node (node (lf 118209782161559) (lf 15033172052) (lf 118209782161559) (lf 118209782161559)) (node (lf 17248559295) (lf 7305649325995941199894) (lf 17248559295) (lf 17248559295)) (lf 62129722466349) (lf 819754099167117364)) (node (node (lf 1400995) (lf 16846225512) (lf 1400995) (lf 1400995)) (node (lf 5167947789) (lf 8560036937906308562980) (lf 5167947789) (lf 5167947789)) (lf 14020088513050675347548) (lf 864785690750451728))) (node (node (node (lf 2617434119) (lf 810734799982854174) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 9002839845076273135624) (lf 99517816152213) (lf 99517816152213)) (lf 1827019) (lf 3162439)) (node (node (lf 95668115988618) (lf 12080283700) (lf 95668115988618) (lf 95668115988618)) (node (lf 2056383) (lf 7305649321597894688782) (lf 2056383) (lf 2056383)) (lf 7852564549) (lf 819744752580083736)) (node (node (lf 1261021641035644936) (lf 1130511267736879112) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 112713432342661) (lf 17181212708) (lf 112713432342661) (lf 112713432342661)) (lf 131407344877742) (lf 12886237248)) (node (node (lf 8486322024707295297670) (lf 138003206160422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731087) (lf 8707755005684329529380) (lf 7449731087) (lf 7449731087)) (lf 3187075) (lf 105560632983568))) (node (node (node (lf 9739988966106397196292) (lf 117658348077086) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 1153052355618258952) (lf 34638307581975) (lf 34638307581975)) (lf 15101304989) (lf 3539291)) (node (node (lf 1220629) (lf 105558754050112) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 101165002326036) (lf 12953559221) (lf 12953559221)) (lf 7047274535) (lf 89620667285532)) (node (node (lf 972878684850667656) (lf 1130538755796418572) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4899528773) (lf 129755526299716) (lf 4899528773) (lf 4899528773)) (lf 7852433461) (lf 138551552344142)) (node (node (lf 1044936279761125512) (lf 1130538759554515012) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12396716473472877428808) (lf 1153022670817132582) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 3162391) (lf 16912449552))))) (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 1130537660177088582) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 1044953873154637880) (lf 46734814781461) (lf 46734814781461)) (lf 3391773)) (node (node (lf 10268778631) (lf 138549069316126) (lf 10268778631) (lf 10268778631)) (node (lf 135801968418983) (lf 82472767504396) (lf 135801968418983) (lf 135801968418983)) (lf 6510338135) (lf 3195235)) (node (node (lf 46732801187861) (lf 9298167925027583557696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 17181081620) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 107212853608476)) (node (node (lf 1286299) (lf 1130531059349127182) (lf 1286299) (lf 1286299)) (node (lf 57729259986953) (lf 127556637229126) (lf 57729259986953) (lf 57729259986953)) (lf 1135041812513980596) (lf 123158389325908))) (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 78074452492296) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 1153049061244076102) (lf 135804250415255) (lf 135804250415255)) (lf 3309863)) (node (node (lf 24740957921293) (lf 819750794927980590) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362543157) (lf 7305649320498383061004) (lf 4362543157) (lf 4362543157)) (lf 140752589668568) (lf 3391869)) (node (node (lf 47832447049751) (lf 138552156323916) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 101165136543766) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 918841537910636588)) (node (node (lf 10551960965571011592206) (lf 1130538756467507222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 972888033719779464) (lf 17181802604) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986815033) (lf 83568521052176))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 134149546344456) (lf 12282405043) (lf 12282405043)) (node (lf 119311374549144) (lf 1153056760912593012) (lf 119311374549144) (lf 119311374549144)) (lf 3350935)) (node (node (lf 25839664226315) (lf 100067638165556) (lf 25839664226315) (lf 25839664226315)) (node (lf 516147) (lf 90169483231246) (lf 516147) (lf 516147)) (lf 1925315) (lf 117660831105040)) (node (node (lf 6715326495144419672198) (lf 1135030259722092640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 9076626829067826954262) (lf 565315) (lf 565315)) (lf 1135037413930598604) (lf 1135006073083625524)) (node (node (lf 11611185285) (lf 16846323828) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 7305739405685070168100) (lf 130305886871693) (lf 130305886871693)) (lf 141304224719085) (lf 11543085072))) (node (node (node (lf 11208302727) (lf 864777995108745246) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 972886380290555912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056395) (lf 3244369)) (node (node (lf 1140973577) (lf 105565330604086) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 9076536752677232869390) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 89620398899224)) (node (node (lf 101715094462613) (lf 1130534357481406472) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 107764488110136) (lf 1630279) (lf 1630279)) (lf 7584211053) (lf 13423370312)) (node (node (lf 1368201) (lf 1130512370469748792) (lf 1368201) (lf 1368201)) (node (lf 7583948877) (lf 1044953871812460580) (lf 7583948877) (lf 7583948877)) (lf 3514795) (lf 1135019264605519888)))) (node (node (node (node (lf 1138821) (lf 10201186328) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 138005219836022) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 1153049060304551992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3359007)) (node (node (lf 13490004101) (lf 9297969755648862617644) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 101164465455116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376054815) (lf 3342697)) (node (node (lf 99516071190661) (lf 13422411848) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091037) (lf 8560117993903508357140) (lf 16980091037) (lf 16980091037)) (lf 15638257831) (lf 783715955963707422)) (node (node (lf 1286173) (lf 1130494775867523092) (lf 1286173) (lf 1286173)) (node (lf 7047028745) (lf 17181491270) (lf 7047028745) (lf 7047028745)) (lf 138554908639412) (lf 14362894422))) (node (node (node (lf 2483101701) (lf 864776897878818844) (lf 2483101701) (lf 2483101701)) (node (lf 11745452175) (lf 6124994647185017716744) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 1062977069904658536) (lf 135804116066455) (lf 135804116066455)) (lf 3457325)) (node (node (lf 95118293049483) (lf 8265060175009817395246) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719541) (lf 9076536751577721241612) (lf 106115288719541) (lf 106115288719541)) (lf 843843) (lf 3506557)) (node (node (lf 84023517546408279848181766) (lf 14362001486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047702584) (lf 129752439291926) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 11544059948)) (node (node (lf 999886538786652302) (lf 12349038648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1044953874296242312) (lf 135256305746036) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2056315) (lf 85767544340496))) (node (node (node (lf 1006706695) (lf 94568603549726) (lf 1006706695) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 8707601867903835865096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 104576584825608356753915930) (lf 3506497)) (node (node (lf 43433863553039) (lf 105565196386356) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 130851414065166) (lf 1564861) (lf 1564861)) (lf 8929278100447367282850) (lf 138551552344080)) (node (node (lf 7896026205551489900678) (lf 137997836312584) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1663171) (lf 91270471270436) (lf 1663171) (lf 1663171)) (lf 9298226494919463764140) (lf 1135007172595253302)) (node (node (lf 10846928735012479320070) (lf 16846340214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097464516) (lf 9076626836764408348708) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9445872513899808129212) (lf 98961684070416))) (node (node (node (lf 13355835527) (lf 9298077834343338311710) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 1044953869933412360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389369941) (lf 3359063)) (node (node (lf 1543675923) (lf 1135007169977679926) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 9076626824669780443150) (lf 8389140541) (lf 8389140541)) (lf 15906676901) (lf 734173611149213724)) (node (node (lf 101715094446217) (lf 1130484879725854732) (lf 101715094446217) (lf 101715094446217)) (node (lf 127008023060679) (lf 130854232637496) (lf 127008023060679) (lf 127008023060679)) (lf 16577896691) (lf 112163273179212)) (node (node (lf 1351817) (lf 1130534360702631992) (lf 1351817) (lf 1351817)) (node (lf 7584096335) (lf 1108004266595762212) (lf 7584096335) (lf 7584096335)) (lf 3293449) (lf 123151745450000)))) (node (node (node (node (lf 1138823) (lf 6641539521041959993372) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 140753058881640) (lf 15906218155) (lf 15906218155)) (node (lf 65426780905495) (lf 9002902928456405270596) (lf 65426780905495) (lf 65426780905495)) (lf 3490079)) (node (node (lf 1006739467) (lf 112161729380396) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 127552744914956) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 3424627)) (node (node (lf 810733705035423890) (lf 13690847308) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362592287) (lf 8560181044298291658772) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 918823944785068062)) (node (node (lf 121506572181645) (lf 1130538756333289492) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107668906183) (lf 16376332404) (lf 128107668906183) (lf 128107668906183)) (lf 135805928259798) (lf 1335408))) (node (node (node (lf 2483200005) (lf 85769423798300) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 90169080578056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1099008065946943596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565)) (node (node (lf 112711552966797) (lf 1135002771931119662) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719513) (lf 1153051256375050252) (lf 106115288719513) (lf 106115288719513)) (lf 1990885) (lf 107212852920336)) (node (node (lf 118208171548823) (lf 917582) (lf 118208171548823) (lf 118208171548823)) (node (lf 175926223028280) (lf 17181098006) (lf 175926223028280) (lf 175926223028280)) (lf 1941613) (lf 918829992434565166)) (node (node (lf 319523) (lf 13288824902) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 7231871364596804927524) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2056435) (lf 1008893184392282128))) (node (node (node (lf 1543626759) (lf 9297942726354516951070) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864341) (lf 1153012773199069192) (lf 64325255864341) (lf 64325255864341)) (lf 2056413) (lf 3195205)) (node (node (lf 783713206178758790) (lf 112162266251316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 6125057700878335901710) (lf 2056381) (lf 2056381)) (lf 7047258181) (lf 734172511369134104)) (node (node (lf 31337759301653) (lf 16845438984) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681079912863791333380) (lf 127554355527716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110620845065368920025317422) (lf 105564055650368)) (node (node (lf 12282290311) (lf 1130537657895387172) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472097415308) (lf 9076680879959936892964) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17249042624) (lf 12214255632))) (node (node (node (lf 1122313) (lf 10603839518) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 8707908112678497615880) (lf 31339772698647) (lf 31339772698647)) (lf 8389369885) (lf 3359067)) (node (node (lf 14161191059) (lf 12214730806) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 1153051256509267982) (lf 4094009373) (lf 4094009373)) (lf 1892455) (lf 864780749122306076)) (node (node (lf 828746454143238280) (lf 1130504670935449612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8486466154191170060422) (lf 108864805060676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007157) (lf 117660831105102)) (node (node (lf 1908921) (lf 1130531062973005892) (lf 1908921) (lf 1908921)) (node (lf 7583932433) (lf 9076870031144286797860) (lf 7583932433) (lf 7583932433)) (lf 3408145) (lf 15033171984)))) (node (node (node (node (lf 1204363) (lf 94568469331996) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 1130538762373087342) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881991) (lf 1153049061109858372) (lf 122610110881991) (lf 122610110881991)) (lf 3162407)) (node (node (lf 11476787339) (lf 1008900882047959084) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558553) (lf 135249326424076) (lf 35737953558553) (lf 35737953558553)) (lf 1153045214564942040) (lf 3539321)) (node (node (lf 1237015) (lf 1008918474234003532) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 8707908119275567382548) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 10940039198)) (node (node (lf 990895282651873420) (lf 1130504671606538262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119310502109321) (lf 135255500439656) (lf 119310502109321) (lf 119310502109321)) (lf 135805122822326) (lf 702645106632753168))) (node (node (node (lf 10000343173) (lf 10469670940) (lf 10000343173) (lf 10000343173)) (node (lf 1581229) (lf 14496628744) (lf 1581229) (lf 1581229)) (node (lf 119311441666201) (lf 1153052362060709992) (lf 119311441666201) (lf 119311441666201)) (lf 3277113)) (node (node (lf 918828892453707914) (lf 117659421818926) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 6051207674188580175886) (lf 12416622745) (lf 12416622745)) (lf 1990887) (lf 112161125400592)) (node (node (lf 100615985488019) (lf 138546787516500) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559225) (lf 8560027923010472411158) (lf 12953559225) (lf 12953559225)) (lf 68726792233005) (lf 864790095440904244)) (node (node (lf 1466531) (lf 15838961772) (lf 1466531) (lf 1466531)) (node (lf 7315496973) (lf 8781397866791225835556) (lf 7315496973) (lf 7315496973)) (lf 14020088513050675347516) (lf 918828887084204048))) (node (node (node (lf 4764917767) (lf 9297969747952281223198) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 972885280778911752) (lf 134702322573461) (lf 134702322573461)) (lf 2056415) (lf 3211591)) (node (node (lf 95668115988614) (lf 1135006070466281524) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466539) (lf 972867688995258382) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 864780748853870616)) (node (node (lf 1261038683667218452) (lf 1130512367248523272) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1026932878649893058) (lf 101166210285606) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040935598) (lf 109962102161480)) (node (node (lf 1368229) (lf 1130531060959739942) (lf 1368229) (lf 1368229)) (node (lf 61028197556295) (lf 8781541981979301953572) (lf 61028197556295) (lf 61028197556295)) (lf 3195139) (lf 12885426192))) (node (node (node (lf 9740205138888510980100) (lf 1008893185466564638) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 1153055654153191432) (lf 65424633159703) (lf 65424633159703)) (lf 16980353229) (lf 3318163)) (node (node (lf 46730922074131) (lf 105560633098304) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559213) (lf 14496727060) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 107212853329948)) (node (node (lf 972878684850651272) (lf 10403037198) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259987013) (lf 134153572876356) (lf 57729259987013) (lf 57729259987013)) (lf 68727329169461) (lf 639011)) (node (node (lf 1400875) (lf 138003206422598) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8707908129171172032550) (lf 5839167571) (lf 5839167571)) (lf 3277079) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 155655) (lf 864774696573861912) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 1130538759688732742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 1062968271664152632) (lf 51132995510293) (lf 51132995510293)) (lf 3440925)) (node (node (lf 110511187370119) (lf 7527082324569524437036) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505322663) (lf 8707538819708075819020) (lf 135802505322663) (lf 135802505322663)) (lf 6510338127) (lf 3178857)) (node (node (lf 86321931657363) (lf 12885819456) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091061) (lf 6789140490831622602772) (lf 16980091061) (lf 16980091061)) (lf 16040927463) (lf 1134996726765027356)) (node (node (lf 1302683) (lf 1130534357884059662) (lf 1302683) (lf 1302683)) (node (lf 7047028805) (lf 130855172161606) (lf 7047028805) (lf 7047028805)) (lf 138554908754100) (lf 138549404860500))) (node (node (node (lf 7158066364012550996100) (lf 100066027552796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 7305577260705321746440) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1153051260267364422) (lf 118211661586583) (lf 118211661586583)) (lf 3326247)) (node (node (lf 42333143965709) (lf 100067235512366) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 972867688861040652) (lf 3825639449) (lf 3825639449)) (lf 140752589652184) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 7516880974) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226783) (lf 108861718052886) (lf 12819226783) (lf 12819226783)) (lf 15638241481) (lf 94568939421740)) (node (node (lf 10551960982613777399830) (lf 16845668388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044945627757707400) (lf 134156391448686) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852597305) (lf 10200743952))) (node (node (node (lf 11074183301) (lf 7527046288075924013086) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 135249057988616) (lf 12148170899) (lf 12148170899)) (lf 1008925627905540248) (lf 3375425)) (node (node (lf 17043571204103) (lf 864790090139303988) (lf 17043571204103) (lf 17043571204103)) (node (lf 1007679) (lf 101164599672846) (lf 1007679) (lf 1007679)) (lf 1925283) (lf 123158389325840)) (node (node (lf 7895918115861830975622) (lf 15033303136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 581699) (lf 8707908120375079010326) (lf 581699) (lf 581699)) (lf 1135037413930598572) (lf 12080930868)) (node (node (lf 15369347237) (lf 16509747227) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629957) (lf 972878685588095012) (lf 130306960629957) (lf 130306960629957)) (lf 141304224719037) (lf 1135002771930857488))) (node (node (node (lf 13355786375) (lf 864777997390446622) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 8707754990291166740488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1663131) (lf 3391829)) (node (node (lf 1140957193) (lf 112162400469046) (lf 1140957193) (lf 1140957193)) (node (lf 4362575925) (lf 6789149494732342476814) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 1008913529116033048)) (node (node (lf 119307280507029) (lf 1130537656016338952) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217785703672605851654) (lf 108863999754296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211049) (lf 112163272900684)) (node (node (lf 1908903) (lf 138003206307896) (lf 1908903) (lf 1908903)) (node (lf 5302231057) (lf 1062968270321975332) (lf 5302231057) (lf 5302231057)) (lf 3547567) (lf 13690830864)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 1130533264412213352) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 1153055657374416952) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3408159)) (node (node (lf 13490135177) (lf 98967589650476) (lf 13490135177) (lf 13490135177)) (node (lf 9076626847213796245654) (lf 107761535320076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989279) (lf 3244399)) (node (node (lf 99516339626117) (lf 13422690376) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 9002839851673342902292) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 810737553727979550)) (node (node (lf 10478164998020038606868) (lf 1130504671472320532) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 119310502125765) (lf 15571026024) (lf 119310502125765) (lf 119310502125765)) (lf 2023543) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 7305586267904576503816) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 1099005866923688040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408175)) (node (node (lf 112710479093899) (lf 963865983540903982) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 8707691942095406694412) (lf 12416639157) (lf 12416639157)) (lf 106994141370981130044981282) (lf 3539325)) (node (node (lf 100615582834835) (lf 1135030259721961550) (lf 100615582834835) (lf 100615582834835)) (node (lf 1441187619047702584) (lf 130851950936086) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726091) (lf 810743601377476654)) (node (node (lf 999903581552459926) (lf 16845832248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302231115) (lf 17181868148) (lf 5302231115) (lf 5302231115)) (lf 1024123) (lf 10469212176))) (node (node (node (lf 1543577607) (lf 783713201815928862) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 7305658325498614562824) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3522881)) (node (node (lf 25840603750411) (lf 109963242962996) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548467) (lf 134149948997646) (lf 1548467) (lf 1548467)) (lf 1876069) (lf 1335312)) (node (node (lf 7896026205551422750854) (lf 1130480481410842632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1728707) (lf 101166076067876) (lf 1728707) (lf 1728707)) (lf 1135037413527748780) (lf 12215148598)) (node (node (lf 10847144907794593103878) (lf 2097307) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 7305793448880598712356) (lf 990904631520952460) (lf 990904631520952460)) (lf 9335178535360133824700) (lf 1135006070465789968))) (node (node (node (lf 11208417415) (lf 112160789856286) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 1062968268442927112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820701) (lf 3408215)) (node (node (lf 82814444134824463330082835) (lf 12214501430) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094074925) (lf 972885281181564942) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 774708756574732316)) (node (node (lf 119307280490633) (lf 10403020812) (lf 119307280490633) (lf 119307280490633)) (node (lf 1035945575462789314) (lf 134152767569976) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443662547) (lf 13691543628)) (node (node (lf 1908901) (lf 1130537659237564472) (lf 1908901) (lf 1908901)) (node (lf 6510206993) (lf 8707908128071660404772) (lf 6510206993) (lf 6510206993)) (lf 3326217) (lf 138546787287056)))) (node (node (node (node (lf 1204359) (lf 7526983236581629083676) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 140754334580840) (lf 11611185293) (lf 11611185293)) (node (lf 12618104422856248672278) (lf 1153030369411907652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789)) (node (node (lf 9597722763) (lf 94565516820524) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 129751768203276) (lf 35737953558581) (lf 35737953558581)) (lf 193520556818524) (lf 3252619)) (node (node (lf 810731505810817156) (lf 1135019264605585484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 1153030366190682132) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 89620801503262)) (node (node (lf 846763051944411276) (lf 140747891441684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125705) (lf 16510550134) (lf 119310502125705) (lf 119310502125705)) (lf 135805928259766) (lf 917571))) (node (node (node (lf 4630683653) (lf 10469621788) (lf 4630683653) (lf 4630683653)) (node (lf 1433773) (lf 101164197019656) (lf 1433773) (lf 1433773)) (node (lf 9076798002144061472918) (lf 140753462034542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359031)) (node (node (lf 774704907278172292) (lf 11677581358) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639129) (lf 6051198666989325418510) (lf 12416639129) (lf 12416639129)) (lf 1876163) (lf 107212987154448)) (node (node (lf 100615582834823) (lf 16912449614) (lf 100615582834823) (lf 100615582834823)) (node (lf 175926223011896) (lf 6125057705276382412822) (lf 175926223011896) (lf 175926223011896)) (lf 68727060930637) (lf 107214061289518)) (node (node (lf 1351843) (lf 16845946950) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 7305658340891777351716) (lf 1679437) (lf 1679437)) (lf 2056427) (lf 10603446288))) (node (node (node (lf 2617368583) (lf 95668115193886) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 7305739390291907379208) (lf 64324987297813) (lf 64324987297813)) (lf 1810587) (lf 3293509)) (node (node (lf 86871016292486) (lf 12080234548) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564851) (lf 6789140487533087719438) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 774708756306296856)) (node (node (lf 31337759301641) (lf 1130494775062216712) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 134151425392676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040935654) (lf 107215269249088)) (node (node (lf 15503515783) (lf 1130504672680280102) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 972886382169604132) (lf 7449731143) (lf 7449731143)) (lf 141304157438144) (lf 105558753935376))) (node (node (node (lf 13745036271621) (lf 1134993975838146590) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424767508519) (lf 1153049057083326472) (lf 65424767508519) (lf 65424767508519)) (lf 15101305037) (lf 3440987)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 1153052356020912142) (lf 8389107757) (lf 8389107757)) (lf 7449944167) (lf 918823944650850332)) (node (node (lf 972878684850667668) (lf 1130531059214909452) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1035945575395639430) (lf 14497120324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389566549) (lf 10939662414)) (node (node (lf 1908873) (lf 1130533261996294212) (lf 1908873) (lf 1908873)) (node (lf 7583899665) (lf 9076897052742051069988) (lf 7583899665) (lf 7583899665)) (lf 3457297) (lf 138546787516432)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 1130538762775740532) (lf 130304812884109) (lf 130304812884109)) (node (lf 122610110881943) (lf 1044953874094161990) (lf 122610110881943) (lf 122610110881943)) (lf 3211559)) (node (node (lf 13624270987) (lf 9298167914032467279916) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 17181016076) (lf 4362543159) (lf 4362543159)) (lf 123709958095064) (lf 3187075)) (node (node (lf 30238650343447) (lf 9298167931624653324364) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575599) (lf 9003056024455457079316) (lf 12953575599) (lf 12953575599)) (lf 7584161895) (lf 13087522846)) (node (node (lf 8117414155484147122316) (lf 1130512368188047382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595131529) (lf 17181769832) (lf 128106595131529) (lf 128106595131529)) (lf 1112522164304265398) (lf 810731499300257808))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 12886327468) (lf 127552476479496) (lf 12886327468) (lf 12886327468)) (node (lf 123709622395033) (lf 1153055660595642472) (lf 123709622395033) (lf 123709622395033)) (lf 3391803)) (node (node (lf 918828892453707908) (lf 123156980039726) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526425) (lf 6124994650483552600078) (lf 12953526425) (lf 12953526425)) (lf 1892547) (lf 112163272884240)) (node (node (lf 118209782145171) (lf 917588) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559293) (lf 8781388851895389683734) (lf 17248559293) (lf 17248559293)) (lf 139104127639757) (lf 918833290969448500)) (node (node (lf 10773348923200854310916) (lf 16846258284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 9002758795676143108132) (lf 59928551661581) (lf 59928551661581)) (lf 14020088513050675216444) (lf 1008900880973791248))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 8707745983091911983112) (lf 134702591025301) (lf 134702591025301)) (lf 1826971) (lf 3227975)) (node (node (lf 783713206178758790) (lf 12080513076) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371)) (lf 6778560549) (lf 918823944382414872)) (node (node (lf 1261038683667218440) (lf 138003205914632) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 918844288368394372) (lf 134151559610406) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040902830) (lf 109964249645128)) (node (node (lf 12416508069) (lf 1130537658029604902) (lf 12416508069) (lf 12416508069)) (node (lf 52232104501263) (lf 9002902910864219226148) (lf 52232104501263) (lf 52232104501263)) (lf 3219847) (lf 109956397858832))) (node (node (node (lf 9740205143286557491204) (lf 123155906297886) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93694038668630720082395158) (lf 1153056753664835592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738461) (lf 3408225)) (node (node (lf 29139004497941) (lf 12885540928) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559197) (lf 129752305074196) (lf 12953559197) (lf 12953559197)) (lf 7449927719) (lf 89620667334684)) (node (node (lf 237595) (lf 16845488142) (lf 237595) (lf 237595)) (node (lf 40136939708425) (lf 135253084520516) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576181) (lf 1335374)) (node (node (lf 3154485291) (lf 1130531063107223622) (lf 3154485291) (lf 3154485291)) (node (lf 7718232147) (lf 1153049059096592422) (lf 7718232147) (lf 7718232147)) (lf 3424537) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112160387203096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 138004280311912) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 1098997068683182136) (lf 64327135043605) (lf 64327135043605)) (lf 3490077)) (node (node (lf 13490004103) (lf 810742496564248620) (lf 13490004103) (lf 13490004103)) (node (lf 7010591510958326464662) (lf 90169349013516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338079) (lf 3211625)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 8560027921910960783380) (lf 12684992669) (lf 12684992669)) (lf 16577798375) (lf 1135014318951071772)) (node (node (lf 1269907) (lf 16845537300) (lf 1269907) (lf 1269907)) (node (lf 4899512329) (lf 134153707094086) (lf 4899512329) (lf 4899512329)) (lf 134706416615604) (lf 1335380))) (node (node (node (lf 872488965) (lf 7527136358968959959068) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 8559955857719852957704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 1153055658313941062) (lf 135804116164759) (lf 135804116164759)) (lf 3391789)) (node (node (lf 42334217707533) (lf 8265006131814288850990) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543129) (lf 8560027917512914272268) (lf 4362543129) (lf 4362543129)) (lf 843877) (lf 3441021)) (node (node (lf 84023517546408279848181778) (lf 688206) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 864796144030826654) (lf 14496743446) (lf 864796144030826654) (lf 864796144030826654)) (lf 128108541542600) (lf 107213927350316)) (node (node (lf 10551960982613777399822) (lf 16845684774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 135255903092846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 206716105818168) (lf 711654505045000208))) (node (node (node (lf 13221666949) (lf 774706004842872862) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 17180983304) (lf 12282388627) (lf 12282388627)) (lf 778333) (lf 3408193)) (node (node (lf 25840603766799) (lf 8265006135112823734324) (lf 25840603766799) (lf 25840603766799)) (node (lf 417835) (lf 108861181181966) (lf 417835) (lf 417835)) (lf 1990851) (lf 13087146000)) (node (node (lf 7896026205551489900690) (lf 138553498501216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1614019) (lf 1153049058022850582) (lf 1614019) (lf 1614019)) (lf 1067481769849749676) (lf 864791194952532022)) (node (node (lf 12148056197) (lf 16510050422) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 8560118002699601379364) (lf 121509793800333) (lf 121509793800333)) (lf 9445872513900345131228) (lf 11677319184))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 9002902895471056437256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224371956932425629850) (lf 3424597)) (node (node (lf 1224988445433233416) (lf 100063074959414) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362575917) (lf 9076545759876487626766) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 1134996726496591896)) (node (node (lf 119307280507017) (lf 1130538755527983112) (lf 119307280507017) (lf 119307280507017)) (node (lf 98531217821732469624815622) (lf 14497022008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194665) (lf 112161125466188)) (node (node (lf 12416508041) (lf 1130531062167699512) (lf 12416508041) (lf 12416508041)) (node (lf 7583948873) (lf 1071975469576732708) (lf 7583948873) (lf 7583948873)) (lf 3178761) (lf 138546787237904)))) (node (node (node (node (lf 1335429) (lf 10201464856) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 1130537662458789992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262509764628) (lf 1153056756886061112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3440927)) (node (node (lf 900803497552822404) (lf 864785691690139692) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651826838) (lf 108861046964236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321431) (lf 3285391)) (node (node (lf 6641530511650192507012) (lf 138551887888456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592311) (lf 7305793440084505690132) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 819744752982736926)) (node (node (lf 10478164998020038606860) (lf 1130531059751780372) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128106595147973) (lf 15839461484) (lf 128106595147973) (lf 128106595147973)) (lf 7986798647) (lf 15033983072))) (node (node (node (lf 2483134469) (lf 918820091528314908) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 8707538817509052563464) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 1108013066178445416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3506479)) (node (node (lf 95118293049477) (lf 1008901980485697582) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107974297) (lf 8707908114877520871436) (lf 101717107974297) (lf 101717107974297)) (lf 1892581) (lf 3383707)) (node (node (lf 118207768879251) (lf 15033172046) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187619047702584) (lf 134150485868566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 819750800632234030)) (node (node (lf 999903581552459918) (lf 13154607172) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15772262603) (lf 17181884534) (lf 15772262603) (lf 15772262603)) (lf 1007731) (lf 774706000279355408))) (node (node (node (lf 2617319431) (lf 8264925058224903012382) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 8707610875103090622472) (lf 31339638464533) (lf 31339638464533)) (lf 1810643) (lf 3547567)) (node (node (lf 43433863667727) (lf 918833287546896436) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548459) (lf 135249460641806) (lf 1548459) (lf 1548459)) (lf 7315726437) (lf 548880)) (node (node (lf 1253401) (lf 1130481580922486792) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 62129856700463) (lf 13087719478)) (node (node (lf 10847144912192639614982) (lf 2097403) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 972885282657959972) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141304224555201) (lf 12080021520))) (node (node (node (lf 13355901063) (lf 1008893184392675358) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 1098997065461956616) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3424599)) (node (node (lf 10134659219) (lf 9298167919530025418806) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 1098997065864609806) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 783715955829489692)) (node (node (lf 119309428007061) (lf 16845471756) (lf 119309428007061) (lf 119309428007061)) (node (lf 963880284776317062) (lf 135252279214136) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662515) (lf 13691805772)) (node (node (lf 15637717129) (lf 1130538758749208632) (lf 15637717129) (lf 15637717129)) (node (lf 7583948817) (lf 1153049058962374692) (lf 7583948817) (lf 7583948817)) (lf 3244303) (lf 688144)))) (node (node (node (node (lf 1335431) (lf 711654510547943452) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 1130537662727225452) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748167) (lf 1044953873959944260) (lf 119311441748167) (lf 119311441748167)) (lf 3195173)) (node (node (lf 11476770955) (lf 11543363628) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813337) (lf 130851279847436) (lf 31339772813337) (lf 31339772813337)) (lf 141302345490649) (lf 3424633)) (node (node (lf 810733704834072708) (lf 13690896460) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309023) (lf 1044953870738718740) (lf 4228309023) (lf 4228309023)) (lf 15503777959) (lf 107212987547678)) (node (node (lf 990878240020267148) (lf 16845553686) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147913) (lf 2097368) (lf 128106595147913) (lf 128106595147913)) (lf 135805928128694) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 85769423847452) (lf 4630814725) (lf 4630814725)) (node (lf 12953444525) (lf 107761266884616) (lf 12953444525) (lf 12953444525)) (node (lf 123709622509769) (lf 1108019663248212084) (lf 123709622509769) (lf 123709622509769)) (lf 3424567)) (node (node (lf 918820095354028164) (lf 1008901980485746734) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953526453) (lf 8559955861018387841038) (lf 12953526453) (lf 12953526453)) (lf 1876131) (lf 107215269134352)) (node (node (lf 118207768879239) (lf 1135030259721961556) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575609) (lf 6789140491931134230550) (lf 12953575609) (lf 12953575609)) (lf 68727060930605) (lf 11678277678)) (node (node (lf 1368227) (lf 2056408) (lf 1368227) (lf 1368227)) (node (lf 7315497029) (lf 972868789983297572) (lf 7315497029) (lf 7315497029)) (lf 2072701) (lf 810742494416699408))) (node (node (node (lf 4764852231) (lf 810734799580200990) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 8560117987306438590472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827027) (lf 3342661)) (node (node (lf 95667109314694) (lf 1135006070466052148) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564843) (lf 7231862345302922264590) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 810737553325326360)) (node (node (lf 31337759285257) (lf 1130504670667014152) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 135250937036836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407344877742) (lf 1135012670153392192)) (node (node (lf 100617059360903) (lf 1130512369261789222) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302181903) (lf 8560181053094384680996) (lf 5302181903) (lf 5302181903)) (lf 3162371) (lf 1008911876090232848))) (node (node (node (lf 40133852274697) (lf 10603888670) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424767508503) (lf 9003074032256896827400) (lf 65424767508503) (lf 65424767508503)) (lf 16980386013) (lf 3490139)) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 8559964871516177481748) (lf 8389107741) (lf 8389107741)) (lf 7047274567) (lf 918841536836894748)) (node (node (lf 7969822186296669536392) (lf 1130537656284774412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1646665) (lf 127556503011396) (lf 1646665) (lf 1646665)) (lf 8389566517) (lf 13087146062)) (node (node (lf 15637880969) (lf 1130537660042870852) (lf 15637880969) (lf 15637880969)) (node (lf 7584096273) (lf 1153056755543883812) (lf 7584096273) (lf 7584096273)) (lf 3522835) (lf 917520)))) (node (node (node (node (lf 1597579) (lf 7527082315773431414812) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 76974940848136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804250415303) (lf 140751985492038) (lf 135804250415303) (lf 135804250415303)) (lf 3227943)) (node (node (lf 7453250302387237781643) (lf 123156845821996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655833) (lf 6125057699778824273932) (lf 3825655833) (lf 3825655833)) (lf 1153045214564942040) (lf 3219847)) (node (node (lf 47830836387863) (lf 123158993305676) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575583) (lf 1153049057888632852) (lf 12953575583) (lf 12953575583)) (lf 7584161865) (lf 810742501865848876)) (node (node (lf 1302559) (lf 1130531059885998102) (lf 1302559) (lf 1302559)) (node (lf 128107668906121) (lf 134156257230956) (lf 128107668906121) (lf 128107668906121)) (lf 7986913385) (lf 819738698689216528))) (node (node (node (lf 10000375941) (lf 1134992876326748188) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 129751499767816) (lf 3691421747) (lf 3691421747)) (node (lf 123159866687688) (lf 1153056760107286632) (lf 123159866687688) (lf 123159866687688)) (lf 3506491)) (node (node (lf 1171471) (lf 11677859886) (lf 1171471) (lf 1171471)) (node (lf 864792845495992472) (lf 6789077437138304417806) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892515) (lf 13086867472)) (node (node (lf 100615985488007) (lf 16912449620) (lf 100615985488007) (lf 100615985488007)) (node (lf 17248559289) (lf 9076536757075279380502) (lf 17248559289) (lf 17248559289)) (lf 139104127639725) (lf 918841538447507508)) (node (node (lf 10773348927598900822020) (lf 16846274670) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 9076545771971115532324) (lf 130305886871749) (lf 130305886871749)) (lf 14020088513050138345532) (lf 94565516541968))) (node (node (node (lf 9597689991) (lf 819741998834958366) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 9002893888271801679880) (lf 103915996881045) (lf 103915996881045)) (lf 1728715) (lf 3293511)) (node (node (lf 9346855575561) (lf 138550545711156) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056347) (lf 8781388847497343172622) (lf 2056347) (lf 2056347)) (lf 15906709733) (lf 918841536568459288)) (node (node (lf 1261038683667202056) (lf 1130531058946473992) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1026930679425286276) (lf 135251071254566) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407344877742) (lf 109962102440008)) (node (node (lf 11208532105) (lf 1130538757541249062) (lf 11208532105) (lf 11208532105)) (node (lf 61028197523471) (lf 9076689887159191650340) (lf 61028197523471) (lf 61028197523471)) (lf 3293443) (lf 13422362640))) (node (node (node (lf 9740205143287027277830) (lf 1134993975838375966) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93696104730989123407855638) (lf 78074720927756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980353181) (lf 3514795)) (node (node (lf 46731190542357) (lf 1135012667535818816) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123837) (lf 134150351650836) (lf 16980123837) (lf 16980123837)) (lf 7986798663) (lf 107212853379100)) (node (node (lf 253979) (lf 738668406630473742) (lf 253979) (lf 253979)) (node (lf 7047028807) (lf 17181474884) (lf 7047028807) (lf 7047028807)) (lf 139104664461493) (lf 639043)) (node (node (lf 11745468587) (lf 1130533262130511942) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 8560181064089500958776) (lf 14430134419) (lf 14430134419)) (lf 3490073) (lf 810731501045317656))))))
set_option maxRecDepth 524288 in
private def p18746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x359e06f807a9a9f139c6a744a989521482337c66f0d3219d26b2c0670291358e13785969ac315ac28ac5150b251a2e2f6868b0a410e4e03783928bf701642fd4371869201941b8468d8d2a1a326a2c4e31a891a0e28486829abf0c041354d5d89be01fa6adc4fb07be30da6acc2731a9105b60b6803b011d355e2b5859486bf0d1c1af45f98d3a17e269ec273039d087610e8544810306cc0404d2b81d604a21c9c50906920e4c6954cc38442035a27fc34504f613fc6a483c79a7a197a1e0c3c70782119a341c4e31aad08ae1a485070726330a109c22b0426026c10242858b86174a141c283050a0b82256c69f0d0612b2683c1b3009e02062808d0680ff14ac2a3400180fe00040404d57871e149a6aac343005a0d5265ec1631979354e28285589a8b0d1c6a24d51886a150a6a7c56b0b86160267accf50ca535360d9850104f6073a6a5c56b0b2535160238d449a9306cc28181ce8c9b0d1432683669a8f108c2cb4d4587320d7a6a1c50303660d1463f8597098210442ab83670442350632f8d3d0399193620885968433002400c864c8423086410882e09a7f326432d4d3d8cf6188a69dc459079534e610d83c90171157e286859d0982157a20ec41d0832119a69bcce10d0934d62a2843589821602219c43308ae10d2657c071195d34ce2768ce69a630d1c3264003809a04a4001807c8d1f09ec34744ff89fe104c1b34d2f80fa17ae33d85ea851f144c0328372851b0a3416a828e9a5b00e42cd4cd38362334a347c1b30d1d17be34a85ee9a5710841b94d29801a00240a14d2780120512692c1b3039a1fb403e468f89f201640e7436d86920db22fdc1b301d6054c13981cf02521884166c68f0bf509b6035837084d309b416682688b17123c24e4585883e0db20a5cb6702ae2bea0a3c14b002a051a2a6c5850b1515262a684b10a91348e354862b8d2218aa47fc5770af223fa690c5d30945347e0fe82269a3b13c40e44d1b8a56155a168c56b0b0506be16882cb092206ba68cc4770ba5345e19082869a2b13240124d1381de0512345c6430d1506f60d8802f041a06f2688c0ef0229343e04a80d68b37025405c45978b2e12ec2cd44a5868e11d41b044a3894a113425146418592193c32046378d3218da401c5911005066e0c1819a9a1b124424e4d0b812a02da684c09501a933c60288cf09a0f09d40e74d0584421562681c017099534062818c37868a0d92604cc370b4a302267fc50f0aa933f61a2805d06cd33ee118855a99f3090c1704c038b42300a3f6c55d0bcd1f363f687cd0aea1f2a3f6c5770af21fb267bc07b0c2f185c67ac69f0bd133ce2ae868499e30d141b2807b19df196434e85e699db005400d80d499d70e2c1bf895a932327b4127899099d31a9c333c6990ccd339e1a3839b007a0d7a672c4cb0b6615c423346978d4e169c2f0c5e10d2d338e1a1835299c31a7432c4cdf836206f22ddc5ad0b753376030808e8b7316b42dc4cdb8a0a149a66ac5b319a9335e27385c319ae151266cc34309a60e141a94cd78ba608dc2ad4cd58ada119a669c24f09aa00cc0df40bd81de044205dc0bb001602f2340c3230d0133460bf8317023a0692667c17f0632033c0d341ad830a06b2666c48b02fe047c0d18ccb882a332664b860e8b9711ec2e541198b6217242e5856b09ce132a089c113001a04622eec04706b9176e00385dd0bb50dd603783748bfb1a642fe4375869210ac2898374998f138c1ad4cc589aa06f2661c41f06e5330612482e0997f090c1444cbd81de052231dc68f0c75195633d865499771a7c30b45998a1232d2116c41f0b31027e0c4809e845308b411482e09973027406a4cb786920dba65ac34906e132be1a48cae996715bc2c44cb18a561552657c51706e107660db81d8995b03d40a14cab81de050a303c4790c0d32a62898ca786920dd2652c3490a2e0dd264ac1831929328e0db851703b1328623a83cc9927060c6494c9f8ad6160264ec477060a326e2d885ca99331a7c329466b8d5e19aa313c6a50c4d19c633f8670992f17843374c8d8306323264ac47d19270bf40cd4c4788fa311a319c6330d321812646c47f19193246329869f0d0d323e0c2818901a93236185819a991715dc17885bc9913141c2934c87895e1652642cb8d0b4a2d9a2c2c4b30b09320e25784b10aa9320619a86aa98ff14342ca4c6385e6318a63ac2ef18e90a4614882db046531f60dc81bb05c131ee1d8846698f316c418485410b99315e2d68c5698ef167c5c64c758b5a11cc2bb85bc98e7191c301c6a50c0531c662f832c98df191c318c6a50c6131b61a5834d08cd31ae11f825698d30fec2054c6787f61052632c537041d318e23985370b7d07fe12181ff06020b82630c17d08e6063262fc6a30c8d317618181090331316e0cd81970606045262cc23f04fd315e23985bc8d03061409881ac8c9b13b41af461b8c2a157634e861a81b7033c06d455b8ab612e42ae40db8a9e2b2a06cc0d90026036a2f2c5e50c9917662ec868109593156192823c98a70ad4041813502f131460778024989f06140d74c4d838e07e2351c6a50d45312e0bf83130662069c624c6450c171abc30546138cfe184a623c1830166181e183819a8bc70ba40be83310146192c0c783358bc6181a0ccc18303310cce19a82c10665311614d830f0665) (ReplayFast.packedGroup 6 0xe542b58bb506ca0f5c5dd8c370aca34da049c39b176d02060f883770102024c0688bc307ae13fc6928d63179503461ca8bc4812713e402983771a7a09cc311855d0cbe1a146b88093072a2f346a085a30aca2f7c2d2868d17b5024e0498bce810307c41bb839107362f140298d3d0c46197c6b88bd4800f07c42228087011a0ddc003898112fe2aec5698add15aa13e402a8ad919e6020456b84d30b46030c137814901de2ad41a98b3d0aca169455140c38b462b8c6928adf0b4a187c570408187362b6a02ac39515b5001e0f8844506ee001c59d8b35166e015427c808116720f5c69284a904de1a643ee408183e2021c6548b3e800f07c42228087011a022c1bb800701a2194c0408bd717722f1c5e8834507ae015c6b881b31b0a349432d866104de10140a481cd01d203bc58380350bb6030c14f87a0810302045da8bb117660f5c02b84f7186e33843428d410aca168c2d28bbb177e187c5de40819b0a02045e18bc107ae35c42698d250cb633841378c990d0a05246a0801b01de159c5828bc9006a086c552408180aa2a7c0e781cd010209bc1128aa0954b338c1da80b8954316945508d7119c21a145518d410b2e2f4a551c5670b2e2fdc5f98bf10cfe2fd2550c59717bd2a7e311855d0cbe1a146b88bcd1a82168c2b38bdf0b4a2f845ec8d4f17b9194e0688007088a2d4c1cd8bb70736021c046808b06ee36145ea83d71ae23494670826f0d0a052400d8d3917ca133c2b3852081a307c42228395178a03445a945ef88ea0f2a068c5a306ea2faa049c5a317d613e40e785a50aba2fa4342856b1a820d942b28be6800f07c42228087011a0ddc5a585ef15422a940498007176a194c5d940078366034400383431799024e5518a9f07ae015c3488d251552168c13786991555001e04980551b0a03445e68031000d2a961bb808d07362a92550cbc3176203445504aa597aa2edc0688aa48bdf2f5c5dc8aa701a3015404980e107ae35c4692865d04de17bc0a3819f01a12d2e222839516a1001e59086510aba001c0e780e904de052259ec5211a82134456b8ae11a662b6a222c1e308892c860188cc48d1b2f7430fc56b06c9136626c8d6a8aa704841b344459586322c62d844503e22c845a783d7169622b45a644a996762cd459e8055044a15940e6861f0aba1a3434284a90aa5361627c850317ad360e6a083e319b1360617e8198915b09cc69248a3915a048c4514d7f8a0e352a6bec4e306bd35ee23e81968ca713dc1eb80570062194c6624b3f96762cdc2d18b3e9af312440d54c8b80ca32da642c0650d39316e0fa8c5b00ca321262dccb719090a4619082908fbb09cc13a8b3e8d5f0ee46714445888a0184645869d18b600e43ee444580c2322c34e8c5b007a00343578167028a05241918445189d322e6bc8c5b007a00e464587dd9af61f7456183d7169d35ee56180e1150d322e0308c8a9af3018465b4d7799223502645ccb719162f5c1c28bcc9aeb350426980350d0e32646b54d598c1606926a1c4f7186d350626985209a4b340466bc3c71a91316e0308c5b16a133161dc8cd899170dfc1bc8bd09807300c6804c8596a60dfc5a74c658922313a631c479032d2b7e1eb83d515bd316e0b3808e9807198420281cc8d5f2f541bc8bce8d4b145c1b9469d8a120dca066c0cd0bb51a662868d4281ef31b407b4695809e3492349c18318b51a4627d8d408cff14ac66b467b85ea319233ccc85172513fe02e84fe8ceb01746ac46738b3e300a331c1b1198906360be818c834305fc0d041a782fe069a2e0c5ad0b8106fe0d881be831f05f40c7435786860d5a0d4c17f035106960bf81a4834705fc0d141cb8366072a1b3c34506cd07360d981cc8c9f16b463146438b5a322a2dec5ad0b790da61a283688b7f16b42df40ed8c9e03b231cc64f0c71182632786088bff19fc2ff45ed8c8617b22efc67b0bbd197e33d865e8beb1a442fa45698d3215a2164c6a50591175e35785d68c6b1abc31a463d8d2a198a003c69d000d15a63498568889719e422545f78cea112a2ebc67308950b2631e82c881db17dc07640078bae001a2efc5df000d34d62e184e71a6935ce26085449ae3140c02e83d7186d356e02b8d5a9adf11e46864d4980ba3522147c349051d09b61a4826c9a3b06d468e41bd89ae06f2680c05d1a01172e2d885ca999f123466745dd868e1772663c347198d181e0c18606840b06e410243b386960eca0cac1830329065e0c18196833b060c0ce41c9836a07221aec34706b90d861a383608b9316c42e445c78b62171a1b9c34906e5092e0dd824a88030d3420041ab830a06aa2e6c5b10b99315e17b8c5686b70d1c1ad42138372084a651c071194531e623d8c7899e7015c02e8ad28d3f0b6c16b82888cef0194653463f88960b2431f867686df0d24208836e8cdf143c65a4659872a0d2420f828e8ca734fc61b4445892211120ffc32103fd18fe33f863e8c4b093408a44058c861892201c4c9097e164a1b2c50d0b250d56679852086a700d41a286870d0a1a7c34e86530cb20d4c1aa836706ca10142018489075a112c33784149a6f34dc29045858a261612332c6a50cc935b6639832a81ef335423380f7080132960388ca49ad70d0c1aa41cf8366073a69ec1b309f234f2109c52f042535a618282e09a8306cc6ad82251a81)) (q (ReplayFast.packedGroup 6 0x35a6bbc04306c1358600d81488cef0eac33b83a08137026c1024d4f819212340d34d3f837e186c0e74d398916069a68ac0c918952b6619182e08c5f14d4317464f8c9e11cc64082f2819b016406644d987ea136222fc45f15b130de1bf8d3e981313e468a468d86fe1a32092c38502492fa62768be89763136c6a74b5380a230da0d1c48b03452cee1848bb08d5f0bbc59d45af86022d4a07ac02f0d5d015607a80548303010c69c40ed830203b22b4c5af0ad12b5617b8d76915b00dc45641cb80ba2b5201ac035039510a6287842895b7018456d4abb808e2aea552c06f154916161a48584980f0c7c632425b9812167c2d18c068497096c1254be789da35825e9c2ff17a51a9623f8be680e301c43524d1d809234726c6c19b17ee02e25a5c2f708e6180c351818d1696315a6c5c1d11a2d2fa61ad847d17d1362623682f29acf11c46b34bb9860e2ee2665cccb0349361e245811f0349112e1d68469089504c60988323050d36161758b389aef11cc0c74d6988fa066a2e5c5410b95359e052818e878b0efc1e28466849703c41254281809e0a026b1ccbb0689358602383609aa700dc26e8d6a9aa3139c6a84d4f84aa06fa69fc05d0d1934be0f4826686ab0d540e6479d80ba1e72348c05d0d213316281805d0aba3312681c03709ba337a601c0191a05194e32981571a5e18623cec5031805194e26e86528bf317e43ce80ff0f5117e608181010f3504a630a85f90251346e1eb8cf09147134c671484d867e174a288c511045e346a3e4c22507be228c42646178c2e334a3dbc7b701521f2269ec61b19bd30de1be8c3699ef33dc66f4d3788ca060c22a8189017602d402183ca800305540004d2d88261dca695c43d08720db268ac4cf0a41341623982f70b7d33ce624832e95430e2c26a8aa0977b11cc5de44fb870213ea66ec5030bf533662958d5297eb01145fa4aab80a22aaa662cd050399330e028836684c3098408b4187830e06242638d149927324c0de4ca98576098a1dec3bd0712338a649c6190bd619ba642c04d02a234aa62dc313065d068e08f81a298a30d341a4842e97ef323401f8bdc97eb09845f24bf3868e0d2c1e5457f8afa15fc26544938646124c0a081ac97e312ec257858683570eac1d18509194d04ce249813303552fae249813303592fa6276898106be02c40ce42f385e6028c0c74be7861617225e6c47f17992f7623f8bdc97cb13bc0e44bdf88fe2f7a5ebc30317ad2f8e0e8828c969f0a8c5a74be188f231725efc10917bb0c2c0cc4bdb891e10e424e4bd388ee2f4a526c2ff0b9e29325ecc2f905720d025e3cbc70d4d2f5e0848194969703e45a54bd58b9e172464d80e989ce03a42a34bd38b9e326a317c46f0b7d15c62b88400844f089c309c6130c5d2f4627784eb0b992f3e0fe820e979b0c2c64d4bc98c4e18c45e44bcb891e12825e4c20f058e095a03fc4e700fd2f1e333840a978b075c68b46ad8d5a2cda5e1c1c104c52f061218266977f13a41af4bbd865a2eee62f85be977311e43038199007e02ac08280248c6f18dc3074bb788f206625dacc71167d19a630486688bcb179434d4bb3857a020c0bc4bb1991a11fc10d8c9a96a707041324b4f8af2169a5a5c57304cd2d062478439093d2cfe2358642967b09742a6468189221a0259dc0fd03192ce623585750b792cde2ba8c56966b11e46c04b058a260dc2571c6a70bc216a2570c47919252b7e23c819a95bb01bc65b4a4d86360acc1a04a2d8bea1842515cadd145a017402d8a2a945b2b74526805914592b76026804f00a22d0256dc1611a250e5e1cb8c8495b3113c07b4ad780ce314256ac50303992b4e2c38581048635a2551c4d5005617a42f38cbb0aba198c0df828105da07f4316466f81ca0002316c4f9009e0a040e7823f062a0b26164862d044d13661f783f3154512ae035866e8397101c26c40e98982161a066c5e70bf215742f481b30c4a09cc07584ab039603340744aa399c634fc680456f89e22a8a1a2c4dd0689092e2b7824a95770e341af44298852329a55ac647065d2aae27b8383005613543454aa9805a01f2258c4c10962161a553c0270096359a552c421071a1a92551c04906bd2a8601384f501ca1594345c68b00f5106e20d841708cd2a7e0a8807c8d1b13d42b283d50d1926060238d308fdb09443f6497f80de1662456c4dd19c51fb626d81be8d5f137435744fb89f6009c07283d519e11f76121828a8f4313f402780e3044a01ec3f681cc8d33059c66e468d9a6e30da329c035049e06fa312c05904e6073a2edc6670bed12a6226843088af12bc65a445188ae1272222ccbb053206fa1e9ccbb037d0f3e23e8198873f00dc26a85210d0e326465d8ce319be0ed41038d2c86a708c46874345806e18940df428189f20732101c3cf08a20f4a0f3c50300ba157466181cc824b35dc59040e981d6054c09240d18486098a049c2030995001e00381e7000e11140498b4d16a6168c2d28b571ac22d52061c0970409024e1cf8b5081030edc66c405585020522029c0591a79001e0fa844506ee07c4003805315ba2ee45e3805517ae0e545f1405587ae22b2029c00703e211141bb805315a62b5413980c300aa2b62029c007088a021c040805309e613dc6538bb480a707c45d880931766134c02983770b4616945db8bbf177a) (ReplayFast.packedGroup 6 0x264a28cc1eb145607b416e82d9050e14644ce8273133e12bc2d985b10b4a16044d0499d89e607b40f581cf0c42188c16685eb0cbe165c2088e7313fa26744ad815500060ddc1c4856f13e139ce0f5836706ee39c41c1856f0fe939c61bb81eb12be0dec2b7895889ff27544cd89e309fe27ba356c5b30d59282e50589ef1cdf169450e4a0b8b46282a736c5a313c139ae21c8c8a9cd3108456e4e6786fe0e144f84e6589de1602731c59513bd39862d18a049cbf12bc2c94e5d8b6a16cc0da834709e2132a72dc5a1141d39662d289dc9417167c4f649f78b46282a3fac9fd13e60df44af47e389a613444fb469785fe1a5a3f0c7e30fea14ec3f047e38a7214dc3f14e5785fa06521aac4f906a937f607f8dfd1bad089e067822686570a741954e5589220c7c0d64e5380be023a728c02b00f533f62818cfc9c1f005470746978b9e17222dec6970b79393e14a832c9bb714241b64bc7967e15ec5e34d6d8612376a20ac48b082906a618b81a898eb0ad463a4bb180662ec2214c06f08512f5623b8bd497930bb45e4418f85d2063a52dca5b070a29aa00dc01b02211c1e2c9828c831f35b40c746ff8dfe15d43834e4d8626361a720c06d1a2536c60638db09aef0f246bb4c119822296c7208a6a9c970c142e642d585aa0b2c1324e498036003405c4e4781e60442722c47f0b992b660c28ad89c870d3426384bd0b2a10b26d4cda9033130466088c1706fa3072720c37b14c530461c183891821363609c8dd08a9711fc64680951b1910d627384350a9538fe27084e504c937761828ddc9c7b31247014db388f60f2a133c3031b66099c13281b51b5138ee0da81b703f120460528810881319942044d7789d235da71ccac501c22a2a511ca2301c2038c50f4a2394fe03945114e37814e028c40a4d9f8626367a71ac4ed0b0137063058dc08e63031c3984d998606060c63e8d9905c138ce62f83329bf712ec25785809b9f06d40dd8dce9bdb0bac6f685bc9b9f132425b8dce98e336141758c7089fb13f42fd4dab84ce15ac6fd8daa9ac3004c6b041a98916048c0d44e31898e12d42c3407f8d4a01fc5e646ab8af21aaa0ebc13503ae0a32717c4ef0b05194e01686529807388c60184ca9b97017c6e5808e9be3019c0a240d381a637c2685c0391a15378e0058de281a7006c00a80d29807300c00f80d28c6f0c5c31b4c75825a31d2059c3070165095e17282569c5b086c11e4e2b85ca0cc2672c51319c90ec622c83b09c53002c00d81149287156c28c491d97ba2fdc08a491b85fa226e18d82b106812246448891d113a14e44a14891913614d4448489b9236226a2e5c3090b95389e0e882b50261389627685868d570bbc3558e169c47007400b80d28b4f16442d346af8036005406b46338c661aba710c4bf098a1552095c01b016d049e1748330800b04ac00281269acf0ba46b34c819c2e320459f4dc99b9222f2355c1030d55387e123828a866b11cc19a41a38192068a70ec509099537266e489449c3707441484dfd9bfa181270cc2a3065d31d61238d8a866b0cd463a4e1785de11b4081818c8c6f048c245827f0c6e0692355c63304ad0cd635583350d5d385600e800f016d384e18281c7068134be697826a9c230b9c1074e0f80120442706c267008a0992705c013001202e2704c01f002202d248dc53b1235348e0f6826886570c3c195469b8bfa183a2e0c5370b8118e631c869a8b770bd429b867b1a4616ea703c4eb0a89381625c8544827f04fc09d80249bc7002406b41c79bc61a92086c303021a071a701c2e70661380607c81589bff183c6fec5fd02b524be4a283ef125d37ee13184ef04cd37e619182888b830bd41078d230b812b661218ad8844f07f41134df781f22f726fac2f5167128b651680e69be700ec0884df180ce050a6f7c33118e6375a6f6cc5f066137ae62f8c569bd30edc4564de781fe18226f2c5130b29089e2a78226882b16441fd81230829378e12e8bdc9bc31644665c3fb0916332a6efc30117ba09746ed4dd788da375a6ddc2e91b75377623f8bdd04ba17326edc47f191a086c2e64dd988da0ba46ebc0ff03192f1609a8bc49bab03fc6344c61897a130c2aa4ae5863e0d0255cc0d915712af617b8c6084ef2b9413b8abc9ba72d8413a8b709ba3090c1434d9785ee11cc6cb4c4f835a019c6274dcf8b0209926e6c039011d1ab628385948c130bdc63086090d59372e00580d29b93153c497425984b20b826e3c0610291371623783bb0b7d370e12280ef04c516f617585bc9b8319141994da7991e25ea6b3cda71acd071e0e382629b7f0b5c10f4dbd85d2359a6ddc46d031d36e64e78c7c9b6f05a40d64db58626353a6d9c1bb1b31365e2df8c8115a934de1758d97066102ce0598d369b43122c6d04db18632069a6d7c47305ee36bc0c64d39818e0c6469c4daf9902315a6d6cc4f012a363a6d5c58104cd36a6083810d0049068662481a09b4f31cc1984da598920cc26d1c313054e33cc6c34da18662367e62481a69b3b007c06a43b18762363a6cdc08703f117fe2ff864a912314dc4484d99848a0092113cccf0632089a69bc47d03390ebe1d783b10409115622a84651a6e0f426cac1991b2a066a049cc7d01260b826cbc6470d4636126cac03f0171364e0cd8199007e166a6c8cc730665363e0d68c4f00ce))) (q (q (ReplayFast.packedGroup 6 0x80c24a83470c062b5405086a31a0a14cc10186bc892b0fb43b24485892a12143b844878aa61da2203c3b70ec6101c33e83bb877607bc2398de7090e10ec3728495090a1b82243c4730f1e120e2418494877707bc21e85531bce1b7a0f7c487068e0d241d083a3011a07dc0f785ab031616dc26184b500460044263801f0222160413485530a8602dc1dd876919021cfa2a9c4750aa50eee1db83ba8b5724bc36243bb868e16ac1dd8b788b570d1c5464487868e121c2d5867d0c061a8c2b48ad518ae34140508533040615d43b444878902121c2418c510692390c0a0871c8907121424187728b5711cc24a456985ee180c3518dc515a90ede1dc83b71b2d101e30186a3157a101c62b455f8ae603e46d7455386960d1c5f983cd0a6602846cb4551895e12e42a3450f8096038c1c5807a89e3013427844ff8aba33842a981ce89e701440158cf689e300ac0aa807c895b2e341bf8b8088c700dc6b5446188ee1a5a1fec2f717790f6e1c88c8a879316c44264355809e0d5202bc05707ae350a1dec081192213dc2b38d4086cf0fec2ed8c6886870144014815700f90b7e4fe837913e508b62d9851304590aa602681550a3109c64e185a51359071601680808007076c00141b3884603b62d98514800707a4001409189a60e246aa40498b66164c2ca841104de0122001c00303da26e2024ccd719f900d62118592800b16d42d983491c39000e4d6800303d601240e28955000a2562018c041042a166a002c1eb0062256c4ae8421055216cc002403189f207ac1bd85a312ce00c46a085a512ba19d44b284230c3e258a018c4d306f601742d18967068613e40d9894b023616ac34386850d1232642ae8ce1039a073c1b38d43044209bc13884110912157c4b1869107b615444a784ad00ce343c0f383fd129a024401885df1ad6338c234844b0bee03b401a8568838b01244d680030b6616c42d185a51cca16cc3f18a09143a27742118365009e164c50c85130d1a280a024c9ad009211842d28a08809326b402484f1077a3962024c2df038a397427889ad000616cc2d884630a1a108c2c08e5d09e60b4c16e80491a5e347410b8215079213fc287815709f625aa287c38300a201f434a85e70bd633843448d010b4a153c6048a1689ff009c014896a8793169450c404989e20124077816506c20e0c27f86850b4a28642b284fb181225dc1e48a1689ff15746708d491a0235c413783d50292019c4c24463935a168c737846189e20ef62d9836f8b62160216fc4f1135a16cc2d8858103d616944b24261809209820e2c4f1068e07ac4d685b508c60b7c22d8453036a07144ad8ce50553168c4b341c5838a0aa423089fe855307144d684f1068e16d423182df08b6114c0da8ce508c2168c5d041c5935a000c154806f038a116c27881b5068e114c2da846305be33944fb42a9935a0aa472e84f30006275c02785a3140a0dbc342855d039e09bc6a389fa86df193460442a99cba118415489ff0ac228042868e608553397427883470b6a118c16f845b08a606d4672850f0b46286c2b08ba0838b10841c68cb68383009c072807a800b144c2c9400383d616cc16c82dd050e07b4001895713aa279c4cd84f9000a27bc15481c113c207141b789e30a26167420f89e4838b16cc6a0846118fe07144f4436f89f2013c34286890aba33842f58d4906ce048428c41c19cba14344f5845b036a0d1c22985b508c60b7c2788ce513c607b44f385b30b620ef44f6836f038238ba1dec4d1186d0dbe68e82d30b620b745fa8daa85530e241c189e113c6144c72e400583d6000c4ab89d5009e266c0f689e70d1e188c2f5800505520ddc1c4856f13c10aa62cf89ed17ea26340148a9e800b07b400189e713aa266c347861d193207ac4ab8217042a27a44b9800513c2193426789d513361a3c2ae86850b1a13e427f852112e207162b089ea800b009c26783bc800707b40f585b50b6606d4001858d12be25e44ed899f009e09d42808d0702aa188431182cd0bd619bc4f9802d00fa0ddc3fa8349055209341b785fb038a001426545fb97ca396a1b7c009008a263c1b785fa8553341c310863b04ea16c415483290ba62852337c1ed0b6616c427885a10b02283a002c1ed13b6013c10a823512ea009c337807906ee037c4c1894301b201ac0cf8cb7082200124bcc5a3000511862da85b108c125c62da8cfe92bf07b40f585a312bd19d62da85b10ac22584230c2171c0d000e0f682dd05b20a1c0f585b3000611846f2896688c316cc23089df0a26167420f89d888c3013c23085131422268c02981550c4617ac28c89f912f219361bb856e8a330e245544461869216d42d981b5099613bc28c8e6f0b3a107c2d9845b08c2165421845198b6628442ce841f140d000e0f682dd05b20a1c0f585191cba000c3fa864d07060e244f8464d83d639c44ad4003945616cc001859512cd000e33a80030c9919d62d985951345000e1398155000619d402989fc800716cc3108623059a17ac001807d082200b42ce89f88c9b16cc731451983d628ac0f682dd05b20a1c279851913b625544cc89d713be0e0c4b885e719c219324b8c155070619bc03e8971005208544c58bf51cb114660f58a2b03da14642868a1112ce268c502838300a6055431185eb12f319bc03e85a512f200a450e821517ea) (ReplayFast.packedGroup 6 0x183a265c02b009e34f40e744c7812a00fc00842f39b220bca261c47709220c2c0cc8adf17ee31940d68095002112f62868c9b0a5604621e9c0330a4235d4343810107a5118e26e83e119ea118a25ac06b196d121656780e3148911161ac80b107990ef60218d7706c213b42e6401180222b5a1a5c0111b51099e0088266869300446cc413f802204fa049c01101250b7e0088bb885bb00442bf411980220462169c01109950096008802484e30e1c6f4425389f2013c0158253039e09c414f807c84e3135422285e884a7013c26a802b0c3a188c65d85eb037e0a9403e422d8436166a0d9c04f15460d320b9cb83170e16945b2404981c6346a01ac349006a26dc0b98049036639a40d982d905ba0a1c1168253069609c41c289f884e30e141a58e6c84a706cc16c82dd050e08b450541b385ba33ac28d82df1a6600f416c8699050e282c2d98595095e339a024c173136e00d428d8349000607e400189a7134a26b426a85a3139619644da8c37009214344df417383c60d241388485006a26dc1de825302e606cc505417380060b74169826302e6265c3fe895302a2261a1dec00305ba0b4c1318caf0b6616c42c1834b077909c62428349006a32bc00185b305a616c416e81e304e209944c08581077b139c00189b5134a254c4d889bd00560ef2138c349006a16c42a68270890b00d465781e319d510be1fd840788d62f1a1e4c3c913490f86015804d00f90f66582842e879326b412889c283df07bc1e488850a6a22221e4c53b0a6e233a0f7c8d1111614e446d403593720d240f289b7006a07bc35689c3139616844d6425380060f244e889d304a626221e4c99104a209544c640f581ea33d40e0434d809e39420cec08f007606721a5c5b30b6238d21a4c3c9139d0b7e73382de868f24ac45d854f128108762838592806b16cc16c82dd05120a1c283803483df16cc2d884e10b01065e01d806102c2023a06ecd771c4a1732011c00d1a4d007e2098b8080230d1c008848480330ba41954011802210f41f040118da20f641a6878f0032060c1f08437002216c410e8407004500461f08011080e0d2a00cc1ef069a1e3c1f080dd0032007c1ec8437032e087406a8348832f065c1f7864c83df0d343c780dd0d6e07bc35943d987b21d841f4877687b30fbc1fa875c86930f6433a86fa802331841a48011136a26fc1ea8778869700441a587788047008c00c814516660d2c30f8716895b36dc57243df86360f7a24ac2ab197d0f7e15587dc80ab015417043d998c21a3c1ec434b98c20d245c583d51751037606e8347869a1e3a06ec0dd0b9e12b206ecc610692037423c847508ee006400f8347047608e424a80d7184a31045798c0707bd0376250848f095a118406e834b055638c21a5c4bd098e164c1a58bae81bb128424784ad05fe087425e84c706820c7418d859d0696008c00c814d097a076400f80dd18c20d245988b89174e2b3c3e48b5e868f130c25a823b068e151a1eccc6106922b1c1ec8b848d1f0f5c1ea8aca87bf0f7c38b8735018e1afa33ec46b07f604045e3443b864606b20f7c2e907c207bc21d86cb0d72087421e84370d6a1ac46d186c28ceb1dcc3b886e10e2e1d54153811f0c6d19be3378675187e168460546758b3e1694607466f981a310c2d18c3c8c9b1c0c0f7879086971d3c2c8878a868f130c25a834b068e38241e6820308f61512093c313024d18be175862e8c7739346248c5a8c6f0ba46fe434d869a0fac1fb86be8c3f1dcc08f86e08bf70aac1a045f781fa056a2edc57918d116d670b8669081516ae62f8c5a8ad30c2c0ce4553847e0a642c886368a870bc45da449984860aac18d8286890f2e4c5b3825116a10d3636383ed0eed087623b85b106960d3410e43e186920d1c1f083a303ea121a1f0c3e1090f121c24c8762895b00443cc4499868e0d241d0421d830a087224ac799092a1dac29d8726892b14d429b87228907123c21743b7892211e424f421d8922119a0cbc77903de1bea008c1ef002211d423c86f70e060f8c37d401183de16dc2418499090a12d40118011098e065c203843d05ba0b4c00185810ba6270c37f8199022a0adc13241978b6e07bc24284c3097a12746868555091e0edc10e8197092a2e9a10ec3491701065e1a483470746130c25a84ad0eee1bec3b9841317222c9c2b18adb171e065c10e8198895b0f5c1ea8acb0032367224cc43b09461d8c1a48b8b139e120c26184bd096a008c00c834b098e0d3421e84370b022eb437f847908ce164c2488baf0aaa05145d48b3307aa34b224ac3d50f01121621d87628907060c25a84c70dfe16044e0443b8692121421d848306f226ca21dc349136a0dec21d89b88907120c1a5834d090e125c24c8466890f0d2421d84ac890b0d1c4d88b7f135e101c5ba41ef83de12141a48347090e2dcc1bf8b76890f0de41c28b82890b10ec0f7448386920d1c5bf8379171510ee1bb83e1897a12d429343bb84860c045e143b7897a131c2c941ef8ec60edc1dd81ef068e0f843c189b116fe26bc203c499092e31b21f0c5b7096a131c2c083470aea2dea1ddc1ef08e60eec1f085690cfa120c21d87711bce1b821ddc473080e19f41dd8484880f0d1c3018ad501421a8c682853304061dba1dbc3b7080e121c3c18473090a19f43518d05068e180c56a80a10a66)) (q (ReplayFast.packedGroup 6 0xbcc0db81bb05260a8c14485890e890bce23981b9036a063c39582f30c061a8c56a8d050c86028429985bd0e890bce17481b70376191c62d832f0e360c3434082890dd20cd41568744831f11cc17986cc8033132425f85930e120ba40dd81b50f2e1e243a686c108e60c3c2c88019031e0ff42b086470ae615dc3018745157a03e413583010e5608345ab46c1853a1d3232cc6c9166e1b022dec301043d16ae23585750b7916261658dce8ad30bac15185ab0c8515866f5832e8aab048c6f044db8c8e180c3748dd90f0d1106189830f0e1d0f3e3a48c710e9508ae11584410dc508ae11583cf0e81121e23f856881c3038439c874705421b6222ac5770d95111e18f82ff18f9110636b81030da50f3e07e86fc86df06dc00b8021037605146fc814885a3124400b801d1af206b419280d6826304c438d426796b22dc4127826685371c1429b86ec852f0c4c38d426784a236ba115c0ff02021bc20e7c48b023e19620cdc00f003a02d42e58e1482631b346a7877c81c3038414b82950db5038636b829b0e75024e0078017003a03840e782d10ae6024c0988267016a2a2c0fa85a5152504c6098874483233884119413181260b442b981cf01c206d41268131011a08ac0c88487036e003c01081bb022a0dbc165828908460a1a0c8c1cf0042005c0498131011a06440cd81448793060c2d8830b18f9066e0dd81b7033506460e782d1036a06dc0dd82871a2e0c8c0c84255897e06dc264870684572a1c1288a8a8263073c1688093001e04c434c857303ea19e2098c1cf036e06ec049800f002e023c09882d1036a345c0c8ce2303221b740da81cf05a206dc0dd8d171c4606442aa870a83232b141288ac2812706d40db81cf03f20b44070801704de024c5438a891516287c26d8251005606fc30a855d1a92341c5478a9b04562a42049c1cf05a215cc0078017003a02d413383cf0dca06d4007801d016a0f3c2b98093047a0f2436140938aee060c25f84b7099206ec0da832104721d5c15189ad169a024c12a819115f10f3e0c185b106161b0c2c442d18da20b421b7c00f003a02d41e780b885a3110407084b7001e06e4264801d05a202d44b7896d15a50b460db81cf03760a2425b84c906de060c25b800f0372005c0dd801d06920b8418582d08883003c00e80e1153202d44e186c313821bd400e800f039e005c0708a99016a099c4e186c316da110422383211c462b3422a82a30e621c4222ac70d018e1cb2223c441003a003c00b826713861b0c0da8b5516da27040db81b903760a1c170811b03222bfc127871f0e761d0c38683131c0637b432284471ab1110600e800f002e099c4e186c3036a2d545b689c1036e06e40dd832302620b840c88aff049e1cec15386d6839f12dc0db84c904de0ab415a86e70d8e160c5ae86f709260c8c0f981f11732290c27c804f039e15743428b9308aa31942204455836e2d7426284bf096e005c22a8231194e15145d28b87173e0e0c2b08c088def12dc26482ad0d8e160c373801d002e035456681f101c6290a363c00f003a09bc07082ad056a1b1c05a802112391b9e007801d04de038415682b1056a1b1c05a81830dce16c437ac30b0b13162463e46e7855a1b7e36f86e58d961d0a36fc5770f2d1b1e36f8c8d0d8d1b8638f85770e511b1e25b84c90b062a6437086e50d8e01d40f88a1e8dcb06d4543800f0042095408a8a808dc31b5c2bb86e68dbf06d454384b7001e0084264810f150200cc36382550b0e2a62363c1b7151206d454381f303e22a4c50f84d509f2013c69f46c383061b1a2aac0cb0e29115600b801d01ad038622a8555033e388c07086c3158a1b7606387368d871154158823c8aab115439580a3014e028400b801d0aaa035c38d8c650d271df41f6878c8aab0b2c19186eb1ad21c4a22ac321098a12fc0db81b9002e007422a80d50aaa08ca22ac72b014e028c05081bb1c4e1c24349876c8807367c199419b8646100c14440e18e56066c36880e10dbe028c05380a1037206ec22a82e10d861a4c38083ef0df11a4e007802108fa1a4a361c6f50dba0c0c17e873d05421d4222ac18308aa1bd2070c19b0da2038405184c5096e005c36f85450d86369c63e46c3860a0c2c17f86f10d860a8437946df898a12dc0da85b1134a151410689bc8dab1bac06486f88da30c8418d823c8b130c8411e419b8336028c384419b81422f5c646858903361d0c2bc8784833702845eb8293036e06ec09880a7002e06d400e86d10daa066c51980df01aa2b0a36ac73d0af61d9a0cdc1b7037611f46bd819b02c20b2c14346d184a21b2e2ba87408b1302845eb84b7099232342c484c5036a2d541068545173d1b1e18d82fd18f91b1619082328d871b4c05186d48d7f074465f46bd87ee0fb444a46b9814e029440d46b7980a168461942138fc21eec3df85350f81004e0098009016d015618f8491189e395460381850b620bfc5e985cf0682084c02a46b582460a642c8831718b11ace67981a48d630c4c6d28db080230c9400846ad85fa11e456f86ad033100366e3800d0d311ab672a84c7180d1a5e1758bbb06611436634850d1b0d1a3e1538dfc8ceb03e43018abc8bff057c2ff832e80231244632801103591966189864d9bfe069230fc3050b9116d61748dee8b3b11b408185b48aff047c665450d8cce) (q (ReplayFast.packedGroup 6 0x2e6c18481f1148a013c26a8b01062e2eac5d886151976157434381cd0a4208845d7833f1c5a0c9e2b38ba0862f00a45cd8b0100662e54276835f071a2e240d98049159d0c26127829783e22912127c02907162e6a104c4f903cf07845af40cd995e2d7a014c02900f307d452240299602079c5ca8acf01c600a402581f303da07945b78b5716be0c2412780790bd2033465d8b31037e0e4c2538b8900930e0402441e78412079c5ab8b95073215ba0f3c1e703ca2d7a104c4e300122e541cc835e83cf06cc5cd81f5148a07cc5b781e706ee0e045c48b950d3a12ac6a2842108222e9c58084fd1661079e0d98b9b03ea29140f98b6f061200ac027807d0bd2179c65d855d19c21fb45d58297160226041c78b8903ce072c680809504110a5e0d98b9b03e62dbc0fa8a450056013c184807d0bce33842f48cbb049e06fc25384d70d2a2e841108683171234041ea82968613055c5ca8d4516010bce6878a9a841308841ea8a9b174e324c66c8ba0836706cc1798a44836706cc54d809503022e842b384d5017e27144e4802b071630241aa86870d0a088465d855d0cc606fc10582090c5a30dc5c4806b1a1d06ce05f89c513920bcc522804f0716039455081b285eb0e6c5ca42f383e22dbc5ca82d19a660abe2d28baa852f33645d3426b81ea194c54d8255898e2c02115c009196d08961858e44843f0acc2cb41bb85ea38cc2df419b88fa11120c7c3170aa905ae1e484c282d30c6c24a405786fe015a0b2c04f1545058e17f8bd482830c0c1a5413380321d62070c221098a12fc2ac80e1175100863ac81b716c20c3416584bf096e005c01084c9037606d41758737064a0c842ca8baf0b022eb436f8dcf04d60a4c07c832f0c8e180c55e87090212050c599827b079d04c604985d281c3153c3be409381261b3206ec295047e095a049c0930d2502de05186bc8127050405b83c901260384192832105e60c3406e40e1816e038425f84c50aae04cc39b40e18282024c05b83c9061a1ba415380dd82620cca049c141065202dc1e480e101260c946b6823c8127050405b80e101ba0f2419483271ada024a06ec0b707920c8405b8be10e8a1e1c0a080b717c2132418580e108ee17342998bdd191a028406e83c9061a15e41728be10d82132425f859501f206dc0da8b6d16f62eac5aa8b5d065e05ac0b184dd0a02191c5218b2f04f62f2426541418282173c3ac41418eb202dc18583c90b62131425f84c90d86066c18e85950aae388c0a040e1896e13245f0858681b70c1456c40b781c202dc0b280db0b9e043e17f889a81b7005c00e80d51c4205a40dc81b50126036c184821f0a82043a0b4c1b703721b12087c017003a03540b48a7f014a043c3a841699c4206dc33a80a515122a5c112873682cb132425f85951c42005c00e80e101aa06dc0dc816504660c3418e8759031e1c220b2ce21002e007407080d50b62043c3ac85cf05fe05060db89cd15a22ebc5d48b6118fa089419b8dd30e5d043e7108017003a035414b818f01b5038605b84770b6206e40dd81850922066c250814101c20b841868325047a1d6463c81650e110386168849108ee066c24e84bf096e0c24182809301c210f40b481670a4e38ea070c00f0042043c15f80e104562be20cdc1850b62111a0b2c2e90662191c3018dbd0ed905060c285b1037206ec0da85c30b8a087c62a82e0816f066c007801d016e02d42a085b108ee173c1848c7902820abc25b81b9099206ec1e5849d08ca0b842c383fd08822f6c11a83270832059412a4441801e00840dd81b50222098c11a8419855a0c9a1fec1b9002e008456c82d102ca052421b83fd0ebe0fbc3ad4165837606d40b28ca887fb0fd41f48774855f11646d94141837206ec0a0845d0922125c1708759061a005c00e80d515921b540c7c2e9066204c6322860b02610506007801d016e12dc00b802109921274699835f086e10041e08c8f12f6038c4a8413389220f2418f847f044216c40c284c5003a0b4411e8c471ada0ecc233845f08322e441108017003a035c09982d107920c7c191847f0b62061426284b7099208f46238d6d076610742c38ddf159206dc06582250ea60bcc5ad40db8e021bbc37580db0df1006615780190e1211043cb847308aa05040c7872a82830504179c2a7053a1b620a0c1b7036a0bcc1658dd102820ff222ac797055e115438444738f2e0abc38484550f2e11042de870882830c3c14b81410e99110614982af0e12136c19942af80321aec3848561055e110414982e9096e13242c086bf0f0a11cc19786470c061a8c0c680f90b121c942f186588d7f12dc264858100321aec3848561055e110414982e908da0cbc3238603031a03e42c486bf0e52178c36446bf8e12006435d856105260abc6388441861a2fac220456185261b7c17486bf0f0a1584186831317d61c6235fc2e90d7e1d0c70b86ab0c060b0c55a46bf85d21584640830d06262fac38646bb8d76006435f87088d830a8c14e87388d7f1e5c35f830d06262fac38d46bf88e61b7c6f646bb8f2e06dc00c8dcf059636345f584410e1206d41fec47305d20cc41fe8dec8ceb1ccc38980c70d7516f618082f288ab11541158dae8b1306ec0da8d5e8abf0ab435f43fd8ae6191c33a826885e706ec0da82650abe098a00cc7090032132425f85930f2e) (ReplayFast.packedGroup 6 0xe2414b400d80022df40148b9b00662914016803116de00342f48c991146071459083b517422a6c5d7821b0a92170c157400d80520004019800d07560e945be8a45005a2e6c2878acf00d6014c0278b5f0a2e0132029c029001a000401983a5075629140188b6f16fa2e6c1548b31084200b42878acf00fa07040a7815715360dbc12a4031805200040198b7d148a00b45cd80790172014c3438689193217ac45181c5164201ec1da8ba115360fcc018848480a700cc5228029000202e403c8b7d005a2e6c6a085650ace2e9c5d08baf00ae17a464c809100a607a202bc029001a000401983a516fa2914016807b0382121454d806b06a501360268ca708422cc2019c1eb16ae01a45d381e316be00cc0148b9b001a2e541ca8b8900ae33ec567406980022df40f58b57001a00a45cd84d309ea01a4290868519c2049454d839f159e356c5c48395172901a60148565173500c60008b7d00522e6c26980b9006208b428c8b57007e0f4c580404b8052012c5cd400d801a2eba025c4f9019900360068a4500022df40148b9b005a01a464c88a307722a6c0408ba101ea0ed404884d300962e9c27a85210d1217ac2878acf00a600c45ab4053997600045be80291736134c0df85791756170c029404b80022df40068a45005a01a464c8029173602045d080f501d62e2426984ab0cfe2b3c2428bab009616945b780790d1503d60148b9b00022df40068a45005a01a464c88a3076a024465d84d3077215940408a9b174e2e845d7821b0a5619fc2a38bab09d615e40df8b5681d700a45cd800116fa0034522802d00d2326445184d309ee03ac5af8b9501ea350401684d907c633c207ac4f700a21a143448ce10bd6330c28c8411029e110a075c029173600045be800d148a00b40348c9911460ed40f08b6f0b4a2eac5d780eb038a2e82075c5c31aa102e602781e680f300a41048b9a80d31a1c2f4800116fa00a45cd84d300d2148427b84f5171201e45d340698bd200a45cd851d00d22e2403c8565174d01e60008b7d001a29140168029173612ac2878ace80d3196c2f4800116fa0034522802d00a22d4c1f7807a80a7326465d88ad1a060ed41038434801b00340f18b5e801b003401cc1eb16ad00360148b9b001a2e2401c861d03e22dbc5ca805302c900e60068b8900ca00045be803700522e6c4e389cb193232ec4518663076a081c0348ba10a9215441b98b21153600e405c80bb01322f740c9841b172901a60148b9b00022df401b8c99010100ce0008b7d006e00a45cd84f909a6196c32f8c9919761a244518d530cc606fc6a083b5040e14e41268579174203a45d5400d80022df401b80291736134c0f88b6f001a196c3308cbb080a06fc14c8d48801b33f42088029173601746a1800116fa2e540f88b6f006e13e4006861d0aba32643428d82801b00a45cd8d4900a609bc5988167001900a603c802903e62dba014c02903da2d5a014c1e516be013c0008b7d0052194c58080330bd2326465d8d03040e01a2036c3fb09120eb431f406980022df445683b503ca2d7c027802d01ea09c454d8ba1007e35741168ba70f422b3a019c1e516be013c0008b7d0052194c5808293005a01cc278807d00f62e54598814f01de0e4c5c4848504d6003c1b78d630822196c67e402980020e1c5be4001805201a4019800105ea2912000c029000201a65cd8d45172900060d98b5f01d62e24019837700e606f45ab812903ba01a40368b6f159e1214598805719de00020dec1b316be03ac5c484f7005601245678069025106ce0de81b303d307a45ab41b38366179c2ae8281044217a465d81bd0056198c1038baf067e08f20d9c03306ee01cc10b8b57069a06cc242421783d206f6019837700522dbc1298b57042e06f454d821517ea0aba10bc0290bce157402985a516622eac0778be717ea311c13041bd809e0ddc0e0412981d62e2427b8129174e08bc0ed8b570056012456781bd01ca0bca0decaab0ace14445d0412981d62e24028868d09f6133c54d8d77174103ae019838d172900ce0148981175616940de8b6f03ce2dbc0f880eb0052011c5df8033174103ae0f8838b148900ce522804f09f200ac0148981175613440d98567090a1a2a014c03316de00a45cd82af01d604a45c4803316de2e540148b9b160234cc522856f07060d0c30b8b5681d704a45c480eb00662dbc5ca802917362c041bb839b148a01441a185e90bce17ac65d8ce10d12334c6a185a516ae0f545d58baf174e093c2678ba1042e34d2127c5210cfe0c9a094cb95071a04a40dec56f16ad05967348b3082532e540198b6f00522e6c09482d1148904a60198b6f00522e6c0948b5f049e094a094cb95071a32ba075c03316de2e540148b9b160213dc27c84f517122d7c5d3838d03b62a9403881e3045e2d5c5988411148a328c669804d02a203ac1378128806700a45cd820903ce2c040f48b57061207c4522804f02ca002c0048043153600cc5d58bb10c2a18642ae85eb039a2a9c11080d7159d00ce0b28043153607a45ab830903e2291402781c100522e6c58080330bd232ec33181bd040e2e8469a8bae82cb07a45ab802917360c240f88a45009e2c040198b95138a272418b8a9b065e2eac276835f071a2e2427d804902ca0702197c04f16022ec430c85eb03810c5e0f48b570052))))) (q (q (q (ReplayFast.packedGroup 6 0x169a15dc4151049043618182bb021a000c068410d85760c0c1218c75077a2f140868024892b090c6c5435d86ba38dc422448782460d4a1dec18907791216433881904e221da232c465101911ee05e8bc088e733b46f8446f87023072232c4110b2e200c00041df83be0992027c5230a4a013a067c0cf08310cbe17c832e88c721cc2a7888088bf033c06387e6814b0294051888488af378c72944558b221f4a204c4090cd90fb62a788fc87d7164447a42df85be0fb41f587f68893202c223cde7124d0b7e16f87e888830a7422044459232164447244418b2216aa21ac413171502ce07c80b285b71ad431c85a6825b04b470f42d785ae0b6c15a8286886712242c88c668353033c2a781a90c26347a0d2ce3d034910b615381ce808b0c2c23f8bd10089106620a8cc90351103e1d688ae881b11fc62e8bcd01d21a920b3c3fb02cd0b3e23b85cf094109261fd824884030b3c1008d948817156c5654405800231dc5c943fd90020a7440243f7900e203c1f987a487c30b9c6d143d38c0219ac63343cf855a37421e4c2ab01a10ef6100837287730b9c172888c80d301a456c43a598ce24021d0cd111c3e04521cfc59104590e665fb8d1117b90e4e2c888608723048408f8860871f211c29d887e86ef07440fc4373864233e2054c7a701521eba1b7c11d053e19321b4c1fd0b810d760538810869714d429c884886770a942fb42ef8d721eb405487c284bf0bcc19d4255854e095202dc05b0695072e17781ca826f097c09b40f5863603d20d6c39103590d66190855e86ab0adc2a6435386261aca1a5c50309fd0d26188831310a90d0e18887c680b30c1402c85c8808b07240228041090d0cee3e387b5019e1fa219cc50908590cae19587c68663096c616432f863617ea195c7e9199e1ed2193c11315fd035628080d4862f140c1b4421b863608aa060c0c50182086a184c57910e90bee2268d3a825712cc64340139a52004c09542f5818e0bd2179c2fb018e0bca17dc87301962152095c12b0285052e0a58a3a85eb032445942f3819222d2169c2d317390bae69480bc85bf0fdc49942dd8a1210ca169c37b17150b462bb88d8855f0c4471540df81be2b22154c5f90f561e8c07e87ca81bf037c548429b8a7e0a5e2588224850323fc46485751189096622784a8849315d4205413780060962097c137025e009210ec249043909e600a800902290986246826084e30a9c6c88dd884d715e42d44267864a05aa130c2e71a29095e0538539041d09562bc810104ad094e2598d72849f10f408c422f859636b2116c29f168500661898018845716cc660401188f20042099c1330bb1086e09985de842f090c6974209860e01b20f6c7f112820fbc49541e98742144c33b41e78aea2b8c59b41e187be39040b4406d88f22b7c0cc803f064601b404a8c6480ab124418f82ff0b9e015425680ae83bb173c70941ab86b206aa034c20100d1072e07e82a518d507160448c750106009206ecc6f01b90706172832a837b0c2c0e08be9037a121a042c085191a02c605680b1004906ee29b81ba8383011c4c08bbf044906f66bb822483730c2c23f83bd090e011c5f3836109d208920dbc5cf0b9502be23b85cf093d00461838607015606640578010836b0d741ad800908ad06ce2cb8000835b00f4032808e834308ac1ae41938ce2192a0c8c1f303e20eaa0b3c5790b3900862cb802082cb0a7463841418cd2375a09fc49108f21282099c77f0f2a0fbc367413185d6316a094c46f0a6a1a5a092c4750935046623a849c81eb0be467c40eb881a112420740e181c2032c063887081c322c4064885081ab09ec26540cd88ee173205cc2d51ba102de01f812b022101b62488069035900b628184dd005a118c1f085e90bce326465d855d19c222b468181bf1a92072c6618b5308d20bb40fe823f04f201b204fc30b0a95024e100809e801f003c2634091801e12f2008c00f0021020600786ac800b003c0024079801e0502034c00f027d016600782dc80af003c16f4053801e0462027c00f05a500960078024809701646a64039889a06b2019c47917b500862c88000803b0c142c34019988a04740d040178bfa1924199400f8f26003c0498796801f024c01985d300661b34049800f02660fdc497400f812600cc0078183060e03840108db8801f00cc049823d003200e4110800f0372005c00e804b0a6e013c01089cf0691013e25b84c90b061b845d6404d864a12446db83b6809712dc2628545174500e60198130803300cc04986cd001e007405a80390baa0064390864f0de500e602580190071012e25b84c50a8a1c84379853701462aca01cc4b7098a15144978ba3153a02dc14d4033812600cc17d82fd05f20cf419d84b7098a15140da8ba30a6e0a6c133871e806700cc0258c7d08b608e401c801d1b1e1c6a025c039030a1c6a01cc0390066067c00b801d01aa06dc0dc81908073067c01986cd098a12fc25b84c918061cdc063897b12fa31f2019c4c9096e131418f84bf063a300c19c86cd012608ec2a2871b0e6e031c57985370e5500c623d85cc805310dc2c5400d80de329a000c029173600045be800d0712291401c803116de00341bb800116fa00a45cd837b1712012c1c48a4500ca2e546578b5f02da2c0466986150aba18940b2403180522e6c0008b7d001a) (ReplayFast.packedGroup 6 0x166c00783b5164622b4016805b0ca1007e00f8000810b021442c857510b502162bb830881070cc42b9867304b630ba022ca5b07160e1c60b4039802a07b40198104802b011400a8039063a2f645ef8be10ba100e616f804517c2005408480e905be02ac0228015064a317401c811b010a04240418be1049a08bc477889d125a24dc2c8830f053a0b9c2448c6703260cb2055c2df008a2f84497804517c2005408480dd05e1020e5ef804480af101c6fa404d887a128a022c04d008a23741f788d4809b1f3c022c057020a01342db85d3027e02ac02280830b22218418888ec8107104402281b2809b02ac20880450b2e041400a82a30106174c05888f50b22303c026888281630b9424582948107005413380b110c2020c43b40b18aa623cc3e983ef11d102ae02282970822165c0828015081e099c43388e305322402041c3030bca0702022c0450b6e174c2a685771759011604181050d02021444180451919020e05582a3020a020c6318c8d0ba6153449f8579187205bc6064083810a04140418045127d020e055808506260a8c1728579065a19242f08b4f0b52163428d80830ba6153415a866e815702144838c8d01070414022c045002a104463a82b5015602c40418bc503ae08741bb40ab802a074463a8bdd061616c4190868108f210440c18d93040236540dc840d046608ac04c83650802119c2538429092e2b6c64183a319b60dda042c2350029015e11c8015810a04145f088a1020a021400a8057166a03e457080a117c2236446e857508d604341b48667111a1a9c62385b90a6a234a02bc105002a021420c805717c2020416d405797c2293446f4015820a2f8404281350d0200541a788d90882230a00ac23d010a04145f088df020a015c09a84910c0e02ac62782d9002a311c208847917c2060c14d8348869f0414042842e826b04d40828be1010a106416dc85d1a72183c64b82db11b104d60828085083210bc09a810517c2021442e83b9069d04d608280850c0e028402b8135188e2f8442e848b018e34e42018611052617d4073807302f210f446983f1119910be5f088ca883304145f080850f9d101e674810c81d324bc16f87d701d21faa178c2df0fd508be16f890317be231a074c2df08821f4206ec2df125e1ecc0c787d0810b0bc420380e9010a0414340822f01f20372203c0e9020a020448082f181d204140428407045f11e42488c63045e066206ec2f10aee0374476410585be24bc3f94085810a041407480810ba604fa082c0e90102095c082440f8ba615341408c42820b03a4040823d17ba041464684790b621044248824d03060a6c05583498766119c200856d1ad9021616f892f010905fe16f892e810b1f1c0bf80eb010a1fe20bfc0e901d602043ed40e9881e05fc07483490546150c43b440f891605fc1a480e905e20a8c20786b118e222e2207c0e902fe0d2415185430fdd0c462358568860f0b7c06480c7115d05fe188817f060e03a459a80f9085e22e2188c31102fe0c1c074841901d2103c59a80f915c20284217889903fa15dc2dd440f881e106649e84071669103e6238b3501f210bc1f98916860f05fc074823d120211e41838199080f03e421743118f8e05fc0748311166a03e421787ee862305fc07487d508d61f6423c8643085e1aa407c862b18c6066405083070f720bd60fe867a82ff0b7c07485ad05ea229c427817f091622dc1fd8b3f08d610bc35085d701f2360423e840f11550bd616f80e9125e0b7c17885b70fae1fac1fd8b3f0d52101c31580f91cae3604050847d047622445e787bc81d70b7c3f940e9862203ac074885309160b9417a8c4a862303ac441841901d20b9407583111a72182c3228e18883303ac3fc434f89161ac2075c0eb117e06a63e383ef116903ae07481a901d60abe3da888103a70fbc43940eb85ca122c35880858fee1fbc5ee810501f20a8c15785790c8e192433285e10bb603ac2d48469069e146c28f87e50fbe021421e83aa83530b7c07481a910f61ecc1f7886e83530b7c172848b0d621fca074c0e908fa131c64a8d81020a02c40d487f905be252444188c1018e24fc4a3841911ea04d45d9843d07ea243a0d4cc9508fa360408280b1188e0bf40e985cf149a128c254843d061a0b5c0d483e987de0fa448641a98f861ed43e387f703521f4a16bc9330fd20fd448541d385be093402282fd0822060c49c84c5056604d45d9808303a60b5c0fc843f051a086c2918592898f03a412bcc47047903a612b84c701d2248c1f1894881d3093426485cf17a6118459d80e889930b7c4a283ef0fe5131e47b83e31209095e26388fd124e24d41268bdd01f2058c16f87f3128a247c45e889f08d20bb40fe82570c52199c2ed44c7847623f2262c2df11e20a6443e445f90da0f8c43942f585ea117a188c3130621130e285828c877b0ef441e445f88be1f120a2c06102890a5e2c888e284d714bc14b4249854a09aa086c46b04910426084810c897f11b46ea44878626121a016c37d005912f640e854f106912de35b8ba088c7118c42a44ad8aee15e449f42db882a230a14cc57905320b6a06ec0dd09590c461888852895b0c3c727429591be0a5447a4377856a0dda243c31911510a5614a848689570bbc3f244a9857a0d02181c5790605129e15a8be2877b164441243038532)) (q (ReplayFast.packedGroup 6 0x3d410880971b290a360238d7c84ef00dc293426d95e2168457741af818e06ba02ec05d062d00de29283d3006e24841a687f6806f0f4c2718525095e1fdc01b827706e228dc136807b00ee038c09a8d2b15d909de27180370a4a07d4139ca37064a2dca01bc52505de0d1426f84e307a61fdc1f483b509ca138425784cd04e600dc0fa8a4884e70d141f48371195e25fc49281f300f609cc46e857914b229bc1528d2b026909ce13b82d5079e24c4473857514b229441398a30806f00dc0f981f514aa0a3412887ed11ba186413b8655126215d41ab43d38a4a0f461a582d68793123466841bb88d606ea1ddca37066228f21dcca27062a28921d6c34516ed0eae15383a99b8239321cece0f00de0872147c28f05de0c94530428f94d20d1460a4071851e01c21cac34514e50a7614e8820803b12ec257855100390a361468c13064a297a146c3450519035e06b8940872703fc080881281fb20e407e838f91ae03fc410438b858a30c21c4cc19068a29c21c3c2ab05f2090c71f8c89070b07940b4438396fe0bbc5c5438196fe0cc45ce437f86fe2ddc1778b8286ff0cc418a8b72867717f419d437d80ee05721bdc1471ac20c7c2488d8e86f315ac712406984860d640e880691c1a022c6bf8c4c86bf00045b385a31719005600a81ec851b0bbc53340d78b2223ca033c0d901ae019c72a407180e20a32004c00906bd0dde5b58a4102aa2cb21aec0ff06b90da63e682a90a9a2bfa1b3c3af01860f421b2c479002a2d040f6435d880e2ce21a8cc8b0b2e007a1a7cb8d17020c245ba4231803e07b2105c48f04620f64105429587120a521a6c3f105290d2e1f3829486930fd414a4345870e0a52198c38505290cb61c18294864b0e0414a431586fe0a52188c37d05290c261bd829485df0de414a42c587160a520b7c2ef02dd082e21c820a819f033c082410d8a660432131c2f904c50166176805883bb077408240f789c603da0fec1fd020909de1768e4a835700240d542759916376c02241af835e09d4560827315d509d613a82c4835f09dc573401d993600742e3401f803e2c9a03bc077052904d640787a507de202a099c135026505be0b78892814b02940d743078a3e0a52181cbf119690bc6231811f068d011602283ab05290bb623b810485a70a541698b7e85bf03f407f888685b70c4c2ff42d18aea0b4216cc4550fe109061d4824105290b2e608829485930f4c6eb42958fbe24341f7890a835f1ea435c881e814b02943db40a986ba02a43d8419989220b3a055c22102f901f603e80ab0815032e17c83c880bf11e463181991b9a017c0d740a7852a237203ec307014e032c03e42c584f62afa0e5c6330395096e1c888028483090412d8a62857320ec08088228547047c090885e85430e4c43c429d8af220e214cc4b31cbd0a562bb8579127505be103816f0955080646e80fd0401098e15b8262805700ac5b2428b855a0eea0a8cb4714ea054458f425b86fe29aa120c38b08dd08fe1ca8c8a8427084c4824231889e1142117c2cb1b7d088e5958a3f02a22bf210ecafb14760544593421387da22a2105c25917b5080646e8101106d02be2478439015d07f623b861e83f3153c47441d78946346424e41cf85d21a3a0e0c3131b4106e61508101039d06c61568494835315dc2ba888682fb05f411c81a883271304061821a830312bc702417d847222fa0b7c2ef014620c209ac34b108a14dc4354133871e21a2086c21317a603aa084cae30b710206040810481ef0e74074c03d06bd03762d880f71c95033e2d8830515b20c8c248818508ee090c26084b90a5e14c42c98e4b01ee0ab41454055860a17242b98bcb120a0c1402a80dd07ee0ae4526843d06820c7449e80e91282033c44040e990e22444484892911ce11a41a883fb0812105206ec93d1266015406e817d08da03fc440848d124225041d6802d058a0d9a06ec055110221044a081dd063a0c6c067c8bf019e23ca058c2e91b4502ae16f8dc8814f0b7c427407d85be21ba03dc2df1289016e523805182a22c0a024cb2708e62b22021c437091e0462016c48b023e15fc28685a10c9900ae51a8b4d00562d6c0fc8503005a2d8c028804300922b12021cb4d146a0b7c05f8503005626ac4d483811a0233c43ce8d250cb619740728315197618f45458043012a06045b484d719be06fc10381fd041608fc2cd82c9076a158c1fc4051946a2d345ad850300560124562805104620f545b5405187aa156c5b5402d8a060144015837d01562b1401688ad0ca2195c2ae8ce10bda07346a48cfd00fa08841378411029e016c3578d65164500b60558ac506fa13742818051005626ac4d4802d0aba33840e68d4916a633f418a8489014e01ec27985e903fa326465d8d6b037e0fec22582ed047e1902053c50307ca2d4a016c37d09ba014401585e70c2a19441a6807d1a0606fc6b580a7040e0404545802d15f102ae1be84dd00a200ac34880ab16d635ac6718505076a02c42f3861500fa2a9c68181bf029e2a2c10381011c922be401f8344816313741be802b0156338c6b5869116d6140c02881b1135626a42ae8ce1198a07346a48b5319fa14a429583150196088c1ee83fb02662da4279844b0482082c32040ab86fa140c02886510cae157467085ed039a2d4c065834c805b00fc1be89ab1352) (q (ReplayFast.packedGroup 6 0xbf4493432598520c9453e435585da00a21a9c0b905b10d3606b800086970d341a0c341069624ca1a6c7e512420fbc489434b87e61fa21a0c3e307ca1fda0d0c1a1064a0b145c141b5836a0eea19bca61058a306a188c39310ed0c0e07f881285df030c21d42cd886a2cca154cb25062a2ca2139c20106920aa207ec38f049a040407e41dd897a2102025c04b064a0b145ff41bf877206fc1928b12837f0b141dc41b5858a0eb20d0ca3d062a28e2060c31101820c9453a40c1862a0c42025ca55062a295a017c27305de0d1451c40278a9a029c5144005800a009c532831514e5009e162832518410016146800506620e52004c0c10c4500160da802f000a06845bc8009195e2fec4dd8c2b03ba39a42c28b45174209ec025861d0c4232ec166832d082203d420b8c85078215bc58d8aaf17da2aec01384cd095e06fc65a824d04f100260048b78836b06d45bc4005941a27d427180048447186c5d841a1805e2974539800989c600242cc402f858a2974536832d084200bc2ee8223034100be196856f149613542108a2f083e2e8420b80f512c226ec1e08a21195e00bc527804b0c3a32ec0df824d0b3e29dc10c8302865b32dc196836c83bb03b40ee8cb7065b12bc00441a187ee03b40d0425186c607d40f181eb03e22c1c5848b0b065a140c58b8d33007a1a641348b1d1ca62bdc1288ab70c4a0f5c311865f00ba050c42b811f0ffd0cb6196831506622c3a196cb1305de2c42188cc23058a29a2184c31517190b46153829f11c10a8e1748352853b29c41928c1e852b0b4414e405385da014a146c50904ed05460a88c23182a0a54534415182a20c241968a6082a329d41888c1a80e701cc162815084db07d41bf4059851a07d402c40c7818e09b2146c1f303ea0a340bd41898472097a097c0f5025e109c0c440898546023404480ed01ee34c40f88678854707d419b82a286730d7c6ab8678866f02340f880ed160a0d7a070c0e10fed0a8e0fa808d01da0d3a04cc0b501760264151431d90c60fbc4324319891a06943ed426d84da2ba218bc34b07d21fda0c4c07f031231ea186c0f504ee03ac19c4165861e059217ec3131a6d0b7613b80eb05b90bd6215808285e72dd41778b80820b34c40414095812a0412135c26b02090b8664e8104859f39ac08242cb86f60412033c067020906de0db810484130824082404380860412151c5ef02090496092810480bf017c082419983320412143cbcb020902be057810483af075c082404d809a0412141c2cf02090046008810484cf099c082424f849e0412036c06d020904fe09f8104819b0334082411982320412014c029020905ae0b5810484970edc0824229966a041210ace55020908462308104840b301c08241dd9a5604120eccbdb020907565268104835f2f4c082419d98ca04120c9cd210209058e0b1810482ff1a0408241439af2041209bcd6f020904562528104820f343408240f5891e0412078c497020903b621c810481cf10dc08240e3887a0412061c491020902e62e78104815b1284082409f8936041204ec479020901fe23a810480fb2edc0824079874e0b2a02cca3b17020c445ba405584d22b6c05c400f82fe2b840508003009e08ec0be800f018e0c6407385f10be6182c3138d4f112e24cc17a8934801f003c040834907d221c2007c23b02fe2b84050800300aa07b4007807d02f9003e0bf8059009e01540078b3515c211e417e808103060c6c11c889b0562064c03f849700f2078412182990b26160425c8265018604da03fc55b08c62e4202cc05503da05fc57080a1000605f402c807d818e28b469c405980aa003c0408147009e07b409a80030722016415b835503e202145184059810201542cb800f028e07b409a839f10c101560bf84790051003e007817e8007000c0bf403380d632e2001c003026a003e0198014800711e459a8ae10102053c03b8003001e123c0218437093e0cfc02a80591955003e001814f0102051c2cb81ed0002096c11c80e31571000e03b814f15c22cd423c804f05fa02040c1831b001e10dc1588341092e01e4121810703c20a642b88c9f04ca000c09b821508ce03d411c83ae80f300fc08a83a11a2203cc078828701da0a0c2338229042214c4061400f85622cd45708055001e038c56440598476382a02acb6702aa2c9a027c09d00fa2f3423f82fd0b922f746468bf5020a0d9402a82cf0a7a02b424784a3123601fc19b809f00f201642be81d50886013c6cd409f97ba01f4082836508fe0bf42e48c8d00aa09e404e80ad123601fc18e817d0102036419b830d059e123c0a38481026a03e45f8859703b2027c23181af06de23ca04fc55b01b2025e1798aca80ff2f7423f82fd0b92092c2d8818303ba0b8411c820480ab01f417e889b00fa04141b28bdd191a0274724847f05fa365404b8bcd0aa201fc705809f026a17242d880810652060c12581431aae0b8418e833703b205f448e82d900aa06bc1bb819d086e0fbc0f682a3169106be23181af03f10b6625181048443329c00f409d967601f603e817d0442020406c407d8156173c040807c812b027404a8ca084d70ffc241420b856a00dc07584c30a4d01ee105807a81d700dc644407b81d60d2403d41a5862606920cecdcd03390816135820485ab165c16c800081eb060c17c831b0486) (ReplayFast.packedGroup 6 0x3d422180c303da00d417983091afa138c0118c89003d00d607a805e806303d40188443006a017202fc32d04e9017607a85d301c500d607a81bd04ea0bca018c03500be0174078806508b215240cd829301ea030c0188147055a018a018c03500be01740788065030203d41298593196215240f680c316662ea401882f1026900c60788b3301861134000825b059a0744018829080cb311c1a5405f80ba03c401a80f50186071c3528c8d057e0e6448e8bf119da32c46a58e1b1c59017601a8193191a35dc0c84035806a030c07a8147055a00d402e805f01ea030c011829300c7344403e82e3026a153407a81ed01860a045d6405f806a0174078819280bb37741cc403581ea07b422c844d06960f2c01a80f10ba62f746ee822504f20de45f88220806b0d2c5e6844d08b20f2c16c839b01ea07b40618b33026a00d408f8b3d07220ab40428bac80b7047c5414051808a0ad40e28176806702341814031806601ac1c68d090799009631b87ee8033022c04380248013081c0048031003221041a480e7008602ec0b78a9080330984194820707de0064440403b81ce00ba018c00900761eb418b80e7006201442bc87cf054e0ccc322860b0652081c00c83290f6a0cac18c83c9023606c43e940518b86039c5c94031854e0ccc32485e1061603342b985a9171e159c3fb40098fd20ca4103883500120066133823c80130c2c43982a705ce0024050819501f2039416d40098b62060c185834b054e0ccc32485e11266002429980310ae6159c2d4400986c621cc15383330c9217f432386310c4e191431a877b05ce2f3c10788b503f60b1c12a88d506e623a408e801904fe09f40ae815b018a163c0e6807501f6002201dc2ed01ea00ec073809e808f21dc3f78261124d00ee10380050236011c07a82ed013e1a945e684e70616060c00282ed0b62108420e81bd0a5a151c1e1828f032a00ec34c40478f5a01dc153801702b900b6245811f01fe11b401682c101d237f42d082c8807b07a420240378b2e0d32003c3130b690016003800505b200dc01e83f700fe0a1c11f8382807b00140038b3305b20e0c1c0806503ee05b45b881531605001e0028047000a07c4002803d011e018c0d68b3300ba001c20880f71a62016c18a825117fa3374605400780ba001401e808f00c6394c0d680511666001c16c8d3303da04d4090805f162a0c54128405f82a63004606809917f101762ee807f050e017400281ad08860d9202ec1f50009016e6008c230b4a309a028c1eb000900d602d8b32800b02d40028035058a0cc4530851b01820114221841f14fa32d410c805c806b001405a82c50a360304289803512d229f41988a6100a201762cf8a7a80a312bc25d804517e21604221835b05da0b841df841a800b001453a8b3304ee142c28285090a0e294c53c8a69064a09ec1ea841300b900160028051051a0a3a028c0b5008a04d459980b51a8a0142002c345016a011419b800507ee17740394005868a0cdc05a80451666110c50980c1006a03d420f8417078215bc61f83c515622fbc657805f000902d614e8389016a0e2c53840b59bb603d404f807f198d017e5fe84d7041a035201fc00d0269006e01f801b016900be09f8081008a017c2e981bd005d03b607a80e7024903a60a084be81c7020c5cb40c7808a04d202ecd49078e017204cc2231a91023608081030ff50226653839d0269010610180410131020e022844280f70cfc04f4079843a04d2025c24101ce012a038c12718e636ea02cc161006d01360758000806f023401b8089191500de026807b00b203ac01b4059809a01ec118404d81c603b4645826d01da038c645817101ee339c69982a9191603dc0f6804d05320002026c41302e5011e044808d00b20ad40388059011a082c02682b502ea011c1a74059809a07b40468350809b0234167808d03ea0d5c14c8ce705a500be017828d03690036006804581c60c5c16b403799160c22006c037011a003201bc037009a01140068c8b069e011401b84ed05320af4041404d806e00340228c8b01d20d3a01bc00d008a0e5c02c400d857a00dc006804502f22b7403c817b008f260433c4037801a09040268045194a005419f817b02f203bc0378375069601fc08381ab029a05a408b400d808a0414159801502f60c6c0068047025a07540bf838500b200dc11d81e502fa08e41448cb30216152406c84b70266031c086410b8356045a082c239008a156c1378b90808f141c02282d906a603ac2cb82990b26087c1d1831b098205ec629823b008e094c0c38115067a08e41158367069500362848045057a00340bc404581da0114057830d05ba109402c40af80860d2a022c089057a0114076817902f602bc01c854d01de045c02382f500f10116076817b02f2042c0ec80450272010c0978104827303b40bc813902f62f9c041804702560d820ecc45303b109be2cb81f980020d1c2c880d703f22292010c9270fd20084474826f10e6003c499883506d20be4155832f048602e449a864f1696225c30682371a7222d2137c17f0102066409a88351bce24d2010c41104de00821b6c44712690da641a892702ce23521b2cc1f062a30c21b1c31310e5065e089836880bf017c01d81971ca6050a140c2810c7602121afcc710fdd0c261848b8086af07b4166800085fb)))) (q (q (ReplayFast.packedGroup 6 0x1ac1e8883280d70174057807711fa0b9c1538df705b501760f6805b07c223f202dc00d00ab20d401c8134809f003441a4045801a24d4016c04f106900360518055001a02e401680050236011430285fd026a02d44934045808a016a016c355124e015401f802d1255016e4938091112d0156038805500d6027c0588055869601c406180450316067c03f8009008600dc0f6805b0132078c0f881eb0736025c101805d1a6a01541b4405b83da122c06180450316067c05f8473018a030402d8804818701140c580bb00e2010c0f680c30269021e03f803680e30f44022889511f624940438070818700b448083e11131011602289330062244a04fc313013e244a058c00d11f901160048045026a032407381ed018600b405888f88193030c00480c701920c4c2da83d1124903261e888fa818b0ba462540c3836e0db401f40a3926a0bf447e800d089101ee08d807a800700fc08f80a30d36000a003c007147503064148087111d02d603b80ff02b1001e06f800680f70df40034015802a01ea059c31d000d003e0078006809f013c003407780ee001a056c01501b902ae00a81d68147068c00340a19b6a001a04fcd67000d02665118006812f38e40034093802a313a048cd89000d023e3278006811b005466a4089802a10c2043c0a3000d020e064800680f303940034075802a119a02bc3ef000d00de00a80ac80630fcc003402f802a08d40e1822f1b1d009611c84568007001c0018e010451008e2e9824a800f001c1a54009802a0462003c0150232001c02b800901ce00bc02287ef026a1eb415385b5039e0b0c1a1830f02361aac3e981b10f9d0026004800700ae0b5419182ef02d6046c0228135004a1eb2004c7f900ae00243e18c4700620114011879b0f4618240b280f905161e7a018c045032d008e00487c3188e1eb46f387ee8013015c02281350fee0a9c3fc81bb0fdd001e02b8329006207b401b8045026a008c3f780070b6a311c00487c2806300c4208808280631ed402b804501ce1fc401887c3026a001c059842c80630b9c018813480af01d43ed87f700ae124c3da87e9047605f411387c280af005403c87f1001a04d43f780630f5a08a462380f900ae1f0a03ac7db002a003409a87d3053e0b5402187ef00ea01e614187f880eb1fdc183857508d6079c08487ad0a6e311c3e1407388460012037c0ed000901ae00a824e80d316c406d4065855a01a2012c2a700490076176801c80c70bdc1ae405f801a078202ec2d107f9016601c839880a300e448e404980b237ca023c0b9129100f61768090806f1ed418987da806b046c17740078f6a1eb400387ee8063368c3da4023826a1f6c3da82a706260d7c3fc40218046093401080fd0a9a0034089857915fd008e126802101fa15340068113122a20e41528471095a072c58682b111d5008619a883b0af60404126854d001a0c9a00fc1e30931005607a8015007e030c0108933004603c401887f7110200dc08f81a3065e183c46e85fd054a007c0ae8003108100c607a89408047008407a89410042005401f80c31102047c49980230192005400680f501860122011c7f70043008c06180210f6a03d400a803f0fe2047c0068b2708e60624564402381ea00843f88015007e03c416a832f0f9e008c3fc867d0fdd008e00a802101ea0b54078810e804303d400a8023004224aa011c015006203240114031802a02ac06180d90ab6118c04b40238472005406180d90ab62b2c2a7817c803f068c08f833b0c1d005600f80150186220200fc01501861ed406181d3002b008c06180f5003e0054243848104be069c30586450062156c06c8acb024e0772018c0c304be156c06c8030804703d400f801503da008c3fb8933120a210406482e90381008e01183130055008e011802b8fb60fbc47e4023806a00ac01180f503da117422d87ef007a07fc0c787d2807b1fbc0b387ce806b00ac3f4802305d2030c07a801f03da11643e183191c06070408d81230c8e02fc3e98603008e11b46dd818d014203e404980508057008c17480c30902049c62586470192180c11a88971b12011a011c0f5003e00540f6845d08b61eb441688350192353c13081c10c1e206c1728c97104607fc15d883a803f00d409a80f503da047c00f80c30056008c0a38597007a0a9c591403d91c60a5c116402b826a007c06180d90ab6097c015803184262b2a015c2a70061008e09a802300560a9c3ed402b804604d41538023006a04d407a81ed023e120447e82a50346232c3078359192e16341d24023806a04d407a81ed0046163411a802b075223f40648ccd07f62402015c03501ea07b408f84810fb606943e140238642007c07a80c303a22f8c1ac869f0512008c2398233048e08d46418429028a0724015403581860aba018c0c301b2097c562401f818600d443b801f01e200c407a81ed1032219c09a816705d2217407485730aea07f4441403580620a4c07a81ed026a00d441d882d0372063c41182ad104900d607a81ed023e120401682a31201007e01a803101ea007c28481f70111007e0188035003e03d402f803d07b6022402f805d006900f607a803c80bf0b64142805f05f60d2a02fc035006203d41ed805f02262fc4653806f00f1017e07a80c3055a09740a3821d08c901762898404806b07c40f98240803f) (ReplayFast.packedGroup 6 0x141148392801f003400282f90556032c121800f00320032005c00d0526005c00182a510ee003400282291026002c07f823b04720bb40d7821105fe02e44ca816309ce161c04683af0435005e00b801981720cba00bc243001a0be400280d1001f36ac0ed81688017000c1528877001a001411488131bce237a002c0050016016a002c0af001a0014005800f0046017c14c82430556005c17c80b9029e383c64f8d1304ca076c24c400f801a053c00781128017003410a8081029e02f40058018800b053c0028113002f003c0064005801a003c0028017001a0aac0a78e0f197a08540114017803e003417c8ae5000a053c7078d13004a006c0438017003a008c6a5805e804b08ec006401f801a0be45728005029e084411d8e0f0036344c04380178006002405481330a922a1451081551559001600682f9002e0974572804513022e5c004814f000a0bac210838702a1005e0228b97001a0be40a7801715ca007c07582770a1605a41758004803f01cc3374017856e0032004c01f004a002400b814f02260274014401f801a003c00682b705f2009400b800901ce022c00f8211029e012405e8e47048a09ac01580890b5e09941b581ad069616541298040804b005c00480e7001a007c01282b703d609a2004c0030012003400f8211005a00bc0428aff00060034004801f005a00bc0078310805f0be410b8022805b0034004800f003e053c56d81f102260be4011802b8486077c24c402580060034114800910ee007c108814f010a00cc58c401f801a003c016802b193e13bc0068025002e04ac065808b029e02f400f402b8006003401282f9002e00ac073802d001202e401e823908c630d2012c02d004a0032015c00d005a165c2b580250056145424c402b801a00b4012859700122b6c015402597e20092016c009001a053c0168023063600bc0a282470562078c144402f801a0024016802307be153417680b9006d00b600b8355005a005c073854d005e0964014402f801a00240a78061195a32ac0f58262805b0034016854d07be04f400682ab05f2003c0f5804901a100b61aa8016805707ac06540258a9a12c417f80b900a5005e001800d029e002411c81f51b96118c2ad8017017230ec18380e115e9005e001800d001e002443b83d1002d008e0d980030541005e0018009102e379c43f40098046003400b8009008608540a782390595005e0068081033200840068205029e00940068215002e00240a780431ac20066102823900cd00260068215040a04ec011800900320e6c04a4017802e008e0068205029e009200bc00d01020c7c04982150332053c04580bd002e0be415b81eb03ea370c0688269029237ec0738338802f003410280811a1608ec008c00d033202042a481ef014a2a52006c003002e003443b80110046220415383330c8e1a8c6c28003006221aa011c003001a02ca008c0170059003600680170ba604fa006c011001a206c011804f054e00ac0dd883a8057003400b88428047005c006882b106e20fc1538e331be9004600b802d002e0034008802b054e00bc41f802307a2039c0c9402f805e20bc41b8e330c5d00be7198d84805700340088341104d008e00b802305de04ec015854d1aa20a2c008814f016e0444005802e80570bbc008814f00560c0415682431c1a11ea015c011002e003414a85d31759008e02a8011802e008c00882090076174c2cb855b03f22ea200bc02b002e0c1401a804700da014401d85970002035c018844480a300d409b8047800600ac440800308bd00d60068841005600340188830802f000c015800d002e00d440a8031102d00d601581830b620bb40a78c8d17ba01447148e4901e60a6c1d98074802f005c133805900a21abc0a1401785da013c01a8017005207b2015c00d008e015c015805d105a00d60a78113054e005c0f68493057e09cc57c4017801a104400b803500a90176006804300aa0bbc08d804f002f0a9c00b82b902b5015e0018047090900ae0158047001a0f4418b88328057011c021802b00ab00341de81b28057010c0c283050b620bb419182ef00d200ac0ce83b1015a033c2a0809a808f000c02382a70616015403683330c9217f443b8881188e01f442580f902b6046c02e805710b901760d8823c80af0a9c19986490bc217f432386310c4e040412a824902be0b1c2b380791c210156001804700aa21dc02b804300b7000c1e8888080af01540f68003054e0ccc322886110e619ac0908432808f011c02ac26704ad013e006882c808f000c433402b80ca06c2006c00d005609c402b8926805700ac006403981522a42016c5d3010d003648282711279000e006800300722412006c02d0019000e0278039001a000c0238de71279013e043834a801b003402780a10c1619140938002809f00e401f8904808b039c5cb403980ae0032001c003001a015c4204003801a0c5c1a580390086000c0f64039801a015c01c8135001a020c246805d120900b60068083091a0172006c04f126600e4006802d007e20141898d37101100b600788fd001a16dc1948313054e0eac09881290ba607b432485fd122603b403d806e801b24d4022800d005a003402d805503da0eac47e405b80b608d444b405d854e100a02dc933033e036412f8ac901ce0f42022c045126a016c02e80af001a)) (q (ReplayFast.packedGroup 3 0x168c15b804a802300340038199000a09dc15b8dfb1a45003e03b80091479001e001800701ce016a003c00b0045000e001800b001a00141148009029e0874008800f002600e40088009000a002c10e814f001a08a40078013046e034c00340118022003e03f800e8023003411d8009000a052c00683530452008405d82b70021003e0028009001a00540a5400b801a08ec006800b0332003c2a680050012005c00c82a511ba237c00d8a4302ae2bfa00dc00d000a08a414a808f035100662a6800d000a08a45b68295014e2be416f808f01f9005e158800c8017002c006800f0562000c43b8017000a2be200bc003001a) (q (ReplayFast.packedGroup 2 0x31a001c03f0003003400381990006002407381ed00160014114859700020ef41f5859100c623b2004c00d000e0814004800f096a0684007800b009a0f4406b400f80ee003400382150332000c002800908420f440078027002206fa007c3d1001a001c10a80030842108c0028229001208040088001001e) (ReplayFast.packedGroup 0 0x180ab0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18746 : (runProg 6 (evenMask 217) (s18746,get4 s18746 0) p18746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4994 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z6588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2133 u106 106),(R Z7704 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3451⟩,⟨⟨(R Z167 u20 20),(R (R (R Z5309 u63 63) u120 120) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1389,(R (R Z6902 u16 16) u80 80),Z1389,Z1389⟩,Z2382,Z3765⟩,⟨⟨Z475,(R (R (R Z5737 u63 63) u106 106) u127 127),Z475,Z475⟩,⟨(R u93 Z1531 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49),(R Z4174 u120 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6115,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u40 Z1825 40),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R Z2993 u106 106) u124 124),(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5125,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z6726,Z1148,Z1148⟩,⟨Z2224,Z7782,Z2224,Z2224⟩,Z3503⟩,⟨⟨Z247,(R (R Z5520 u63 63) u127 127),Z247,Z247⟩,⟨Z1425,Z6948,Z1425,Z1425⟩,(R (R Z2485 u80 80) u104 104),Z3873⟩,⟨⟨Z522,(R (R (R Z5813 u63 63) u120 120) u127 127),Z522,Z522⟩,⟨(R u93 Z1590 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2651 u20 20),Z4326⟩,⟨⟨(R Z745 u16 16),Z6284,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1865 u104 104),(R (R Z7481 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u60 Z3056 60),(R (R Z4743 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7845 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3596⟩,⟨⟨Z302,(R (R Z5586 u63 63) u127 127),Z302,Z302⟩,⟨(R u29 Z1468 29),Z7066,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2515 113),(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z557,(R (R (R Z5859 u63 63) u120 120) u127 127),Z557,Z557⟩,⟨(R Z1655 u80 80),Z7323,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2780,(R Z4442 u106 106)⟩,⟨⟨(R u84 Z920 84),(R (R Z6338 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1957,Z7512,Z1957,Z1957⟩,Z3183,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5257 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R Z6847 u64 64),Z1353,Z1353⟩,(R u109 Z2323 109),Z3651⟩,⟨⟨(R u40 Z357 40),(R Z5655 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1499 93),Z7092,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2550 113),(R Z4092 u103 103)⟩,⟨⟨Z593,Z6012,Z593,Z593⟩,⟨(R Z1763 u106 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2841,(R Z4576 u120 120)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6496,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u40 Z2032 40),(R Z7538 u64 64),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z3333,(R (R Z4872 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5029 u103 103) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R Z6644 u44 44),Z1102,Z1102⟩,⟨(R Z2157 u44 44),(R Z7716 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3458⟩,⟨⟨(R u84 Z181 84),(R Z5439 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1408,(R (R Z6933 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2393 45),Z3799⟩,⟨⟨Z497,(R (R Z5764 u103 103) u120 120),Z497,Z497⟩,⟨(R u93 Z1535 93),Z7221,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2604 113),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6180,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1834,(R (R Z7459 u16 16) u80 80),Z1834,Z1834⟩,(R Z2997 u106 106),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5140 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1175 88),Z6761,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2233,(R Z7796 u64 64),Z2233,Z2233⟩,Z3530⟩,⟨⟨Z267,(R (R Z5541 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1434 u20 20),Z6955,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u49 Z2491 49),Z3877⟩,⟨⟨Z536,(R (R Z5824 u103 103) u120 120),Z536,Z536⟩,⟨Z1606,(R (R Z7301 u16 16) u80 80),Z1606,Z1606⟩,Z2681,Z4362⟩,⟨⟨Z750,(R (R Z6305 u16 16) u80 80),Z750,Z750⟩,⟨(R Z1869 u104 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),Z6797,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2298 45),Z3616⟩,⟨⟨Z309,Z5606,Z309,Z309⟩,⟨(R u29 Z1483 29),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2519 113),(R Z4042 u72 72)⟩,⟨⟨Z562,(R (R (R Z5871 u63 63) u120 120) u127 127),Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7394 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2784 u120 120),(R Z4486 u106 106)⟩,⟨⟨Z934,(R (R Z6343 u16 16) u80 80),Z934,Z934⟩,⟨Z1969,Z7517,Z1969,Z1969⟩,Z3207,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5281 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,(R Z6855 u64 64),Z1357,Z1357⟩,(R u45 Z2334 45),Z3715⟩,⟨⟨Z406,(R (R (R Z5686 u63 63) u103 103) u127 127),Z406,Z406⟩,⟨(R u29 Z1503 29),(R Z7121 u44 44),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2554 113),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z601,(R Z6026 u64 64),Z601,Z601⟩,⟨Z1791,(R (R Z7439 u16 16) u80 80),Z1791,Z1791⟩,Z2916,(R Z4596 u106 106)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6516,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u40 Z2037 40),(R Z7549 u44 44),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3352,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1124 88),Z6668,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2189,(R Z7734 u44 44),Z2189,Z2189⟩,Z3464⟩,⟨⟨Z194,Z5476,Z194,Z194⟩,⟨Z1412,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1412,Z1412⟩,(R u109 Z2412 109),Z3830⟩,⟨⟨(R Z507 u106 106),(R (R Z5792 u103 103) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1555 29),Z7251,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z4210⟩,⟨⟨Z714,Z6224,Z714,Z714⟩,⟨Z1848,(R (R (R Z7470 u16 16) u44 44) u80 80),Z1848,Z1848⟩,(R u60 Z3009 60),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5164 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1184 88),Z6776,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2238,(R (R Z7822 u44 44) u64 64),Z2238,Z2238⟩,Z3564⟩,⟨⟨Z291,(R (R Z5562 u103 103) u120 120),Z291,Z291⟩,⟨(R u84 Z1444 84),(R Z7026 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2507 113),(R Z3976 u72 72)⟩,⟨⟨Z544,(R (R Z5833 u103 103) u120 120),Z544,Z544⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7305 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2726 113),Z4378⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),Z7490,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5231 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1322,Z6815,Z1322,Z1322⟩,(R u109 Z2315 109),Z3632⟩,⟨⟨Z322,Z5623,Z322,Z322⟩,⟨(R u93 Z1487 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2524 49),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨Z567,(R (R Z5970 u16 16) u80 80),Z567,Z567⟩,⟨Z1723,(R (R (R Z7404 u16 16) u44 44) u80 80),Z1723,Z1723⟩,Z2803,Z4518⟩,⟨⟨(R u84 Z967 84),Z6360,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1974 u104 104),Z7525,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5288 u103 103) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R (R Z6868 u44 44) u64 64),Z1362,Z1362⟩,(R u45 Z2338 45),Z3722⟩,⟨⟨(R u65 Z440 65),(R (R Z5701 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),(R Z7156 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2558 113),Z4138⟩,⟨⟨Z611,Z6052,Z611,Z611⟩,⟨(R Z1814 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2933 113),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6536,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u40 Z2043 40),Z7559,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3392,(R (R (R Z4893 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5072 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1135 88),Z6692,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2219,(R (R Z7753 u44 44) u64 64),Z2219,Z2219⟩,Z3495⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1417 60),(R (R Z6943 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2473,Z3861⟩,⟨⟨(R Z511 u106 106),(R (R Z5806 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1567 29),(R Z7275 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2626,(R Z4226 u106 106)⟩,⟨⟨(R Z720 u80 80),Z6244,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1858,(R (R Z7476 u16 16) u80 80),Z1858,Z1858⟩,(R Z3049 u124 124),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5176 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z6784 u16 16) u80 80),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2275,(R (R Z7831 u44 44) u64 64),Z2275,Z2275⟩,Z3579⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5571 u63 63) u106 106) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1451,(R (R Z7053 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2511 113),(R Z4012 u72 72)⟩,⟨⟨Z548,(R (R (R Z5846 u63 63) u106 106) u127 127),Z548,Z548⟩,⟨(R u88 Z1641 88),Z7311,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2750,Z4422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1937 40),Z7495,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z3179 u64 64),(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5240 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z6836,Z1341,Z1341⟩,(R u109 Z2319 109),Z3642⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z5637 u63 63) u106 106) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z7086,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2530 49),Z4074⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5992,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1751,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1751,Z1751⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z988,(R Z6424 u44 44),Z988,Z988⟩,⟨(R u40 Z1987 40),Z7534,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z3318,(R (R Z4855 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5302 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1377,(R Z6880 u64 64),Z1377,Z1377⟩,(R u109 Z2359 109),Z3741⟩,⟨⟨Z459,(R (R Z5725 u103 103) u106 106),Z459,Z459⟩,⟨(R u93 Z1527 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2579 49),(R Z4158 u103 103)⟩,⟨⟨(R Z616 u80 80),Z6096,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u40 Z1819 40),(R (R Z7448 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u60 Z2962 60),(R Z4644 u103 103)⟩,⟨⟨(R u84 Z1039 84),Z6564,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u40 Z2051 40),(R Z7587 u64 64),(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z3422,(R (R (R Z4903 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5001 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z6592,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2145,(R Z7712 u44 44),Z2145,Z2145⟩,Z3452⟩,⟨⟨(R u84 Z175 84),(R (R Z5312 u63 63) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1401,(R (R Z6917 u16 16) u80 80),Z1401,Z1401⟩,(R u45 Z2383 45),Z3767⟩,⟨⟨Z478,Z5745,Z478,Z478⟩,⟨(R u93 Z1532 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),(R Z4176 u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6148,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1828,(R (R Z7455 u16 16) u80 80),Z1828,Z1828⟩,(R Z2994 u124 124),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5126 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z6733 u16 16) u80 80),Z1160,Z1160⟩,⟨Z2225,(R Z7786 u64 64),Z2225,Z2225⟩,Z3505⟩,⟨⟨Z261,(R Z5524 u103 103),Z261,Z261⟩,⟨(R u60 Z1426 60),Z6950,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2486 u80 80) u104 104),Z3874⟩,⟨⟨Z531,(R (R Z5816 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1591 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u84 Z2664 84),Z4336⟩,⟨⟨(R Z746 u16 16),Z6288,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1866 u104 104),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z3061 60),(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5192 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7852 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3613⟩,⟨⟨Z303,(R (R Z5597 u63 63) u127 127),Z303,Z303⟩,⟨(R u29 Z1473 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2516 113),(R Z4028 u72 72)⟩,⟨⟨Z559,(R Z5864 u120 120),Z559,Z559⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7351,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2781 u120 120),Z4462⟩,⟨⟨(R u84 Z921 84),(R (R Z6340 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1960,Z7513,Z1960,Z1960⟩,Z3195,(R (R (R Z4812 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5260 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,(R Z6849 u44 44),Z1354,Z1354⟩,(R u109 Z2325 109),Z3691⟩,⟨⟨(R u40 Z360 40),(R (R Z5662 u63 63) u127 127),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1500,Z7093,Z1500,Z1500⟩,(R u113 Z2551 113),(R Z4094 u106 106)⟩,⟨⟨Z594,Z6016,Z594,Z594⟩,⟨Z1765,(R (R Z7434 u16 16) u80 80),Z1765,Z1765⟩,(R u40 Z2843 40),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6500,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u40 Z2033 40),(R Z7546 u44 44),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3337,(R Z4874 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,(R Z6648 u44 44),Z1113,Z1113⟩,⟨(R Z2159 u44 44),(R Z7722 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3460⟩,⟨⟨(R u84 Z183 84),Z5441,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1409,(R (R Z6935 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2395 45),Z3800⟩,⟨⟨Z499,(R (R (R Z5767 u63 63) u103 103) u127 127),Z499,Z499⟩,⟨(R u93 Z1536 93),Z7242,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2605 113),Z4198⟩,⟨⟨Z671,Z6184,Z671,Z671⟩,⟨(R u40 Z1837 40),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5144 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1177 88),Z6766,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2235,(R Z7818 u44 44),Z2235,Z2235⟩,Z3531⟩,⟨⟨Z281,Z5554,Z281,Z281⟩,⟨Z1440,Z6957,Z1440,Z1440⟩,(R u49 Z2497 49),Z3878⟩,⟨⟨Z537,(R (R (R Z5827 u63 63) u103 103) u127 127),Z537,Z537⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7302 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2708 113),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z6307 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1870 u104 104),(R (R Z7486 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3105,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5221 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1304,Z6801,Z1304,Z1304⟩,(R u45 Z2312 45),Z3618⟩,⟨⟨Z310,(R (R Z5607 u63 63) u127 127),Z310,Z310⟩,⟨(R u93 Z1484 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2521 113),(R Z4044 u72 72)⟩,⟨⟨Z563,Z5874,Z563,Z563⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7398 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2785,Z4506⟩,⟨⟨(R Z957 u20 20),(R (R Z6344 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1971 u104 104),Z7520,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3208,(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5283,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,(R Z6863 u44 44),Z1358,Z1358⟩,(R u45 Z2335 45),Z3716⟩,⟨⟨(R u1 Z408 1),(R Z5691 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z7126,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2555 113),Z4122⟩,⟨⟨Z605,Z6036,Z605,Z605⟩,⟨Z1799,(R (R Z7440 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2921 113),(R Z4608 u120 120)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6520,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u40 Z2038 40),(R Z7550 u44 44),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3357,(R (R Z4884 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5060,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),(R Z6670 u64 64),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2209,Z7738,Z2209,Z2209⟩,Z3465⟩,⟨⟨(R u1 Z195 1),(R (R Z5480 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,(R (R Z6940 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2421 109),Z3837⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1556 29),Z7259,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),Z4218⟩,⟨⟨Z715,Z6228,Z715,Z715⟩,⟨Z1852,(R (R (R Z7471 u16 16) u44 44) u80 80),Z1852,Z1852⟩,(R (R Z3046 u124 124) u127 127),(R (R (R Z4718 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5168 u103 103) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R (R Z6779 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2239,(R Z7824 u44 44),Z2239,Z2239⟩,Z3566⟩,⟨⟨Z293,(R Z5564 u103 103),Z293,Z293⟩,⟨Z1445,(R Z7030 u64 64),Z1445,Z1445⟩,(R u113 Z2508 113),(R Z3980 u72 72)⟩,⟨⟨Z545,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z545,Z545⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2734,Z4386⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),Z7491,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5233,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1323,(R Z6817 u64 64),Z1323,Z1323⟩,(R u109 Z2316 109),Z3633⟩,⟨⟨(R Z347 u72 72),(R (R Z5624 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1488 93),Z7082,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2525 49),Z4050⟩,⟨⟨Z568,(R (R Z5972 u16 16) u80 80),Z568,Z568⟩,⟨Z1735,(R (R Z7405 u16 16) u80 80),Z1735,Z1735⟩,Z2810,(R Z4522 u103 103)⟩,⟨⟨(R u84 Z970 84),Z6392,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1976 u104 104),Z7529,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z4848 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5291 u63 63) u103 103) u127 127),Z141,Z141⟩,⟨Z1368,Z6869,Z1368,Z1368⟩,(R u45 Z2339 45),Z3733⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1508 29),(R Z7166 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2575,Z4146⟩,⟨⟨(R Z612 u80 80),Z6060,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1815,(R (R Z7444 u16 16) u80 80),Z1815,Z1815⟩,Z2946,(R Z4628 u103 103)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6548,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u40 Z2046 40),Z7562,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3393,(R (R (R Z4897 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5101 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1137 88),Z6696,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2220,(R Z7758 u64 64),Z2220,Z2220⟩,Z3498⟩,⟨⟨(R u65 Z232 65),(R Z5499 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1419,(R (R Z6944 u16 16) u80 80),Z1419,Z1419⟩,(R Z2482 u104 104),Z3864⟩,⟨⟨Z512,(R Z5807 u120 120),Z512,Z512⟩,⟨(R u93 Z1580 93),Z7278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R Z721 u80 80),Z6252,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1859,(R (R Z7477 u16 16) u80 80),Z1859,Z1859⟩,(R (R Z3050 u124 124) u127 127),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2277,(R Z7839 u64 64),Z2277,Z2277⟩,Z3585⟩,⟨⟨(R Z297 u72 72),(R (R Z5576 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1453 84),Z7054,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2512 113),(R Z4014 u72 72)⟩,⟨⟨Z550,(R (R Z5848 u106 106) u120 120),Z550,Z550⟩,⟨(R u88 Z1643 88),Z7314,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2754,Z4426⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1940 40),Z7497,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3180 u64 64),(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5245,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R Z6841 u44 44),Z1343,Z1343⟩,(R u109 Z2320 109),Z3644⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5648 u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),(R Z7088 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z4078⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5996,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1759 u106 106),(R (R Z7412 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z4558 u103 103)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6428,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1989,Z7535,Z1989,Z1989⟩,Z3319,(R (R (R Z4858 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5303 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1380,(R Z6882 u64 64),Z1380,Z1380⟩,(R u109 Z2363 109),Z3756⟩,⟨⟨Z463,(R (R Z5728 u103 103) u120 120),Z463,Z463⟩,⟨(R u93 Z1528 93),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),(R Z4160 u103 103)⟩,⟨⟨(R Z617 u80 80),(R (R Z6110 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1821,(R (R Z7450 u16 16) u80 80),Z1821,Z1821⟩,Z2965,(R (R (R Z4645 u63 63) u103 103) u127 127)⟩,⟨⟨Z1042,(R Z6576 u44 44),Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z7618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3427,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5004 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1091,Z6596,Z1091,Z1091⟩,⟨Z2154,(R Z7713 u44 44),Z2154,Z2154⟩,Z3454⟩,⟨⟨Z176,Z5434,Z176,Z176⟩,⟨Z1404,Z6927,Z1404,Z1404⟩,(R u45 Z2384 45),Z3793⟩,⟨⟨Z486,(R (R (R Z5749 u63 63) u120 120) u127 127),Z486,Z486⟩,⟨(R u93 Z1533 93),Z7204,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2602 113),Z4182⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u40 Z1830 40),(R (R Z7457 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z2995 u106 106) u124 124),(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5137 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z6755,Z1167,Z1167⟩,⟨Z2230,(R Z7790 u64 64),Z2230,Z2230⟩,Z3506⟩,⟨⟨Z262,(R (R Z5531 u63 63) u127 127),Z262,Z262⟩,⟨(R u60 Z1429 60),(R Z6952 u44 44),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2487 u80 80) u104 104),Z3875⟩,⟨⟨Z533,(R (R (R Z5819 u103 103) u106 106) u120 120),Z533,Z533⟩,⟨(R u93 Z1593 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u84 Z2670 84),(R Z4342 u106 106)⟩,⟨⟨(R Z747 u16 16),(R (R Z6296 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1867 u104 104),(R (R Z7483 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z3067 60),(R (R (R Z4750 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5213,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2293 u124 124),Z3614⟩,⟨⟨Z305,(R Z5601 u106 106),Z305,Z305⟩,⟨(R u29 Z1476 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2517 113),(R Z4032 u72 72)⟩,⟨⟨Z560,(R (R (R Z5865 u63 63) u120 120) u127 127),Z560,Z560⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7383,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2782 u120 120),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u84 Z922 84),(R (R Z6341 u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1967,(R Z7515 u44 44),Z1967,Z1967⟩,Z3197,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5264 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,Z6851,Z1355,Z1355⟩,(R u109 Z2326 109),Z3708⟩,⟨⟨(R u40 Z366 40),(R (R Z5679 u63 63) u127 127),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1501 29),Z7096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),Z4104⟩,⟨⟨Z595,Z6020,Z595,Z595⟩,⟨Z1788,(R (R Z7435 u16 16) u80 80),Z1788,Z1788⟩,(R u40 Z2846 40),(R Z4592 u103 103)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z6508 u44 44),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u40 Z2034 40),(R Z7547 u44 44),(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3339,(R (R (R Z4875 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5046 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z6656,Z1114,Z1114⟩,⟨(R Z2160 u44 44),(R Z7731 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3462⟩,⟨⟨(R u84 Z187 84),(R (R Z5442 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1410,(R (R Z6936 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2397 45),Z3821⟩,⟨⟨Z502,(R (R (R Z5785 u63 63) u120 120) u127 127),Z502,Z502⟩,⟨Z1553,Z7245,Z1553,Z1553⟩,(R u113 Z2612 113),Z4202⟩,⟨⟨(R Z694 u16 16),Z6192,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1846,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1846,Z1846⟩,Z2999,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5147 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1179 88),Z6770,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2236,(R Z7820 u44 44),Z2236,Z2236⟩,Z3538⟩,⟨⟨Z282,(R Z5560 u103 103),Z282,Z282⟩,⟨(R u84 Z1441 84),Z6987,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2505 49),Z3879⟩,⟨⟨Z541,(R Z5830 u103 103),Z541,Z541⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2713 113),Z4370⟩,⟨⟨(R Z773 u80 80),(R (R Z6308 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u45 Z1873 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4767 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5227 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,Z6809,Z1307,Z1307⟩,(R u109 Z2313 109),Z3619⟩,⟨⟨Z314,(R (R Z5616 u63 63) u127 127),Z314,Z314⟩,⟨(R u93 Z1485 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2522,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨Z564,Z5956,Z564,Z564⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7400 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2786 u120 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z959 u20 20),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1972 u104 104),Z7522,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3209,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5284 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,(R Z6864 u44 44),Z1359,Z1359⟩,(R u45 Z2336 45),Z3718⟩,⟨⟨Z429,(R (R (R Z5692 u63 63) u106 106) u127 127),Z429,Z429⟩,⟨(R u29 Z1505 29),(R Z7130 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),Z4130⟩,⟨⟨Z606,(R (R Z6042 u16 16) u80 80),Z606,Z606⟩,⟨(R Z1812 u103 103),(R (R Z7441 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2927 113),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6524,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u40 Z2039 40),Z7552,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3359,(R (R Z4887 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1133 88),(R Z6672 u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2212 u44 44),(R Z7740 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488⟩,⟨⟨(R u65 Z221 65),(R (R Z5484 u103 103) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1414,(R (R Z6941 u16 16) u80 80),Z1414,Z1414⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3854⟩,⟨⟨(R Z509 u106 106),(R Z5800 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1564 29),(R Z7264 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2616 113),(R Z4222 u103 103)⟩,⟨⟨(R Z718 u80 80),(R Z6230 u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1853,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1853,Z1853⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z4719 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z6782 u16 16) u80 80),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2240,(R (R Z7829 u44 44) u64 64),Z2240,Z2240⟩,Z3572⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1447 84),Z7039,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2509 113),(R Z3984 u72 72)⟩,⟨⟨Z546,(R (R (R Z5837 u63 63) u103 103) u127 127),Z546,Z546⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7307,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2748,(R Z4392 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6316 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1924,Z7492,Z1924,Z1924⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4783 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5234 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,Z6830,Z1327,Z1327⟩,(R u109 Z2317 109),Z3639⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z7084,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),Z4062⟩,⟨⟨Z573,Z5980,Z573,Z573⟩,⟨Z1736,(R (R Z7408 u16 16) u80 80),Z1736,Z1736⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4524 u103 103)⟩,⟨⟨(R u84 Z972 84),Z6408,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u40 Z1983 40),(R Z7532 u44 44),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R (R Z3316 u120 120) u124 124),(R (R Z4852 u72 72) u106 106)⟩⟩,⟨⟨⟨Z152,(R Z5296 u106 106),Z152,Z152⟩,⟨Z1369,(R Z6873 u64 64),Z1369,Z1369⟩,(R u109 Z2357 109),Z3737⟩,⟨⟨(R u65 Z446 65),(R (R Z5707 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R Z7169 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2576 49),Z4154⟩,⟨⟨(R Z614 u80 80),Z6080,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1817 u103 103),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 Z2958 60),(R (R Z4634 u103 103) u120 120)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6552,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u40 Z2049 40),Z7564,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3395,(R (R Z4899 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5114 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,Z6704,Z1141,Z1141⟩,⟨Z2222,(R Z7776 u44 44),Z2222,Z2222⟩,Z3500⟩,⟨⟨(R u65 Z233 65),Z5501,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1420 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2483 u80 80) u104 104),Z3866⟩,⟨⟨Z518,Z5809,Z518,Z518⟩,⟨(R u93 Z1581 93),Z7280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2633 60),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z722,Z6260,Z722,Z722⟩,⟨Z1860,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1860,Z1860⟩,(R Z3051 u127 127),(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5182 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z6787 u16 16) u80 80),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2286,(R Z7841 u64 64),Z2286,Z2286⟩,Z3591⟩,⟨⟨(R Z299 u72 72),(R (R Z5580 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1456 84),Z7055,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2513 113),(R Z4016 u72 72)⟩,⟨⟨Z554,(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),Z554,Z554⟩,⟨(R u88 Z1647 88),Z7316,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2768,Z4434⟩,⟨⟨(R Z906 u20 20),(R (R Z6332 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1943,Z7498,Z1943,Z1943⟩,(R Z3181 u64 64),(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5246 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z6843,Z1349,Z1349⟩,(R u109 Z2321 109),Z3645⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1495 93),Z7089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2532 49),Z4086⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z6004 u44 44),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1760 u106 106),(R (R Z7420 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4560 u103 103)⟩,⟨⟨(R u84 Z1017 84),Z6440,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1995,Z7536,Z1995,Z1995⟩,Z3320,(R (R Z4860 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5306 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1381,(R Z6883 u64 64),Z1381,Z1381⟩,(R u109 Z2364 109),Z3759⟩,⟨⟨Z471,(R (R (R Z5731 u63 63) u103 103) u127 127),Z471,Z471⟩,⟨(R u93 Z1529 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2588 49),(R Z4162 u106 106)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6112 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1822,(R (R Z7451 u16 16) u80 80),Z1822,Z1822⟩,Z2979,(R (R (R Z4646 u63 63) u103 103) u127 127)⟩,⟨⟨(R u29 Z1044 29),Z6580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2095 45),(R Z7622 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3434,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5028 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z6632 u44 44),Z1095,Z1095⟩,⟨Z2156,(R Z7715 u44 44),Z2156,Z2156⟩,Z3456⟩,⟨⟨(R u84 Z177 84),(R Z5436 u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1407,(R (R Z6932 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2386 45),Z3794⟩,⟨⟨Z491,(R (R Z5752 u63 63) u127 127),Z491,Z491⟩,⟨(R u93 Z1534 93),Z7209,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2603 113),Z4184⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6176 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u40 Z1831 40),(R (R Z7458 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R Z2996 u106 106) u124 124),(R (R (R Z4670 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z6758,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2231,(R Z7795 u64 64),Z2231,Z2231⟩,Z3528⟩,⟨⟨Z263,Z5537,Z263,Z263⟩,⟨(R u60 Z1432 60),Z6953,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2490 49),Z3876⟩,⟨⟨Z535,(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),Z535,Z535⟩,⟨(R Z1604 u127 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2675 u120 120) u124 124),(R Z4356 u120 120)⟩,⟨⟨(R Z748 u16 16),(R (R Z6300 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1868,(R (R Z7484 u16 16) u80 80),Z1868,Z1868⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5218 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨Z308,Z5603,Z308,Z308⟩,⟨(R u29 Z1477 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2518 113),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨Z561,(R (R Z5868 u63 63) u127 127),Z561,Z561⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7387 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2783 u120 120),Z4470⟩,⟨⟨(R u84 Z923 84),(R (R Z6342 u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1968,Z7516,Z1968,Z1968⟩,Z3205,(R (R (R Z4825 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5267 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,Z6853,Z1356,Z1356⟩,(R u109 Z2328 109),Z3710⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5683 u103 103) u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),Z7105,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),Z4114⟩,⟨⟨Z600,Z6024,Z600,Z600⟩,⟨Z1789,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1789,Z1789⟩,(R u40 Z2852 40),(R Z4594 u106 106)⟩,⟨⟨(R u84 Z1023 84),Z6512,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z2036 40),(R Z7548 u44 44),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3351,(R (R Z4881 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z6664,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2162 u44 44),(R Z7732 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3463⟩,⟨⟨(R Z189 u72 72),(R Z5456 u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1411,(R (R Z6937 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2409 109),Z3823⟩,⟨⟨Z506,(R (R Z5788 u63 63) u127 127),Z506,Z506⟩,⟨(R u29 Z1554 29),Z7248,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z4206⟩,⟨⟨(R Z695 u16 16),Z6212,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1847,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1847,Z1847⟩,(R u60 Z3008 60),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5158 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1181 88),Z6774,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2237,(R Z7821 u44 44),Z2237,Z2237⟩,Z3542⟩,⟨⟨Z290,(R Z5561 u103 103),Z290,Z290⟩,⟨Z1442,Z7022,Z1442,Z1442⟩,(R u113 Z2506 113),Z3881⟩,⟨⟨Z542,(R (R (R Z5831 u63 63) u103 103) u127 127),Z542,Z542⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7304 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2714 113),Z4374⟩,⟨⟨(R Z774 u80 80),(R (R Z6310 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1905 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u45 (R u29 Z3124 29) 45),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5230,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,Z6813,Z1321,Z1321⟩,(R u109 Z2314 109),Z3620⟩,⟨⟨Z320,(R Z5621 u120 120),Z320,Z320⟩,⟨(R u93 Z1486 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2523 49),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨Z565,Z5960,Z565,Z565⟩,⟨Z1712,(R (R Z7402 u16 16) u80 80),Z1712,Z1712⟩,Z2797,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1973 u104 104),(R Z7524 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3306,(R (R (R Z4837 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5287 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R Z6866 u44 44),Z1360,Z1360⟩,(R u45 Z2337 45),Z3719⟩,⟨⟨(R u65 Z434 65),Z5700,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),(R Z7155 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2557 113),Z4134⟩,⟨⟨Z607,(R (R Z6044 u16 16) u80 80),Z607,Z607⟩,⟨(R Z1813 u103 103),(R (R Z7442 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2928 113),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u84 Z1031 84),Z6528,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u40 Z2040 40),(R Z7556 u64 64),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3385,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5069 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1134 88),Z6680,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2217,(R Z7748 u44 44),Z2217,Z2217⟩,Z3489⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1416,(R (R Z6942 u16 16) u80 80),Z1416,Z1416⟩,Z2467,Z3860⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5801 u63 63) u106 106) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1565 29),(R Z7272 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2617 113),(R Z4224 u103 103)⟩,⟨⟨(R Z719 u80 80),(R (R Z6236 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1854,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z1854,Z1854⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5174 u106 106) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1229 88),(R (R Z6783 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2273,(R Z7830 u44 44),Z2273,Z2273⟩,Z3575⟩,⟨⟨(R Z295 u72 72),(R Z5567 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1450 84),Z7047,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2510 113),(R Z4008 u72 72)⟩,⟨⟨Z547,(R Z5845 u106 106),Z547,Z547⟩,⟨(R u88 Z1637 88),Z7309,(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2749,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1936 40),(R Z7494 u44 44),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3158,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5239 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z6833,Z1330,Z1330⟩,(R u109 Z2318 109),Z3641⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5636 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z7085,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),Z4070⟩,⟨⟨Z579,Z5988,Z579,Z579⟩,⟨Z1737,(R (R Z7409 u16 16) u80 80),Z1737,Z1737⟩,(R (R Z2835 u120 120) u127 127),Z4546⟩,⟨⟨Z979,Z6416,Z979,Z979⟩,⟨(R u40 Z1984 40),Z7533,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3317,(R Z4854 u72 72)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5297 u63 63) u106 106) u127 127),Z159,Z159⟩,⟨Z1370,Z6875,Z1370,Z1370⟩,(R u109 Z2358 109),Z3739⟩,⟨⟨(R u65 Z447 65),(R (R Z5724 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),Z7182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2578 49),Z4156⟩,⟨⟨Z615,Z6092,Z615,Z615⟩,⟨Z1818,(R (R Z7447 u16 16) u80 80),Z1818,Z1818⟩,(R u60 Z2959 60),(R (R Z4636 u103 103) u120 120)⟩,⟨⟨(R u84 Z1035 84),Z6560,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u40 Z2050 40),(R Z7566 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3410,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5118,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z6716 u16 16) u80 80),Z1146,Z1146⟩,⟨Z2223,(R (R Z7781 u44 44) u64 64),Z2223,Z2223⟩,Z3501⟩,⟨⟨Z244,(R (R Z5502 u63 63) u127 127),Z244,Z244⟩,⟨(R u60 Z1423 60),Z6946,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R Z2484 u80 80),Z3868⟩,⟨⟨Z519,(R (R Z5810 u63 63) u127 127),Z519,Z519⟩,⟨(R u93 Z1582 93),(R Z7282 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u60 Z2645 60),Z4318⟩,⟨⟨Z724,Z6272,Z724,Z724⟩,⟨Z1864,(R (R Z7480 u16 16) u80 80),Z1864,Z1864⟩,(R u60 Z3054 60),(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5188 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7842 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3595⟩,⟨⟨Z300,(R (R (R Z5583 u63 63) u120 120) u127 127),Z300,Z300⟩,⟨(R Z1462 u124 124),Z7057,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2514 113),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z555,(R (R (R Z5852 u63 63) u106 106) u127 127),Z555,Z555⟩,⟨(R u88 Z1650 88),Z7318,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2769,Z4436⟩,⟨⟨(R Z907 u20 20),(R (R Z6336 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1956,Z7499,Z1956,Z1956⟩,(R Z3182 u64 64),(R (R Z4809 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5250 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,Z6845,Z1350,Z1350⟩,(R u109 Z2322 109),Z3649⟩,⟨⟨Z354,(R (R Z5652 u63 63) u127 127),Z354,Z354⟩,⟨(R u93 Z1498 93),Z7091,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2549 113),Z4088⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6008,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1762 u106 106),(R (R Z7421 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2839 u103 103) u127 127),(R Z4574 u120 120)⟩,⟨⟨(R u84 Z1018 84),Z6444,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1996,Z7537,Z1996,Z1996⟩,Z3325,(R (R (R Z4867 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5308 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1383,(R (R Z6886 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2365 109),Z3763⟩,⟨⟨Z472,(R Z5736 u106 106),Z472,Z472⟩,⟨(R u93 Z1530 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2589 49),(R Z4164 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6113,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u40 Z1824 40),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2990,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩,⟨⟨(R u93 Z1070 93),Z6584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z7699,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3437,(R Z4983 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18746 ok18746)
