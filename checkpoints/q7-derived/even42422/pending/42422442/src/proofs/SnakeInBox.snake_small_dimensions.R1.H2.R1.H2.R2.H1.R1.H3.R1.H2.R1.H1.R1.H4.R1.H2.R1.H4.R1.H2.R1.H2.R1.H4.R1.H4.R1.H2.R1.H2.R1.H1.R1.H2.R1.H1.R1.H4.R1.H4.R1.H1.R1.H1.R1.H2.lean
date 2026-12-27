import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s34082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 7305649321597894688782) (lf 57349)) (node (lf 8117414155484147122316) (lf 112163272949836) (lf 9076897092324469669996) (lf 8117414155484147122316)) (node (lf 1564861) (lf 11274813480) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701))) (node (node (lf 40134926082057) (lf 3408215) (lf 8781388851895389683734) (lf 40134926082057)) (node (lf 1384489) (lf 6641611576436974796824) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 963865983540953134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130512371275055172) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 9076861023945032040484) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 9297915703657241051164) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 1135024762163740736) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1130537662727225452) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421443301511) (lf 1134993975838007326) (lf 1071975471724216388) (lf 87421443301511)) (node (lf 30239992635415) (lf 6641602572536254922782) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037532) (lf 8781532959386884407304) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1597587) (lf 3359023) (lf 8707908115977032499214) (lf 1597587)) (node (lf 6510092319) (lf 14362632278) (lf 6510092319) (lf 6510092319)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 936838892849070116) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11342651529) (lf 3539297) (lf 1108004265656238102) (lf 11342651529)) (node (lf 11342766217) (lf 98966247473176) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 98961684168756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 140750642962500) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422724115) (lf 10201096216) (lf 7674728341350577111096) (lf 3422724115)) (node (lf 1433769) (lf 7895990175650529263644) (lf 1433769) (lf 1433769)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 8781280757807751200776) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 918829986596020270) (lf 1153035867104346182) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 98966650126366) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 140754333827084) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636552766) (lf 1044953869933412360) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 7305739396888977145876) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 6641530511643681980440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 843811) (lf 1130517866820010022) (lf 843811) (lf 843811))) (node (node (lf 42333143932939) (lf 3375481) (lf 1153012775078117412) (lf 42333143932939)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 138550545711156) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108541542568) (lf 138003206504528) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83417800140907063963435012) (lf 89620667334684) (lf 1153035866164822072) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 9297978754052024352796) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 1130484879457419272) (lf 7449698375) (lf 7449698375)) (node (lf 138554908754100) (lf 7674521149379438624776) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 101715094462613) (lf 12080144436) (lf 1062968273274765392) (lf 101715094462613)) (node (lf 35737953558553) (lf 112160789856286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905540248) (lf 1130533258372415502) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 9076437672385918910476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1153030366190682132) (lf 2617434119)) (node (lf 88858040197222780681601030) (lf 7379409281792660979736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015575691422) (lf 7896026214343152943150) (lf 105015575691422) (lf 105015575691422)) (node (lf 8929278100447367282850) (lf 1130512370469748792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758603405) (lf 3383707) (lf 8781541981979301953572) (lf 13758603405)) (node (lf 11611234445) (lf 6420178592157042720796) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 138550679928886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 17181638683) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 810733705035423876) (lf 810737553727979550) (lf 7674737355146901635140) (lf 810733705035423876)) (node (lf 134702591025301) (lf 1008892084881096732) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 138003205914632) (lf 123159329734856) (lf 123159329734856)) (node (lf 1112522164304265398) (lf 8560036922513145774088) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286299) (lf 117660831105088) (lf 140753059381352) (lf 1286299)) (node (lf 101717107875993) (lf 810740296198815784) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 8560226075896518934540) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8781388847497343172622) (lf 1106053)) (node (lf 10551816850382935736334) (lf 13691543628) (lf 1153056760912593012) (lf 10551816850382935736334)) (node (lf 2056381) (lf 8265042157312772997160) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1071941933532561430) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 8781478923887937257494) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 7527055291976643887128) (lf 31338833174537) (lf 31338833174537)) (node (lf 918844288368394372) (lf 9298122879135705120814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 118760409694235) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171597) (lf 900803493189935128) (lf 8781478932684030279718) (lf 1171597)) (node (lf 11745452199) (lf 7379472334386467536924) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 9298077857433082495048) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 140753326931995) (lf 909359) (lf 909359))) (node (node (lf 118207768879239) (lf 11275624488) (lf 8781695121958818873412) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1540295949585891398) (lf 936833944040112140) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 14020088509751603462204) (lf 972886380290555912) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 9076861011850404134926) (lf 1409359877)) (node (lf 6510092313) (lf 1135024766928781398) (lf 6510092313) (lf 6510092313)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 1062939682415673380) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 1153049058022850582) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 7527091320773662916632) (lf 12416524453) (lf 12416524453)) (node (lf 57729259987013) (lf 1135006070465888308) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 118760544624710) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 8781532985775163473976) (lf 10134659219)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 14362001492) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 8781289765007005958152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910037) (lf 11677491246) (lf 140751985492038) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 7896026205547059920926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105596) (lf 8707908112678497615880) (lf 2105596) (lf 2105596)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8781478922788425629716) (lf 11074183301)) (node (lf 99517413531813) (lf 7526974227183351070744) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 9298059827641410191404) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3506553) (lf 8560118002699601379364) (lf 9887797112474035109892)) (node (lf 15772016811) (lf 918817892505059352) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 963870381587300406) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108407095464) (lf 1130533262801600592) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 1108004267937939512) (lf 86321931657363)) (node (lf 64324987297813) (lf 963856087936139292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588686) (lf 1130494775062216712) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986896983) (lf 1153003977105915912) (lf 7986896983) (lf 7986896983))) (node (node (lf 119309428007063) (lf 100060054945846) (lf 9076843033735778336848) (lf 119309428007063)) (node (lf 35737953542185) (lf 1134993975838146590) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866572952) (lf 1130538755930636302) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1071975468502990868) (lf 10134560903)) (node (lf 100617059377319) (lf 86871619387416) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 95663149285422) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 138003206307896) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3506559) (lf 8560226089090658467876) (lf 112711552835717)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 630859) (lf 13422362688) (lf 630859) (lf 630859)) (node (lf 139104127639757) (lf 1130533264412213352) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650327059) (lf 86865915412510) (lf 9002902928456405270596) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 9298122869240100470812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 7674674271766769500168) (lf 7986913337) (lf 7986913337))) (node (node (lf 1286173) (lf 548928) (lf 1108016364713328750) (lf 1286173)) (node (lf 833265998702641304) (lf 8264952085320225423400) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056403) (lf 1071941933398343700) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 140751985016844) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 972885281181564942) (lf 1597573)) (node (lf 999903581552459926) (lf 117653516222531) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 7896125290236420390952) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 140754333909014) (lf 14832738461) (lf 14832738461))) (node (node (lf 11342520455) (lf 3473755) (lf 8781532967083465801750) (lf 11342520455)) (node (lf 57728185999397) (lf 9297942723055982067736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 1712271) (lf 107212584943640) (lf 8781532975879558823974) (lf 1712271)) (node (lf 11745419407) (lf 8264916049926136627228) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 8265105225299742343240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935598) (lf 1130538762373087342) (lf 16040935598) (lf 16040935598))) (node (node (lf 118209782145171) (lf 94562496806956) (lf 9076861041537218084932) (lf 118209782145171)) (node (lf 101717107957911) (lf 783713200876404766) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419007622332438) (lf 1044920335097200652) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664527037) (lf 9076689871766028861448) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 7674521155976508391444) (lf 2483134469)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 819749694476828716) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764496) (lf 140754334023716) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3342697) (lf 1153052356557783062) (lf 2885804043)) (node (lf 128105521160357) (lf 900803493190172696) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 109963242962996) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 756694358065217564) (lf 9002902921859335503928) (lf 14161207443)) (node (lf 12282388627) (lf 98966515908636) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 16912449620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566549) (lf 7674512142180183867400) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 98960543318068) (lf 1153049061244076102) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 900806791725056030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1130511268139532302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249042656) (lf 9003074032256896827400) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1105927) (lf 3260741) (lf 7305793440084505690132) (lf 1105927)) (node (lf 125906229502117) (lf 85772107743256) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 11543412780) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1130534359494672422) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 3375485) (lf 7674728330355460833316) (lf 11610988683)) (node (lf 59926403964941) (lf 10201235480) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 7896107283534492270646) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 140754334384208) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 10940022812) (lf 9003056044246666379320) (lf 99516339658901)) (node (lf 101716973740181) (lf 7527172387765978988572) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 882790748243132424) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 972867688592605192) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007049) (lf 963877534855512118) (lf 1153051260938453072) (lf 119309428007049)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 1130504671472320532) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 8707691942095406694412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 9076870022348193775636) (lf 11208351879)) (node (lf 127004935774343) (lf 7379454317788934766616) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 1135002771931004974) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 878287699444989976) (lf 9076734923155465437220) (lf 25840603750411)) (node (lf 15906218125) (lf 9297870667660967264284) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 13690830912) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 107212987596830) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 6715371534432717832222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 1107960283042897928) (lf 64327135158293) (lf 64327135158293)) (node (lf 206716105818168) (lf 8781478916191355863048) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 33537050976269) (lf 138551552344128) (lf 9003074085033454960744) (lf 33537050976269)) (node (lf 499763) (lf 7896026211044618059816) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 140747891441684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 9076870017950147264524) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 972891878251429902) (lf 1597575)) (node (lf 4362330141) (lf 688195) (lf 4362330141) (lf 4362330141)) (node (lf 1400987) (lf 1134999473396285480) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 891802890870751259) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778629) (lf 3375457) (lf 972891878788300822) (lf 10268778629)) (node (lf 11342766245) (lf 7527082313574408159256) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044231) (lf 100067638165556) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663))) (node (node (lf 1712265) (lf 1008895936929988632) (lf 9076843010646034153510) (lf 1712265)) (node (lf 16040452239) (lf 6715398554930970476572) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 9298167929425630068808) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 140754334679156) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 1008900880973979692) (lf 972891882009526342) (lf 118209782145159)) (node (lf 135802505339063) (lf 95668115193886) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 1071941932861472780) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513899808129212) (lf 8781587002582412951560) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 7305649324896429572116) (lf 4630814725)) (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 963864884029161516) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214430691536) (lf 1130511269750145062) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11476787339) (lf 3285391) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 15637749897) (lf 1008889885857677336) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874249) (lf 12080283700) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 1130537660177088582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 89620667170844) (lf 8707800052675719594040) (lf 29139004497941)) (node (lf 1482805) (lf 819740899725983772) (lf 1482805) (lf 1482805)) (node (lf 5436432399) (lf 138005084799003) (lf 5436432399) (lf 5436432399)) (node (lf 139104664576181) (lf 1153002877594271752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 963869282075697204) (lf 1153052359779008582) (lf 31337759285257)) (node (lf 31339772813353) (lf 10603724830) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 1130517865209397262) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 1153052355618258952) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 8781532965983954173972) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 6420178589958019465240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516127) (lf 7896017207143898185774) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 140754334040102) (lf 1925315) (lf 1925315))) (node (node (lf 10537246853) (lf 3473789) (lf 7674737337554715590692) (lf 10537246853)) (node (lf 11068532857727317475340) (lf 123155503644696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 12214501430) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 138004548747372) (lf 16040943787) (lf 16040943787))) (node (node (lf 702645114753925252) (lf 1135014318951071772) (lf 9076870042139403075640) (lf 702645114753925252)) (node (lf 103916265447573) (lf 7896125283639350624284) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 1130512367248523272) (lf 123709085556937) (lf 123709085556937)) (node (lf 135805189939383) (lf 1153011673687425032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878684850651272) (lf 112155286855744) (lf 1062977069904658536) (lf 972878684850651272)) (node (lf 4362543129) (lf 7379472340983537303592) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 1130512368053829652) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 7231862349700968775702) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 774702703086764056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 9298059828740921819182) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1130538758749208632) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879698046982) (lf 756694357796782104) (lf 1098997067341004836) (lf 9961448981879698046982)) (node (lf 1433647) (lf 756690504942682140) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 688192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413930598572) (lf 140754334580840) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546408279848181766) (lf 1008913529518686238) (lf 9076734940747651481668) (lf 84023517546408279848181766)) (node (lf 31339772796951) (lf 7895963155152276619294) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544200348022960848916) (lf 1130481581190922252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072827) (lf 7305793433487435923464) (lf 2072827) (lf 2072827))) (node (node (lf 846763051944411276) (lf 13423370312) (lf 1153055660595642472) (lf 846763051944411276)) (node (lf 516139) (lf 918826688061112360) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130494776001740822) (lf 8389402717) (lf 8389402717)) (node (lf 3490079) (lf 8781316789903305113614) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7674584203072756809742) (lf 155653)) (node (lf 1302559) (lf 963882476215304259) (lf 1153055660864077932) (lf 1302559)) (node (lf 1548467) (lf 7527172394363048755240) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1044920335768289302) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740061028098481635332) (lf 3424599) (lf 7305658333195195957270) (lf 9740061028098481635332)) (node (lf 31338833174565) (lf 6715398552731947221016) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 1008901980485746734) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 936856480001851419) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745353871) (lf 89620398735384) (lf 1153052357497307172) (lf 11745353871)) (node (lf 11142328850567594852390) (lf 6420241642551826022428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 15033172032) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1108015258624950299) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 900812295390167080) (lf 1108004268743245892) (lf 100615985504407)) (node (lf 65424633258023) (lf 6715389548831227346974) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 882790748511567884) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711436585663037500) (lf 9002893888271801679880) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 9076842997451894620174) (lf 7158066364012550996100)) (node (lf 4362313753) (lf 14362001475) (lf 4362313753) (lf 4362313753)) (node (lf 4362575925) (lf 783720897457799212) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 1130517866685792292) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490135177) (lf 3162467) (lf 8707908120375079010326) (lf 13490135177)) (node (lf 15637749927) (lf 9297969744653746339864) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 963869282075672628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 140754334285892) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570207763) (lf 13087473688) (lf 972885284000137272) (lf 5570207763)) (node (lf 1417385) (lf 95667980976156) (lf 1417385) (lf 1417385)) (node (lf 114912724033677) (lf 9298122895628379537484) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 7231763262812585050120) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 963877534318641198) (lf 1044953874094161990) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 698139315632504846) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636487230) (lf 1062968268442927112) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 7674674278363839266836) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 6715317487938654404632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022027194524) (lf 900814489111822380) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 106994141370981130044981282) (lf 118758397141030) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217674763) (lf 3408249) (lf 7305739405685070168100) (lf 42334217674763)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 900819985864589366) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 1044949473161969744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980732527781374738436) (lf 107212853379100) (lf 1044953873154637880) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 900805692213428252) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 1130485978969063432) (lf 5033746447) (lf 5033746447)) (node (lf 134706416615604) (lf 972859992011096072) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507029) (lf 1135006073083625524) (lf 1071975472529522768) (lf 119307280507029)) (node (lf 4362543159) (lf 9298077834343338311710) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 1071941932995690510) (lf 123159866687640) (lf 123159866687640)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 8560226080294565445652) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 7526983234382605828120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 100067235512366) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 936849887965347896) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3408255) (lf 9002902910864219226148) (lf 13758734477)) (node (lf 15906218155) (lf 6715326497336932417564) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 109956800512064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 17181638811) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 810734798842003486) (lf 972886384317087812) (lf 1237015)) (node (lf 103915996881045) (lf 10469670940) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1044920334828765192) (lf 1728595) (lf 1728595)) (node (lf 135805122822326) (lf 8707610875103090622472) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302683) (lf 123151745310784) (lf 1071986468182671468) (lf 1302683)) (node (lf 101716973658265) (lf 7379508369780556333096) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 1130531059751780372) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1044953870201847820) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 9002749776382260445198) (lf 1138821)) (node (lf 105014031999119) (lf 13690830915) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 109962437656616) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130537656955863062) (lf 16980386013) (lf 16980386013))) (node (node (lf 9740205152083657170950) (lf 3359067) (lf 7674728322658879438870) (lf 9740205152083657170950)) (node (lf 57728185999399) (lf 783709903683698712) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 123156980039726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 118760410406980) (lf 1892455) (lf 1892455))) (node (node (lf 14026924173) (lf 918817891968114712) (lf 1153022670817132582) (lf 14026924173)) (node (lf 11745452175) (lf 7527046286976412385308) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947140) (lf 1008916274136907848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935654) (lf 140754334613612) (lf 16040935654) (lf 16040935654))) (node (node (lf 118209782161559) (lf 13087604776) (lf 9076843027138708570180) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 8264916051025648255006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1540278906820018198) (lf 1130517865075179532) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304224719085) (lf 8560181037701221892104) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 1153051256509267982) (lf 2483101701)) (node (lf 1297071879068287000) (lf 15033172003) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 1071946881670430756) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1138699) (lf 3178857) (lf 9076861016248450646038) (lf 1138699)) (node (lf 11342749833) (lf 7896026202248525037592) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 138003206422598) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 734173611149213724) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 12282405043) (lf 7527082315773431414812) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1135024762163740756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 6789068426640514777096) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 1135002771931029550) (lf 8707908146763358076998) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1130494775464869902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249042656) (lf 8781695088973470040072) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 99517145063557) (lf 702645110390882328) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 918828887621337132) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3539321) (lf 8781478931584518651940) (lf 9887797121270128132100)) (node (lf 15771984011) (lf 112160387203096) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013061) (lf 1008906378532094006) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 1130534362313244752) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 1008895937198424092) (lf 140751985377336) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 1008892084880932892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262753647902734) (lf 828747552714588168) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986896951) (lf 6125057697579801018376) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094446217) (lf 918834384642531382) (lf 1153049061915164752) (lf 101715094446217)) (node (lf 35737953542169) (lf 8265105202209998159902) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 140754333843470) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 140751985082388) (lf 11208302727)) (node (lf 96218610196615) (lf 9297870665461944008728) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 963865983540789294) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1044936279022436408) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3539327) (lf 8707800041680603316260) (lf 112711552966797)) (node (lf 15906218149) (lf 7895918118056491204636) (lf 15906218149) (lf 15906218149)) (node (lf 7181279307) (lf 1135017065582231616) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 1071984265065775208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 107212987432990) (lf 9076689904751377694788) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 123155772080156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1071941932593037320) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 972878683709046792) (lf 7986815033) (lf 7986815033))) (node (node (lf 1946329101) (lf 1597504) (lf 1108019663248212084) (lf 1946329101)) (node (lf 101717040758936) (lf 9297969753449839362088) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 8707908114877520871436) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8560172033800502018062) (lf 1138823)) (node (lf 999903581552459918) (lf 117660831105108) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 112161460944936) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 747687708499165220) (lf 16980353181) (lf 16980353181))) (node (node (lf 13490004103) (lf 3490139) (lf 972886381230080022) (lf 13490004103)) (node (lf 57727112224777) (lf 6715425574329711493144) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839069255) (lf 819754093865517108) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 1062957274601717828) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155209) (lf 963859940656201752) (lf 8781587019075087368230) (lf 1155209)) (node (lf 16040452263) (lf 94568469331996) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939107644646129676) (lf 117661166649416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040902830) (lf 140754334629998) (lf 16040902830) (lf 16040902830))) (node (node (lf 100615985488007) (lf 918828887084392492) (lf 1153051260133146692) (lf 100615985488007)) (node (lf 135802102669491) (lf 7527055295275178770462) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 1130531059214909452) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131228) (lf 1153030365385375752) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 972859992816402452) (lf 4630618117)) (node (lf 319523) (lf 1135030259721961539) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 100067101294636) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 828753601303609382) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9597722763) (lf 3359083) (lf 1153055655092715542) (lf 9597722763)) (node (lf 128104447385737) (lf 918817891968090136) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 9298059832039456702516) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1130533262130511942) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 783712101566103580) (lf 9076689898154307928120) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 819740898383806492) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 972858892499451912) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759301641) (lf 918833285130903604) (lf 9076861042636729712710) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 918821190502973470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 891797947900542990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 9076861008551869251592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 7674728321559367811092) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 9297861658262689251352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516151) (lf 117659287601196) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1130537658029604902) (lf 1892547) (lf 1892547))) (node (node (lf 13758472331) (lf 3391869) (lf 972885282657959972) (lf 13758472331)) (node (lf 59926403915789) (lf 1134990677303263256) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 109963377180726) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 127557845606504) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 10469531676) (lf 1153049060304551992) (lf 99516071190661)) (node (lf 99517816152213) (lf 8265042150715703230492) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 1130511267736879112) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 8560027915313891016712) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 1008906378532118582) (lf 9076870055333542608976) (lf 828746454143238280)) (node (lf 3825639449) (lf 9298167906335885885470) (lf 3825639449) (lf 3825639449)) (node (lf 1558296054108602394) (lf 882790749048438804) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3326217) (lf 8781478918390379118604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1153052356423565332) (lf 13355835527)) (node (lf 100617059360903) (lf 7895963151853741735960) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 900815588623450158) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1071957876786708536) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497675) (lf 734173610880778264) (lf 1153035864822644772) (lf 2080497675)) (node (lf 103915460010125) (lf 6641584557038233780252) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 1135019264605519936) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1108013062084804712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84022336846697872777953286) (lf 963859941058854942) (lf 8707800059272789360708) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 756691603112132638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 1130538755527983112) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693418338862825528) (lf 9002839845076273135624) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 51129237020685) (lf 918844280247222307) (lf 9076861061328427384936) (lf 51129237020685)) (node (lf 499755) (lf 8264961092519480180776) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 140754333892628) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 1153052355886694412) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1044953870336065550) (lf 1204363)) (node (lf 6509813789) (lf 138549404860500) (lf 6509813789) (lf 6509813789)) (node (lf 2056363) (lf 8265105207707556298792) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 891802896575283236) (lf 1843297) (lf 1843297))) (node (node (lf 11342520453) (lf 3408225) (lf 8781587010278994346006) (lf 11342520453)) (node (lf 101716168335525) (lf 810731501447970840) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789314) (lf 9297978767246163886132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1107993268392067099) (lf 7986798631) (lf 7986798631))) (node (node (lf 114358739894408) (lf 1008889885857701912) (lf 1153049059096592422) (lf 114358739894408)) (node (lf 131403384938639) (lf 783712101364776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 138551887888456) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103080490516530) (lf 140753998405750) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 6715326495144419672198) (lf 11544059948) (lf 8560226107782356140102) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9297942726354516951070) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1130534357749841932) (lf 135804250415303) (lf 135804250415303)) (node (lf 9335178535360133824700) (lf 9002947931467330224136) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 7674584206371291693076) (lf 9463472261)) (node (lf 1466531) (lf 5829873772398985314328) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 1008900880973955116) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877))) (node (node (lf 13624500363) (lf 3482023) (lf 972868789983297572) (lf 13624500363)) (node (lf 128105521160329) (lf 10201071640) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 117659824472116) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 1130538759688732742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 85766403784732) (lf 8781587028970692018232) (lf 46731190542357)) (node (lf 31339638579237) (lf 7896026204447548293148) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 1130480481410842632) (lf 7449747527) (lf 7449747527)) (node (lf 139104664461493) (lf 6124994647185017716744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410057) (lf 963877534721294388) (lf 1153055658313941062) (lf 3825410057)) (node (lf 31339772813337) (lf 109961766567966) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 1044920335231418382) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 1153055654153191432) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 7674737328758622568468) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 98967723868206) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 882806692436803640) (lf 1925283) (lf 1925283))) (node (node (lf 11610988677) (lf 3506557) (lf 972886382169604132) (lf 11610988677)) (node (lf 11068532865973856059404) (lf 138548666662936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 138004682965102) (lf 15772246187) (lf 15772246187))) (node (node (lf 810733705035423890) (lf 756694358199435294) (lf 1153052358839484472) (lf 810733705035423890)) (node (lf 134702859493557) (lf 112160655638556) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 936833943771676680) (lf 14027432137) (lf 14027432137)) (node (lf 135805928259798) (lf 6789149491433807593480) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1269787) (lf 5637693504) (lf 1071984269159415912) (lf 1269787)) (node (lf 3825541145) (lf 7895981175048344272936) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 936833944576983060) (lf 2056413) (lf 2056413)) (node (lf 3260685) (lf 8560181039900245147660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305649325995941199894) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 774702704428941336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 918829987132964910) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 140754334187576) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 774702703288090648) (lf 1108004266595762212) (lf 10671480971)) (node (lf 25841409253391) (lf 7895963154052764991516) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162635) (lf 138546787287104) (lf 59928820162635) (lf 59928820162635)) (node (lf 1067481769849749676) (lf 1071986464089030764) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301523) (lf 10940039198) (lf 1153035866970128452) (lf 87421443301523)) (node (lf 31339772698647) (lf 8264898036627138740254) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 1130484879725854732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 7674728314962298044424) (lf 2056435) (lf 2056435))) (node (node (lf 990878240020267148) (lf 1135017070347386952) (lf 1153056760107286632) (lf 990878240020267148)) (node (lf 516123) (lf 92364614402088) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1130504671606538262) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 6051207674188580175886) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 972867688995258382) (lf 155659)) (node (lf 2080563215) (lf 963882483530252364) (lf 1153055660998295662) (lf 2080563215)) (node (lf 1548459) (lf 900812290088566824) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143286557491204) (lf 3473751) (lf 8781397859094644441110) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 783709902341521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 11677630510) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 936856485035114564) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 83567380529176) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 11142328850567594852366) (lf 6715389547731715719196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625501773) (lf 16912449600) (lf 59929625501773) (lf 59929625501773)) (node (lf 909419) (lf 1108015261108060268) (lf 909419) (lf 909419))) (node (node (lf 118208171548823) (lf 900827139132686376) (lf 140751985475652) (lf 118208171548823)) (node (lf 65424633159703) (lf 774706001621647390) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1130511268005314572) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585662906428) (lf 1153029265873731592) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1153049057485979662) (lf 1089541)) (node (lf 6509797401) (lf 14362894422) (lf 6509797401) (lf 6509797401)) (node (lf 4362575917) (lf 95669054717996) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 118758262923300) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490266249) (lf 3195235) (lf 8781695096670051434518) (lf 13490266249)) (node (lf 101716168335497) (lf 819738699360550936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1008905279020466228) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130517868967493702) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 1134996726496591896) (lf 8560172056890246201400) (lf 3422740499)) (node (lf 11678351528) (lf 6715425576528734748700) (lf 11678351528) (lf 11678351528)) (node (lf 130306960629957) (lf 123158993305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 972855593964519432) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 1008901980485607470) (lf 1062968272603676742) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 819741997895434270) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 698140415144149006) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640652350) (lf 1071975467697684488) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 972878684514353172) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 702645109048705048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 7896107278036934131756) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 138003206160422) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3424633) (lf 7674674287159932289060) (lf 42334217805837)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 918834384642506806) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 1130531063778312272) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 963859940924637212) (lf 1071975470918910008) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 918820090991345692) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 738675560167014408) (lf 7449665551) (lf 7449665551)) (node (lf 138554908639412) (lf 8559964864919107715080) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 101715094462601) (lf 1135014320561684532) (lf 8707908152260916215888) (lf 101715094462601)) (node (lf 3825655849) (lf 1008893184392724510) (lf 3825655849) (lf 3825655849)) (node (lf 119311374549144) (lf 1130534357884059662) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 8781587009179482718228) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 711652309645639704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 900815587818078254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1130517868027969592) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3441023) (lf 9076689887159191650340) (lf 95118293049477)) (node (lf 130303739125901) (lf 711654507326717980) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 963880277192015936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590604) (lf 17181925592) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 47830836387863) (lf 878300893987373086) (lf 8560181070686570725444) (lf 47830836387863)) (node (lf 134702859460757) (lf 1134992876326518812) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 8781397851398063046664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 123158389325888) (lf 1099008065946943596) (lf 1269907)) (node (lf 101717040857256) (lf 7527082322370501181480) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 1062968268711362572) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1153011674090078222) (lf 1204357)) (node (lf 855771350710796430) (lf 13691805772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 9298059825442386935848) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130538756467507222) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205152083657170948) (lf 3391835) (lf 972885281718435862) (lf 9740205152083657170948)) (node (lf 57727112241161) (lf 7895990173451506008088) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 9298167915131978907694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 138003206406212) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171593) (lf 89620398899224) (lf 972885282792177702) (lf 1171593)) (node (lf 16040452267) (lf 774704903452196892) (lf 16040452267) (lf 16040452267)) (node (lf 100344237589254090412032012) (lf 13422461000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 1130537662861443182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 783720897659125804) (lf 1153049061109858372) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 94568603549726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1540295949585891350) (lf 118757658820620) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304224719037) (lf 8781541966586139164680) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 9076870019049658892302) (lf 4630585349)) (node (lf 1297089471254331416) (lf 15033720928) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4094074909) (lf 98967589650476) (lf 4094074909) (lf 4094074909)) (node (lf 141302345441489) (lf 1107975676205760539) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1006739467) (lf 3211625) (lf 1153051257046138902) (lf 1006739467)) (node (lf 15637749925) (lf 8264961083723387158552) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 900818887158333492) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 7674737348549831868472) (lf 14161191059)) (node (lf 12148170899) (lf 810733700471226396) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 15033172052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566579) (lf 7231790284410349322248) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301653) (lf 819754099167117364) (lf 8781695123058330501190) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 828747553117241358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249042656) (lf 9076842994153359736840) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 9076626827968315326484) (lf 13221798021)) (node (lf 125906229469349) (lf 7895909108658213191704) (lf 125906229469349) (lf 125906229469349)) (node (lf 532543) (lf 112161729380396) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 1153022670682914852) (lf 9887797121271134789636)) (node (lf 8633859947400709554314) (lf 9298077831044803428376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 12214337590) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1130537660848177232) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 1008892084880957468) (lf 8707908139066776682552) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 10469507100) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 1130504670667014152) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 6789140484234552836104) (lf 974935) (lf 974935))) (node (node (lf 119307280490633) (lf 100061195821110) (lf 9003074071839315427408) (lf 119307280490633)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 7674674273965792755724) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 8781695095570539806740) (lf 13355786375)) (node (lf 100616656707719) (lf 6641584554839210524696) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 1008901980485582894) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 734172511369134104) (lf 8781587017975575740452) (lf 7527046286980775231620)) (node (lf 12684992653) (lf 8264852999531353325596) (lf 12684992653) (lf 12684992653)) (node (lf 5167996939) (lf 112155823800384) (lf 5167996939) (lf 5167996939)) (node (lf 130307900154029) (lf 1130534363923857512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984211) (lf 918821190502998046) (lf 1153030369411907652) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 9298167905236374257692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771729391762) (lf 1130534357481406472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597305) (lf 8560117987306438590472) (lf 7852597305) (lf 7852597305))) (node (node (lf 4093878285) (lf 138549404860480) (lf 140753864687732) (lf 4093878285)) (node (lf 101716906541208) (lf 7379517376979811090472) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056395) (lf 1098963531162615828) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 9076861010750892507148) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 972886380693209102) (lf 1204359)) (node (lf 8191210140077751713934) (lf 123151745450051) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 9298077839840896450600) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 828752501791981604) (lf 15101321431) (lf 15101321431))) (node (node (lf 92919001325703) (lf 3539291) (lf 8560181045397803286550) (lf 92919001325703)) (node (lf 57728185999369) (lf 810731500105793560) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 7896026217641687826484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1130533261996294212) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026907785) (lf 963853888912908312) (lf 1044953871946678310) (lf 14026907785)) (node (lf 12819226767) (lf 9297933718055750565916) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 9298122893429356281928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 1130538762775740532) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532423) (lf 94563637682220) (lf 9076870048736472842308) (lf 118208171532423)) (node (lf 105015777091751) (lf 783713202218582046) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1062934733606715404) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131196) (lf 972891877848776712) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 8781325800401094754324) (lf 2483200005)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 918828887084367916) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 1130504672680280102) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3244397) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 12416524425) (lf 83568521379864) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1071965573368102982) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 810737553593761820) (lf 1153030368606601272) (lf 1220629)) (node (lf 16308920467) (lf 7379517370382741323804) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 8559955857719852957704) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677893641) (lf 98966985932852) (lf 1153051260267364422) (lf 1677893641)) (node (lf 1515577) (lf 963857187447767070) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130512367651176462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1153051256106614792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 972885281584218132) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 6198817661073102192664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1130538757541249062) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3416479) (lf 8560172045895129923620) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 117657945423896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668971721) (lf 9298059833138968330294) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 138004280311912) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 13087506460) (lf 9003074058645175894072) (lf 99516339626117)) (node (lf 134702322573461) (lf 109961632350236) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 891787497707888648) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896983) (lf 8707601867903835865096) (lf 7986896983) (lf 7986896983))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 1153055658985029712) (lf 972861642219094152)) (node (lf 35737953443865) (lf 138549069316126) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 1130511268542185492) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 9002839847275296391180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 1153055654958497812) (lf 11208417415)) (node (lf 127005875298439) (lf 8264898033328603856920) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 711652308504789016) (lf 1044953871812460580) (lf 3154239499)) (node (lf 130303739076749) (lf 756690503600504860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 117653516222528) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 963877533244899358) (lf 8781587035567761784900) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 140747891343368) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105719864) (lf 9076626821371245559816) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 85837127663780156267462668) (lf 963880282359513160) (lf 1153051262549065832) (lf 85837127663780156267462668)) (node (lf 499739) (lf 100066832859176) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 1153055654421626892) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 1071975468100337678) (lf 1335435)) (node (lf 4362330137) (lf 138546787287107) (lf 4362330137) (lf 4362330137)) (node (lf 2056347) (lf 117659019165736) (lf 2056347) (lf 2056347)) (node (lf 6510321745) (lf 1130512369127571492) (lf 6510321745) (lf 6510321745))) (node (node (lf 13490004101) (lf 3490145) (lf 1044953870872936470) (lf 13490004101)) (node (lf 128104447402149) (lf 7896017195049270280216) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 900818886352961588) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1130538759554515012) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 9076861025044543668262) (lf 1204243)) (node (lf 8781505959233624260750) (lf 7527055294175667142684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 13690896460) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 140754334695542) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 11543273516) (lf 8781587036667273412678) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 810734798640676894) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1130537656284774412) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552814) (lf 9076734907762302648328) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 11543248940) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1130512369261789222) (lf 827427) (lf 827427))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 1134990677303099416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 123157382692916) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 140750777180230) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 107212853215260) (lf 9002947957855609290808) (lf 46732801155093)) (node (lf 31339638579221) (lf 8264961085922410414108) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436399631) (lf 698136016694919176) (lf 5436399631) (lf 5436399631)) (node (lf 138554908754148) (lf 6789077433839769534472) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428896601853558792) (lf 1008905279020490804) (lf 1153056757825585222) (lf 10330428896601853558792)) (node (lf 3825655861) (lf 918821191039942686) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 1130531059349127182) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 6051171644292049518604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 8560181044298291658772) (lf 2617368583)) (node (lf 1368103) (lf 6715326495137909162008) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 819750793988456494) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1130511270958104632) (lf 1990851) (lf 1990851))) (node (node (lf 13758472325) (lf 3539325) (lf 8560181053094384680996) (lf 13758472325)) (node (lf 11068532865973856010252) (lf 6198817663272125448220) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769540) (lf 117659958689846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 138005085618292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 756691603313459230) (lf 1153055657374416952) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1130517864806744072) (lf 15101206733) (lf 15101206733)) (node (lf 135805928259766) (lf 7305658325498614562824) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 237595) (lf 13086916672) (lf 1099005866923688040) (lf 237595)) (node (lf 101717107974313) (lf 94569274638376) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 1130517865612050452) (lf 1810587) (lf 1810587)) (node (lf 3326221) (lf 9076689873965052117004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7674584207470803320854) (lf 1122313)) (node (lf 8486322021408760414342) (lf 94568200896536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 7896125293534955274286) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 891820483057057819) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 783709902542848024) (lf 8707908128071660404772) (lf 11745222795)) (node (lf 34637770711055) (lf 8264898035527627112476) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 1008923970718318656) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 1130534364192292972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834835) (lf 10603749406) (lf 1044953873959944260) (lf 100615582834835)) (node (lf 65424767508519) (lf 92369580261406) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 738675560435449868) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 972885280778911752) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873428) (lf 112155823800355) (lf 9076870070726705397868) (lf 990895282651873428)) (node (lf 417835) (lf 963862685005905960) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 6789140487533087719438) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 1008918473160097859) (lf 1153056760509939822) (lf 4228112407)) (node (lf 1548443) (lf 7896107275837910876200) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205152082650513412) (lf 3490135) (lf 7674674279463350894614) (lf 9740205152082650513412)) (node (lf 57727112241189) (lf 7379481339386699038744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878649893058) (lf 117659421818926) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 1130517868833275972) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722761) (lf 107212584779800) (lf 8707691956389057855526) (lf 9597722761)) (node (lf 91277957943849737030778894) (lf 774704902110019612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960495) (lf 1130538762238869612) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615582834823) (lf 918841537642201128) (lf 8707908145663846449220) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 774706002963824670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585126035516) (lf 7674737322161552801800) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 872488965) (lf 3375413) (lf 8781713106670514438158) (lf 872488965)) (node (lf 6510092317) (lf 1135024762163740739) (lf 6510092317) (lf 6510092317)) (node (lf 4362575901) (lf 810742495222071340) (lf 4362575901) (lf 4362575901)) (node (lf 123709890961617) (lf 1044925283906158628) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110512261243017) (lf 3309923) (lf 9076843001849941131286) (lf 110512261243017)) (node (lf 128105521160359) (lf 7379517368183718068248) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 12080119860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 118760543928347) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570224147) (lf 1134990677303123992) (lf 8707746009480191049784) (lf 5570224147)) (node (lf 1466419) (lf 810733699129049116) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 138552156323916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 8559928836122088685576) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 11678277678) (lf 1071975471858434118) (lf 1253401)) (node (lf 135801968320663) (lf 7527091324072197799966) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 738668406630473742) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249042656) (lf 140751984984072) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 8560117993903508357140) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 7379400274593406222360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 972878685588095012) (lf 9887652997285959254020)) (node (lf 11745452171) (lf 9298059816646293913624) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 100061195796534) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541313192) (lf 1062963871671484496) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 83418980840616371656237060) (lf 963856087936163868) (lf 1098997068683182136) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 85767544635420) (lf 33538661720085) (lf 33538661720085)) (node (lf 1504246260973486094) (lf 747682759421771784) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2023543) (lf 8781325793804024987656) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 100066497396790) (lf 8781695128555888640080) (lf 119307280507017)) (node (lf 3825655833) (lf 10603888670) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 1130537656418992142) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 7674584201973245181964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 1153035863748902932) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 8264852997332330070040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 918829986595995694) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 118759605100600) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3473791) (lf 972891879727824932) (lf 112710479093893)) (node (lf 12684992677) (lf 7379409283991684235292) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 1008916274136809536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429720636300764741676) (lf 1062977065811017832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47832447000599) (lf 89620801388574) (lf 8781541999571487998020) (lf 47832447000599)) (node (lf 134702322458773) (lf 117658213859356) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 1153012773199069192) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269899) (lf 1335360) (lf 1108015265201700972) (lf 1269899)) (node (lf 101717040857240) (lf 810740297540993064) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 1071975467966119948) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8781478919489890746382) (lf 1335429)) (node (lf 999886538786652302) (lf 1135019264605519939) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 918826688598081576) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 140747891458070) (lf 16980353229) (lf 16980353229))) (node (node (lf 10268778631) (lf 3440987) (lf 8560172038198548529174) (lf 10268778631)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878448541828) (lf 819754092523339828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026924169) (lf 83568521404440) (lf 8560172046994641551398) (lf 14026924169)) (node (lf 12819226791) (lf 7895981168451274506268) (lf 12819226791) (lf 12819226791)) (node (lf 100344827885064449117683724) (lf 1135017065582329928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 1108016360619688046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 9003074065242245660740) (lf 118208171532435)) (node (lf 101717107957927) (lf 9297933719155262193694) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585793046) (lf 138003205947404) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141304224653501) (lf 9002902895471056437256) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 6789077440436839301140) (lf 1409392645)) (node (lf 1297089473536049176) (lf 15033172035) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 9445746397716005191888) (lf 140748495478820) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885787659) (lf 3309929) (lf 9076870023447705403414) (lf 2885787659)) (node (lf 101716168319113) (lf 100065759117336) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 8781541992974418231352) (lf 12013723795)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 1135030259721961556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679253) (lf 7305577260705321746440) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677910025) (lf 98966985769012) (lf 9076843028238220197958) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 9297978755151535980574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1130504671069667342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105568) (lf 1153049057083326472) (lf 2105568) (lf 2105568)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 1153022669609173012) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 963864884029325356) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351))) (node (node (lf 10537246859) (lf 3219847) (lf 7305793448880598712356) (lf 10537246859)) (node (lf 1417261) (lf 963853888913047576) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1135007169977516086) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 1130538760359821392) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 86321931657349) (lf 1008913529384468508) (lf 8781695115361749106744) (lf 86321931657349)) (node (lf 101716973740197) (lf 1134992876326354972) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 882780298318929928) (lf 5436448841) (lf 5436448841)) (node (lf 974903) (lf 7674584199774221926408) (lf 974903) (lf 974903))) (node (node (lf 119309428007061) (lf 963870386754863158) (lf 9076861048134287851600) (lf 119309428007061)) (node (lf 31339638497305) (lf 9298122870339612098590) (lf 31339638497305) (lf 31339638497305)) (node (lf 761883) (lf 1130494775867523092) (lf 761883) (lf 761883)) (node (lf 3260681) (lf 8560117989505461846028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 9076861015148939018260) (lf 10134610055)) (node (lf 127005875314855) (lf 756688304577249304) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 11677466670) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1062950677531951160) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 702645109250031640) (lf 9002947946860493013028) (lf 1171471)) (node (lf 15906349229) (lf 86871887822876) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 963882476215304256) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1099005862830047336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836371463) (lf 86867056287774) (lf 972891881875308612) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 138548935098396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1130537656016338952) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818216) (lf 8707691939896383438856) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 6241361933) (lf 138546787147840) (lf 140753998905462) (lf 6241361933)) (node (lf 516157) (lf 7527091329569755938856) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 1153051256375050252) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 8560181040999756775438) (lf 1335431)) (node (lf 2080612377) (lf 1335380) (lf 2080612377) (lf 2080612377)) (node (lf 2056371) (lf 11274977320) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 882795697320525860) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370119) (lf 3318163) (lf 8781541974282720559126) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 7379508360984463310872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 118210990497927) (lf 8264961099116549947444) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719))) (node (node (lf 1712269) (lf 963877532842246168) (lf 8707908129171172032550) (lf 1712269)) (node (lf 16040583343) (lf 6641611578635998052380) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 123158724870216) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990771) (lf 140753864188020) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 963864884029186092) (lf 1153055658179723332) (lf 118209782210711)) (node (lf 105015777091735) (lf 8264925058224903012382) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1130533258238197772) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345000124) (lf 8560226073697495678984) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153003977911222292) (lf 4630683653)) (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 94563637657644) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 882796796832153638) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624254603) (lf 3309933) (lf 7305658340891777351716) (lf 13624254603)) (node (lf 15637881001) (lf 963853888912883736) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 1008905279020630068) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 1130534361642156102) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801122323) (lf 819744752848519196) (lf 8560226100085774745656) (lf 46732801122323)) (node (lf 8929043885775664726162) (lf 7527091322972686172188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436432455) (lf 138553498501216) (lf 5436432455) (lf 5436432455)) (node (lf 68727329169461) (lf 8781316786604770230280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410069) (lf 107214463991860) (lf 9076870049835984470086) (lf 3825410069)) (node (lf 35737953558581) (lf 1008893184392560670) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 936833944174329870) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 9076870015751124008968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 8560172037099036901396) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 6346391613663047041048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516143) (lf 7527082325669036064814) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 140748629696550) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3441021) (lf 8781532974780047196196) (lf 112710479093899)) (node (lf 11068532865973856059428) (lf 9298122867041077215256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311039013001) (lf 112162400469046) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 129756868862060) (lf 16040943819) (lf 16040943819))) (node (node (lf 6641530511650192507012) (lf 1134996726765027356) (lf 9076861034940148318264) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 918820091528314908) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791060552) (lf 891797947497889800) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986667575) (lf 8781388844198808289288) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 1135007169977540662) (lf 1153056758496673872) (lf 972878684850667656)) (node (lf 4362543145) (lf 774711499179786280) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 972885281047347212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 6789140491931134230550) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 109962840309806) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130537659237564472) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154370575) (lf 878288798956634136) (lf 1071975469576732708) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 7527028272577902870556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 123151745450048) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 140753058881640) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546404981246148614) (lf 1008893184392585246) (lf 9002947964452679057476) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 7527028273677414498334) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509879364) (lf 140754333794312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206715971502136) (lf 1153022668803866632) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 103914386137229) (lf 963880284506996808) (lf 1153052362060709992) (lf 103914386137229)) (node (lf 516147) (lf 900812289283194920) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 6051198666989325418510) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 140751985033230) (lf 1335443)) (node (lf 6509813785) (lf 138551552344148) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 123156577386536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 936838887815544859) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110511187370117) (lf 3514795) (lf 1071975468637208598) (lf 110511187370117)) (node (lf 12416524455) (lf 8264952076524132401176) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 918833285130879028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 140750642249755) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 10939990040) (lf 1153052357631524902) (lf 1543675923)) (node (lf 1433773) (lf 783712102706954268) (lf 1433773) (lf 1433773)) (node (lf 121510062301381) (lf 1135019264605585484) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662547) (lf 6789032397843495747592) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 95662008434734) (lf 9076734941847163109446) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 810734799982854174) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1130538755796418572) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 1153035862943596552) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7231952420594004721684) (lf 11074084997)) (node (lf 29140078370853) (lf 6420169582758764707864) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 1135001672419377196) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 936839992360697894) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3252619) (lf 8707610890496253411364) (lf 1155085)) (node (lf 3154485291) (lf 900803493995544600) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9298167918430513791028) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 140754334302278) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 9076734934150581715000) (lf 46732801187861)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 1130481580922486792) (lf 7449747471) (lf 7449747471)) (node (lf 1135041812513980596) (lf 7305586267904576503816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122774184073) (lf 12080930868) (lf 1044953874765250640) (lf 84122774184073)) (node (lf 35737953558569) (lf 7896125284738862252062) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 1062934733740933134) (lf 123159866687688) (lf 123159866687688)) (node (lf 3350935) (lf 8781289767206029213708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 8781541973183208931348) (lf 4764852231)) (node (lf 30239724216359) (lf 711652308303462424) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 891813891691561016) (lf 1990819) (lf 1990819))) (node (node (lf 11611119757) (lf 3359103) (lf 8707755005684329529380) (lf 11611119757)) (node (lf 11611234469) (lf 6346391615862070296604) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 123157516910646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 138005219836022) (lf 1941613) (lf 1941613))) (node (node (lf 810733704834072708) (lf 774706001822973982) (lf 1153056756886061112) (lf 810733704834072708)) (node (lf 134702591025317) (lf 963856087936303132) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 118756382826504) (lf 15101206729) (lf 15101206729)) (node (lf 135805928128694) (lf 972868788104249352) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 253979) (lf 117653516083264) (lf 1108013066178445416) (lf 253979)) (node (lf 101717107974297) (lf 6715425583125804515368) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 138003206012948) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 972891878117212172) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 8560027923010472411158) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 9297933715856727310360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 112161863598126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 891820488761327684) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 810737553325326360) (lf 1153049058962374692) (lf 10671480967)) (node (lf 61026049777679) (lf 92369446043676) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 14362001472) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298226494919463764140) (lf 1099008061853302892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 13087522846) (lf 1062968272469459012) (lf 118207768879251)) (node (lf 65424767508503) (lf 9297915704756752678942) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 1130494775330652172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 112155823800387) (lf 1153052362329145452) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 1008898681950699560) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 3277089) (lf 7231862345302922264590) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p34082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8420f538da4d221629c5c009002a4e261b0815ca70f225c408538589521ae29c1c7650b33195c38a45958b3216542f853818a8a43b29bfc2330d26190a9bec6f925cf195c39e45b388e212fc97345b18b62177c2d9537b80f249f29bcc46700c612a42c3936fa6da4dbc0bb53778d0a4ba29bac46f243d4dce02a8177000602229b8c38526b14dbe9a8885ca6db1a642c38494a6d7225c3e85369838e01a405443b18d5a01b425043af875e102c1d8536780b608140ba53658cf21b129b1c05b015a001a963c231258d4d661199358a6c31674250535f801a00240cd535d801206729adc2330512098c9808088a6b31a4c0308264a6af11c424d53558466047c0d6837b04ca4d4e0bb880f26a322e43f6437380e6127a1b7c37308060dba9a7c6150c61499e03c9266a69b061430c85aea697166c24d4c2f899a19ec35f41a38852108c2128c2e833f068c00a819e8e8b08d402282528e830f6c1eb8a948e031d14324874081af006c06b922a8dfb1c0432386fca693236440ec8bb10394d1e399873519f54d163d48636a6871a2412d53418da21c3299fc6850e7d084e20384010c2e084a99ec60b0f514cee22d83a8a67304a40ce53378c8e1c32121c23100620b4c121533582520572999c7790f551d8e38e87428ebf1d7c3288762a473078c91c85f08c7311bc304848e8c6f18e42ea8636a66323ac41ec3ff109220f2997c8e51067231c419532d88de1a14247532b8eba1d6c1d385aca6530e7c2d6532783c207fa992c6170c614c8e11c82c300454bd697a808aa64302dc27a531f8d3e1c2a98ec37d04c94c6e17c870ea633005c330531786261aac3875315862e1c328f5c46f0916002c27a5149a3d61db48a453138d521c2a988c46900ca1252987c3190e214c36195841ea6170dc41f653098ed2450a983c04b02b14c1611981af070a020c981c26526031c4c3e452ff826216542b652fd854a1aac035827aa5f7021c401c80325f3233c3e552f78e2622aa979d2e525e6021a97ac85725e723343e452f18aee237e46f88e110e54bbe3988deea5db15dc975c8d710ef231c43b52e988de134c973c04109191c8e330877b0e4617c2972c4690466202c42b82650ea61252971c4d10d7d4b8634f86c0a5bf112423252dd8d6e300296dca770d6e2b12462c8d70ee21f063e088c4a5b3119c23f52d790024b5646688568f7f1efc42a52d386fa2fb2968cce91776087456252cf8462090a573cb4315ce0874523502f836a06bc0dd902e9b9b06d40d78dcc8e3f1dec38f52cd8f161ea2965c4670cd212cc23f52c985c6107a38fc71f0be14b1e1a0866b006a0912962c12902b14b0e27485f70a19488e22e9222a5831d343ce451588661b8c3c3421183c60842287c50f0b9a145295fc5f50c3d1e6692f87f682c3183c3cc415b82b600340b052bd800a000c28180c8855f08d401f868706be0abc12c52bb8096122295cc0070f731ee43db46d78dae13d2251c07709454ade90688988fdf231c3f744a388e216a435684a2a56b19ec24352b3846e0e6c153827ca56319ac12152af846e4aba946c47125194abe14f839b04f94ab62cd84a0a55708dc35282a304f50cce199841ea5530cac1d552a780960572952c01b03394a8e09481a0a52711c494952a188de08d40268022a53f1a04292848ea53b233c3f24dc39b8a370c2f8529b8d1201342455299912e214a94bc8cf10054a5638e8760a5271674260849ca523130c947c6a325014a362ce84c109414a2e095841ea513166c3b048098f7e2022943c023017b079c05e5285861e0c2420f528388e21272940c471093d49f6238927ca433006c0d2486fa43221ba93fc6d10e1549f6358849ea4f71abc13e427f846e09fa93cc6570e7d49de23884a2a4eb11c435884a2a4e708dc358827e8fb322fc3ec47e78fce0512436c8e110d949c6428926f91721f9a45ac8bf116920b6304852c8f8b1f14416526d8c1610ec935c7790f3149a6467884ca4cf1ac413e5265916a22fc427487f91c221fa3e1c7c310dd206e46a881aa4c7234c44d526190fe23844684887913e221a92fc7c1110520d6443889f106949760f0925c900f214c44b880681d71844075525d8c26496292dc84d119e22b292cc44103fd495e399842f0f09495635086bea4a719e439f86510d7d1b26322875c8d8f1b1c32286c8a4a3194432b870aa49f1914323870aa49b1a9c3ae47c78f8e237c3d1524b8f42492690688d0a47f10b491f43f188ca0fc41c4524787664916209831ca48708e411d841ea4831de421f86f50f3548fe30387330f091fce46a87f2a47b48bc232523b8852109462452398262084291bc84310532354414523588e611d42f852338aca15ea918c5650b1903a6074824f05ed0b0619582c1086e107a3c1c3cd0e6611943c1922f91a6210a916c43902a207f2915c1ff03f610e40ae522986520e22913c3e103ad48963038784a447078c0c18210a44319e435f521f8d0a123290ec8010e27233440547118e22193c389521b91d6228e23288478f8a211a3dac7b51146190a90cc8bb11cd02561f08095030e075a90bc7a3242b0c14473882591762092410c8e11041484e0948022a423078c10948d391aa234a907c8e90ff3227c3fc520d91c2237a905c8df11c22102075c1e101d610f40ff41fd83c207f2053c0a703b1) (ReplayFast.packedGroup 6 0x218440890f10b324e629b7c58706fe4dba9c0d0d900a243147a7907d27ea42e403890030d4a4fcc00b938100e2400c35282730a8a4f4a9c0c27906264e029fcd03b27f243bc338857509014fe633c871d0e861cf43b0832b08760da29fbc28901124c049f853f585121a7498153f383ae0a0483e81a71e9e4314028939d01121f4444b881127e20a8c85c53f186f64e529f7c4710d46132424f53ed846e499a9f5c1bf01514fa681d90c521de0dbc1a28a96a7cf0e7c3a690f0a7c706a481d407fa1d201fc9ec8f4ea79f4f3c9f153e58ebe43c29f1c2bb0d8d4f8681d8fc71c4207ac52381fb0c1a17229efc46f09194f7608693aea7b30ae49e786c6a7a743b499b86c0a77f4efc87553cf89b6439a5bac20516e94f2e46687e8a78f0dec132452788de011c29353c586b20fb298ec23326394ef636686e6a4e349c424053bb8d821b1c33d84de828b0ce41ac835b207643bc2ba811f02894ede26293b5856e1b1a9d1c6a308e213149b0539786224aaa9c3c6530caa008a990c469070a4db49ca92f3a70e217a293c5290915146e293851b0be14b8e33d93caa59316842f852ad811200a481d524d8aea43ba0b5c4710d421314956407fa1d201fc0b58281249a4ed432890e705024934363866309a2434433890ef277a43ca05cc30b05c602e4166524da1d619b486893db21cd1c1e35286c08d33015c1be93c504c905ae9dd863b21b2016434c90d902d6439c87880590cc64e7404387d1112e204492690b9272a0df4383524d8cc64e8a383d3c7218905ae873816b0cc61c1c877867125c64342383c663277e43ca0b5d0eb0cda4344237816b0d464eda0b5c63b21b201640b586998d4a1a8485c90f121ce4e74979416ba1d619b4868866325c6439a03fd0e9249a01fc33b828102d61a8c360416b80fe4e5c86c93b50c9e1a9434f90b921ce0a0414490c521e205ac34c8385279d1a66990870682d71b1c26890d1273a08cc878869900b211a433b8e231c420dd4383816b05f2116c133880d1026233c41f884d10c211fc9b684f720fa1bec1c882ef25914c5646788a50c851e4637b86fb0f224b220b5c1a71c46388419283ed05de0b8c195841f072e05aa383d39d046643b4878869900b24c5404287d1112e20443838266a76b19dc14086c0a72f19dc14092b38d421b02429c23704f901fe03f90e681571a8c25e867b0d8901fe9da90d900b243ac1409397218a4acc85c80ab0d3e1a8487686cd27b2069c03f932110a6439a990c1a707d5214e875869f21da1a74119846906ea214c42c885f119e225c426881104ce0bfc80193db21a211fc28481091f8d214e34f86a10c9e194c328869d08d212542c093db21a243b4878936d20fa0dd487986cd0d3a08cc234932110a6213444b88cf116e20449e982671f8e0be42848325059e1b9a990ce231c42170c23f86230c5213dc28492ff0be24c847e353db89a21b1a9ecd31521cd4f461b08742a62b43c434e823300b211a49ce80850f961f4c467883f114a21849ec40ab8502439c87580ab034e0fac87580ab034e4e7495990b90d3a08cc02c846906ea4f4487886c10c961934323867b0cf243448778719262a214c44b88a71022190c13386cd27b54c5687890ef0e320dd485c869d046611a4875847f090214242ba8fc720764c5432188a5119e20349e9826727b74c6c8765315a1d6388c71086cd21da010c98a83ed06560d641d9841f025202d401153d98c861d2424a53d786c24f560da903aa7a71a74119880d04ce0bfc0849002a7a30e7c0b5c1af20f902ae9ce92b321721a7402c8469010a1f2c3e987d10f921f34467883f112e233445f88a5109a1edc43088110fd21ff424a8581015605ac3b090f126da4f3e83e81c907d505ae32486c0815708cc1ba826705f202ac83e839f21e21b0432386790e1e43bc87687190d9a190a055c5810156047408f816b2076073c2e185c50c361344868847f0a123f1c021815903d208b2959c05908d208dc35292b304fa41f41ce90f126da215c46687c921ce01649ce81af01094e5e86c8281051242e411b86a5272d4f361198057263b1a6c98e408d8da21bea045c08b000202329e5c4bd0d7d4f261ce827ca5470704951539b88de4e6a9e3c2b70d814f1640588cd0f92021c9ce90e6a7871a9415386c0a5cf4b9c37b53c18cee4e9a9dfc71d277b1e2c39e524da1d249349ddd3b521cd4ee6119826504c21a5c17c871121d94ede25e849ea5f34be442653b58d4611c4262849ea49b436492690e6a75b493c360524d80b243a49ce80870fa2225c408924d06ea4e5485c90e90d4a08dc9d6939784f64e5c9d9c311276343b49d7c54520054eb615190e8a75743bc9d4c71d0eb54e6e025939aa74f1a949d1c2a30d814e56119869d04c9493602c939d010e1f4c41f886108d24e8c83e936d21e2493485c869d27294e8e3e488cd27454e9635292b2a7474e7c878869925ca42e411b86a5054609f2055c173000e080c05580f3020a400a926c6a5249a4e8434a925121d94e862349395a72a12529cfc59f0ebd4e76012802d21a211bc33d939b89a21232981c23303660dec981808aa49b11a43b0924d0b0243b434a8494a73311a4119869d04ca12541ba85810ec14bd697a8494a72f0c4c95553958b021d7a9c9c0090032487a9c8c7d3107e22c435c538f85da)) (q (ReplayFast.packedGroup 6 0x1f4611982ff04c51a3e34793ab20fa4ab47a7807f1c421f44878876721e643bc96481c902520d842e1815d02b61c04314804324b11f463478641275641f403b92ad1e9e0e7c9e494048d1f19049d5907d00ee4ab40e48f4f00fe1f2c3e987d10d1e233c41f889721722134458881104661a4c13283752546068481d800d00524a54878847100fe1d9c87793cf21a212ec90f53cf80fe4f1e33486b8a52b01dc951903b00fe1ab49ad9295097643bc8688667277315d49d8c46709014eae7a793ab035e50129d5c07f0fa2225c408868f21724dc49e793588d1f1f4c41f88b1255a1904238807f046e01e4358829f0942499c25d839d21a243c4334868f0d714ab695690c4a5eb08cc13252ada55a1902972c2330d264f1a956c07f0ed643c435693aa8c833d3c86c8059277201fc34884690c82160424a8857119a1f24956885f112e2044972859f280a43c43b390ef27fe42e4119826506ea4f5c1f352e5a0fa3d3c86c86410b0206bc97240b98daa02e2972c07f0d2211a47a7805925e94ab60d381cf255929ce1ce86af04fa09e403893b08c8343649dc8a7320fa072432090f11e9e016403f86910d6a1d9c87793ff21724b9446687c9280a06d481d83610252171495384e0a7ff0a7c9eac39b07d529ce32090f121b24ee47a7805908d24c849b685872172215c14f88cd0f9206bc0448a730052073c81d4641a1b24ee4320839f0ebd4f2695193d48c8343649dc8641217241f47a781af20fa501403f87d1112e20449e49358a7734ffc85c90c51e9e0164a0387d12772225c87888112639501e8628f4f037650160458f4ea77301fc34887d3107e22c49dc53ffa18a01fc9dd807f0d2211a47a7805927fe160424a8857119a1f24862859f280a41f29ffd0c500fe4eec9ff90c4a80b06cc0455401874e5002a01c31127630c4c9d8540180fe1db43b0871d21dd4ffe35793ab80fe1db49d553f5846e4fd29fec07709394fee0e785c4a7f31db487753f780ae4fdc11b90b89107220c463888ea7ef015c02a90b920fa4fd61cd9266a7e701cc93b53d98ece43c29e9c39f273d4f3e87893c986ea1d7a9dfc6af27914e0e03f869108d212542c09382a7771dac87853b980fe1ae43b686630cca43bc9df90f2a70701fc3b6876b21de43c438e86af0eb54b2681d8029036a0222874c1cb270520de2d392c880ff43a403f84a5106e1b1a9dbc8130c8620fc45453ad894a4a0241bc837056e43a29d1c07727454d6e23880770b5212829aac06126a94c0e15c86c2893f11c424f4837a6b643a4351807f094a11c441b849f80da127a41bc837217243147a7828900ae4d6c87493ad00ee41f4981867b21a200b49db90f10d364c129dbc07f21d2439c9ad86a308e212949a55303a6b643a4351930300fd4eb69ad807f094a4a3c874535ba75a4d6a9dac10d20051f7e46687dea75b43a403f939d894a4ed29a9c0590356047c9a9539b803604129a9c3850b0e4d4c9ca535ba1ce01fc25290e926b616647a75399839a4e0e01e80a8a6b7436403f90e9095643449ad93818cf64e6a9add0d9106e42e487490c505124e74032903b03724d6c35090f125c64c729add0d921d201fc25590d10cf64c0e25286bea5c7202c46687c9010500160028172906f43a403f84a505461b1a3e7c8e1106e0ffa135c7ed11721f3a03fd0e900fe09ac97193b721cd4b8e03b806d00f23d3c02890b9218a0a2483e81b306f64934868802d01121f4444b88112771493635192e28d330a24981426b80fe43a413593cf0d31242697490d08d3343a434c807e8fd3193c36047e5861a1b6438746998d3201bc801826b21b21514876869f056e4eb234ccf4f20fa06bc873924d1e9e4e7434c807b20fa1fa486c90b90d3a11a40288009002a388404287cb0fa6233c41f87e510c24db424a90f10b02242481d81590b861834084922a92131a84484524d856e09aa3f4c26b0fd2072487347e9a1b21a6485c8f4f04d6014403d90e7034e4e7404281cf207641f40d384690f961f4c467883f0fca21849b690f10d421fa4484c11f273a04247e381eb02861b0433d8679249a43423f4d07d08d21f4c41f886126da43c434e84950b020f843af46999e9e09ac028807500e21a64873807520fa06bc135939d00ea41f415390d900a211a404287d3107e21849b690f1073a0faa34cd00320fa0a9c3528f4f21b21a649dd41758052047c0ba80848d33069c9ce81cf2076047c04281750b02161c8788641873a1d7a135d3d904d5166615c86c684d743647a7859921ce4314028826b00ea01bc85c9003273a06ec34e828908d24d6c04482f905fe1f4c3e890ed107e225c34f88611022125498e93950b0243c41ba938284d74e74862805120fa190413590b88c8306cc9fb426ba18a41f40d9939d00a2002400a80712006081404287cd04d622fc3fe815903d208b430d87af21e509ae81d811f00e2400c352846900a21f2c3e987c9119e20fc466884d0f6e21843f4936d21e209ac26890d102ea16049fc41758f9223343f487d3107e21843e588cf0f6e11a424a81750c8203cc003426ba076047c03890030d4a014448493e9000e4d9438e826d04d61d84543858101e205d22ccd0d900a24e0403a806f217243147a7900321ce1a741448233034e4e749ad808905f20bfc3e987d121da20fc44b86990d3e) (ReplayFast.packedGroup 6 0x436403f806b0c8241f41a890c5054a126c9cc90f109a61d9c86890ef06c20fa40ae8375023a4de21a8c00300d601fc3b590f105420d42320c07f0c8243143c8c76b21e21abc2cf94008db30a2c9724265846611a4405885704ca12541ba85810341120601e8069072704a4962802301c218441c7c4f10a6105d61c7841e828b000c03f86630cd22422079c17521b2000c03f8e2121ce074407984a921a24ddc87786b70ece43c415a810d1162400c1f5907d040a0e641068a5481e705d48738883217240ec03f90d908d2120483e8f4f01e643bc3b390f121de000c0e8903b07d60fb41c98371028a4344269811327c1051603f8667006e15d4938814481e73d3c00181d110ba000c9bb90d1006e047c0e8823300fe1a44234937921e22abc1c983990db2099c406880f119e22e43db87ed000e05cc07993b48db3000c36c90ed05fe4ed236cc00326ee43440e883ed00fe047c9bc90f10d4e388c710835b083e1b6498d4717800614240898fc68d971a9c3ad44818006439c0e8903b08d201fc0348f4f1162434433480370d9643bc3b3857521e212041cf859f10a20fa40d088b9067204743f346cba076000c8738f4f1162434401b807f0d2211a43c8849510b2233c00188b121a201fc3348469109a11fc45283970722044c7e390f30a121b2c38b90ea914b000c0e883ea8f231604539800321ce07449f38aae8d9701fc33480031c463884452884d26fe11fc36584f702263f1c28490eb0cfe1e4293dd3d321e1499e97b86b89e9f0ad400147178cfe1e2c38b873c94e70dd43a993e49163010426993689107439c001817503a20a94035849b21e240ec03f90d90ece43bc9bb90d10c8241f408f937910bb0dd41f5464180060a940e893d484d7067c08193ae82eb439c862807f21b2000c0ba84a921a24ddc9fc4175a18a40ec03f90d90d22000c70f817520fa071c13590d10cd2190485c823305161dac878868f04ca0dd49cf468f806e11a44068813119e20fc426886108fe120424a85730ade13a42e988830b191906001817520fa01fc03490c506b24eec246c237074e49ea1acc2a1000509ae001937709a64fa20bad0c520764364001811f06b243c40ba90b900d609ac1a8417580fe0a2c0ba4351a1b21abc1a8435988d24dba1a8c237280609ea135d0c521b2000c1408175054242e20bac07f0d22000c972876d102643bc41f937711624344334938481af4f2c455400380fe3d3c2468281052a4314001805927ee4362001d0e71e9e01fc2468295218a0a0414690b900064fd483e81af00fe3d3c246828d21720a0400180790d620a548628e211c46496406b8359039e0fb206bc07f1e9e123414690b9000601e4358903b275a3d3c03f848d052a4314140828d2172000c9fa907d046e01e4358827b0622400c9338375023e00a4102817304d60212001c07f21b23d3c246828d217208dc14a90c50502000c0ba907c80073d3c0d7807f21b21a442348f4f0962035c2c0849510ba22e43f68857119a1f24246828d21720d440389003010a000c9b3435180fe436434884691e9e12c406b8581092a217445c87ed091a0a3485c823705020d44001868e86a33d3c03f90d90d2211a425880d70b02125442b88cd0f92021206bc07f1e9e4364246828d217208dc14a90c50502035c0bac39b00ea190206bd0e71e9e41f40d7807f20fa05d481d8f4f091a0a5486280d7039e4e2c8778015051a42e41408e231c4229cc953835106b24a149ec8ac1846e0e74357827894e73d3c03f848d052a431483e81752076073c86c84b10d6a13845608a730b0e43c206bd07d21ce3d3c0d780d6a4b308dc13e827b071e4a1206bcf4f00fe123414a90c502ea40ec0e790d908d212c4140828d2172126c878936d10ba22e43f68587046e1ad4710891715821384025925904f609dc3228375091e05dc08e802302b2184406b5259a1b201fc7a7848d051a500c85c4175a1b249640ba8a7321e105d603f8f4f091a0a3485c8071200606ac258858702e929ce03f8f4f091a0a3485c8237052a43141408a72a4b33d3c0d5811f00fe43642588469091a0a3485c8237052a4314140849b21e24db42c3885d11721fb4347c17706ea190613e82770d564eca24dc237277d12367a7807f0c82129425b84b121a24364873846f091a014402b8055217241f43589360891b3d3c03f8641096e434423790e709624364252868f00961234322868521de126c2cd93d88d1f3d3c03f8641096e434487384b121b21294347859d08de4ff2347cf4f207600a492c807f0c82439c25890d9094a41f408f81ab255a16042cd90f10d1e05dc3f688b9101e4d649bd90b8a55b01fc7a7864121ce12c486c84b721a2129495690f1259201e485c92e326e14b2603f8f4f0c8212c486c84a5096e4344237849ca55b11bc94ac6ad269549668628f4f0c82129403f84b721a212c486c925921cd21d646a8874a4b311bc03f876d0ed643bc87893930b361ab425046418c82439a098c71f0be204c42b6521f8036057a3c6c07924e91a3e1ba838521720a7c9f6464180fe3d3c34785810c82166c878859d20fa1dac8628e231c421d9c87990ef0f1a42e49b883851016203c46688b90f921fb40d793728f1b08dc03c86b1053e499c13d838f250a0d6c3c687008d1f19047a792ad0d1e015c9fb829f2171))) (q (q (ReplayFast.packedGroup 6 0x119c85c823300ba212c42787b30fbe1f640918121257a03e40f981f105f60bf413e50f38f66212a878c0991f8d41f6034907ca1df01a494150eda4b64f1a83ed28320fa437425990cea1d74f1c3348037115a49a49d850e78d521282870c2ff18ed437e86484ad2185436680384ad20014356871876721c9434680384b31ffd431697987e4a173140c965507d895a129c86a503b89ee140c28390cf21be400e340848a9f8f01a446a93691f8d22f61da836f20723f1445e90e29f8f4a0c53380029e9f10041d54a6794ce436a711c0cf0045388692886ca94e7185c90848d580d2000c1908a7311a9387e3068439264d29ce388890891ab4a0c001871111a9299e29e9004949f18340fd49098a7a14ec80448e18006171446648d5a002233e29f90e0919b436c25690f4918f0c4c45fc6ab04f522f60f58345165122ee55c8a670432293a45cca511167089c55d48a98d621282453c6a3094103c607892b8826348d409848a58d5e4caa44fc0552609227614f9258912f0784915407f88de01fa44ac1cf2711224e34f930291230194990488f88d24db2446c06527e1222e3b39308910708c495848498aa24b0a123c231048d09061188240848b08c412241f583ba07d2104c1df0411099e119826684c308cc130449588d21252131c23304c51fd642487f49073227c41c487b913e2272435c89f10f520fe44f886a8fa720fc3e947bd912e1ef242fc89710bd21a645d8868902f22ec40b482b918e20aa3ddc8d50f750ffe46a83fe90cb2354432471b91c21c6a367c8e10d9d2136470884c905f238441747ff91721ffa438c8bf10e11ff645f87fc8faf233c3eb47b3919a1eca38dc8bd0e351b3e45986ce8c8722a4321485d914e190a2e9c8950ba5216e44785d290af22442e9484d9116174a41cc8930ba51eee44685d287ff20e41ff40078f76001a3d9c7b3000d1ef63de800690771e2c33f937c90171aa49ab47eb8c1a4c923f2c06527290dce23883728cdf08d49a142438cde090a3f1c47525fd1b5e23986d682c31de40b047dd85224b1a3dfc46f25751ee603b92928f6f11bc94f479b88de4ad23cbc077251904ce0f281328e531dec39442cd84720b3213dc23704f509e611b827889eb11cc27a41f983c207e20fdc1e103f508060f0820084b708d412d4259846a096212ac23504a9095e11a825684ef08dc13b448988de1222247c46f091d1b763be86dc8f2b1de43cb47938ef21e523c8c7790f25128623884a0866f08ec19b456d88ea15b2129c23504a5083e0f1820e842b078c10a420d83c6083238bc7790f351a3e21a9224891711bc245448788de121a246c07509191906356935a8a4f01d49d240b9847202e2240c071272d0d6603c927284d711bc94d40c78c1e490203fc5230915000e001848121b2031c03290b900fe0d6413593d5218909ae03f848121b2031c032826b21710d6624090d9018e01941ac90b88007120486c80c700ca42e403f8003038a09ac862449d82f6008a240c00300fe01a423890e7098e167424e447f81f6008a1d8c355083d0d6e035823705420c4413d407f86b6000c873807f00d641f4031830d21b10d6e00190e700fe01ac063830d8d620996263928080ff41f485c807f04ca439a13ec5d307fe09f4449426580060184063806d098e099400182b521d24f8a132c003276a000c03080c701e643c41c282330006074406384c700da0ad487480a9022640ec01280411f8e047c868820508ce05cc9b187b90fd501fe873907d2172431403f8061018e000c07993ba83ff1aa4940414580da49f2079c4c708e2166c1d840c7800601fc86c81ff018e12a487390d126ee43bc3b6876724f64312063d0e704ca43140ff80f3034e01fc86c84690006388c71081450c8240ec15a88b121a200dc9e990f10ece43cc87783eb07da0e5c1c8835b083e044c08693dd1f8e400c87681eb015a0c3419292cd059e43ac06387170fba1efc23f426583fe058c079807f21b21a440018e1f0eda1dac1ed83c721ce43bc0a2937721a209ac85c8265272a1a3c81d426b80fe1e4487341ff81e641f49f180f3034e4364001807f1c4200f4873826b094a12a4868846f26ee43bc24485c90eda182486282b521d24f14089801503fe0562135c00320fa03cc0d390d91c46388413590b904ca431415a87b721e24f141f583ed06560e6420f93dd21da1a9c3f2426b800641f407990d9046e09ac42d88bf022604343f18fc7200606c40568205218a03e417c854525fa43b2135d0d9270609ac86243518d02149a160c6170b8d0a9622d82c084fb227c41d426b8006204c87882a500d608dc07981a700fe43643488469092a4db42c0907d073609f413b86ab04d643b2079d0e701e64364001807f039a0d4425284a90d6e4344237937725d24aec877864d0d0212043b68767218a43c415a83eb0732202a409c06b054a126a1a8c0f30006073486c835121720994862864120fa1edc87882b507d60e6483e80031c420434801820d040a29a2405d07d000638840869003041a081452a47ed907e204a3f3c2b507d91ede03f8767264243bc140836107d9190600181cd007a01fc0348129271243bc3b390f1073e167c9514265828a01fc348828b04ca41f493392e484cb051400181cd00fe1a44034812904ca233445586b886a3000c07981cd007a) (ReplayFast.packedGroup 6 0x1e7a5bac53f20512a9e3448256952f14fc8e743938232043481491cf19560e4c8f34a7180821222523c2e904ad0e4e08690290726131c26b88cf9fee46ca45fc24522010e4e45f839320de046408991cf1fda233c8ab82b503a21b1c8f98a47035242ac9b488b1007e464429791010a060a1c6014a47a0de3fb40f58a71148e0a1c0fc9101087a10e44c2c03f04a5233e1c9906f02263fb40f588bf036e233c15580a12202291c1a081f908722a5a467c39320de06dc08988bf021a40a436391f3051626145388983011e02640e38b5116ea42aa45fcfc523ce129445f88cf0d8e47ca467c4a5095a12cc8d9919100da01049bb80a9240207443b69156917f0ae415a91f322ae12cc45f919087270434814803d23ce07347ff91b308e201b426380a90232044c14082b905420ad415591cf1fda47cc88e9157220201743358031154e12cc8c8937524024ba424483430c9a0e4c12288cf21552a9e7ff91b300da00f48f381cd098e02a415a915705424474190810d205243848fe90e70b3a42ac0d88aa69fff043481481191fef14f48e74fc58232473a7dec06d27dd386629e91b299574474805853f23f92a9e0b182a1056a0284052911d075e455c1bd8aa691ab4d5485548cfa43a1b6245fd3770eda4802438c151087218440fe4851894a12ec9e3919090631a4c14682628a6b1f2c3e492970e260914967826325ea10ac19f82bf089e0ffc41883888a5f14bc2ec853488ff04a423f933886370c6c45f4173a1da20f208ec11f035a05ca003c11d000d0b9620f82e50daa02d23edc32b06d115ce357827a88c7213c41e42c98592198205ac0b50599047608e806b00060a8446388cf023a01ac93a427da49e4b820f8c69f04f9047608e8007800e1294001900509b6134c8038fff02263ef441e8503109e21c42ab861b0f5e403208ec0030a7a001c08e84c909b6436a08ec0030a7a0472093c5012595047608e8007000623540f88463098e437470c907b0a72049c0898fc4824f081402e812688c7436c0368ff6823b001c00181130a7a04740f8d0b7098e42ea08ec8d508ce11dc23180691956131c86e8fc50ae602b401987db10a240e408e828b03e20684861803d073e225486a4cab9fee436a46ac8d5098e32aa46ad0db097e434a231c4a5038e071487a90bb207a431c3b6869300ba1dac87c90fb08c643dc2a282ff21b6098c25f871311aa434a13ec6770d81049e056883d0fb6212c4278127024a1f7c3ec80f9257a0bf417d81ed03de09f23edc46700ba08cc3ed50778c161e4281cc05d0466080c07b819d033e04741ba87bd1022099a800c405264d0e461c881a09ff7018436c4ff78a7e49dc35490f69b4f1aa493b4cab89a6433a470c6090a55235645593c690a308cc29e885108ce433a428c0ad00ba15cc29e90cf006620f442587130f664bd408e837503411f6e05680330fb520f601990b888c71c7436540078b32001a0f9c6712761001e41e900703e63fec231800710a24b6c80288d50b8e41fc5dd48d582ca344a428cffb056a3ff40d88ac4907b001c7e480030a7a171486d47ff88020eca3eac0410cf6122a231c4630d8e0ae4231463d8bc218d22b9c6930d3a4372231cfc9000e238219ec6a10d8908b61028a5c800f044c0034207865a04ca0a1c6a1275102be1988132800f069c0f98003000e41dc0e681d1045a3f2431e8da71f7a3ffc7fd8ff71ffa400405790070283028436340af80c607ac08f85030066437c85c8585109e21443ec87fd24de03240668143028214dc057842b0ae60cf42e9883d08c6081c115463d80063f2431e853d1f8918f600181f3000e41dc0e681a7045a3f243ff84671956016c05680330a0614f481c907d023e03243ea87d90f66213c31e92d88fff14f486747dba1e642e2116c22d21a2387446a422d9f9241e429e90cf1f8a41f40198503015a081406487db0ffe154c1165079a0f6129c83c5077a0ee401286fc0330d2242e486cd38d092940ee2f08630a0170a8403588c6995714f483d48bd90e2213a003c041000e22f47de8cab039a07449bb8ff71ffa402c1b781eb068a2ca40fd8611091132ae80288bd800e01040018fc920ee07340e893770a7a22f25a8c20f0bbe2d4245ec36f1f8a430c81c90e3207622f41a281fb0c2232aa83fc617041d41f67e281eb207141de0018fc90a7a436a81ed0c721ea0a2c85d4fc980da4a0a70ec06d114d2d46106820f081610342f08133250d233e29e88ce800f001c0208a678cf64f7a003c1f30006299c036806b000e4362533ca67200e40140e893771ffa1db48054a6796a207cc0019283000e231c53384ad119d299e29e90dc919b13c405e402f9c3638742f84007919a074486f81cd034e299c23484ad00be41fc7e490bd207a0dec08f8205015a00bc119817326a2001a7e3c45b248d2d460018b51092214f486c4b5180060ad49418a67919a437486f93770eda438a484c20520ed0b0628192d883e743c47e3800d03e6000c03481a1033a117445392110582299a46ad001094e3ffa0f9cfc700820034034800311aa41f487790f1033a068422e81f3091a0e6c5a89001118e24225a8c53d21ba43943b590c283e7080c01e803b0082009400181f11f7a3ffc7fb8503242217542f081eb03f614b45a841f18a7a14e486e8e191f8a433c81c90b7015a)) (q (ReplayFast.packedGroup 6 0x22042c4528d808e1222938c4bb27bd499e344804d091d47f634884b1005619ac7834b75a66e0a92428c02d0111145e152831309871c4415242f38cae191c3a142a5898647cc8fe82a50a2e2144880866b0d1a1ae417990ab0a2e2dd47f691fd098647cc34682a507263ecc457936b24f640a4037927107263ecc1528b751fda145c9335287804e021a93dc02700a6021a937c12906ba05722cbc6890b2d47ae26593de90a3479c937936b115e145c8fe84c323e61a3415293c70d7247ac8c88663239e013429d885123650a6e14d93f4a4df0bcc855851716ea3fb48fe84c323e61a3415283931f6649bc028927180ae016488e91b324e2473c0b9919123ce167425d88a8a4e31ac43cb91e6a4df145c1c98fb316ea3fb401382a5010d0bce28b83931f662dd47f68027054a0154937927122020e4c7d980550a2e2dd47f691fd098647cc34682a50f964dac93488af05e6473c29d9251107a46cc3319191009a479c428c85127bd0bce17991e6a4e70134154835f04b147ae28b91fd098647cc34682a50d724f1c33191910b2f132c8f542f38f921c4c1c98fb300aa145c5ba8fed054a47f408890290a8a0bcc8d9911d0b2e130493e527187263ecc02a851716ea3fb48fe84c323e60a943359250a4df06bc0445267804e4966457936b010d4946013868d1e0f4e440434517898647cc78390ab24a244043358516a4a30e4c7d984a5098647cc25b9191248f1a248f5c04d27bd3c1e26191f307263ecc25c91cf096246cc3dc91e68a2f2dd47f683931f66009c15280550a2e147e0d780828a2f0e4c7d984c323e612dc8c891e7096246cc25c91cf094a2dd47f68027054a3c1c78287cb0f924a5c38982450b2e491c28f85930a2e4a04322864f23d5147e28f84870f7e1a1483783492401165e26191f323fa0e4c7d9807900e6165a923c3931f66130c8f984b1236612949414597a23a490481445938b2e164c2f8524185fe20c2915c1ab011143ce33d84cd21e543ee0259374a1e7011c03f4857a7624b642fe85650a2314444348856a1cb0ac433e90c786ba096246ac343218d130e15291fd07263ecc8728b751fda009c26182b70546455c88e869721f6129446a902905fe098c408936b010615140d991b32156436e03b928e91ab12941c98fb321e646cc03988a721b616048e784b52322479c9c093a311aa41ba879c3931f6612bc87950fb89860a8c88e83931f662dd47f6802721ca43ea912c67525b143ee8fe8697054a0e4c7d980870f921c4c3848262a1b71a8c86d42f38d2e009c17950c78ce60912261c6c7218e440426184a507263ecc5ba8fed004e439415291fd010e1f2c93482c121f64642160c6750581431e8fe92250d4646cc29d90c7239d130e8e784c32366431e86391fca44b19f436050fb897a14ec8d950f9899a1b0a879c111239d43c627786dca1df1a8c36150ed90aa1f4c04350e7804e020a872c3931f66015c029911d090240a25bac11716ea473a871c67b21c313443624b75a3fa04245ba43578d2e015c179c2ff010e4c0413142a5a3fa0a9417991f300120d5c8d990e10a76473a870c357218e46ca86ec4d50d8d436e2618372a1ab1a8c26286c4a1a70e4c7d981ab2156433e9d191e686af435494742f3804a00241c98fb3052644040268049232241bc17990cf23650bce33483931f6612dc1499101052a455c146911d05023c1c78290d327ea1ac481490ab113a014c0d582e706ae021412a87cb0d0e49a49dc9200854b0a048fe83931f663c1c78282f31fda0a9486d910121ba47cc1468295096244748ab90e12365437614084a50d8d436e1c98fb3094a0a4c14291f3223a1a9486191b300f24a3a861c3931f6612bc25591cf1fef30bc8c842a587263ecc7fb90c323e60a948808285051e44748ab8527035e42aa152c28107263ecc7838f050cfa096412b843721b642ac152911d0512455c16f90dc854b01d415250dda1b642ac0d38f071e0a0d3c20f839707d5436e1c98fb3036606ac8ab835d20dd430e1c98fb305023c1c782828d052a0a4c88e91572202436c03c80712185436e86e889d0c8a096412b834f05be4a1420f839504ed3fde1c98fb3004e0a047838f05219e46cc86d902900a602143e587d71fee47cc1468295052644748ab910121c301e4358889d21bb0b9c1ab82529fef0e4c7d980ad21ba4404142911d00f214fc7fb50dd8d460e4c7d98027050219f412b82cf019613dc86e91910a06473c26186c2a1bb12f424550db87263ecc14090d323e6120488e8285220219f435186c521ab13148f350d380e60a041c98fb3051a447418890d18d6209ea867c53b239e431e2a2811120512a5e16f841e85e70e4c7d982f322020a1488e829323e6120481491fd022e2a5a861d1b30a8a40a2179c28107263ecc863915705e6447414690c2a18f0a041c98fb3052a430e8f982e900b50bce1408f071e0a0bcc17482570e8a1914323834f113a4a140098279059a0e5420f42f386ae0bca85cc06b015142de96c925b0d7141f6030837b25e941ee43b885aa0f31a1c12c503d8656116c1d650398baa16ba806c6452501401e071852ea00b05fc099405b8cfa095a002c05b0fbe4f2c00280f89fff177c3184ff7a522473a179c2f304a53f1629191ce854b1a9433e885304f60964152825699571a2412c479fa662) (q (ReplayFast.packedGroup 6 0xd1e2eb8130866f01bc909431b8d3a098a152c12b066d08b6037939b034907ce335802b0f961f2494b871311060914418842b057e07ca07ac0f5054a0c6426141f38d26015c41892f50652113c1ff8823060905e603981fe824715d40f9412180e20c6a07ac3931f66145c88e80f502420a141a380492201048607a81230242073c8f3412182460e041c98fb32052014c0909191005a021c3e487130a2e44740bc92f506ea08b48f9866907ce048c1c083931f6640a40298121232200b404387cb252e03d419c835d117d08b628b911d07263ecc8148053070204848c8802d010e1f24389817925ea0dd409187cb252e03d495182b722020fa433a8339048905e6091838107263ecc81480530242464401680870f964a5c07a8517223a18ec34991f325464404122833902f20adc1f4417987263ecc0909191005a0e048148053010e048c28b911d0d2647cc34587c90e260dd413082f9056e2dd4360412387020e4c7d9902900a604848c8802d010e1f243898517223a05e41ba83af25ea1f9409141798a6a05e411686cf24221b3c07a812907020e4c7d9902900a604848c8802d010e1f243898517223a0a9430c81a100ee46cc34e871b04c508b607a851f02f3455c1c083931f6640a40298121232200b404387c927961c4c28b911d215622341bd86990db246cc34591f302f2455c28b911d21560dec1c98fb3036614d4814820d045914d68ab838107263ecc81480530242464401680870f921c4c28b911d054a14d4855837b04c21c6e17c87108a6b14d438d86cf08be130a38dc2a508b61c4229ad15707020e4c7d9902900a604848c8802d010e1f249e587130a2e447429a90ab111a0dec34c86d923661a2c8f98179834e08140eb8179098a16049ab47038cae1d0a367c0f502520e041c98fb32052014c0909191005a021c3e492d50a2e44740cd819f00ee16048d9869d092914d607a851f8386479a1c0c2a507263ecc0909191096e47cc34f84ab2366129425a91cf26ae16048f393a32156145c88e902900a60e043e493cb035e08140bc837b22ae133615b90dc870304848c883931f6612ac8d991e7096e47cc9d190ab005a40a4029851e824303d428b911d07263ecc81480531e06012c0908fed068e479c9c091f30702440401584bd010e129425c8fc50f7d12f6335802b0d26014c3e587c9252e1c4c441824510624bd4194842b05f60bf43e7881905b50e0607a804b23ce04847f690290d12499c9388523119d0d1e07a8517223a0e4c7d9828505120a34880915721ca47ca090d1e7024247cc07a804b068e4dd490086670a2e447434983931f660a3481480ad00a60a949ef84890c8a191c34484f722020e04406931b04c50e061c98fb3004e1f5c94b80c911aa09140f491570672073c0ad4347a052479c26584bb119d0d1605f811a824340a409084cd0701048607a867b00964f7a07ac517223a0e4c7d9902900a641bc01480f522ae0a240dc808301e242ac090869d02471a4c8d990cf23e5048681483931f66014c28b911d20de00a407a9157051206e404180f121561f2c94e834723e604848c88123239e14f486791b2828f011412b4123854a1a7c1c98fb3037200a408b8fed03d6048c90086790d7e13548f341238aea0d140a34121a0de145c88e83931f6600a481480f522ae0a2402981b901060d1c8f98123220219ec152869f02423862091c67b054a1a7c15681230d860e0625e91ce868f145c88e80f522ae0e4c7d9902900a641bc01482890372020c3e592970fba44041c09191009a1a2409191cf0a7a0d1c8d9438181ea455c1c98fb320de00a428b911d051240a402981b901064dac45784b7278d03c63e493cb0e261f2c119907d06f6047c31f826101e204721a3d27123cd048e344804d23d6479a090c7cb252e0e4c7d98029054a0d043ee824523e619d434f8ff681eb41bc8f3853523e6145c88e869307263ecc14683b5005208cc8148053054a1c0c86180870f961f2493492970e264f2c41892f505f60bf41ba80f52366434c8e781210702048c8c884bb068e198c3358667220249cc9004347876a0d1c367833906920f9415491008d9f0e4c7d98029048a491c880434787263ecc0148f0324021dc434288c127be1f3c0269101068e0912091c4670cd24ec496c85750ade13e43b888c10d9e1c6c3da4121a05214d48f983931f6600a40298517223a0a3486180870f921c4c4188233076a1a4c97a82fd01ea46cc15286a9215601dc2ce927681eb00a402980870f924b543e58469092a03d495c811f024604841c488350b19434e15283931f661aa4260879726ae42ac2c0811f03564d9a861c3931f6600a402982a5094a12e425891cf23661aa43cb93572156160408f81ab01061f249e593668a6b0e4c7d990f921a646cc28b911d254e440414282a50d3e00a48148053056e430c29a8086a1f3145c88e83931f664a9c8808285005240a402990f9273a022287cc2b70a6b0a943e487130f96145c88e83931f664a9c88082850d3e0ed401482332052014c78192ad236611a434e853d04c6473c17c80f50e1e4ae4323811f21f214d433a9190a55b479c26286c6a54f0a9433e82b125c14a8e02490e48e431c8419b4e19a39e1afc25ec4bd1c3100161028004a53f01d41cd8852a5370124343836704b14a4e2a88ad8a51f) (ReplayFast.packedGroup 6 0x3a126a8cd5b096635428fec05923f9500e02c8494a80307940f08158a7fb0e743ae53f9840a28ea9fbc1e503c616740ce53f58d02132c9f8c52109154e1e0f281e7270d4fbe0f18144a7d301540d58082a7cf142425b92d8a7cb4dac04550eda1da4b629afc39b26bd4f8e2cd83ac87071e941c18302a7c30d7c12a53dda4ba010c7fe4195831e065401153d983ba17ec3dd4ceb86ce33aa9eac7390e7619829e4c45d0c32065c10853b38ca219143a153ab89ce137c3519276a72f11740c1820ca6db18640c2820e910b151c3e18884a6c718640c28210a337115c1f9c709242d0b7622e819304190b6616e83f305b13e5e8b88f970956466a968c91d044223da48cc8f30442246293cc4b509663eba939d17b1f0a12e48c650fd8bfe1cdc3c492eb246505160a292d084d309a41f648c988821e520a2cbbb028a232285fc61326c53ff630993c8919323246744f55884a4db268dcf5521fa0a3485f4d158cfe49e437c4ceb8d0e096a671c6131a3531162e884f90af12ac621c93968a2b17dc8f58514828b2eec9ea8144868b0d140fa4145828a33a2530c565109905160a28b5493eb008c32d84f4828b2eec2258ce31a1a05143a68c46828b2eec22581450f4227d447549f78312075a4facce31213108c1e688a2828b242453087470e9e344c669818b0b62075c0a283ae921334345588bbb0896338c2dc8c470e8e1d343a78cd1188a2eec2dc8423079a4f5c3068a61156224249d98d14921327d44fb925d2792053c0a481c3019e0ebc011807104da094c603823f12123ff2623c7a12156311a671d3d71961311e1e6927296871d349184b09a7564eea530cbbb188e4f5c58483df0672298410c8ceb19863cec47188d319c61a3a530cbbb08b20ed45588b4314c23cec91d921aa7af18349164b09988e0ce41da8bbb1562182c68d845927aa2d0c5848a61084a4ab29eac21919d14f4e47287a09a3705449e44c4797762ac46238d1aa79f038492e53ad8e9a159427485fd20521e82623cce904324eb45aa86df0896182c22093c90e2e04d43958cb1076a108c232884310520d2c1948c47069a334c1f08c0aa75b4eb467453c9888207f29d6c2191962108c22583b508ca2104421920d10361e843a78cd316aa311c1f0925d181602fc9d64d1b99d20ed455881a32766346a9e2c46524161e829d9cbbb0896119442188d327654efe07081faa7771ea431953b98c0e2dd29dac6150b7218c29d9d0f91a194ebe4178826a42b1c2490a87a4a75b08fc16e4fef818a3fba9d5c5d70b5d4e1622c875727094e960388276a73f190445483aaa043428c1029020a73b4cbc46b539b88b21e8a1a6c42b047e0f441a6539782a207e29cac68304ad4e362188e1d0e6e1fd446e9366a7171d349c4c77121561e829c2c1710f4a483c10447f781ee1fda9c1c07504ed4dfe34182548603097c180537d8d0e1a0c38b536f8e2247da9b6c2bf05b54d9e37186030f114d8e220926aa6c3180c28a535b88ca4d661fb834aa6ab04d42bc534b81420f8c0ec524b8e9a492c3c253498e0245729a1c5c52673185431a53378cae1bea998c4651082483495848cb8f8a232a997c8770af54cae139933a95632ac45dd53218e9a4c6e22687a0a6130f2496f530591821dd2981c8870b192ac65588ce8a5ff10f406f81f90292053c36c85d9011e008c99192fd821a02f297bc5650e9a15ec46f87a0a5e7116495852e580ee075a971c55d0c1218c296dc0db01a2008a558c21915622d52966c32b06d94b262ae80e30dea47ca963c5e10a6132be27c8576981314b4561c68127bd2ac65588b2915852d4e3e2887c958710f4110844b04322d4c561932724ba07e42f98d1902a2342c6578737247a0f241918c08a47b10a491e8784a58717fc3b888cf0f094af6232922f0f0d4ab690d8f3a87131d5c1c4932f0f41338e3988ce2a42710f490947f788a205c43a98209071220cc3fb4f0382be075259ad20d1e052ca621e92ac94c3298459a83df165123261108d1690d721ac46452bb908e232a95ad23d15cd4ac63a687a0a55b183436c52a781ee082294ec0df24b949ce39a8770870f097c1c3521381be07e25a9c0df16a5480630a85b90c6547ce81d8530a3d7236c673c87b0c3d2ac60d3821d043e2ac25d8c3c70e9e3cec39890c295cf17fc92b4ab194c22ac43068ce695632ac436c8a60956310f4530cae71562088c10c8a6095632ac410b8bb0a3cf185c91151cfa6920b5a3cfc75706521e7a70cc45f1c3146ce3569356a32313a42a451578e121e8a88ec74d2495440632786be8a931e8c4378548a1f317fc3988784a1cb1c2459150d38dc62dba867d2490f09430e3b890ab8f822392841d2491e7541be41f88e8a05320e44744ff790ee15da381c67f0e061bea7f6c7090f493f1624987570aca16227d9c7351a613d763ab87a09e7f483479dc4531e071d3c3d04e1d885617f4062813f03e938660818a7296eb114c3a7924b24ad233e3e088d6917f2df435b8bba910f221c47448838d5a127a418c68704a9208e46b87c10eed1f7680d820521391c6e27a85f08db3037c99346cf8092094a31dcb8d018a2bba29ac55f0d8d147e33e82548a2f183499344c380ee4a0a030c4c300c201940318f3a80c3130c7ae80611e7d130e02a805700b2420a1c9c67d007e095a1c0c4c91c39))))) (q (q (q (ReplayFast.packedGroup 6 0x191c9388ed6815702c476380ab0232359a055c59902c60304077807d00f615bc7498125015650b2092c5991c9608cc2b78e93018201440588ec703b6101c0f085dd03c6045c6ca81af040a02b4041895d15ba1f2c3e481ed03d607bc95c81691bca049417e82fb21f61f3c38b88d10f0e2dfa2ccd3ef0ade3a4c060807900d63ac46b384b11dce3b5c33d86a5054643822b7c1e3028a0304004801901623b1c207841504c2359c25b84ab1dce3ac476b86a309fe01dc26692211cde0ea477f87690d7e3c143249288897b1a6c44f42618162046476340c184c236540608ee701623b1c0f281e703c604640888d671b7e200c0a280ad00a612c425b8eb11d263b5c9508e290cd60a4ca17804b1bca06d40f580830f961f5c94b80c9048a13dc1a48eff05631a14a0542618162045c76340cda43a4b3a060c0b11d8e078c94881191d62359c06080cd0546392c0588ec725223ac40f1814504c216646b3426180ca02c476381e503ce200c2558ed71d264e0426692a10cf607ce71482851bca101c20a8e6f06d206e404187cb0f924a5c38988d5263a3bfc3b18f04819b02c476390dd1dad03068798e9309560512058c1f31b7e50d405880c11b2a011c06684bf00da50ba066c0c11b2a02c4023846f03e636fc0668e2903b6359c015805304c20ac427f8e4b0ade021c25e924d1dcd15be05880c11b2a011c1308d6709723b9c76b867b24e109860f9826089ff07940f3823700f2008a058c1f31b7e50d40668e291d2619d401c84670a9a17742f7852b03e636fc11880c11b2a076c0f081e70226359c25a80530562021c0b687cb059e49a494b80ed244a4ec4122804309fe13e42158de50ade04dc95c80b105b6213440c42b185020334714828505260a3c7258ee7287239ba0b6c675007203c697d92ce819b03046ca854d0bde07940f085dd03ce011406680f11d6205b4703806f0a7a36fa0b6c0f102da03046ca816303e6044c03d41f3818204246ca40f180ee01b46b38051018236542a681f31c0e03c40b68e4b055a3b9c3498699055239ba078c16d1c9618fc02887d51ace12bc25c84b50f663ac47738e931dae381c03993811b7e379401488f905020ac49f480f11cdd23e633e90d48fab18fc25280c11b2a01140368eb1095a129c7738e930566016c07187d48c7f03046ca8045046a07940f392a1004611c474984a71d6105b60b6807100f20986a1a8dbe83e70ba402285ef03c217740f380ed154e14aa0b6c0c11b2a079c02281e10a9a17742f781e5019b4a8429582e901d9030631f8dbf019a0304a138e4a819b07cc47c8d670a9a17bc2ee80bf0a62129425a826b1d25030647c8d6700ae09740f9863f1b7e03041408289285a39bc33e80cd00e63ac429d8260819b07cc9518de50cfa23e46b3802703ca079c9508e930a0607ac0da80850f9649a43eb8123019a3bfc16793e0818307cc11a88f91ace18fc6df854d0bde177405f853103ca07840f392511dce030495082ad1d26140c4c38af700460124a1d40c1804e015c04387c925aa1c4c3e5825d046617bc2ee80bf0a6207840f1807300de3ac4703941b08d21a743f28495056205c40b68b7715ba030495c525191f2359c0138057010e1f2c93481f30a9a17bc2ee80bf0a6220f49338e9283e723e46b380270c7e076c71494311dce12e4149866b287e392c02b925103e6021aa1fc63f287b36fca13c311284d50c671494311d2650f42a685ef0bba02fc29884a50f3550f60f1814509a23b5aa18c8f91ace009c31f8dbf096a0b0442a84810fa6392c02b9405850a021a47cc63f021a36fa3efc1e503ce501231fc1e503ce18fc6b387df1c9614fc29e8efb1d6211c4354806d25021324773809d004608d47149431014a0a1c47c47df8c7e359c80587dea87707ac6f254398a4e1a942f285eb00f2126c9409277098a16baa1bc075073609daa1ac53d1d611f7e29f8efa8f6712bc25c8eb11dce4e8c76b463f80fa03bc05f854d023509869708efa82d308cc3ef871304c6098407c863f02d21ecaa19c5bd0b724d5aa18c099014650be9c39280a85b392c1468ee6a85700240824d5183c6358c6a88144917b22f496c54298cca0a3435c542783ce078c5bdc07102092bf65ff8afd04322deaa12cec3051a38faa0ac607086a1e1a968ce4705fe3baa6d9cdbb095a36ca4b3d423283d24e60f281e703c6051404e80a3004624660f081e3123224e447682291295246648c8903042e259a48cc2231231256e0f1895b282a088c96850d180f24342a11c53f0a7a3ad2a10ce2b05263baaa0fc5ef0bca17742f58db71b8614ec6d9541d87660faaa0dce4b1c0e3ac47378ec70d3a12bc34c4ea98cee1b0a745ce8b1da612a475453f18c96193401144cf8d02010426793f09b07360c72d81eb06ba374aa0cc6590c96156c37d5417895a12cc73f541592b6078c4b590fd843627924adc1e103c624bc4a78221127924c609e90fc91f307840f1895b11f2085c498541383ca079c2378041004550462538e8ea80b08d401f8022900707940f3940525425022120c8030481503e19e85aea81b07940f0804906ba073c0ab540b8996121aa04c027005a360aa03cc3b160e086c5c251018cee440437d429d8d4a0a72a02c02b004e35f2742c4a5095607fc7564ceb809233aa14ec29d0d8135466a884b70972) (ReplayFast.packedGroup 6 0x384a0f9ce6b051a38ca0f6c5451ad506766a382871a890496140840f082a0ed414a82891c8e1ac49f680790f2e4f8c25040c1852a0a2472340ab85220a546a240939ac60a3c713403b8502078c060819d01260514055823700d6504c058803b0d6204640f9403b850200ec055806b0126078c0a280b1024a402c1ad885303da1adc0ed41f383e60a44a0b800283e715bc76141ed80d6103c20a82fd24e9049611b806b282649f474540b18d4a3aa2055c093033a0a04060803b01561b1c0584093833a0a04060803b0bca177409280ab016213640494125861a01ac252819d0502030409285e50bba04640f641db9b763ab42a28eea805f17bc2f285dd0bd600bc6d485451c550496805942700d6129409284d709b616dc003896705223b0a0cec03b0502078c0ed900b1ce607cc0ce8145061a397c08c853b1cc50c36238809d09fd067603582372826103c20a819d27da49d473382fd8b3a4f8a17ac5451b5907ce80586770d4a12043618dad09b21324a118e6283b700ec0ed810d1b59076e01d8281018202ac73586770bca177408c81db1126024e252809309b607b6318812483b7398c29f8e72833b39ac72f84a91cb5066e34182f504ad04960f08939024a05a60b482190442253a0b4d0fd127904960f081e3018725ac497822712f102c671382831c8d02ae05582910516384a055ce15050e38ca01dc2810bca17ac0f1803b03a2071405880ab046e126ca0985af2782028c45481ec815700ec0e281d1050217942f580c3015619dc264940f070102ae05880c308e21f7c01d81d10155030e08680b100760a0406186770d8e027c9c386c0818700ec0e882810186027c04880aa818700ec0e285e50bd607442d680b103ca079c0f181451d16133c9508125000d02c6047803b80760a040f281e30182030c6fa8069033a066c1cf839b0226384c6be80b11c4e0464001816927ee38920b4c5810bde17942ee85eb005e16ac25680651162437c70b40c3818600ec140806700d601b40348da51bee37fc1438e0303e2151470440c3850200ec2f285eb0162076c0f982fd073e0e6c18685ab1162030c2db84a512b624e2061c1e3028a046406181690adf5044756430d80760a0405881db03e60bf41cd93f702490bf614085e50bd6380c1438df7093616d418685ae83e70a040f285e50bd6078c0cd8e03050e37dc24d93ed0b69076e0f281e3033a380c1438df724ea08dca098dfd201638240f18dff095205140f9835b03b507ce04e938683b715146d240b183ca103c20a81e30cee4acc058819d0d820fac35283b2818300fc04840b18d8e17942f584c909b616aa01dc2810182076c323864f0da20464004803b007a01040f1809d028a1b0c08692811d16507c0f9942301610bee33b86fa816306a40f081e31b1202c46db42798cee43ba0f9cdd31bb6129c2598dd71bc219dc86a41db8182002401d803d007e010414085ef0bca177408c809d0a5a076c32286f704f21e2c31a86c707d617240f9849b015507ce0b1840f082a078c0f94279880e105498541f387661ac40f6ce8b0289076e060803d007e0a04203841503b619fc98540ab8156390a0edc407082a1bdc985800f00224f541f640c1850217bc2ee8119018204340ed80a9022607b40f9852d04c21bec18f828101524e1c0f9827b04f207b413085ef0bba14b437b80a9094a079420381e10bca10541f689390c6a1e2c0ac837084f317942ee84712682256ca0f86312846136c061800284c307940f393f083e717942ee84d3282618c448c41ef880e177437e86fb0cfe1e520f6c1e503ce196432d802283b701b4035810d0182046414085ef0bca17742f581e301261b1c0ed8003005e389c256814483b7078c06181451b6605a429e8eac82d30a1c2568e3a824b3b4c1438e42818738fc1438ec281830a0404840b183d64fe2055ce25050e3b4a048c2eb272901fe03f80b11d8e04940488e93015638a433a80390462119c03f84a501623b1c0ed80c11d6201640b487cb0f9249a494b92d527624b642fe8ed709aa3b9c3488293092a05b412284e90aca1cd4426885710e6030c2bd8137257105a60608eb100b2024474980ab1c5200e403f84a501623b1c043828f052639bc77384cd1dad030603f80b101823b1a055c07f01563b9c0588ec709aa3b5a055c0b11d8e01fc05581259ace135c76b40ab80fe02c476380ab1d6203062608ed68157024403e86b500fe124427180ab050250b414a8e6f281a37940608efb0a8a50f2060c0911d26231c355831300ea09e45608e0706ea03d408f81ab26f102ae34880911d2619a403f84a5015603049c8927a818302c476381111b7d02ae0588ec71b2a02ac0858dbe81570244749807f094a02c40ed8059005a021c3e587c90a8649a496a8857280502460588ec700fe132c76b407f818200242b78e9327de01fc6df807300ce3ac46b384b114ce3b9a03fc5991c964fbc2b78e930182014400480b11d8e01fc703806900ee359c75884b11dce3b5c879867b27024e4c6ca8027012213340f94091a70219ec2038415055a0964266836c80ff15bc74980c1001202c4763809104c2359c01580271c523654344807e812302c476381170182014405582810122359c0d780830f9216640b180ef00f6392c2b78e9300123654056832102d20bfc77d86a90e1e)) (q (ReplayFast.packedGroup 6 0x1e1a5bbc73125852bde03a827a95831cf41b64aa7a4ca1b9a54bc14d02aa008a533c73d06dd291e1ec83c3155927d62ba90ea92f311242258b9692cf02fc7aa42c98826101420c82c892bb052c0114729865e1ca24adc36b06da012412b4939865a008a498c283023d2466469878891f30b1c18e42c9a4860b2420f48c9808a016a454c6490c8a1d8244fc7e906e10d3e21b834f152d223e023848e910b006c0d0485780d609da1fec3fd060520fe16290f0903f117420f481988be0c72401c045148d1fa620982f68fbf20fc40f47d5887207f21a3c5e7068d1ece34994288f2f1734622478388e627d23b1c60b259105ce259817283db19cc0f64721885e24c236cc29323f90b0602b9240806300c41604391825e0e42368c4531eb902c615180b08637019418d46c380ee4fda355c68727c1048e01b81228d3310cc9b3466f887a1b62323c04b24e118fe23892948c77018c44745d388521e0a1aad1490ece1dac8a342fd86aa0bf217ac68505e916660268aa68727184c46442b385660e4a2bdc079115115be026866e89ff11643d044d981be2ac226bcd8f1b1a17c21fbc4e90bfa174a1c6c18308ba0ea21c5d21102890e0621490f886b7184499341618dea05821a8c03f05560242189c38d07ee0e2a186c565110a162a17ec12b0e410bd6025848e853b19fc97342618c5a1e9a0f7c27f0642214a0f6c349048906762ba834917cd066e0378104823f19d401c811e82ef16d431a85c68033006498c411fa5b2201c96740c1844e088451d40ab84362912049c66925b10236022819a80770134048402f80760a042f785dd011a00bc049868301220bac022804d0a5a05dc0609427015503060608d631a8e0a2c6a540ab811a024c1408091001200bc01d88c7015607bc0ce811f1cc60a54761419d9ce60a54775411f8a7e36ec14a8dac81571a0c14e4093805e00ec140811f0126352c055819d1ac5024e140803b005e047c049819d0619024e140803b005e047c049819d8cee1c1a08fc35b1a8a351c1418d4a805f0a0408f80090122023401d802f05e2067433b92b30d8e1b0435282f5081e10543d7811b0b7a01bca0e419d805e0bc4140811f00120244046803b03da0672017c281023e0024048808d007609840ce807900e20c4c01789671ab509861308281011a17bc20c840f0bba19dc0f886c70d821344352852d02120c7419242f59aea38bc1428e5684c30a0408f80090122023401d81e103ce03b40f6819d03e719dc0bb41ed80e2046a08fc08d00760a040f2840f082a079c0f6811f01220bac02292a103e605dc37d864f0236509c130928124ee16ec2ce859b283909860f184e11aa2509413084af02890986756828d1c7505de3f482fa823f07b4046803b0502079c0f1811f0d8e1b04268864f270e07cc37d831f05e20496082811a823f023401d8281033a047c13d90d1270e00ec0ce94270236049402384e0823f023401d819d284e07b418f811f0c9e4e1c37d80dd0235047e140803b033a0234a138407082a047c08d87af0f521e2c09285bd0b6e0fb493b837109c2012ca00412580760d44092411f807606740469427046e07940f3811f08de008c023811a823f00ec0ce8237011a07940f3811f004611c42708124823f00ec0ce828110a60dd494f831f05f2231c046942703da101c2ee802503e61bec37e86570f2a4f4409284a509c249dc2c081ef09b2373402a80850f924f2c0028177023e368a0f7cd5b1a7a14fc6b541ed811a00ec14086450c8e1a0433b868304c207cc0ce827b03da0c7c0f7419d85fa06746b141f38bde177406e852c83db049427087af0b6e49da0edc043023504962b78d50811b0a040f684ff024a13542ad855f011a0bf40ed86450c8e09ec18f87af03dd076e27f8281024a13540f6808d05fa00ec049830d0abe156c2658117080e17740f9831f04f61944327938703b61bda0f9c4ff024a13540f6808d05fa00ec049830d046e157c2ad84cb022e079420385dd03ce506437d86fd0046195c0edc04f27a207ca046c1250abe156c26084d503da044414084070bba1a0c175808d0dfa076c9f081f38f5e1e520edc1f3052a076a0f9ce5f05ea39ca092c4ff03da044408b828103e61a0c04882eb00924374140825503ce079495081e103c605140408125051a0a5425b84b11c6e396c6c18e7f27da0f7c528412583c605140f381e525420a0420c81e1081e3a3c6c88de11b763a1425581eb1d5a049473593e126f63bbc968831d0aea2c7a0f9c4ff03da0444140838105fa231ca1084d71b764dec2a281f28adf078c0a2856f052612dc70b456f83c6051417e8e8f26f612ac0f9438183da0a041c044ff83da0a04004809127ea13fc2b78381899a0e022b7c1e305fa01e40a281f3095612c474744ff83da0a0400480910222135426082fd03e60c4ca1085451b760a4c6d443138d560c4c9a044d99c060a4c6fa41f39d5a0a4c70d41ed822200ec69e81f31ac61364260855b1aae13fc6a282871a8e15bc18981ec8adf00ec6ab85451ad61aac9a044ff80761a0c175808d03d9136601d81f31ac6135e0f184c98d6e051224dc63b178107ce14090dc818303040f9438181620d6e1ad828f0512384a1adce33050a3852017c02f0526076a186ce6b05263852049c29501250bf617e8e47050a389a17ec28d0526) (q (ReplayFast.packedGroup 6 0x17c2373c6cd05a61b9a9fbc35d0e894fd61088144a7d700b433693b09cdf0d7c737507580d200f49f54fa79f4e06e48354da39b460a241418f5886830d041a19074a7e3038429753ef855a23229f4c02b28094f86174859891930ba446453118d3a4c42123c039048d398e62886e31a39359e5658a7d018a2942462c0151cc513f64628d6687eb1cc43018565257e226444d887511a615dc3c2878107ea13f442653d1892616229e5c3b708c94f063519356a75f108c1e690e0a73f186c9cec7af02c14e46573873727394e1e22c82088b1f1d342c7537f84a60954004864510a543ae22890ea83db00d40f6479f88a61e7a23fc06f08fd4de603b939e988f1134623536788a63172998c59d09414cae7be84b31f4143ee1b590fb06d14c6612790ba972f10a45cb530b802600240764ac182962b024acc9430e62256297dc461083d128603b84a0911f1ac433045298a52223a246c48d0b554b9e16586dc913f227c244527ba4ea3df493d8fa0a5a3191425052c988761c5a963c40b24214b0e3098716a573418c0f58fe0a54312dc8b7481f83c6207a94ad24705d214ba54bca9703f94a4623a865d0ca61d742da5275a4ea45f425591a2a4fb49d47be927b89523e2293ac4b1096e458a938c5f70bea33b2802c5f70bea31ea560c569200915ae2b58ac0a4cb09ac24387bf0d0a0dba92bc6790cfa0daa928c32d09112ab621d8aac99f717e42fa8cfaa49b012c1b752418da2331a917c5fb0bee17d45ab489f809a227a6d6c74f167528062fb85f514010cbe21d93d50e2d0cb621c8155008e07e2125c32d082e0cbc6d6404f8496013a912c0dd00454016196900481830304110822715b935166a29138818303045b9495d8086257290ed199237e12c47ca510585ea0daa060c21b15e902ae06080ab0182297c1128ae4818308a406040ab843e02aa879c681090d223e340888ea17b00f44ae80a896e343cc1eb83c316e142ee0a9804ea16b14246204f53884e10942148b149e9b07541ae81d69c073d4c7b68f4d050e0a4c7014f6d9ea60a541458e029e9b3d3414690b49ea73d4c7b68283051e380a7b6d105050a3db27a9d0c9217a0a247a94f51a43a3d4414382931ebd3d467a8828d2175487687a8fa1050a4452907c6850e79227e21b80470096227a8fec32d029604ca8a4c5f90bee33ca8a3c43903c224e69218939083d43f632886450e7936fe11a823b1b7d0d6e070835a9b7f197c3268dbea1e72dcc1e28ba4a1e317e42fb85f51a3d1c761b6871d158338ac56047878bf210a41c0878714f61b8c564488580262212877c0150012057a875c171041143862269330a1bf1974325874286974ebc1a550d59f9e07ac823458d8b1a495a697c3291dd532fe343873e996f32dc6978cbe996f1ccc65b4c978d06096a5ffc56f04b61a0c2954bf3992e2fcc5f483b717fd20c6072814f03f10ff6418937f0f210e1e12f83c507fa0e1a83cc74f17e53e1e07793969b1b363423240e78c22053c0734f67a4361b427aec429076e2b9c7add22f25bd3d2e85587749e0b05c41c44cb78e6232da77fc0bf24b93bee211834a81cf039c0fd4eef88521e1a391c6ad0e453bae15f842b07fd3b9e7fe93dd02b9396e69b8e5b18a9058621f81609daf10fc20f4ed38d061bda697c7351a5d3b1e32a865b0e153b0e3848c8a9d630ddc1814ea986620eb2749c13f0e6a0d2a745c6a30cc13a1622491569cff15942bc4e1788ba385a19fc33f05a90e2622983889b6f4e5c0c18db7071939ce322873e99570a4c8a94ca5809a32aa64bcca5192e0f246654ca587720efc6524e6f808a41e2735c5e10a59336e3a78cda9ccf19ac12242db884a0b6a731c00902b1256e21d895b0e2d391e02583689aa3092c6a848898fea2222523ca471cc52ae6723803f06d1291e5238ab89cc7291c66548f98ca61a9c47c80229cbf0a2c7b34e5b8dc634922c6c5cb0b191d8632b864f0ec1392e33f86f89c8f0da471582569c871a0c37c4193832606340114e3f8e5a1ed271dc71d0d921cf271bc8870b1138ce2b485f08e3f1c7c39e41479c56051c1b44e2f91a243e2715c3690d0e0db2714c0770341207e195881e92b70dac341895a9c4f00f40ac47c788ae1f1a712d20d1c37115c8ab4e178c32065c10a4e158d5a1d72709c7530aca05c42c64e078d5e1d726dbcdb70759380e7ad8f4b05223d826ffcddb0ae60eb26fec7af24d52ab63098ffd06c21c5a1eac3d5155a2ffa6fbc187265537d632986590e152ab61e283db1559094635282509bcb004c13b4cdb8e9a336a6f0c4a91f0d376e19583a89baf084403792109ba710dc0aa80e503f13736468920d0da10946360843704a136fe39e836a94eb29d47b3425184a219e41b54dbb9cf63be41488e309b6f1abc038827a9b671a843ae4dad8ada17c26d4c457256136961a9841e9b47442c7b3828f2181365603481a095730f1c55c4d9180d6214a6c7d20f27353636420920d22ad362630185070f0d360e004827694eb3d641438fae87ab29d41ea83c117e529d655683bf14e935f6196812906d1359e21487849ab7109c2128b108fd310dc3f4836885af1b7c3c582d7047a0daa6abc40d05ed35460a983689a973cfc42045b18312125c2d84d47847624e26a2c509224134f62ea92c6988b1df4162841e893b060424e4b9791a6) (ReplayFast.packedGroup 6 0x99c3828755276d2fd670284b7046a4dc414c84a509664c4c6a4877d08e2178c2ed85ed083a1c8c6b98d5d1ac2009c20884170f72350c1d983850d6e2fd2989c23508e2009c20d85ed082e17a401f8257262604647605373a73207441b653719c0a12dc2528642a01b1db473246438d0e1a0c322866908ce0dcc806805100ee01e40368d431a9235846b48d6f1a7e1a4c4468d6d0d9a0bfc3218ffb1ae5190e1198719070a190c3f6c7ed04cd38166fd84a51c0a3594036900d004e37ec7028d65094a01b401f8471083617b420b85e9046a095c76a9313a6d24e64099802325b64bf26fdc2350cfa37ea702c4b508ce12940138ec51daa4c4c0148ffb1de23bd433887190f72381402a937127da39241c2869b111a04446de8e4904663bb417f8267101a1c1498a53719ff6104420b9351a6f60eca989c4a50f7239b4013877b08221de420b926f07524a2477a876928323bc2944c77b0d5a4a22937d3ed27c615ea6e8ce6d1cba39dc4fa8dd0a4b3139c940488f805a049a14cc77d0ef611c4447402785320aa4013522b809249ba72ace450052394c7fd87671ca93fee3bd8e009c2b1dec70a4f118952048a783c0291add3806356859b0eb532fe3b380f4917b1d9c78846678efa504a014c77b0ef200a2030c77b0ef23aec3b38eb900530d7c65f4027855a199c03080290efa1dec11a8027117a11c433086871de238042d4875a9c031da477a48bd855a199c013940d1c92018415582811d5e22f47068ef528163802706c77b0eb61d742c083751c85009e7068667055a392402b802905021a2c3228e010d5a1a9c783875f06ea4bd4408936b1ff6364c01382ab0502021c862c4a5284d3fee7768eaf021215146de4f078b3e3b52700c667055a018477a877b0ef23802745c74d1e3939e63a68e43a18a4c42706c66705560ab46b24dfb8efa1dec2388e8a9b5f04a40e181a08ccf0184014877b0ef21dac3b694190ccd1c763be85ed083a178c2ed8e9d1d0211c439146cb8ef21ea2333c77b0ef23b7478a8f190b3e1b2c3ad8f0d0d5a3ae429d82611d990dee29d8f0c84931dec3bc873c80c300a40308e5d0492398473480770b3a12ec94142638ef21d9c87e8e76849309241568e6c8493018472e940d0d160aac6a68e3500ae0a0425882631cca0924457936b0a7a36bc08492871b0109263d9824884c712c43be877904c61ecc1bd8e7084c7015c455871304c60be43888e750a8a04446d7408b8ef20984a0840619c6a018473082ad1cda19a41558d4d09561a74016805705023c1a030c77d0ef608d423880611cda19f474540619c6a00a41558d4d00c239e434d8281096e022c9e34249969639c2045c4b7005a015c92c40618ef616a4356875a80530aac140877b0822105c1d482ad00c2353471a8e6d1bf61a4c0148e791c1a022c72e93c70492398435687650b3639a2124c69300ae22ac457871325aa4dac3f2849502ce1f22045c2ab1a9a0ab47368e0d0d26015c140877d0bda10742f185db046a11bc34487231cc2092445588af0e264b549b587e5092a059c0454249855635341568e6d1c1a0a043bd87790cce39dc38e8249197d199e34986670d711c762b784090ef2105c675871c9c1b12dc2588e5d1cc21ab4a064029855601846a68e3500ae37ec1568e6d05024dc4408936b1c1a00a425284b7248e3972014c7671cee33ac6e880292455383615680611cda38d41408dfb26e2203493482ab1a9a0bac1748e711b02383472e88510cca38d46fd93710e2622ac34986b89c1b009c33293e69c17142496c4061855a01843bc87a91df138063b4873d1de101863b5806096971df43bc837a911b1df4989437b85d6390a030c2ad082e10441d482ab05021dec030837b1c2a35ca1bdc77b06f6395435687650b3639121bdc05706f61ab477a8e0d1ff606cc408936b0f923a740458851894a491a3e4c4b710a10dee238877d0ef608d4330868706f62d2c3b2859b0ef6178c2f4875d0b5d0dee3bd8ef50eca166c76a4061855a105c20883a905560a043e4940d00c222f41bd880f896212dc740437b855650946ac406180c21dec1bd875d1ae50dee407837b1c01203e3bd875d1c190dee1bd81b3101e22347fd8eae901f1dec407881126a24dac9b980890b0200b43b28e9c9c031deca0b47c985560184156841708220ea4140868b1c0239246a48df91c7a39542588e0b0f924b549d04e0b836612c40454e0185560ab41408e010d4e3bd46b98e0d1d7612c47fd81b327ca2042700c2ab00c20ab420b841107521acc700837b1c0a19143bd87790eda1cf47054e018d160ab4155828125ea203c408935126d6217c3af858128523abc7008d5903664dcc25284b7248e3a02a14c2ab092a1294a1284b1284f491c45e5425894a0aac6b284a9248e354aa11cea3095635da4e8c74d13a136ce3bd8db2a8433a342598ec096971db478a4aed9d9e1dac73248bb815622ec576821d042e2d2a576cbb704462bb2a0fce7b0ed63c72a0ec59d0985506ea0d84ad09663a02a0dcea509523a1aa0cc6870e79505e3ae8e54a8271aa438a54118ed639a2a07c6450eb550363be877b046a11bc3448660a8171a1c3b48ef0a80b1db478044cf9db2133c76048bd9d5e3a442558d648ab3491c2ac92668aaf140433688bd0aad5006324856ca7f3083c0a246d78dae)))) (q (q (ReplayFast.packedGroup 6 0x3ba20f8c0270a06303c2ba8f0106f607c4778486180ca0e148628001004e21842818c0f0aea2d2c780486180024314348826313ea2182449c691278d21860138f01011a367212cc113114900060138259253601941c2849104c61de40008ecd112630146c5886109c22f92430c02725363b343bc8c1510c23b2260ac67d18231df43bc86f6980b009c032808d114a3b225f2cc050e623032452c065070a124413180270ef2200c174867d09c2303460186e317b1224e00080651126044c6c54893800201941c2825906da3b24013929b1d9a1de4430c509182a1cc460747ed8812176c1ae81cb02b6044c99344958066382a1b6c77d0ef23b4a000c25900021404281849506d9198e33e80271006365a24ac049004e19f440180270122365a1b6c5030a02009c94d836d092a009c94d808d1ce2501477444959b0236743b68d9286db009c94d80650922098c3bc8d4306ba1a0c3678f011b2e4bf426e81cf01be056a000c25900ca0e1401385db181e0db4000835d039e1b3c337815a800301941c280270ef230543988259004e01941c28779182a17fc131929b0efa34e43318ef100023b4c78040018cd21a4435c88ad115649a496a8127000214dc24a856520f648ca331ce77004e261c3be877b0822105c11a867d0cc21a9435083ab1ca63c541be8bee86db009c03283850ef230542ff898704c6300c248877d0ef6178c20884170bd208d426e867d2546198435286a1075616ac5f787311822114c97b425980ca0e140138ddd06da096460780270ef2305401492ee86db009c28085031bce02346bd425980ca0e146ee86630ef61de439e80651bba124413180270efa1dec2048779082e08d46f7836d25fa0964008803f0cc2138429d869f1bd5198e01384090ef2105c34186871c56379c6f78501181e305439b8be481170454993406580ca022c44986630e1b1db473446639126022c03284d7899e135a2a0c5411099135e3b68e7a8933009c2f685e30bb617a45a584d68117431c3bd87792832022a032c8a500520194045c4cf1e310196452808b00ca0fa62678f1c84cf1dec35793fc80cb229424c82630efa1dec26783e90cc61a446f1875b0eba16042cf8375073a37e4032826726221c3443082f90fd937e671c8dcf1bf2048c03190d89bc7229426786af1cb21a9c452802904c6126426783e90cc6099c1ba875f0b0238049884267914a00a42678de304cd380670088589bc73804406426780ca229434884cf1bc6099a700d2691c01378e3848f128cc73a446f1812310961c4c96a86630d161abc3538e491dda0194988858126261d7a331c77b0eb61d742c0839d262239221f4c49904c6009c3bd8d4306ba073c36786630c8a1a0c1f4875b073a160408c93291d2235947748e49005a4c4442c926905d24b642848d92a65335dc72c828d1c193c4678886b8914b022c24c849104c6009c3bd85e30bd23b547468edf0d2200a476e88a51bbe350c322875b26521d72452c4910ef617a42f188a51c8a0194091884b0e264b5498885811c421d7c76d931386ea1c2413352fd981a301439b8be289af3b6440184d6a18f3b74862c687049138163828e908117224c702808b18c31d9c2678c608117022c4494e058932381477c4f119aee0a3472c4e058e8e1354014941e9c033c647518f111be5350e02490c698c300a476e4bf58ece092476e4893893209861308ed481171d1c045941e90a3133c78544d59df21d9c78c4499893213543bc87a91dc9203e14493cc89af142426b44998222098c2f184110715098e13184a50931133e3169332870b009c2f685db0a5a02342954263899e0e1413190c4899f0e1413184a5248e203c6ac84a91aa50e161c2806704c6129408c885117ea133c33e889318c2129c6dc85451d9531866d885451d2d2fd601d826a899f506c26748518232098c428867d0d12506c757485184c60d4408c803f094a009c2f685db04ae0ba4298826b28361b1c7574499804e1b1a1c2c03f04c6129401380a9093211bc325865304b204642528409082e0e14a0d937326ca3abc267ce91094e3b1224cc4a5004e00fc054841b0bda102420b849910a231842678bf5194931862f6841b004e129401f849910a2006c05482630812105c11a83852732074463092db028e094a630c5ed08364bf424c4851822a043c05e4499804e00fc25284170bd208d40118c610931133e252802704c617b42ed83850b3209ac07185310d8e1b7c7558ed5095a133a24cc263094a17b42ed83510232044c298826b070b3a3475584a71d81098e2528027083617b42ed84170bd208d4238838504c6126401f806d10a20d4408c8113021a14c405e826b00465084630d369273204ca5fad37726e521466fd8e9104d6046401d4263870a37ec25282631d2209ac428803b804e17b42ed803b27c214c2428c2631bf63b541318dfb04c31de41308ef884c70e1425c87790eaa5034428876b0ece098c0148ecd1dba098478c48518bc611c411a85db0efa17b420e86890e461de476f8ecf04c23c723aac77b1d1a1c147008e9c8e0b1dac3b38e5d00523a6224cc38510a2354a1c2c4710efa106c2f6877b083a178c20885db082e08d42338e050cd212dc9b882990e46198434586a917ea014403b807300da12646a183b3063a34fc6a48d731ada0e1417f823318c2) (ReplayFast.packedGroup 6 0x11c43be877b046a35946b686a90cc21a1c6b787671ae63fec6b0403780c2009c36680371aca354c332868d0a02019469d8173107a212c42788b50dca14fc69f808d1a920c44868408d9aa6119c119828b0f6a35343968f0680cb0184084853f1a7d00de01b8645093e131c74680370d0e131c03085010a9a0e143bc8d271a3a1cc476e403780ca00fc013825705d2000411a808d007e009c12b82cf0bc611c411a85db0efa17b420e87230cca01b40308501277a22dc94c883d024e367c01b8bf51af6131c9cc4065807e01843668263004e3a44336850100ca095c40182cf06f6364a032c06d0c8a099476a406180ca018404941218d161a7c35086a51d6e3aec71e86cd0e3208cc3da406180c237ec130806480c30194030809380023afc2678eaa80c30184032888d1e26133c76d406180ca096403081190d1a0484131802705360abc934839d0126130416082951815024e09086650002098c11a8e69052a1ae4455871301263a6434382990e3a203c71c409384c600b40498edd0d0e12621cec06504b21c34032825909ad0b06090866504c6178c2088e5d092a3604084838a855f1a343328263115a1ae43d982951c6a4dec2608e68853735343b690c51add0966030811902421994131802704b222b445592690e2600a414d82af1aa635bc24a81231a760e746a042af805249a4090866504c6009c15782c11c72394c24a81231afe373c1cec2e927ed0abe09092690d1a1b343328263073a08cc146805725ea0dd4157439d9c7236ac24a81091afd0abe93481210cca098c1ce80291c2a3a7478a846727d61cbc98a425988e20484131877d0bda10742f185db046a0e7415787231ff6099c72287b304b21d521cec0290d6a318426a42af87d23b7a030c1190242199400082631d023564157839d24d222b43d98e3d04ce01821cec263004e12546c382e91cde1d1475c835d02463762157c68d0cca098c7308295278e22b4457926926d612546c381091b6a014c0dd87c88537009c2f185e90d624fb403c829b073a4a0493b84c10b5d09666b084c10c8504865a581211db107c678087671ff603d2090cb4b10a10236382871c80cb00047528dfb1d8a01940008ea51bf63b14238877d0bda10742f185db046a1a1c391802915d9019676687671d9e3fec7604001804e01941c2812106da07c40008d8b008a095c0848db90a8a493c765400180ca0e14000808d0242096476282af1d9a0db40f88ec90d2211a413180270cc61b3c1ae900c8cc719a424a92990a123b343bc8ddd0aea312c4fe8d1f0dc21cb442e41f1859e0234032812104b23b1433482631d9207c476586cd05d2198a0f8c12100ca07c41748d8a83e304840328ec9059e023412c8ec50cd20004131877d0066142424a884f262e1f64720828d1aba04340f88db8855f19a413180270efa1a1c1b688031d92362c2848495109e22d434a82cf277a3b2c98b8e41051a0a2c15746958d0e009c12b86ab007e399414a8d5c855f35741578e6484b301941c2867d182219f4090808d00ca098c013877d0ef608d476482591d961a5436687070cc21a843528ecf1c82204c4648d8a902708cc3368469092a212c96a87b50e924c42383c12100ca3b2412c8ecb0d9a0234336867d04c6009c008805b059e200c331cd8b0a120dee553849484b31df498f41218efa048498f808d04b214042818065070a0db46cb81090a7a370212cc12104b24c3c29e8dbc84b301941c2849104c6341c270810d0242009c3bc924f100614f46bc87a90efa048498b808d0a7a20f493488ad011a19a434882631b9604347884249870a0db2090c53b00ca0234000838502423bb433e836d1dfa14043368263004e200c6cd8033092a213c42a87d90fa609246b68059010a14f46e284811ca20a2473a92a3036a37aa124c0270cfa200c6cd85ed0bc6176c2f482b3059e04346e181f1815a032a090c08d0a7601941c2836d1dfa140424882630d6a341c29e84e1021a3712046c065070a1df43bc808d1d2219f41bd80651d0e07c40468e910cfa019474383850efa1dec11a869f0cc204846c2850714190486013808d11923a42046c0651d0e0004013853b0a7a3a5c6d881211c720a340868d528003000401382491b0a023412c8e948493000401382491baa01240328e87070a024474a850718250dee37b8e948493019400083850efa1de41248ed31d29092603280011d0e0e1413180270ef209246068c030dc6141c5ec82e91b09092600082491d221a441318065092213841bd86450d0e198c74e87071c1a38e2383ce991d2204d4409876d1ba1198e00082491c090dee12480011d220dec3828e9c86f700040328e870efa1dec11a837b0cc21a9c0f8437b80ca00047438385004e261c28388031b09092600080270efa1dec11a867d04923a74350898b0cc109260138263000219f4383874f0e9a390c71c41f18a763a5a000c065070a009c0f8866306f619f40008065004e09247668575182d0dee0f88001006e01941c28263004e0dec34388610d22224c4fa8ecc9127049c92d889290c33b1477885010aea303a1bdc1f100ca0e14013837b1d8a198e2808c1286f707c4000803700ca098c01388030cda1a4435c88ad24d2049c24a8d8a83e301941c2877d0ef207c47698ec883e300040328385218a21840f8836d0cc6)) (q (ReplayFast.packedGroup 6 0x250c10b8910846711bc01392351d4211c475e81e103c608cc0e68d75095600dc2de8144846711bc75081e103c637c42ba894313ba08644b8408b8e6626da013c41708120004772802701160dec0008e3108de3a8c1198df286f7000471884711d7e104423781cd0386073ca118e7b06864fd42dd838481170dc40e7836a804f1de4329865d004e022c3ad8f1d0e621d34514408b804e3b9404585b70ef21cc451a8929045227c2045c021002211bc75185751be605643bc808b0e6227ea013c46f1d4619c40008409082e0084008837b136e0dc41b58159073a022c2c0846f1d460004718803908e23afc3298475004e212c42a92d51012091414093111cb2099c94f85b4873b194c32e8a130eb63a2a1c2c6530cba1d6c74589ba811711c475f846f1d461024253942301163b421bdc0011c6200840088339069205746f9436d88e611d478b8f190be10d5e95b861e86331fd41fb42b38566028c160c2c1120e085c49e42c1843a086447842b392d624bc11180a311ed05e61eb90e0824705e4329864b08e211bc09186be8537182c3bc847308ea0a6a091c55f0246137a14dc1e3053505e6238846f02f2157c26e42af8a8a40aa0bcc17913f109861948f0484b318542d642498c2e18343194179849205e415c846f04c209640bc429b8c2e17c214cc45f26c509962a2901a84c7245c4f0821d12e90986238846f22c61294329864b04c2466425986bf2345098608c8178849305e4238846f049209648b191a3023212cc8cc4259823209648b784a9237d096625684a722f9092625286530c961b120bcc46f08e209240bc927484a7287c39a89c4849311bc23884a50ca6192c93e86bf1f4108ce2ba8349136d07c622f921082f31294329864b0d7d05d625b8de082d345dc3169196824f18a431192348247029436041218aa22832078cb5b1782086467840c3872a05d2060c6450c9e1bea049c13d02722be2043cbe715e604ec536405580aa021a046c059005603c2044c66b0d71021e01581b3051e0222032c21904462952030c6b716f900fe01f80612126081480a4061895a1f7201fd099040a406201dc0c115f900de0b480c28053307c35b8d16804f00e49d84001804e00a4760802700021de42ac87a71dc9009e0008597004e0002014c0010a9a009e01d92668003009c11a80610a9a00dc03e80011bf600a486886b100f20a6434388c706224dec93b84e70b36024c01f8f0d0a7e371a01fc03f0a7e22f201fc7671b9100a601f80011bf600dc03e806104c608d40328e911c9200b433685010466015c96c884b10aa1f4c04382891cda00a477881211dda024c34b808c824311c43be877b0d52493c33040939b7a14fc776408d9d2219b4233854d00e6023477686cd0f6a1c6477a86ad1ff64962046c3190ccd0196032875500010196030803f000200dc131888f24d222b43d98065052a395471a4065807e0184280854d070a009c609403f800237ec238803700c2098c013877d0ef608d401f80931d2a3ba401685031b2e01140328efd0d5219843438f01011a3934146805705d2094c04387cb24d2048c3b68de706ba39c2046c0930002019477e802700f2231a032c093000237ec774823500ca393414c86871e023b6403c86b124ee166c65f40658126018401f8e950a06365c0008dfb1dd200dc0168263051a0d5c0848dc0807f01842a68385007e0db474a403f800237ec030854d070a019401b802d00fa00046fd80610a9a00fc27392cb10961c4c049808d000200dc0908e4d0d26015c97a83750e9e4a2407a4121800208d414c868703e10236000803700c215341c2829506da39c401481f0807f00046fd803700c215341c28263004e300c1b68ee9051a4dec726400180c215341c28001007e0db4759403f80023a0401f8eaf0cd201842a6803700fa1384233838504c6009c3be87790a02223c68489f31806212c14a828d1cc238f401493171d723adc366868d1c7d00fe01b80011d0200b40308263004e19f40498eb30cda140496c884f116a00fc16793bd25c23ada01fc0011d0201840498eb30a0200dc01682630cda4b6442587130cfa119c013877d0ef608d428f805b0022198435086a502423aec71e8eb9101e0d7c7304037806e00046fd8d5905660b3c740867d00c215341c28263004e08d41b688031d66361c3368501092a213c45a877d0ef64ef475b869f141a198201bc0610a9a0e140008263006e3a046ac8eaf01263acc0898d87107a213c3ec8d87006614042f184110aae04346da838b015a028c0648225159500de030854d070a00dc046803f06da35a2049c0610a9a092201fc03f218a11c43be85ed083a178c2ed82351db23b7434187670e463b7a01fc03f04c6009c2f18411098e4da49fa408d806e01842a6838500cb0db4774403784c600dc032808d1dda3b542f184110125023613185e30822023474b80931d190236036803f004e104420b808d27da049c4638eda824f01b426380f301524da40e883ac811b0184280803f0a9a0e141318027011a394476d806d098e300c054828b03a239d2046c0610a02098c2f18411011a024c722408d80c215341c28027011a0a2c609408d846a1dec3be84710d52198434382630bc610440468093898e05e41c5408d80c215341c2808d1dba15d468e408d9cd21fb46ef4065806e) (q (ReplayFast.packedGroup 6 0xa3c20484170cf219ec92b8f1928460d0c5f142718822105c1d580750759020e73d80011c6202c46bb828f0efa1dec2f185e9010601e403a8ebf1c220ae478e85b506fe161c5f88cd104e2508c25880190cf63be215cc77b1c0d020e0418f1d0572385475f42b99cb21a740418f1d1cf6000471880b11aee0a3c015877b1dca0ae478c88d510021c4c18d907d1c2201bc2cf8dcb0eca0bfc3538f1285731de471d40839cb2014473d80011c6202c46bb828f00561df498e880d252e235478c808300de01dc6e58ebf057215142408f13263e0af2041ce7b000238c40588d77051e00ac72c8051263a20449b58e110366020a15cd393284505ce3bd87790cf21cf2079c0011c621de419c83430e023c62058c11900020d040588dbb1df2507c0088ed10efa1dec0798e59046e044c80586af0cc2368432c8f130d021a340b98ea281e73b940798ebf0a763c4c3538e0c816300441a08e7b000238c43be877b08121de420b82b901623964141898309023c7435086610cf2495c97e8f188903104420b874707564b4a058c113016219621a0ced11cf6000471885ed0822176c20b84811cb20a0c33382b906823a8c2538ee51d7e4e8c07982791c220eb478e8f0b0a560dfc2808bee86833b442408667057239ec0008e311cb20a0c772867b1cf6000471884090822105c9c0937711620cf41b483411c220eb478e837f17bd199e77c84ad1d7e3b94079941e89033b44208841720160a842408ef9095a12cc75f8ee51d4622c493744819e263b44240853f1b95019e14080011c62019c73d828f050635dc72c806b27323b92033c281000238c40338d77052619963638ef88cc73a8c2f184111da212d49fa4067a1d201b408c80671d7e1976768853d1b9514ce7518f0b000238c420d85ed0812176c6d082f70a660b4c85a46599e163b440008e31083617b420485db0a62368417b850705a63102329c12d247210040fe464b882610141b4408b8116501c58882191715155e37e86810a59150600880d32449135e00880d91c450b068178f2b03523cf2049c09314de0f34536409387a60f645f040878126021a14dca5514de086451e4123801a4d72090c12102463f7c2808fd68247141c284916e824347047f2850322fd022e045821b04422c1a045cadf044e2e1201bc3df2079009e906932080230044329865d004e078401b81230b7218349eb90df0eb604848f386170536199491a808b1e2904864f58037004e00449eb81230b72048450993af136d048601b8011024616e4512812113d6112c01b82c1028a133e2b2874d256211c6472925f27a1048601b8123004e00449eb85b913d625c44ba836d12c900de518803713d608844bf40378022155c01384cf140227ac01b8a050aa2187c44c920d2636386c4d18103272e199201bc037264227aa01bc027099e2804474887b0242187a013c0370cce048c00885b90ca619743ad864b23ce185c14d86650e7a1ea401386270cf900de2a089eb0022194c238865d146200dc1138557127e25243d7875b0e9a135a2a0c9eb058228c4113895485830b040084473a6aa3ff2237c103272d0bee43b8866858316f409142b38e9a098e2b285f50c3e2264906887f0f421e742c483fb0a8108ce39885ff25ed049e30c81f0802300444fc82fb1462048c00882b30ef20a6c16081e10466049c31082628567194c008864b0d7e0bec51887a9024619742e2873d0c2a048c01386090c4e198c2a78a0c84c7048c3059342802311bc2af81230b6e004413181230c461ea414d823305650046008846f94620bee491822913d500460918705053600443118233058100462af870508e211bc270865900222ca423982fb217d1c162af81230b6e1ea4131c2630c6a1834008c12300220b02131c6530cba185c3ad867d0e9a098a372c5db0bc618d2008cdf50c9611c432e861705361cf431a860d002248148dd853b23a91b361ab8f3a8d8b187c95b92c08d73045c92e46ab94ea0a14149911a87230e4420f46a9852a0a447ac469fa56e4afa34ad1b523fe14ec8e842afa36a0abc8ff4687895a12e47bc467d9bea11c48eb92070a7646f20b6c28502d919c692493608cdb17fc2b2813d27210db63a68c46804f009c1b644d7892646f21f4cf8507d23e4a0f8c10303e111ce239846f09ad199e4aa89eb043225fa129c2530cce47ec3b491528ccf1d9c3b6915e84a74574904876b23f1022e045825287d312a47d742c185820fa449746658e9e2742331c47108de45ec8d084a92395190e93c927289af184426b44cf81c24974267459789623dea2acc3cd0e661d1c27e449586b64a7424a455788e218640c293c92521147e30084dd8e6a48ca26bc0e10a59133e32c864b08e611bc30880e10a6619bc37c44999c4a234224ac6fb217d11d62208200883b430c98d43f78f6245721cec611277d0e16398923c86f710bc95a42338ef20784309923481171cc404540218aa21452008c027004200440ac823306f60e14313839d07d30b044b5822311ed0e76833838508e2418432c86531c3214ec38a9072870b0e1448e822313c90e161138225120d08ce119837b91e20dec4a7822912790dee3058958846708cc09d8907044e24743058731125108ce4a1891104462772013c027246a3b8c119846f1d4207840f18021002205646f8857512e2) (ReplayFast.packedGroup 6 0x49741ad8149019e335c18d84d70a662eb429b8cdd0b724ed40c4855f0216334c23c908d040a404229bc47f19c23ff4220835b19ae17f409a8ccd089a4f5c64c873525ed14ce30b824501fe083a23fcccd089a4f5c64c8b291866183457388d111b24834434847f0a574ac466e447f8b72185423f449989322b9a293c54f08f245ca291c5f509ab154430f449f8a6e14ec3dd88e30f391276384919089033894420447f8bfe18c42a6855d0abe335c66984e90dc611e428544178b021d7c3a690a0874f10ec3ca406b896a01aa066c02b050a015c06692f4813f1a8439280f2812f027c04b8022805b00b425a805721d90dfe908834388024c9a008c60b0c2e11040fe851727ba29cc10880b300210d06039928280a7014c873433d8aca162a19bc6090aba18d2197c17d030e150218dc0470a52123c164c6850e2d02de36980b709e9004600883368577004454b42b980220cba150c0111a8d09e6008893884eb00448a3427180222572133c0112179064e0088192848b004424e423180220b220cac011032907b600893d4833b004496d417780224bfa0b9c01108fd05ae0088b50823f004499140f380221982011c011004502c62b280898bfe4e42041c573075a09da03cc8830b5901c66608c2d0dc632d2035c03125f24a1a033c2a12171015602b93e880731dec3bc920e80331b2c00c40358e12321a00ccee5006a019c01c8ef90032000471880551aee0a1472c8527099a198a01ac067050200e477c80350032000471885e30bb617a433d833d1dca438c3528e59050a35dc45881d1099a05da033c06b00723be401a8ebf0032000471885e30bd201e435082671b6601c472c8375073e1f942d6880d00ce4a5c19e90e30cee3a8ca118f0b094e090c76881151b4101e603580391df200d475f80190bc617a403c85ab0b6a019c0418ea3094e02c2041c8b11aee12bc05840799e3a00e477c80351d7e006403c8e111dca020c15382bb1cb235dc9a993fb1be5020e01c866480f33b9400c81c90b8901c63bd86a10eb501ae605806780723be415b801880733b9401a8ebf00d635dc01c84ad01e500e60358d770032019c1338e59007200d475f8e0d0d4e3c4c2a2810d1b9501ae00c8067007200d475f86910bc61044258806b280616043af839f27e901ae0008e3110be22bc0444067807200d475f80190bc617a478e80551aee12c40338e110b6a161c4488c07053e3962033c0351d7e01546bb84b11e3a00e40338e5900d60dd473c406b806a3afc25880011c6200ac348866b00d639e43a9807128064b5c9674071859e1ad426a84b1000238c401586910cd611a411887790ea61d2ca018859252e4c5412286e106723454785406b8ef21d3c66a4067806a3afc00c839b053e12c43a78bec80ab00d475f810d0232197201cc0351d7e00640008e310bc610441408287052639646bb810d00d6074408c80a91da248449af84ad27e900d60008e31006a00e477c828700a900e601a80671be60a040388f1d000238c42048411082e1a8c9b28f1906e20d2401c8ea30aea3b949d1874f26a2324a01cd0e31dc900d6008877d0ef600e401a8ef90d4619ec330800f27bd00d601c8ee500e23c7435a8083006a3b4425c8d7726ee135201acee500720004718866b00f237cc01a8805116a01c478e888d1e2605ac291811f1b4105ae35a82b109a9047e0008e310cd613dc29086e71e1501e60008e310cd600e477286470d021efc78584f700f236841698243100a22d49de888d1e2501e601c8ee50f7e191c32280830a463b4425c80788107178c208808327e900d60008e31006a1dec3bc824503da0ce499f8f1881073b94041859d0b89020e00c85e3082207249fa40399dca020c01c811f0f72384208fc5e30822058c9fa40399da2020c75180711e3a1df43bc811f1b4200e40b58c030a023c2c17886ff04f205ca0b5ced10106047c6d0803900e23c743be85ed0bb61de429582f104f23be43b38e4b1e3100e604180011c623a8c33a803900e23c7400c829f056e396477c869b02d613dc85b416b80e23c7400c829f1cb21a6c15b8ef901063a8c3be877902d6140478582f10dfe05ce33f84d482d700047188675007242da08fced11d460004718877d0bda176c3bc80bf0a0614cc296811f059e155c37f40839d46020c77c84b7096635dc079c1191da1020e7518ee50032020c6bb84b50163133476840838d463a8c7728019000238c4204841700da0aec9cc93651be60dc40ce8f1880f3127c6bb40719ff63b9202ad37b1cb1006600c8e7b00aa36cc78e876902e63c6202ace7b0ef23be43b6941f1c763c6200cc07100aa3afc2bd80191df2507c2cd8ee4803301c402a8ebf0d62006420884171dca05ac99883ac80ab004403882370efa1dec02a8ef90d4a198415182b880ab39ec0008e31016235dc147802b096219ac03c8e1100aa1f2c94b80f3048901e603883a7283d01c61ba8e7b000238c40588d77051e00ac20884171cb20eac1d486411d7e1f94406929711aa3c6477280f30b3e09140a1866b1df1006673d80011c6202c46bb828f0056104420b808306ea09c400c8e590752066403b8ebf0fca203494b88d51e32050c0798e671df1006604180b11aee1df43bd85e3082201c4136807904ea3afc00c82b91df212c41c542b99cf6000471880b11aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc11c81031031190e9398643239612dc7cf449588821252392c239046a037c39247659b46442c86682851eed0a0e141911a8ebb454c885828721991d6e21993610dc6473a355c6ab14ea430414690fe8eab17e48f58ae6870b0f5c1c240278702009c468474ba19e4bca39fd12b22a212cc89e473d8fc617c2397c8d711ba20ac423935a8e5b0f3491e4725887a0bda391c425078611fa246d3ed09191c7630787168e3316dc9a747158e9a3d2c95843a187460e8420f47138f160a7233ac0092505174622092c28a3f19e433b87908687083c10685d50685068600680090341019614d851f15ba01945b9451f842e087457a4347827e147a0bac4b302e908ee2ef8346813f08ec04f40118ba200420e0c1c12455091e33a824684631034118451d825a2cfa05bc51d016d1bb6376883e8e1b0ef48614387889e0e1a383c6af11f11056879889e857710e415d424b882a092a382c2eb25290d3e000834e8def115c90a43478bd60d1a358c3b51ed9106e1f18d508463106c11846a78ef23b5a331c55f0b7a4c9232fca2d044e2542016c6750059125632d864d092915661e190e088870edc1948efa87f30d841f343bb8c9a197c9eb8742871b15b438d41b98cb6193494e80eb0ded055e386871302ae1934007801f0cbe08d40ac8a6682af1564389870d071a1934007801f0cbe1cfc0ab84430e0a0eec0dc83f91bda37bc921845d0e0d15663868559071a198c35383bb27921c1a353c713086e36fa331c6630e261c342ac838d0e0a1ac4222844704461c1c353819712011c16326800f003e197c39f815703721c12331c70d0cc62492389c3b50e1a15641c682230e0e4f2449289010c0e111c1c2890c8e1b15642dc86150caa197c38691e7030a1d74584470d871a08644bd470784460864479470587f2412a37fc1190c6d1b9e70d89a68dc3157432e46b18c0e08ec11a843706d61cac91e46a784460864479867d8c2e08422acc38d0ab2197c32a875b046e08ec33e83b5079a0eac200845d1b7e08644b0467d8c8e088c10c891323ce25ca323c42721c115662ac83c313a91566226855925623cec4e74559889a0e34213921a871b255c214838d11da0f642ac90e1128915664ab838d11da0f64214894116ee08743a7892b279224da27ec5ff0e6213f21c6c9570d4e0e3449b83c312ae111c1c28940871b255c1c6894503161564495844b0c8e24d41e6867d0d4e48f2323c23707be376c2008dbe8ab30e349e48944871b255c11b823b0c8e24ac1c691e7030611741ef894b076624d42fc85588c8f255c214844b0c8e0f7c49a867d2496255c353c5ff1281191e22589570c8e24d44a0866b879a0dea323c9570c9a197c11a89410e7a17fc2b283810e620dbc46b8135265d0fe61fc866b12190fe632383f9136911d630984748d3b4aec3ba43bb877626b44e383cb12011a6e38480f7270916d64cd8a370dc628220dcc5b50e6606e2346c4b3216d19f639989568cd723fc09f88ec8ccf199c7b581b71e65199e0dd81b52089199633281af036a40ca332cf3303523d0a1fcc13912810b6e46c88dd103a211c16d83f908c9198e4f6822312ad19863f5897a8cbb18248f94659937e0dec50b4647827604f449a46418c82191c82d84b520a1191e25584af20a519067978f2d094e3cc21ddc64107760edc481464191fe0f044d745d183c21de422092428b6b270c39a8a1a83731cc44da41b38d464fca0d6c61b25262b2a0d5c1ab1e82421c0dc9030835706ac79881b3208506ae0d681ab1ed10e4605c839088a305c41de875308a248a2299c013001214ca2bac5ff0f7515ce28685d10af1144630b8336825b14442b98aaf1562497464c8ce119b22b9c468920d025a386c631412d999a04b466f8221175a11342888573155e2ac464c8cd924ba338457388db10f6234443f920d0bf214ac093816319ba1e8c19e853b0c3d15ce666812d0452337a288c12d19be038466b85510a222eb4666812d19be033c1148aaf13aa0364122852b18c6038466b85f7025a337c2b1c3571c3514ae22f8103041914460968cdf0442333223fc48125bd105e23c85fd0afd04b623f8aaf199a04b41ad84410872338464c83cb0f520f9c3999348825b33342268417165230cc66b812d19c24d84468920d0a561444669452b8b6e14aa288c511082e11fc30684a50f524d0a096ccd7199a113420b847f155e2ca461984250c1a11047fe813507b204b436f87170e5633642fe92f719ba16dc66984790afe149e451887c825b335c7fe8135088233342268511082e183409687170e560bd466c85fd25ee33742db852719a514de2fe84790a2504b623f8aaf199a14dc1ec84170c46497406793dd1ffa1de45948c33084a18340f089d5016e17c409684d7043a2eb407f857521c2337229bc51108fe2abc3068ccd0c6a185c2da4511882e11fc5578b290c1a33340f0854d0abe1574316862119a6006466b84e90a6e338492e90bf017e1b7c29480b719b217c42fe84790ac63a7c288453799ae30cc9b088d1241a087470d85371759105e666860d08fe105c5578b29186627543d493dd24ba033c2b98cdd0c2a18c408585750b6b08745d64575832a41fa2b9c3d90aaf109487045379c32318a20bcaaf0c66185c30a8bad033e33740b2841688ff336430689d508fe33842208ffd27ba) (ReplayFast.packedGroup 6 0x27ba425c46708da3ff409a85790442276a402c1df1009204639281df0a4e119c236846b146628545038ffd0bfa04d4425472583be149c233846d08d61c949168ab109b217cc05f884d10c61ecc11089990aea281a3d9c46708d626442ba89d88e4b077c392870f8a4e285438789bc8eeb09d4293861101c248b492e839d01ce052417d877512ee28cc50a89bd03be1c3a3bac1350eea02243d942fba64e10043f6820d06fe060417d82448fdb03fc3f6480fa72e0b743f6c0fb00450226236896f0112258a3d9c81113dd1dd609a81df0e4a170450e472583be08844ed870f13611c862ff885e8e1f119c236846b0bfe1cdc3ba45c188ce11b423585f5109509d613a88ef0a4e246c40785f9124e17dc9e7890a85bb03fc16e45b388da11a42c4872524be0fec9e9427584ea20444ed45758dc6144a25fc74d109d0cb62938a2e85f7178433042758a4e15d42d9894d12ee170429387b3140e1c3c51985ff05f617542ed827510be26f213ad26708ce11b421c832d24a24cb425f88730af204d41b881f90816104c0678dd704e912fe236846910fe20142c581af097d0bee2ff852708ce11b4235866f13321b8c39089bd08721f549938135017e15e417d85128f67149c3878a3306b610e433689bc8e1f119c23684690c2611042e581fd24ba04d4294871d0e561c3a2e5c4410c260c6c23a804b05ea123c34085d08b83149c2d9894d0b021fb42e085cb08ce11b440287b310e606a42bc45c18a4e119c2348e891cfa353c26385c08fdb149c2d9894d0fda172e2fe85ff10a116ce2c0852708ce11a42e585b31d1239f42e084c710c2353a2d9c5cb0b02149c234888d0b823a9c2d988611abd22362e58469097e21862fa87ed88ce11b423481af036a1fb419e44bf897e3a9c2698d54897f12ec25f8d5e8b9717d42e545b380da4b442d9431384be0c4a42dc13d10b515d62ba816503be149c3d9821f0bfa2534428ca33279e281a407c5cb07f6203a3d3c7a713dd1c9623684690e49213e1e98770907f1574992480588da11ac42642b18a420ac43c8452793d2149c42847b388da11a440245278c2a1ecc29385b9107d149e2938609109e18c23d9c8610f662862430c527279e28e242dc7350af9149e2938a0a860b039c1824855972e238a427c5270aba282a2d6c4010a2d0dce2d686ad06e5149e2938a18901311b423588088a4f216c42a846b0a4e213c30593250a9a11344088a2326da4d8c077845f0e0e26a242fc46708da2b9c39b92ec90b728644be885b0432254a42dc4670bfa11b423581df109a21cc2bc81350aee18343ea8ffd13821cdc51c47258e4a4a3a42ac8510b722864293c83f0bfa1134233846d16522484427899d07b23ff421281350a4e15e241fc83f12a521464088a22909f28643d98a38909741ec2bc483f8446248241ec50b05f615da40cc5b70e32204e99e863690231134407c46d08d21d3471b92b0901b0f0c96f47d38f761f4a404d0291c35201639288810b151c3e3a6870f0af9200e976878890034d8437188d910d2144a3fac8730aed1fb644088750af11f9639892ec8fbb185c30686348e1f162443f88728aeb077c236846b0aea1c3a2c8c46d08d21d5c2c847d391c64ac2387c8810e1d1f2630686308f6b213471747b388ce11b439885ff25da0e022e5c46d08d211ac3dd85ca8efb17fc3be47a793b24f3c49d478394064f3c4a3477d88ce11b423587310eeb3fdc42d470f88da11a40b2858a8b972204387457d8afa172c2bf476ba2a63ebc144911a8ecf1d9c8c684ab23611d9e25b84b122d91c96235846d0f751c3e3a685888e0f1c242a446e787860f1c1de8a948cff182c38b4661892a400405e465f8292125232dc61703260842290c52121e519662fc8b748ca7078432985f08cab044c326c2c7017916d621e93268a83102c9224533a53a4f3c06090be89af19fc36980f2801f003c2994097801e025a197c00f065d125600784d687e7003c2a042bb801e0aea15cc00f057109c6007827084cf003c1334193801e064a122c00f04890eee0078706832b003c0ca41ed801e07b20cec00f033905de007817682e7003c0b9416b801e05aa079c00f01e5008e0078022860b182431885e101c20b4e60486e0852707e40fd84010baa084211cc457242d08de30693b4846b0afc22483f28373346c0dc9117050a3ea20dcc293050e3d8a0abd26b0f2210ec3a1401f81de466a00ec43906b5003e0ab89e7001e197c3d78494801f279c0078951084e088c10c891f12f638648f3844d0dce275447580178786228a007c1570c161de44f3865b0c9a003c00b801f003a0784594925d08824f3c4cd811702121e0c37d84250e2e0eec48f821d07b225ec33090e120fe1654510415793ce055c32f8157145a3b1c11a89e703720c9411b822112f5055e4f3844d1d8e08d40ab8b29064a08dc4bd8239043a247a11cc9e702ae08d44c48a3727ae26fc1e48658846b279c32d865506460c844cd870f134e0afc22482390e4a16d4373870911ce209418280ef046a055c109835a846b279c11a865f0f5a038488182d31fe51c96190865b0caa1c3c32683230df2269c38487a923fd08e619089a70e120c844d3897b01ee005c00e81050646266c32d86550e1e193437c89e7046a409c80482190b6a0b4c4a880e11f7d06e60dc8724846f)) (q (ReplayFast.packedGroup 6 0x35405e40e9886e03a2356c6ad0d42139220ac4870d0a105236ec6dd057122462fd85f5168d223e2d785ab031207fa1b9c1850c320dcc9a64769a3aa45043b491d6911b079471948798082012c0ea486f8096057a433d24715860bda431c67b091d218617985d08dcf218c373886090c71b9c1ec83cd1525218655283d3191d217e9a38ca90e62328242ec5d72071214619583b28e1f1c3c3b5484f80023692425c7a30e123cec62e45979f2e05d42cb916090931134418c45726cd1d9e08f80bc87d31d9c1f448118bb202f23efc2c505ed1c6e00d85690e3500de0c5803681cb06243ef40d581aa039206bc0d7278d20262068dd7023d20162fa85f7177916c62dd85b0870f1d3c1c348018aaa4afa3efc17f00451ef622a80f70a15025e2dd8023012e27da34fc5510d3e386a3d9c5510ea90a9617e82a50ba2192499b47a7802a00240ae47778e6a1dda3c1c2731f8d1df622f8010867f206c2118449057e0cfc77540e581ca008a3bdc74f19911dd63a78cdc8e5b1d3c5f8472987863632392c4850a5d170621e883081131704044472196762cbc1dc8afa8e1f0a5472f469985be0b9c20f43338ef60cca2e4c1330045164622585908113022442e45c181121ef22c9d28d0f7e293a2c8c4471751162e3a78ba88af31d3c1e193c48aeb1ccc3964567865636da05ac0b5083d149e07b85138e120a4a021c60d0a2e07f402180b388ba196c0598a72803f007c9cb450b8e1215448c844c1a10643e2236c485275511ae077936c865b1304079408981120cb42fd81dd044e142c235846c8a170224196821b12f911b6404899e88d711b4235832d01124f644408225044e2414295812708de058c4ef8591139113062b38728842b18640ca821488d348dc22143fb8d420fec3604467892a49721fdc6790cee174217dc39d01c21844073814905f50c360a88ac1156212540c4808f03a90a4e15f823881130224186832d08d2130428583fb0526119c90988fa88cf0fec1ce82930042242a149c29308ce17e4235846d03be213444c861f073a15443be89fe88cf0e742fc846703f202fc06f881088cf10e44b1872112dd0a4e0c2936326da0a4c20584010d310fee09a84670096162c39085130aea21cc1fd81df241a1e8c2938151029215e44b1452791ea049c38488fc88cf04d4233858a8a1b18643f6820f0a1a0dfa233c77f0a4e119c2ba87ab1d3d162e4ed890f0442053c0a4896f0af31fb49b6450b843e13042858721045225a44d886190872063c1ad89d90af24c9c0fc85d902aa162a2bcc5f9017e037c40089908a1708a44ed44c18982142c50185f913be08a448a8ab109b202fc40089968a17142c48a822913bd142e43884c193721c845084473816e164a234c579065a11a44f78229124d11a62bc832d061a170423993cf0a4e119c236846908d61c9438785f70c3e226444d884d10ca142c36f85d105ea3a2473e8e8309821722392c5510e1f08a44854473865a0c3438789d90aa211cc4ed470f89ee1e9a2e0cffd061915e6392832d061a0224233846d0b82289c7fe925d026a02fc50885f50af221e443488490f0517063878775026a077c2e089da8eeb3ff44f74725865a0c3404482210e1e289c3c18a110aa211ca387c4670b6626047fe93cf026a25bc2e5896d0b823a2423985550b7605122d9c18526c64db420584010b660a4c34cc1fd01b2175c09987ec8b67053c0a487ec8b171fb41a19211032a103405e457588da11ac2ff907b0a27119c23685ff0af114360678194840f3d6c9b0418f8ad2063c0a6820688e717dc233846b08e63bfc286447388ce11b4433887708e50c3649d8527129a08844968089128e149c4a6846908d608a409388ef12664db407787091c3621bc2a540898112254a13ac17d030e1252044c2750eea1c940448ffd27ba052418685130b163ff492e8135017e119c23684690af221cc43c887f10d216242ba884912d915d67fe814924ba02fc9ee8467101e1d5c42489ca8a273ff40a4813527ba149c233846d08d228544bb8579101e21cc28989d2861b149c4028a150bfa281a044c527011217cc2e790f1245a1c3c519408988ce11b4234830d026a053c0a4808913022874407857913ae21cc289c87f0eae1622044c30d0292053c09a846708da11ac2c5857910e621e443f8869011202fc06f851312da15d44af451381be02fc293884f0f66144c503408982a205240a7813508d20cf40b1808906871fb41a1458b92de203c4e687570b650c36293846d08d20c3450a8a1d12de27fc42781f9052610f40b189950b1649849b0430d8a4e0c345198a0712ee1a6428989e28d33149c233846d156207e44de843d0e6e26642bb92eb0d31144e293846708d602fc06c80cf01be09144cc852b0dc6269428987df1ea90c3623388511302283c18680bf01b2033c122852b109626aa186c46908d607ec0fc82930baa10040b1921101de1544186485188da11a44278ab103f210f442888810b16058c149872112c52146233846d10ea234c2bb873713664d844c7484f817e036406780df10220914295884f132626842d982bf0e121d5c11c8f871395213e2338801131a212e424906f1c352006233846b10012046233846b12be20044b647258eea09d44088725100b17d42fb89fe8e4b09d43ba88110e4a2014439884b0442) (ReplayFast.packedGroup 6 0x32f219dcd371cb60cec62a48b581a20674072808f03ad159e681815d1276159c60f893707ae22d249bc31f0acd22d694e8b6b084e307c645821917a24b7c0bc88411a6622d49e48cde8acf307c62a8939126e159c5b5493d889a3d9a2b3c42507ae438410c8d3305322f421e4c3b5077e0f2466f8cbd08ba159a49dc15d06420c8c49cc939126e356c5e88c8b18aa0afc394c44d003e1ca466f493984322dac49bcce3106b1ebc49343138ea60f140b88e13106a0c4a216c42d1d2524ce1e4837a91bb10a440ec60325791d6e2258d370c06109477788dd108e1b6c1908c1e8677077c15f84490c0610941038eef0eb6086446888d916d61f3c40e833b1eaa24cc65e4935811e008a499c0bf156124be3a98e1310fe4c12495c13f125524b60a58153004524ae39a84429253184c9168927a17e1c0c1c9436f86de1e2c3f448df87ae2fa23d2c479232516163a6856520521e922a5c5850a9520ce3a6864a901b380c53b45718ae207d23dac5650f6919c633892b08db70f5c232464b8e9e2aaa19fcdcd26c105765658abb15b2057411e8e191652294454781dd0c0a109c2268e1b11d6211c19f8ad527922034557433f89d21f4c568431990ea0d1a16ad2b111be39fa11ecb29063229a211cc1df0aca192a0aecad902ba08e455d8e19151e2b2c3bf86db08922b2c53e86e30c06236440e8f551066359a11ccadb1c3229f454782bf157611242128acb124e29446b381dd0c0a386c38488e311d608e43f9881b07fe211c07781f505aa0c9c1fb8213026a0cfc11e83b506d22a82493ce1914fa2a3c55d81e900221174391851c924b03b408d415d9596057456c892714fa29a45478abb0852112c9b0892511b9249e17c8603157629f4534831908fa1b8c419c5751dde2a8446c8439103a259c28b415d95b62b644198a8f14d20c6453e8abb084a11340ae88eb124b211c23283d7064229da0aecabb089a182c95884ff15aa1d1c3a78aaf08b60574490832b04e606641d9483394d2149c53e431995760864528426983ba38742b2831882bb3ff49ee845b1dce4cd40ae812b04d20eca1c3c8e7104a239441983869247290c3ab8a4c924310e43ea814d092a4c9a3e9c5650fa5247e1958370923b157c40c491ba4ce0bda33cc43f0de219e438b49178de219fa48ac4f50261244e5228ab5027e2a52351c4e70d46137a480c8ed045233c20b3c6d102ce2402488c8e524be48c2487c493198524360b387572461242e084925c920f0f746ed4839886e207a325ccaf1071176e16f864a8b6b0b1c47942bb820607c416e852b0baa17840c686610575047e06f843d1ba616d40fc82dd0bb6053408f881e91db08a4476415da66a3aa40ae49018eae4c0a476c901031e23b40968cff0da21d5c0b388e524be48c467c48ed920223b445782dd11aa31bc295831f031a30f424a851524ba3412482c5510565240e9b08c52920308945a648ff831e33fa47ec021184523ee2a8875704c523e6474855119cd21369ee93351ff9160e2c1884c831f23bc30c81f1031d23be4778a69044223de4778aba911b223477348f5971a1b8c5ea48f388b64c32478c425170123be11488ed843e2ee23a0c0fd0202008a1e7c093079e1d0246ac5f70f3b15442b1435786ae1e72464c5510d9922f622b8d2e916f03bc285484f97aa4d845c6465b8cb613d236dca7d26c22b6a32dc6db083d035608f80d48a17115c285402d850a00b21b1c363109d17a622e865a847717a411d48b5889e2cd216dc42505b51a36334868c810f069c043465981de08e223ec44908962e620c7c18f08fa22d4114822114c511f60c788b508fa089c11493c914922aa40aa8a990cb22b32329c3c119ad11f645a818f044e08a43298a48831f063c45e88b7031e4f2423e82250aa233cc5a28cc502aa196464f48b7831e22dc45ec47d043e15445d948b7916a2acc1128653168907b621d81ed0f2922d62a8818e915f1544678447d8aa22aca23dc5fb0bee2c72044c47d08f60222162c2c3058a13d2456cccf26c230c2425c5f70bea2b22418cfd50a1244aa286c13b19410fde21292de831f14341108229031e2964531869f14c9063e2868229031e186c9e4865302aa1b9c1f387ab07ee2046380915d0e661cc454d452390f6148a1fbc7010c362a8c569873507ed194e30d88af016d063e2868229044e186c45d8a49147e18649e4818f1485081e214820687e30e049318522831f0f0c224874f0a16386c07788e511d6083c419884702c60fc20aac619031e055406c80cf0fda065410741558c32063c0aa8343032a1fb4408450d8a1a4f24329821f17222ecc2fb85628f7b1c241ab87a28ca72acc54287bd14bd055621c815503f1143630d88ad044a087c2868b45198a2ecc45786cd016e4522286c5f706ae20c442540b78c321de485f861324ba4f7405b86530a1922be30c81e10f564ccc309925d1ffa4f74286814d0ca61c6c430c0b710c122b65598aa50bee1b32408d211081a20441bf48ab89e64b9a23ad19d238e12a48ba404584b601240228474842b4e9410a48a586aa477210ace171bca0852451c6a91f5d1dae39a8bc88d93192436442159c2e360c10a475d858602f2148c49700f50a0e3ae828305160a44860470f8ed61c3c7bb828d22150a0e14190fe913f079494548938bf217dc56640d58046))) (q (q (ReplayFast.packedGroup 6 0x2e1a06ccac102a22ac406780d9092a039404781d28f0f026449a477b91da2ada180c2bf06011c7e2fc85f517911b16074871f04422f3438f8227044208a430d8aef0d8a29a238fc61b177233fc10f821b15762d34362cce30f62186c21c835b031e0c36560815115620c3406c80cf092a16ec24480e5011e05140e983e30d8e158432146718bf617d45b1441b8836316a309c32b08720544558852584ea253220dc525083603a43098221044e2b844388b9507e22e4a309cb9104362c6c21c835b09b223f4633423990ea08e2292c41b01d21494110821b18e2338c58d452597222e6c11385248b8317ec2fa8b1e8a4b338c570441b98b603a4292841b1202088452c45258c3608ce00e88ba81d303a41198c6e88372a144768c6686af194473940e981d208cc65340e984660d5c30d87af07921c44074875f093e1492074c27103c6186c30c895126c6054c2058401081a224420d8563115e0c9412780e906e1127e3a6877a84c717ec0ee856504c6127c2c44519915a33121abc23306ae14645228ab5003a1a7c5594519920200745a6447b91c6234c87c8b4686af08cc1128aba846711ec119851918ae17dc1ab8227162e16cc62c852391f24c8228cc23308f60d5c17d8227162d0d5e119847b04522a02119c47b0c361ebc11982270a320d5c59880d512511466113823308f60bec598423388f6089c1198901154108ce11993cf16610de61e1879e86af1464384837906ae43c406a8b2b165e15443624357985630a43a685f706ad0de622482bf0e460de464d8c910ce23252119c4490c361eac291839d026a17041148aa3153a08cc54d45c1a7921b9c1f3822910222a8a291c229148114662d9936d116e2caa06ad2130cde17040a485d901a911ee28c8613044e148c138847b163a09c41e488c91631148e309818f12022a345448a8b2642148c4744613803a089c5914519844e186c3d78613079209c428c875f0e22183c388875f1b5a00d4903460f8e9a149638492068a33078c4a8861926c6061404c81530816100420685bb08360c94127837101d2036c20a90ba81d3093c04c80dd0c1e03a485d86f30a4a146438f43578aa20d5a1e4c45d06564e5c1ef81831b6e0b741e446138f0e20cc4808613253a089c52846138c361e1c3d78833031e170c480822714a2184c3af91ef0eeb1d343ba48338f0e4f3c499478792e21e1c1138901031e186c3d58a51023e1d7c2e1883323dd25c63c380eb12651e1e4b889010f0d25c600e8933844e08a45284787844e24cc70d88e311a61e1a392c55b01fe1fb41f9872492df2d6c28e8b6711f62d8a499ca5308720d6c878879d159909c69168ab101b2033c138418592a2054c4a88185013207523cfc75309f9183e30786f512711dc63ab89110da117263688b048b1b1ccc3b888c1118621fc469858c88ff115495343f98132072c2e443cb9a0632f405b8d3707960c8c1fc83cb063e11fa1e5c93312e20c844b783cb0f3e2fca4b7c44d12dd25c64998971076e0f2c62a8c8b15b2337c00fc2bf003d11fe211847f191525c6645844912dd24ce4998321079a25e44b7c37b1a5924ce2268c1f126634b24b6c5ff0f6925ae7c68fab09523e023ffc4030ffd2596006800903490a2e4b2896b05160a547b1496ba22e0a247d44969856e0fb24b3c06f254a066a4b2d14d1ede0a348834963a6563e524b0c04b0915257e005800902492576005942a92b30c8c37e494f996e457242bc129260d0ea69d288570235020e04183a8923743cc48d4855858a17c205bcd03016e253c42a495783ae0d840ea419d830e06724aac17d127d06760be819c92a746bc8c591c9094e0512103c07503ad02de05b939d040d232e465877692a34db456087ec84e309142eb85d50422083c20580ff0fda09c4099494fa53a02da37bc0ef0ded25360e9894b81422ae216bc43b05ad159e21582bf0acd25263a78453117a238c7f6494781de144a05bc0b71a0525163ac83b2928714f48974941928206ec0d88f4692833dc40d790888e1b1c343d0493f8142489a49dd3ab00ee137a0b3c56502cd1ca639c84d6816f31542128729016e337c49d8bd1024e34cc1908c1f126f0efc49e40b78e5202dc692893708de24fa49bc0b71a4a24dc5e843838e12483441083830f9d1ca662a8c8b057e109405b8d2512762f44394893f95b24f3c42a493b816e349449bd3cf126d24e621d8dfc924f028c2ad811a8f3f040c9cb879e885b0d1c5a9842c91bf1d1c01b479f879a2a7a1fcc3cd11bd02de27b8207034e1e7c4938a4719be2f443d7874f10aa0e4c05b8ffd0ebe0fe48af49278f3e13dc10387af17a2184c42ac22316d5184e30982dd1242249a3cfc4f7043a081a022c4410c264df402247999c261e64875437386e64db23adc827125519663a690c31b51159e384879e879303ec050892d03a5081e1038d2486f319649cb433b847e4322103cd030ace057419d82071a6e2f44301829908de0c7c6998cdf1cb6215436842078676159c3d6815d1a6e2f446458429040e0c8c60f83c908fd081e69b86030852113437e8e5b18aa3c247778207057e234400f87cf241a337c1bc86d1215a061469940d581be1fb41a1818101a90cee2b3833b063e396c3ad8c548933053c0fd433b8ace057469b8c8b0676126449bc21916d5126626c8d2d0932) (ReplayFast.packedGroup 6 0x1442fa805f01d20bec3ce8e1b11c6234c5738d2680a3017c07482fb0b66014463e87b319110146482805f05f6319a015c5f5043e007c02f80e90b660bec0f48203034e00847fe93dd24ba172c0228149019e197c40787ed048a0144047875f041a1114064817b0302127c3d0822b11c623a43fe88bd10f61f346b88e2d1d36187c25a802b0109032663580c918b9087e00f805f01d216cc17d82310466087c8788449275e15d46954233990231ec8028522846308c422485f5003e017c07485b305f6087c1b6869f0aea348a118c01f00be03a42d982fb043e0db463e83f11911087e00f82fb03e3008430d883483031e7461a417b8f3a3312064c8fb18cd017e0f8852b020617542f0818102f6125433084990045007e02f801f0192089c10f8ced19ea4db414c80ef0a1631a210fc0c9044e007c02f922f1a3a15442b1861f18d22264237920d2481032600f805f245e2d5c10f80c916bd087e9b6829901de142c58f4183876e24f2064c5510ac6187c58f889908de4834131401f80be48bc00f82270192087c010818303ba09741198551046109769cb93c901de33bc2858c6a8467331461a894918cd08c630f85631136319c1188c22843f00840c1829919de30e470e85510fe6064e44d861e830703a414c8ca28193064c0108183043e0084064818284631fcc70e421f98ce09a461141938042060c295846f02c61dc466282691861060e074846f043e323a045d20d0115007e02f922f0326060c9cb93c901de007c5ac850b1641007e11982b3003e154458e418380be48bc0c98021030608c459b879d163108c61198d4b046108ce585879d160508c6366855108562c745a28b37076e4b7a0c9c05f053211bc4b74183965603a414c846f165e23ec592405f8042017c2fd85f50c3a2c342fd85f5165a22442fa85fb0b9a11341188b3903062d7c9b68299032508c62e6939708de064e07787070b81060e2e78329076e159c1c485c102c614aa064ce1b0632238a02fc05f0192089c0c1418f86520ef4216418383ba03a40c793972792060c22e80ef18de115c38487a311c62394473925f104a30f415f8eeb060e0c9c67f8cf904ba0fd41d9418f81d231bc0ee8e1b11c630f445e8ccc8193017c06440f99c36109422683b7243503265a680e9089a022c48488ea8117386c591405f80420a641d8852b020611bc3918163030205ec12283f30982046c190854d00be089c0458ca117f633d4663832907720e22045c08b1132187a045d20d10fe022c1388cc881171b4467f405f8042187c5a68899114248344238231084a1134232833d0e41008601085f50bee017c04589011591022e02f8021003a17d42fd8a4b0452224202fc0210be648b433840218042017c480808b14d2008402f83390156032415d80dd920222e2064c61b0f5e00840c789010ebe13e4325841a80bf0ce401080ab0c3608cc081852b024e1c8c27b82f90116117c0c9802501ba13042e384c30f5e407c7f491a9015a017c07c87e10fae0324112c2251165130606e855b013a046a22fc339004202ac30d8233024e00743d7875f0836127c113822912450cf6368851c84e3243c19e402189820ce4074852b02f606042378103076209c422f93630c36008439183f3125a249c08d84c30a9a1ebc30d85bf0c3e3fa4835889903d61d7c30d85bf23de3b8480f91a91b5a150c2c142318b922c3a010c339098203a4237845f26c614ac0c081f10baa040c138861b0462184c36280210e76089c5ad46c58d8a1b6c61846138dfa1d7c309874b044e2da43a680f521a62d723a5c6db199d1cee66286db915e1b32362c2271625184e58a8227187d08c63d7843b12721e54060927f0e721cec11881ef0639130636d86c50c2621c4671808b0e9610cc0108ba709822ef23a5cbaf11922f0a36dc6c50c26338c0458b85171e10a43cf42d5826a0b52362c08b0a332bbc23dc22717710e4e4b2930b243203b2186c4250db5098e3688b38843f1d3c36888e524be098a045c08b003a0e4c110821f061a29e45598abd156a063c219877b0e621d2a186c08b0726184c30d87ab04060074110830d19f2116424f87a111c6234c28c884f19fd022e110821b0c36080c0458393169e10cc19c847b0d8a19543a5447b8c36080c045822104360e4c5a78433117611ec79d92f309fe2ccc46f8b48909f05c43b843938442087c0ef884f003a3ff467181351566063c55a877b08b20e4a427c22104362d32419c447175d20464278bc08c270f7c30946a986d600042da46558e622d1a147c28f11463dda147c28f19564332147c28f0d5243fa2dac32b1bee24b40f385b4876314ac0f885e10206026432a824486cb0d941d8476588b609cc4284723858e03f427880d301791bee93f831c8d7b499c92646bb895e468a2e1c03d258913e62c0875f0e9a106e30d85c323dd0fd63a3826280b71c3c02d876485af1aec35e80f284731beca0085f081571b1420d80e91022186c11980ab112620cc1108ab3156a2af4979873107ea238c11c88e8815702ac7fe8135253a186c11982d703be1154110927115662ad41c9d2f305aa1f4c47484f919cd0b5e52f880514ca295c22b92b125ee0afc212872311c61cac8708a5d10360e4c2e883b506560b5a419ca5f14ca009c53548118452087c30d823311da2eca3cfcb830982)) (q (ReplayFast.packedGroup 6 0xc1618c830508a1117e23f870901ee152a228ccc119760ef60138cb8860b0c643d483bd23ce1d7c18287010e9a48241b687331a610c6618c801f016e182c2288b3104322e82228d1e70cc632ec22692b111ca497c65c8cb11f8a326218cc319077b4ebc1aacbcd04322d9a1a5cbc704322d8a18cc01f016e479c9d7830599ba2d9c6948f3f0eb50a461488b9f0e622e8a148c7330ed508ce452872b11160d548ef422992c608a48df84b522f908a625c92a0844f007c380894e844b089460c873317cd0896398873517d5088600f9078843f18542dc93ba8437108c11941ada4f6380c5fb419386520ef41a58450824f1cd48f681cf22b903ae179870a81d3077c4b640dd8e9a11649c440ab803e336a010c329077a1fda00fc021044e0884114801f01d2037451d8a4d024e28fc2408021044e0374114801f044228ec0748a4d015629049e482311485037607480dd003e00841148221003a03ac10d846b14b503ae074801f004208a4110845f032606b410f80dd0c2203ac07080e9003e00841148a8b159e29ec30c8224843f007c010822915ce1cdc46888d7241a20ac70d821e835b007c477419381ba184407580e1035a03a400f80210452064c56b8a7f024e18645488225928e0dfa074c01f004208a4110829114d1008600f8225169a03a423d812719fe125c18280eb0042329c18c84970cda33e224bc0e908f6007c0938291156d03a623d831918de03a422b87090f46238c4698ae719f111ee00f88f688df12fc46088c3241a20a49ac87a086332d340d68d048157007c18c80aa88d7049c54e44698ef2223222fca69024e2b52221c44b1065087e14880dd043e2a341ce93c9026a110c541443d8e9a36b20fdc7450d9e07ea217d3cf253a24a209ec35b117504e6489850d027204f45a3442d960e2c9c11f8af48837259443c43f5a79e24a21f8c17d015d0f2637a90068523007c14880e915420c6618f802085230c6414880dd073a04d4058801f15a10c6606e801f05224f3c56d4291803e22e20d6d3cf01b9064e55e822114d5037606e822101ba007c1828ab30bee064c47f40dd86320c7c01080dd003e0c141f8852b109a2a8418281ad07920c140d6829115b50fc6182801f14d10c6600f8305063206b42b18a8e87930c14564875515990a463aa851514f5037600f80dc843f28fc1138a84843702ac0748a5a82c31c245cc405f8432329a00fc01f063e017a06ac70918dd017e06a821b00bd035606a801f043e11ec02f40d581aa11341e440d582c20fc41fa8bb900be035491f88d1241a455c63740d580be0a44680846b01a90fd6113805e87e3017c113911d247e34120b0c05f044e05841e4c45718dd058602f8227003e186c3d78161115e17ec3de8c6e877309140cd43b18e9a1cb20fcc4e90a8d0356638850b19e5022e398841680e7108c984405f803e186c045805f253a037c26c843d03f204d40398ca719f234146788ae70e6e02c446d8cff10f6200467485bb0f621c048f6407380be007c06f843d03f204d426c929d01aa022c30d822107622f545e38bc10e6e1ec438080730eaa140c7fa43b184422e8202fcb4d00be0356045801f01aa0c7c59188d516b5022e00f80eb169a007c075805f09ee007c075808a80e717fc039438987be16d21a6d28d12350cf61e987768463108c1184301889e0c02193c0010d3106b60d6815c8633212c0ae430788de0f22055c33901550c160d389008577079438d42b189960ac2153c55d0609022e153801f043e0c7c21785f90e661e1404588d0854f0a9c1138cf10523089c1488d04854f2d6c5b78291a73e007a10fc31f01d106ce26f81b309cd0836367898503b107c64b281d2832723e4979409787a21962042d0ef03ae014609481a4803f0834010801f184e30dc0288c35043e1ecc61f401f841a0144010861b003e1dfc153820d00a233c200fc20d00a2008430d81f1054e07c4148820d00a2021400f8ffd24ba025c09a80bf028a064c67c41f1841a014404281f119e50ace39a83d10d6e232c1a642918042007c0428051041a0a4430d821f054f1bf43d882710e02217c90142918c362ecc64f8cf319de01147fe925d24e233b409a865f0e6a1374047887310fa20bc3e28451069a33145fc827507c209b449f890b057a01ec26285be84e31b8c68242638316489a04bcffd24ba197c04793dd019e03940a485cb0b7616c404b849709be138c08583fb054e0a420c9c5f70aaa11e40c9825d90ca21d42b9423388d208c622393ca84571b8c69a420d8442007c028821f1022236c43d820c843f01440f88084841b201426a8bc083030f4460040738e6e2b9c975857e80a302149e7818119f6007c1ce8149026a039c0708611004208346828cf900a2329c39b8ae711ae21dc10f857f08ee4fc429684f109de008c37c808f00e619dc27085530289087e0c0821e80a315343aa8050841b0604042835b080a0e740a480e7279e0384106854d00a2341410fc75519f10606042801f279e088438f835b08420e7409a8021043e06045e38ba10e6e0f34397421f84422f52106c8cd126a046a0c0c0210f0a2f1c39b8ba082f704a40af40c9a38a45c42848fe0810b007c02f8b4d0436146202fc2210a3101460108ca68057108c0c1401f803e0bec02f821f005649c4634879d19d900ae00f821f0056) (q (ReplayFast.packedGroup 6 0x33c208eccf1023a049e0448d20823b080c078850b1652313430693b50abe341c08e8d271ffa04d468e8527056631fc1908c12823b33c4225866b1a39035e06b8bcc8113022406b811d073e049a08ec21901af04dc0b780d723ce047466c83c30112191c5b1411d81ae04dc0b791e70c2e38640448581060a04740bc82d58abe16f434f41798e2216043af8b5518ee1c2466984270e9a05e41e18c0b07c6456208ec44d099d035e044813702de2f1c57785650c0211343a692b111ca497c5a1858902c6124406b84931775035e2af85bd0146137c0ea847705a9018e22692b111ca497c5a185650e9a162403187c111c621d497b93890aee1dbc1e183d7023a1a4425480d682df04dc044816f14d2088c577416f811205bc568822316c505be0b782fb84460bea0b7c6171c3202245288a8f084e11243a692b102f2239453b925f16860c8c0b18a7d041e0afc37b4089811204de05b816f09f1022604481e9073e2ca4074805f06b604dc5e38c5123ce386428e80f919090d6e0ae8a690a22064e9e787a882df009c2e7413783d20e7c074836d00bd02260f4839f011203a49d7805e824f049c225858114a22d8c18285650e9a4ac4472925f1c262d0c2c4851d02c6124c1ef81d701462d52093c08908964ebc02f80e914a22d8c2de85650e9a4ac42388b54816302240588adb16de4f5c02f836d1a6102c6058802716c502c604480e9024e2ca4214805f079a02c4225837b0896398c2e940b180be1ccc2ae835b073a4d1420184010e0204d40e685bd039e070c05881931ee6343489e851d095e0eb431f9130824f03a402f815d073a04d40588ad081d34f5c00e815c8113077c2848551016e173c2148089245a21c42f9850b09f213a43da4089816e173c21487b10bea017c1e6873309f2089c3808565016213f42ff8381026e03a409391ed0e921d4446b839d039221dc28590b30aee13b4275816f01110e7e17d839f078308742ad439f85f612fc59483d9043a155c5c642fb8cda1b6c17d839f08ba00445b1439f8db619b428e8b6307822ca4628842512790bee3d483d90db619b40d3839f1c32160438884690c1e0bea234c46904910e7e2c0875f08ba19f41cf914b16c611a623487dc8db713e4336c0270e9a19b40b381630a3a117433e86d1816e173a2c6c3d30b190e9e30583a68d9f023c04c81c7039a044c086816a8d9b25ac36684b109564622366d1ad096e459a362c94b03b11aa62dc83728d3f18dc99e863086e74db41b985d702224c9234cc00f0c2e183432f814f0fda0dfa234c55f0b890aee0aa860d0c2e1de49e78ee708d2497443082ba8d1f182c2e293248ce331941bc8c5e8b1b1d342c6466d92224c6a330c32b0d524b32325d2f3110e2d0a103cd91040e214a1fdc3fb0f05187e1c487da8c3b23d45e0461b9626434c5ad461991e6259413c40b585fa0bcc05a461390461e02308cf99035e426a2fdcfb703764562035c28500d514967d881bb22a905461958ab102a2136421c8524865b093419645718432138a2b5c0db2631154e2ad8509043215522a4c50d04be171a1fcc1c507f112762b591fc877b10a495e42e58ba21104172925c85f72c8c1118a8e846b1de409892c8821713a42fe84790a9e20f202fcca70216330411a8aa100be2cc417d842e80bf154c02f8ba1046a2a848f38c99088e042c660860b077a32ec14c93b526da316c2a680ef0aba127465a43bd83d208d45508581060908d60d3810b1982017c5d0855304462cc43be884d253a316c83f8c2d01de08d2085c10b19760ef4653410b82162a8402f8ba1279232645d88cb8821732e4653855300be2e848f38c9902162cc42d983791975042e2ff8ca70852154c02f8ba123ce326470c8c5b089e07740f4830526da16e4077847f0e1232d470d84e911c615243f988d30f7636242b8868e80bf042c02f8b30803f007c76140b7803e02da0aec01f02b900a600f80288bf3007c72d43d5803e0f522fbc01f191917d600f8a2a8b9f007c69b45cd803e2db22e4c01f1679171e00f8cca8b83007c68545bf803e2f122dac01f19ed16c600f8c828b07007c688457f803e2f2a2bac01f19f915ce00f8d32845f007c1174567803e2eaa2b1c01f176d156e00f8bd08aab007c6814553803e32f22a8c01f15b1152e00f8c3a8a8f007c62a4543803e306a291c01f16c1146600f8c1e8a2b007c645450d803e31b2285c01f1a49142600f8b6a89f3007c69644f1803e337a271c01f17a5137600f8d1887eb007c68b410b803e32f430684e315420fd465d86150b72042c31943f589c62a8417d84dd07ea329c1de8cc089c7087465344dd803e2ca465e42fb85f6042c5d042fb803e32f43068cb90cc6003c2d982fb1962164c9418cbb196a11e4249854f22c218b48b1410b8216329c10e8aa0821732e43d484dd1976007c65e860b276a16e430a8cb925c6157c65a8cb108f2017c598925d0b964f74067810b20220394102908c89bb329c22c821d154216040ef8305279e4eb465a406980ee01a427044d58446085c5dc44cb969a12fe10e8aee8933046c190819a892f18343ea40739c36482c039448189864a0c7e490ef03a911fe304883e88f7180c0ef845f89d2386c47188e711d21eec3e187f908bd11ae10c8bcc88a3157c2de88130cc50f2e2598144860b0c1418cc01f0795) (ReplayFast.packedGroup 6 0xd1e19186c6812f0c1430a92e30d8e0c4c93d84890f7e21e404b81d8866b2dbc591851d1eba2d8a189cbbb04322d52146c31909b202ac2a9818506690a26342867e84071574071865d082e046c4ae8ac2819310fc07183c90236257406440ab815616f42dc8b290646049c146835119d233e46008cff0d6e1d34101805f0e6a0f441a3886b0ee5080e18f8323007e02ac2de86c71652080c146835119d233e460085b919fe31bc5dc8313199a1adc21f83df0656042c1b783c9052a03c486884791efe4494144910e86df491c72380c882171574316810a86a3049c2dc8349811211aa146c0ab0b7a16e4191831f23ce003c13b828d011200d466e8c87183a0e1c742428d8ebe1b1c6748c0118de333424f92dd04be4462101c7a9015616f41018ce9040602ac2de85b904a5080e18f803f015616f4183801906461b1c2dc8b2904060c1420a864307d2045c3138621283a18fca19937b250619443278013002a13d42b685f11cae383c6ba8f1b1dee502414684bc860f157407185110236257423b4203815616f418f8323007e341410186c70b722ca420a8701092e4b748fc42038b7a1b1c2dc864307d21574088941d20fe080a14ac597052a12d42538f8a852b3dfc257916484a7022468940ab86460c7c05b80ab0b761ec401486c7003e4dba055c31909b202dc01f8323063e1ec418380ab0075094687e82528157007c3888fb901560f7c195915b052a0a248fb8251223d02ae3af80aa860f02dc3d883070ebe007c38880ab8156481a19ac555026f04dc2b9432798de2ee467f869b19990ace0788b4d18de2ee467f81dd0c0a117a133c7ed20fd080e0788bb919fe11ec63741b38366046a0c0c43f0dd61f7a0bbd3250249025e0c583e480c7106442a403f856604641d6860b276a05dc0318305007d018e15983ad0c16060419a8119276a028c0bb8099012e080c0e681c700c5080e04b82b3075a182c0c0843f0232043408980a30132023c191831f0d3e11c42ef85e50eba1e1c150826723fa05f41b48461064d025e159810d022604640e8820308e21d7201fc2b3075a182c0c0832301461b1c08c810d022605dc047803f012e0f940e8869f08e2177c3ae878706620fe201fc0a3276a051404c815f02520734240803f1771060608c86cf2649025e04c80a3075a10fc064832305661b1c08c860b276a04340898145012e071c22484c308e21c5c3ae93b325ba1e1c9d4817d093e254a04bc09901460eb421f80c90566046430593b5012e0cd2064cac309124dd438e4097828a10fc08c810d02260c8c18f83c9012e1cac33f8351000e1b1c600805f06924b741e89046812f1b1c064878b030231945fb8ce5012e32720c0c73f0302017a031c323087e043408981190bb60dbc43383510e0a4b2439580c901e2133c1ad834b179a181403144cf84320d6a064c6c7028a03c496e80c8875b0acc08681130232028c0bb809906461b1c3d486370b721b3c0e881cd038e11dc244849d0eba133c21b83ac899f1c0424b83ca893b176431e4497860a217a1e5d1d523f20f2c8cb44778c120cdc69e85e1181111c62ec903a88d321749da444985de0b8c0518019021a044c04c831f08d217642ee875d0f0e0914224446985de0b8c0518019056604340898119063e4c9431885e10bca1d743c3844982fa04bc97d44178c1239ac97143a187424e0a064cbb92042032428385011fb10eb604c808f0f0e0a8424e436d80c22dc48a143358566046431b81c7039a0434089860b087e18d493587950bbe178437882e3017a1e1c09991fd066a1d0a159c31901320c8c159830712a213c436885550a3215cc2148936856705dc2a942038132023c150811901460c8c1fc81d10d8e175c2ef8631016e1ec401491e0824f16e41ad410b8116057409393d7040603c42af814502160acc1b6835b27ae157c07885b9082a2d8c23c918486db03c4045815d024e080c2af814502160acc10c86051a0a0db42dc9201082a33e42ec8479075a0f8c36392dd22f90eb656083ad0ad6075c07288b50586044405e43ad811e026408a810f0ece1e1a1b6ccff01e213a40ef8cf908f21cc42b28a610fe9042e9eb860b08760e9c935872b0dbe48041ad821919f233fc2b2810a86b72d340448b668567022c0ae812727ae0acc078835b21a60864138435b8dfa022c0ae812727ae0acc1ad81270abe022c0ae93d7040603c41b6814501e20d2c93287a486db045c7f78b4c86b71bf49eb82b30406157c0a280f1076a0f8c363811706b62d3406292dd1fd50d6e22582191ea620745b742b3987a097610c8b12824f022c0ae82030aa6045c558408b824e087410b80f1169a155467f84390c1a125c28b8cf9124204d405f85fd0116045c38c8ce908f20acc471886510ea097420b87970e5614dc36f867e856711643d0939b0e8e1d3c28e81990eca0352045c21d0aaa085c5a68b29187a1834682827126c2235c46c887710d2022c2a6855f0a1e11e4674408b8aaa1c640458ce8824f08740b2864b19f103c6678804381e2057428581271782386463f82b316b62ca46268e1b084a144c47580ef108e084c96f80430ca50ace078816f84460572093c0f1023b08740ae40f18a16047402f93d719e203c40b78185024d05be678850b0b72049a08ec11d178205bc28581798b7224741b9416f824e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca401f83230165021e026804109a6024c01c800100ce2ca401f8323010e02ce16083db00c9021e21b803f063e4c1c462801b025604141b582e90235013602084d300720004594803f063e013498388c50036041408d80e300c10136020831f0002013439583b50b6e019c59482d50585013601f832307d6021c21b8039009a0bac9338d3d0cfe1ea419b408781c6036c174932d00990106043804126ee044c01c8489018e1ea423b40878072000418f8087060e03243d440ab879e0b02049c03900020c8c18f88b10156024c314808701c6046c4ae819b15860e3a055c03f1652215c19188b10072000418f85b709a2067c09180ab01c6259c08d40aba4ce4cb4247804d0c8a01941f68af71c05024e19188b10072000418f8307010f1224946895e809b10dc48f40398072157c2ae862d04d604640008b29007e0c8c18f848709121e6c322800904f60b8201cc55d0abe0464033803f064612240258667082a0fb2000c001022215742af8a73042610341a64001809a024c0f1803f0646021c1f5845d07da10dc1958c4509ea185c10893ff000217a4025837100824f240338b290d3e00e42e2813109a218a435582d51801021e02680010c2e019c594803f06460c7c049808705da044c06d8109015602cc539820f2706102c42b8195251a4cb41b584d102ee380c0ce408781260134000861700ce2ca401f8323010e043405580c30c52182c07f82f10422215c3f480d081ff0a743db86bd009603461e7904f036a3dda061c61703c618d43d48779030213d42f880c305c61a048798713091e16dc35e800d009615b41e787270582082c35340c3887e1de430b81e305e219fc1088595026102ae30b869e810f185c08d8087041d024e30b83230016006c06880fb04ce046c043c8b10d3d013618f871101c60c8c30b847f0a2200040338b29007e0a6c3d4843f0dea0bdc2098857009a1a3c10a941d032e0fac0558093010e410c820853b2091013659480010c2e144414d803f08fe1ea442b80e30dea10fc17b84130646030c08d80fb27b6019c18f85b7090a17a41d483eb01560a0c0ce81768003185c191831f00020ba417582df05ce1a240268ca50c7209dc40f93250c6a0ea49ed871127be499c25d86ed0f521d7c35982b880cf00fc191815d01c618242ae806700020bac16f82e7071e1b8480385311a7a013465285e70bde127411e80c3023603fc3f682a104f2082c0998367062508f601f823c84ef1c649ef4067807e05742ae80670c12038c296849d07921ea2033c03f02ba15740718323063e019c30b847f27b6030c08d80fb01fe0bbc24285e904ee0fac40642ef807e0574191806714ee08562ae80e30646185c23f80c30236144414d820b27b600fc18f85c5032e0854141429b81c608443d486f505e1030e08688b1041d019e01f815d00ce0c8c9ed833480cf2ca401f8323053600fc0ae806701860a0e01f8323066a0fac1418e030f524ddc06340c380ce00fc0ae855d0c12038c5948323063e0bbc97183370f52030c14d843f018e0e3c17882f70e564ddc209811b0d62066c1d98747083a297c542845527110bbe01f815d0aba038c69e80c3807e057437a806706362ca419183350f520a6c97486aa80cf00fc0ae855d0c12038c5948323063e0ea41a386370dca127419b85310bca0b8c17780c305360a3c02084d300cd0d1e18f803f02ba038c2ae8609066a1ea406386f526ee0e3c5bd811a866b15743b19344863700fc0ae855d0c12038c37990070a621a1424e8313818e1ea2178c4011aad0a56264806482eb0a542cb81750d0d0b86355806480c30574030820285ab088c1ad42c38586085c5da865917210b0e5a4865916350a3610e82230e2a2baa104cf2d1e6212cc79a420389aa2d320fcc4d5099506ce89391390a063f42042c21d010906763af83d907d64b140558087209a088c21e41778ebe127c3738f75036a4132055c3eb06d1021610b8b4480c3057411184be807f05dc042843703f20a3405580610abe11c401f831f0c161d8c9da8711033a0c6c17082f10d461b720cec7630abe046c0d9895d091e4cb448b417781560a34030855f268902160fc828d16520184055803f064624740bb83e5010a07620bbc31f007e02ac030828d165224742af8203268a10fc3b1819d03aa43bc9d5831b0096487c0bb419d8ec610fc2af8187033a05dc9d5800b0586499c24786f105ed080e030828d0baa0b520fcc28d08a2018204bcbb908aa03dc10487091b1d01ce2ff838480c302ac01f8323063e0a3404b80f100c233a467c8c0108f21b1c96e917d248e12243df84871ea2002443c81d90c8a4aba030c073063e00fc055828d012e1054030832303f2003c94186c724f6094a0fcc1f900c20d220fcc061051a2ca41ad409788fe080a030c073051a2ca40558323063e061430a92e301e210541a5806116aa2bfc23c86c70d6e45f2030c1850c2a4b8c078834b04322eec23c871102c21b1c030918880e70a3459480ab060a0dcc1a58323063e00fc055828d16520c141b9809721a2124430a92e301e2017c189847d068e01cc9da82290c1612243df887903b2062c1da833506f608645ea407388fa017c211854d06a20ed4232884110da01cc5778b2301ee07e2039c21916fa01cc5cc435183b2075c094815f0092380c5be821915fd) (ReplayFast.packedGroup 6 0x10e043805e806302ec20f401f813a017c00f85510aaa088c284821d0ab605542b984f90062059c278401f806213c400f8555088e1b440218509086a0ed495640438da202dc00f83b5013a017c26c801d156215542a384f90bf202fc16d8380803f1b4402b8573006213c43ab84530aaa10a498d88e311ce23ac412884700aa1454000854703060afc19f83f700be010c438850903ba0ffc00f8eb080ab000405b80570ae600c427887570aaa4c6c47188d30da202cc28494150f5a17e410c855b0a56015426183f50642124c28c83bf226902ce01884f10eae4c6c47188d30da20c7c2a380c3067e017c00e804280af00c427880570a2a02cc06c805f2106030e3688ae709f102ce2aa82990ab60864284405780ae03bc9b680f70ab5015e28980010a8d00c605b80310aaa02cc2ad8553043a15440a8805f079a015a059c555279204da055c3d300bd00c60568551006202ac2aa403180621544056c3df063102ae9e482fb0ae5027619c83188067023c1fc402da43a00b40198f88811b1924a0740878e663eca042c60b016d01b60788bdd0dc63082035c6970fa1019e0da81af206d018e79c81a91e91018624390f305910166313859480af1eac11340558e46040c29584c1048900fe8a691370a0e3f3a01cc6c10d461b1a019c4ad1f4100b625c86ba8003000418c8437007e00b409e815d00630f042aa402d800200fc018802d0aa100c600080b7063e007c38887ad1e26078c18c8437007e0c8c167801d1ba619bc06f9213029a055408f83430baa05cc40483d507423654714915b223e046c7dc91b906c20d742b09205220612943398285011900b62aa82230a11000618f8b2900ce0004872822301a9000603380010c2a185c0164003810a2ba41118bb280030c7c388800100ce2ca401f8323000600cc894803122ea0464088855f0192030c8c090dd0f721b32019c1b7036206ec82c90910b863e02018c003063e1c440008067165200fc19182cf00623e040da81af20b242448c094370252444401981c102b6056486b8339004a0a14120805480671294257941d22cd00c62a68003063e1c440008067165200fc191810d00ae03240189167095a1b1c8c440319f7a46242528fc923021674107829480070c7c3888067165200fc1918003023200c402c8033019212cc2538039229e3ef48974039836e06c401c907520da3ef482f4039a14a3ef484b4033864600fc5948067063e1c440018119006201640868113059e02740318033258a083c03283db0006019c018831f0e2200fc04e8b29059e044c086811900b2018c01992c500c200e2031c1b7228a018680784c7128500ce7e18ff90066140c05690690196136c3ec846320d9016689d81b70362018a018c00302320c7c388800100ce2ca401f832300b201848e1803101923f24363847480c741942e1909a80c31a7c2db80c907d61b1c9e491c70d6e019202cc003063e1c440338b290646016406484b3094e01847de8fc900da476c874859d20da06a485240618d8e46b202cc0030232015e34f8031813a04340898119165200fc19185b707d600c424e83370eba17a40304031864600fc1f6843707d60434365803120fe0634404881e8063019c016cb29010d000e18f87110002019c594803f06460b3c001854d005a015c064869f0b6e00c41f683eb036a06bc1ba805909c2434403186290f521b2c1e4806b206a4214852835d0cd21a4c066908080d70cac21b83970d86107c17182c50469018e83990b123ee447c0e086690d2603348814059807e0c8c18f8711000600b4594806700ae03242a6869f07d60fb41958031035e06d42db83b50d6a131403186e50c6a177483990b1237202ac951943700b24e3c881911f00d63fca031c6b5007e0c8c1f583ed06560ed418f87110002019c59486290f521b2c1e4867925664f0c3608651015621443f180630d4e20e40f28de902460562055c44508ba0a341014031859e0fb41f58339065600c41ca8397073211747b28f471f6e01940d48f3701560d747d582871ead02ae2628f8d0c7621649519297048e3d5a018c3391ada35ac167834f271e3d5c7908031048d015e25284b3096a1b1c7d5402d80ce250401684a5096a129c7d2941d1f1900b603389410a9a0004594803f06460c7c064802d21a201d495584e0805b250402b81b503764124884812902b2056c06d824f1fa6432c281802c80af25041678f651ee206dc79b812902b2056c06d824f1e423d5c281893080070c7c388800100ce2ca419180030166015c2af80c880af250425280c680070c7c191806700021c4405582cf01a23e643089113036a41948e18003094a12aca0e919c8007015c0e0816d0005034618f87110002019c594803f064604442af80c3018e03265aa822319d1031e36386cd0f723e9425b91da8187083c032814501023d1c794820509aa2bba055d0d10156129436386cc815702aca1b86110222157c9fc40ab92824e0c1d180ab01673e640dd913a815704442af838a8063201c0184093898e3f2201cd1450362427a000c03900022ca401f833500c1021e16a8202809b175c7ff404195861b8201cc067165200fc19180930082134c01c815b07da02aa01cc04109a600e40008b29007e0c7c043804d260e231417a801b01c60492026c04d0082134c049800100ce)) (q (ReplayFast.packedGroup 6 0xf7403280811efa046408986fd024106460ae8003042e03340d89123032206ec0db8f7d1c4e4152031c01f0c52189c9e4860900fa057411f8003042e033410a815d24ce1e6c3df8a7124ca018c1ee839b05c1085e5e38217043a2d1a10ac15d0006091c8bd41b1800606c40668bc7042e087410a41b1a11a06c4891407d803e16e40c583df00fa075a11fc60d003d020e1ef832b03a62534050840101050886110823582ba007c52893cf1576157430487a901124ce456a42218442000453e4221957608645348057151e007c30b842703ba113415f8e1b0e12144c47188e711d603bc1ff8825108e484418192df08ba0ddc5574215968e03345a2420fa2f2467c11b8f9c84173e3c1148f9a83db22a492a41cba3be08d48c141c586c6057a0c2c01f0c1a185c08b811106fd051e985811a823b088c61e410b88761de4304855d06560f7c0f683890416051c2cc852d0a5e1e2c24e40378656116c02b8321003e000427b80371a0a2ee43bc843b011605741ef83890416253455c86c50b32062c2de810b26f2049201bc00100ae061401b8bd504322dba01bc44d09ee015c1908001038a2bfc1ad8aef061a210490684ff0e8e00dc08e41c588761de427b832b00ae088c10c815d07be0e24044894d03162f320c2cc3d04ba2e320b9c1d3076a184a0b5c43508662c4a099cb47019a2d3c32a85ff0aca15dc4398877241a235c95883ef0f0904563f28380821f16e418240ad8dfa1c04036822523c901f62eb885d1106096203cd05703d63f6202ac07915fd00a60e8807d00aa028c0568029020f0c1400086c7016e261487a8c3d180208fc02f40fd99fe017c5dc8261199902de1ad807980f2086445f40ad8232028c0148fc9016e0f7c056805500fa29c436384cf01ef1d7c24f895300f305dc600402983a207140518079005102de0518029038a074405b8079823218540268079042902de1ef80a300aa07140e880b6813b176404e40b79f921d7c36388bf02e6162c8ef40af8e821932056c02903a2023c04c80a3038a072c97185df00820fcc8fe80af07c90106020820e80fb00a4019c1cb0c1a07f42018a4f03a20454067804d0065015601481c503a2072c30b8211081641fc04c810f0fda0134099403b876a4382014c0ad000201f402b80b7007605ac226802909c601cc2df4029814600ec03e83e502d6015405b81c5005203da02ac44d00ae02dc0478099020e03f455882a100aa08840c285670afe0de42df42218ae217320c2c0730432148a0b5c3e500fa015c0478099014600ec0e285c70ac605dc0b580ef01fa0a8402a85750f3216d20b5c0570ac602dc07bc6c70f62409410290a880fb023c04c80a3007607140e583b500fa06142e3854b0a1a15240bb8297102a208418080ef01ee044c0b541858396071401d80a3011e0f9405b8099076a01f4226818502260434558816b1ea608842e482190acd088612f8465108a205c2648296830b02dc2fb80730b6100ee0e283e5011e00ec9168ab1092a175c8fe403b83a20f94051808f007602dc0c287ab0442150c3af928301be46f2013c4b7004d091e2a78026848b12d401342418962009a11ec4af004d08de2558026846b12a40134229894e009a113c4b9004d05de35b802682e705dc8d1406783c205ca031c06700c508562dc8468841f157420b420b87be187a09cc1e902710826042895a840313443cd41ed87be1982035c1490d31017602e806a83cb02140f641c1810a0ae20d4c3a7016d067e04292c8833b113c1c14159801211b202dc28100b500f63068a4f007a225a082c95d020a056207bc0f70ac5066e0008324832f16842cd85a70246146c17a41839afa0da43ed92c7034906062af80a3046e053c247893a82ef42742c391de82eb196c2f8417388720d8c100416d8cae1b4c39e413f97f62bd409f8be082cf476c13291a282ab4a0c26181d7118905460ec866702b9053601385ab24aa49ea0a2c0270d7e4d5c93d413d8bd6179c41b85a30765031e64380c718dd04de38880d5093e47a2054c0a101461b1c013808f009a0fe410c836c801b003400a80a8807300e409141258d8e0362081c10302760d6a082c01b002a0412091c22909ce009a08fc0270d8e08a2081ccf9018e34a207fc3db07b2300207cc5071a8902ee01380bb114e1902071d0030512122a06fc493004d02060408026805b1394016802681b706cc7e585011f9903662708175004d034693d80268197174439580ca819b11e401340cb87a61d342374027804e33a2063c223073d030e00f86150b721a7a013c01f028a030c0138b5504462b12013c253028a007c2d982bb028a031c66993c9004e479c2e287a90491009e26e8583004e1702063c375028a034406680cb01b24ee45aa8b29018e03e45ba85ff1885031e70c8a870b66031a06cce1918f203e479f8d0f1892209c594892b16a9032e06880cd028a38641118b551652032c63c80f91891032e3a7844d019503463a783c309ba13f42e040cd8e9e0f0c066814501861d3c1e18ac709fa2afa066c14504462d54066815504a50336594923b19662ddc65640cb8e661c32064c6b90f51031e63c8c730ce231d2061c6a904a502ee10480bb20a612e482b40bb896e12d483140b3a506004c00a838c813b17843194087a48e43ea02bce19003d01563c385690065) (q (ReplayFast.packedGroup 6 0x40ae8057003e00442de80b30d8e003c05780d90c5a189c00a80670dfa1d7c02d80f280cf1b1c00780af01b204440cd8001085e02dc017885300ce0244701875f076246bc8c582371f59019e93587910802101421d80eb063900be32886450182055a00ac01f0b7a1b1c00780af01b2189c31681170032066c00a830f00ea0c240e9875f00ce10bc87780b7087606a49358365005e0ec477940678ebe1b1c00086fd00ce0a3c079c06d076203d2033c19b06120c3c363800f00024dfc0338363016e3bda00ac01f0b7a1b1c00780af01b2189c31686210222045c00c819b000201ec0e18a4f016e005438780c4802b004c07980c1002a103c20c86fa802b05b400a801309ea08e2079d26b0f22101c21d82f31229031637e806d23e902ce00f815d002216f4363801900ae00042bd80c50c4218b4313928326ae002432886450c9e030412b81570166380c036807e818b007c0ae80110b7a015c33a800f02ba007c02b80110b7a02bc062857b0d8e007c007800125060d049ab801302361914076825701d214cc7018357044a0f2a062c15d00ae004400f85bd0032000431186290189033e8c78fb1048a4732063c675018b4a0c1a093570026046c328864f01da078405940af89121efc0f840ad815a45a411e8f82815b0914105401182ba075c02b800f02a204a40d2807500ee02b43af8010815b007c000860d01d207ec05786c7005a380c08b925d015902be00f855f09be02962e593448023007c0eb800f02a204a40d2807500ee01bc4b280010726046c2af86c70022380c106939506ce0d4c104828b01370194012c0250c39004636381510002004404d820d06ce08ca008c01102a1026e36381ad0112307202bc01f02ba003c00086150b72066c05280c30abe046408b811103ae05440c4817f0136002c16380af0bce13cc2468057063a100428b815e813705fc0c485b902a2185401187bf015616e40a8814f0d8e083411993b3040e026a055c6c90b4a16a40a640a582ba066c00f85b901d22b04052810d022604643c384710c990296560819b003e16e430a800f0002075c0a8818902a624b43a080c30abe045c363864d0bce0274279848d00ae15043d4820906ce026e701806b95fe300410c8b7c80af0c5c44783bb0e15009610c861a80230bd4119400f804a01ac0ae801101e2181400793c900ae07740008223187a31bc67c8ccd0862031415f813b03ea06743f8406b801e05e400f400f803e003c22e8a7301de00948f3815d0022015c00080c70a260472007c01f001e157c01280110c2e01ac34f85bd02dd01ae01280f1003e003c2af80110c2e000461e8ccd19fe33e421880c501e2181434f85bd00d60572007c01f0c2e015c007811120fe4844261845d0eea1d7c04d80a519fd026e007801f0c2e0444908845d0eea1d7c83f84c3004a03c402b8711022e00440f4800100c6026c0628fc11fe215147ee409b98a61564619400f801e007c30b85c50d3d003e04d805703360094008801f0c2e488c050800f023601f407d83e3125a499402783b903a5026e02b819b004a00440f4801f0c2e00040848113261641fc10992110d3e11746d780f903924a3403e8183055a021626180d880fb07a4182805f199a33fc0c78cf880d704ec486888903e9009600f861725c602142dc82210022088c02b8139003e185c2ae80850e224b8c2dc8221004a0044035843103d2077466680d518de33e403e82bf0c0204ec289819d01de1fc41a24085804a00440358431003e015c04288490ebe1dd404d8221001e4a0c0558cff0af23372055c089014b1c4406a80df236d026e012801f0aba1d7c09c877500ae02143888849002207a40d38223199a035467f807d078e3edc8e982270e29021609c801f0c12198c11080a5004a185c971855d002207a402b80010e22031c11180d50109009609c8281003e185c97183370aba13dc00881e903c64f2422e91e7019e29cc11080b9021203ec2f480250b8a121441687a9020617b427786ef0f1e207c04d833302b602ac16b80f3207e4354821868b0d1904e602b819a819f04e40c6406b8002007c00881e9187a018c02b8c250c2e386c475884725be088c1e18a7d244630ca008c001019e2c4c008806a831b185c0c892e2830b05dc18683d70d39033e008801f00ae01ac5918b4d08ae10941ad93c90d52147411a83c708ca210487287c680d7063400f81850fd61f743d493dd24ba3ff4067806b032a17120c8d1e70b8903e644281a101d901a689f8f75047a44ca008c0570336029400f855f0c2e1a7c40c85bd06b608d430687dd031a1ea49e78011109a172c22e89210eea1d7c03482b70e2217ec06a839f0069036e0d980f901b5063600f907f0cfa04242d6412186c2067a02cc60b24d61e5431980c10e061ca402c408583ba212424f875f0242474c0428ab5156e14e430085848273185c22e8a73042206343924121893e1d7c7db81af036a42bc83888c51b5d026e00f861703c6117416e8a7307220842042c51314f102067b8913b047a44ba03ec01f0c2e043415a82ab013641fc109921108161174962836902721b9c8244065800230f413880f080c7109c2128b128007007c9e4860900fa057411f808500c6000c3cd84870d121efc53892650cca0f741cd8f5100c9000e0ae80012792000c10b80cd0322) (ReplayFast.packedGroup 6 0x3040cf835f00a33d440354017803e002c30a869f003e002c008815d0002046437e8017056e02a407c804900a201540c492810c8a121a02ac61503aa16bc364896080a3168c3df81d4809347648d282411f45005e00f80010dfa0464005815d001e1b1c00b80a901f216640dc80550f52031200bc0170bae087a00bc61527da123412c400b802205740078001002e012400586fd01361b1c00780b723b1002e0ae8011002e012400f800b02320ed4007800100a202bc03780630d8e1d7c055843d043243842c540af87ca10ec20d80e280df00040ae8011002e002c08c804900a201ba055c1cb235e3e44013916a80df003c363875f093e072c05b91ae80a3130c9ab81d5018204841f2404987c60c1419080968017000400580a1056e00b4014d2830682051a005c00f0052002c244811e802f004400f815d0002157c051804900a21914037801709bd01be0288645003e157c05180010cf6005c0164051801e007c2af80a30016123c35186c10245002e005800912ca075449683e4809300441da815d07c60c1400a40318c8a005e93b93f3028d005600780fc8023007c0ae800f000200440508049002a157c2de80a703ae00c4094896509be00b40d2867b002601bc0c08924802b01240ae80110142007c0078001002e15ec018801501d201449e080fb26ad01fe38080010dfa019442f80ce80eb04b4021821b00bd01464b2814f03a500c600781d702a201dc0284015806201d4000800f23661dd400a407580021bf403291b3093e03d2018c01f01420064000860b005618b431180c6805700bc9ab40178092057400880a10642007c0078001005602bc03a80ab0c16005c017803100fd02b628f86be80ff1d7c388849f01aa46dc8ca82371f6d00c600f860b0032003c182843b035249b40f2873924424d0426b86d50ec2036408b862108c2092c20f8f1b087a00c410c81c302c237a40f58d98806310f410c858b02c238242c38eb4802f007c305800f014202bc00c8321000218b431180d908c21d7c880801700fe03d424f83050876067c39c92210c9e02b40e9814b05fa0d942b68031059902b600780010169005e00f862d001e02bc05683050002003c05780d92202067c3958017026a074c05ac393045a046a056c75f10922ee424f81df041e03c427d850519fe1f4c67c40179092003c0008063015a02d410c8bad178e03342be801710f902d6093801e815b018c3af80ad043210f459b8069878601a2056cbad0ab22efa055c075001e05740248011014202bc3d4808180021bf4007809b00f73ed48da8237232501d600f8049002200ac19080e900ea045c316925d0e22000437e811101d60aba03ac15d003e012400880a1001e02bc06c81ed01d201d47fe87a924a61da402180ac80eb05740158001002202840078049015e036488082a30386052403a8081021201ec32f4081803e00443d483210e22212428b84210d2a04b42bc806480eb119c485807a805701240ae801101420c8400f800f0002075c0a88129034a004c03a8499261607dc00c81e101d2118401582a5016a0b92015c71100021bf4048812d00ca01c41db802b006a020203ac0e5003e057400880a103ae012400781510252069403a8321000203cc07b92650156024493680a881ef0c1404b40f3822e057400880a1003e05440248321000203a492e86fd01d60242010ccff17723334637802100bd03960ae801100920392075c7111092045c00780010152019430e80710346077c09683b7005608c4194803518a621043e782d11fa50396190801f0e22003c2308849003218ac31281170142075c0a88129034a01d400980010ebe1ea492e8097060a499421d80ab0e2e08ec17e80b302ea05845d680eb1e1e0df472740ab818244040a286830579025e3af81368093057400880a10642007c00780010c2a16e40eb81510312025c07980f70c164ed490084610abe040c0bf81890f7e02ac2d580910bd60304389910104fe0af40248c97038a0394165832c82070d6486d9281057a1914060804919d6067c12d40f782ba004419080a1012e007c2dc81d702a2000437e87a90c6e157c3df809121b603dc7da40fb857a191412d40f99f4603de8bf802723b102463df809081e705fc0c480f3003d025e00f85b903ae05fc0c4809701e71834233821e812f007c04b860b0151025e00f85b903ae058c0078001276a045c38880f3012e31ba079c8490166058407583c3175903ae24d8fd28167086403185790a3902a60078001013500c601885f081233e8c8bf82372349015e0a48a4e804b1014927831c802b1bf401280f48023057402b80110146044c08680150122071c0e6801f149e1b1c00780b7024e000437e800f21aa2dc4810821900c9024608c9345003d005605186c70336023c04c81190226043400f800f24ba1d7c00a84710c9a4a0c53880f7016e0c144a982a1015210f200ac0a314e2073408c875f0226497405186c7011e003c05b928301ee254c21e821916e24352008c057003e05740078001002216f405786c7016603643168627002a00244b281d3029e054c02480b7060a016c01788531c06019e57a8bfd17f22fec5eb826917c1016e18280010dfa125c380806523e10056008801f02ba16f4363800f00ae02bc05980d90c4e18b400a806700b607bc357825080b7)))) (q (q (ReplayFast.packedGroup 6 0x71c0e68a71129a020c21d80150dfa1b1c05b80a9238a461c11491aa806b023c08c8113021a007c000804d08e200d43c3892d07e100d61ef832b017a19342068405157206fc6ff402f82ba002c1ef801f01d2004401781d702a2062c0c3803500761e34463892d02a6000401681f30d4a22ac0e080a90122218c9d5403b803e157c93284c30d8e034201ac3df03ae061c0a8892d02a605f40c5819b08b61d0416392a91c420c72019c031091d00be0ae800b07be007c07480110b7a16e4932832b001e007c363819b0032005406c862d0c4e02dc017808108764a147568d63046e3a3a017c19b08b60cac00092a9005e1bf406280a9051500be104802f2751005622d857b26f24cea008c00b003e057400080a107c200cc00880e9065600d42de92650076005406c82a3055a440402287a90876067c1b4814303860eba022c01f24da020200ac03b07c2007c2de92650142000408b81110c5a189c0278045002a0202027c01f0c4e18b4310811700760f842de9265014200cc0c381c302fa014402781e70045014600c8001003e020493681a9005e07943698130808b0f84932801f0142074c022826f04da24b4040926d03ca1b4c36a80bc808b000415e8ceb0352020201dc01f0b7a028401983e10af600a43dc863f075d00a60008028806b002c008832b003e03a40ae80a100660f8404a803b003e02841f08033269600d43df832102aa003c388835b043205848c08fa5046e469a01ac01f01420f844aa934b012a0cac01980350077028400f934b0abe4d149d5843b24ce441201ac7bf02aa00ec06840338b72098a00bc1c304ea293a008c15d00160f84050801f0002004402885bd0b72043c2c98033002e18b43d480d9008a15ec15e40178066007c0ae800b00a2004408785bd0b2616e40508321000210bc4ac8035002e3ed40139192802f00040ae800b0022007c02885b9021e10bc0f4800f002d00d638891f723ea00d40384033803e057400580510022043c0f485bd0b2616e41f080a1001e0004151910100661ea49e0801700f500d69d7803480a300441f080a1003e02544aa826302a20c142338495029e145c0118405268a044405e87a9013900461f080a1002202544aa826300a2007c2af8637014205443d4846710de4eaa028c0a107c200440a88263127e01443df84c301a1014600880a107c2098c4aa80950142054401dc8a701420c840078001220202440328467056500ce01d86a1276600ca01dc6bf24420234019c67f08063d3a00ac02f01590046007801f0b7a16e45dc801108b20054019805f0e6a33e2019ccff0e9a4ac4855876e802b1db40788cf919fe4ac42b285fd019a4bc2008c00f1772116467f8cf900be1cd49c5400b803e057400883b5001616e4019803b00a20f8c00a405182ba0044005803300a200ec00f860b03a216e40e485bd001e0f94363843b0ebe018424f8053016e462c8538fad040a091481181112391014e5e38bb316e603340bb918a8077007c2dc85bd001e000418283e3089a00ec0298b791712162c0c2405384322c4c57d843d030900ee000806300750146019815d0022002c00f85b90b7a0ed4007800100a2019418283e301e2014c3718b1300aa003c02e8219178d017630180cd0aca045202ac59117b601cc627405380ca003c0298b6904322f3a029c00100c64382028c1cf03a2007c2dc81c90b7a01440298055169204cc5a240558002014c682816b00aa0f8c03e40559a0a181c02a806f00d601745fd406f998a33b4709873112322202035cd050c0e00040bb805d198e05c437e86c7214501762b280cd0e62200a02ac60717fa33d4398817702e5014e1da830507c608640298b6916022d945a08177125d014e225805311ba2d5a029c44b0bfe0ef2028c1cf03a2007c2dc81c90b7a0ed40078bc700a20f8c029805515d62bc41bc8ae280ab003c000805508862f3c5bf8b8f175e1d4c0c240558c02003c39888bf02e5014e00780011a0a2ed45728b73174a05ac30381770ea61cc43b988cf0f110146007801f178e00040878d0515ca2ecc5c2938d173900ce0ae80110016073c0e8801f0b7a003c0748a4f1ffa0f9408b8701056e25640198051052247348f882271f610146005815d003e16f42dc8011039e3ff407481d1149e045c2c9807f0c1a07f421081e9076a000422584651086234c07880b1120634d2019c00b02ba007c2de85b90022073c7fe80e903a2293c08b859300fe07a40078001002f187407880b10456314a005c011003e0574000800b01d200cc00b855f022e293c92e81350f7e1bf41f282b701f201d4032401782ba007c008800b01d20f9400f863700660adc09185cb0f51002e0058017123a007a00bc01f001600440ae800f0002005c30593b50232045c088805105020c8415b82a9053e1c4402a805d21ee40747d28fe700a61f2c94b85210486478a02ec84901aa02cc0b0405580d601547af8fa500ba3c9202ac027230240447eb8055221901ae035901b1fc6476c02a911480d73c9c7d58f6100bb0bfc06a816104322c8a02ac05d2602014a028c00b003e057400b860b276a0464008800f07ca1b1c21d806100a201ac0bb91a322fa08dc7d04051802e0574005801f00220f9430593b50232003c00093ed00aa3d343638119001e014202ad3ed02ba0f9436381892502) (ReplayFast.packedGroup 6 0x26002800f03f1001e002800902ca002c00383d30856004492e8ffd017e04d422c92b10e2a032c47188e50dbe206c3f7925f05b206f436c858e8023001c0028009043a05942c68d04800f001c02f400b8012001c002800100160874613400b800a00241e9821d00021d3422c93890e6a30da004c007000a003c000800b07b24ebc47890e0800f003c00380891771001e002801d0115001600880890442004400f80050c1215749da8007001e0d52003c01f000e08842de8005279e1ea40044011803e001c11085bd000a18242ae93b5001e33fc5dc8cf90e9a4bcc2b288e524be037c2c440098aba039c0708476800f088400f8005000e03a40048321003e157400a801301a6006c0088609276a00049a2810b033e1cac4ab84cf002e01dc49681d9076a037467f4017805a1ad467f8c01199a33e41e2892e8013007c2ae801301a6042400d80110c124ed40cd87112696002449680950ebe0d6c10c80d5093e40b48e9853d236d005600980d3003e157431b801b002218249da80010a52048c9f7883b0cee4d1401c843b0dd20c841f1800906d6137c195809f012e086421e80690a39004e00f855d003618249da865d0236005405c819b07c6004c0eb832b0336007c2ae863725c617942f18001002d006e00f855d08e2182408980a301320b4a00bd345107610ec1b5841f055a0e941194015803e157432e811b01724b8c2f285e30c124ed4007872302020c5449681d50c3210ec9a24013801e0c841f1822d03ad0046007801f0aba18249da80d70017003c5dc4009a6960f8c972892c800f007c00286090aba4ed400380a302b200240cd800b073a03840a48741124d002e0cd8007003e157423893450016004424186ef11c1002e051801f0c1215749da815925c617942f18637124e19743c7800a8023007c304855d000e066c05193b502b2042400881d703aa0f948778013005a1e346d392770d5a3f1a009d2b3274e4b847e34011865e0f940bd81d880170c2c18a8741083e227c09781d48013007c00286090aba4ed400583050011002e00f855d032618da004c321003e0014304855d276a003c004893f064d0026190801f000a18242ae800108e2001c05193b502b22ffc004802d0f1a128c15e83e1026d002615b817b014d001e00f855d0c124ed41538305000e05040048321056e075c0b1800b065e025a005c01f01aa15740078001023603bc0058d8f270d002e5c88293170900263638007803e001c08980990081001e00f86090aba4ed41538305005a4dec261834103ae001c0cd801b07c9001e01684c303ae003c19083e100410016000801f02ba002c008802f000a001c00980150abe0464088819b002e0c140048023004a4dec00d402581a2400c02440238336003c00f8065004609cc463857b016e059a011c45b00360344245802501c5006e8d9880b09863f1a004c009250603442b78879009605441cd8f511801005e0c581d5002e002402580d126f64a040ff87591f8d005e0c581d508b61efc068937b02be43bc1988945250100560098007000200540898123008e03b400d801703163c0a00bc015000e004c0898123008e00b40918001006500560cd8007001e005408d80a30186041a00ac013000e007c000810d0622048c016801503aa21e43df848f103200c200ac0010026048c2b7800703160c147a880668027007c00986c71032001c000830501e2017c1ad8cf919fe09a461e40138a6a007a003c013000e497400f85352689001e003801f022e042413a81d50cbe09f40cd83fb2689004e003801f0026157c05281228027007c30681e10b26048c068811702224dec28b819b080610042028409063a07fc40580130c2a04f436b4007803e043408981190132023c28b805708e2008c20280bc800b00bc008800b003e057400085bd0b72001c08c81170c5a189c0cd86c7002e00140fd925d0a2e293c37e8403039e005403d828f00d900160ae8011005e001c00b801f03360be42de86c70c4e18b408881190b72002c1ba800f00020c1401a83fd005602dc0338045000a00a401d4045808a404a002c205000a1fec11740459e4e08dc80b403ba11e425411b8f4480531b1c0e48c3d00be0f4419d4017803e16f436386270c5a164c1588044800f007c0ae85bd005e00440058029002e00ec0038201090e43cc34290770089001e0ae8011005e00a400f85b9000e16f4042801f0b7a1b1a01dc01f0b72005c18281c90386061c00385bd00021b1c01d80d9017615ec250813f0c8a0954701403b800e007c2de8487251a43cc342811b006a007c31485b90e2e0234201840103360c441d54035803e16f43638044805305740058011005e001c00f85bd005200d431486c701b2164c243928d21e61a1408d803b008b007c2dc85bd001e02dc02d403b803e16e438b808d03360c443ff403582ba002c008802f0052001c00f85bd024a007c2dc85bd001e12242c98487251a43cc182868502362574188808d0ffe1e4c24b8065240500a600f80290c1a16f42dc857b006a073c0fe91b30ffd00d600f85bd0b7215ec8d983ae8053007c2de85b90052001e00f8113039a293c2dc810d000226140038305085a16f4538800f0d8e024c05b92b900f208a47ed81eb20b900be008800b003e0574007800101d20cac1ef802f0232028c04780350b72)) (q (ReplayFast.packedGroup 4 0x108c2328bc71086033443a885a802f2ee467c80cd10b621cc43a920d11864e6c19e82270a7e3c8a009c00d003e16dc002800f056a002c0fc4011803e16dc2c98008801b007c2db800500221e6c53887bf21e64a34078803f00263da40d582410019004e1138f1f0a0e3dba008c01f0b6e001400780010026004408980f101b600560fc925d0df9004e12380f080233da489081af046e421c006c59d2259002e00281a7003e044c006803c800700141e9805f000a0f640038cff000a0f1c1ec8ccd003e001400780030226387c0fc40038016000c208840f08020cac00f8615064200141ec83b50002004c2db80870022157408b862d1c3e1c4406a894100b25074040401186421c4400f85b70006100419583b5010e0c8400283d9034e003c06a89410332507400880d9055a0da4962810503b5004e0058321000a0f6438880d503763e92001c32b000a0ed40d3801f0026241c95481990b4a167c3ac85a90022005c3d4801b002a3e9c001855f0aba30bc04040038c2a18bc42b84df0005006e37f801e802f167c00f86150c16005c08c8630802f10ec2d4859f0b4a00140d3801f002a0ab492b836924aa215c2af84de802b185415e802d049a157c2ae826b0299004e136801f002200141ec800f040500463068920801703fc0024007800e) (q (ReplayFast.packedGroup 3 0x1400781f9003e002c001855d01e218b408b81190a9a16dc00280010b26497437e8701008600342668fbb02d2009c8fc400d90621492005c01f0012002c30a8609032618d2005c003003e16dc00281a70002003400980f10dfa1dfc00882b500161f9c1f580370335004600f85b70002004c880801101b2007c00086fd0c1616dc00c8005001e07e400a81e108e5004e006801101e2004c0048017003e185430687a90c69005e00f85b70032078400281a724ba4f747fe890b08822ab42e8884d112a1e9c1f3896900be4ecc095889d01b2065c1d98445000a003c00d8cf9002e03347bd81af2115006e002800f043a) (ReplayFast.packedGroup 1 0x3000a08740008007001e2f32001c001000e33fa000c005001e07e4000801f0c2a18343e480c90c65000600f800b022e000470f80088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34082 : (runProg 6 (evenMask 217) (s34082,get4 s34082 0) p34082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7086,(R u1 Z3 1)⟩,⟨Z722,(R Z4596 u106 106),Z7846,Z722⟩,⟨(R u93 Z1484 93),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z161,Z3718,Z7316,Z161⟩,⟨Z989,Z4966,Z989,Z989⟩,⟨Z1736,(R Z5566 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6536,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4074,Z7559,(R u72 Z332 72)⟩,⟨(R Z1169 u24 24),Z5086,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,(R Z5741 u96 96),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z6680,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z543,Z4247,(R Z7750 u44 44),Z543⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R (R Z3179 u61 61) u64 64),Z6844,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7158,(R u65 Z32 65)⟩,⟨(R u16 Z787 16),(R (R Z4678 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1500,(R (R Z5413 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2466,Z6370,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z184 72),Z3764,(R Z7381 u44 44),(R u72 Z184 72)⟩,⟨(R u88 Z1021 88),(R (R Z4987 u56 56) u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1815,(R (R Z5601 u96 96) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6566 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4107 u56 56) u120 120),Z7689,(R u1 Z414 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5109,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1962,(R (R Z5803 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2928 113),Z6727,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,Z4387,(R Z7775 u64 64),Z562⟩,⟨Z1400,(R (R Z5243 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2229,(R Z6100 u64 64),Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6863 u44 44),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7239,(R u65 Z65 65)⟩,⟨Z904,Z4908,Z904,Z904⟩,⟨(R u93 Z1536 93),Z5464,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2498 49),Z6420,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z256,Z3858,(R Z7500 u64 64),Z256⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R (R Z5648 u56 56) u120 120),Z1849,Z1849⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6604 u44 44),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z480,(R Z4162 u106 106),(R Z7711 u64 64),Z480⟩,⟨Z1321,Z5136,Z1321,Z1321⟩,⟨(R u39 Z1989 39),Z5964,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6771,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z594,(R (R Z4455 u56 56) u120 120),(R Z7798 u44 44),Z594⟩,⟨Z1419,(R (R Z5281 u56 56) u120 120),Z1419,Z1419⟩,⟨(R Z2290 u106 106),Z6152,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,Z6899,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z7264 u64 64),(R u1 Z102 1)⟩,⟨Z957,Z4927,Z957,Z957⟩,⟨(R (R Z1604 u96 96) u127 127),Z5526,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2521 113),Z6500,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3881,Z7535,(R u72 Z288 72)⟩,⟨(R u88 Z1124 88),Z5059,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,(R (R Z5703 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2743,(R (R Z6649 u44 44) u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z511 u106 106),Z4202,Z7733,(R Z511 u106 106)⟩,⟨Z1349,(R Z5173 u106 106),Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6004 u44 44),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),Z6812,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4532 u96 96),(R (R Z7822 u44 44) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1447,(R Z5341 u96 96),Z1447,Z1447⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7091,(R u65 Z19 65)⟩,⟨(R Z750 u47 47),(R (R Z4606 u56 56) u120 120),(R Z7852 u64 64),(R Z750 u47 47)⟩,⟨(R u93 Z1488 93),Z5377,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6278,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3724,Z7349,Z165⟩,⟨Z997,Z4970,Z997,Z997⟩,⟨(R Z1760 u106 106),Z5575,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),(R Z6541 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4081,Z7584,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1175 88),Z5092,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6685 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z547,(R (R Z4298 u56 56) u120 120),Z7755,Z547⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨(R (R Z2210 u44 44) u47 47),Z6070,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3183 u61 61),(R Z6849 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7165,(R u1 Z37 1)⟩,⟨(R u16 Z796 16),Z4688,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z6382,Z2473,Z2473⟩⟩,⟨⟨Z191,Z3774,(R Z7387 u64 64),Z191⟩,⟨(R u88 Z1026 88),Z4993,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1821,(R Z5606 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6574 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,Z7693,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1969,Z1969⟩,⟨Z2942,Z6744,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4407 u56 56) u120 120),(R (R Z7781 u44 44) u64 64),(R u16 Z566 16)⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z6869,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7244,(R u65 Z69 65)⟩,⟨Z920,Z4912,Z920,Z920⟩,⟨(R u29 Z1555 29),Z5471,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3863,Z7516,(R Z269 u8 8)⟩,⟨(R u93 Z1083 93),(R Z5022 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z5657 u96 96),Z1854,Z1854⟩,⟨(R (R Z2680 u120 120) u124 124),Z6612,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z486,Z4168,(R Z7716 u44 44),Z486⟩,⟨Z1327,(R Z5142 u96 96),Z1327,Z1327⟩,⟨(R (R u39 Z2001 39) u47 47),Z5980,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3002 60),(R Z6778 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z601,(R Z4471 u96 96),Z7806,Z601⟩,⟨Z1424,(R Z5296 u106 106),Z1424,Z1424⟩,⟨(R (R Z2294 u106 106) u124 124),Z6164,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7274 u44 44),(R u65 Z116 65)⟩,⟨Z967,(R (R Z4933 u56 56) u120 120),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5535 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6508 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3885,Z7540,Z292⟩,⟨(R u88 Z1133 88),Z5064,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2768,Z6656,Z2768,Z2768⟩⟩,⟨⟨Z524,(R Z4211 u96 96),Z7738,Z524⟩,⟨Z1354,Z5181,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),Z6831,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z671,(R (R (R Z4539 u56 56) u96 96) u120 120),(R Z7828 u44 44),Z671⟩,⟨(R Z1463 u124 124),Z5347,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R (R Z7021 u44 44) u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7130 u44 44),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R Z4651 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),Z5384,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z6292 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3738,Z7358,(R u72 Z173 72)⟩,⟨Z1004,Z4977,Z1004,Z1004⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4096 u106 106),Z7593,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1180 88),Z5097,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6696,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z554,(R Z4327 u96 96),Z7761,Z554⟩,⟨Z1389,(R Z5224 u96 96),Z1389,Z1389⟩,⟨(R Z2215 u47 47),Z6078,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3202,Z6854,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7180,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5443 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2483 u80 80),(R Z6400 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7394 u64 64),(R u1 Z206 1)⟩,⟨Z1030,(R Z5002 u96 96),Z1030,Z1030⟩,⟨Z1828,(R (R Z5613 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4126,Z7702,(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R (R Z5848 u56 56) u106 106) u120 120),Z1974,Z1974⟩,⟨(R u60 Z2958 60),Z6756,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4427 u96 96),(R Z7786 u64 64),(R u16 Z571 16)⟩,⟨Z1411,(R Z5258 u96 96),Z1411,Z1411⟩,⟨Z2239,Z6132,Z2239,Z2239⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6875,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7248,Z88⟩,⟨Z927,(R (R Z4917 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1565 29),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6436,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3873,Z7523,(R u72 Z276 72)⟩,⟨Z1105,(R (R (R Z5038 u56 56) u106 106) u120 120),Z1105,Z1105⟩,⟨Z1858,Z5666,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z6628 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,(R (R Z4174 u56 56) u120 120),Z7720,Z497⟩,⟨Z1336,Z5148,Z1336,Z1336⟩,⟨(R u39 Z2032 39),Z5990,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z3007 60),(R Z6799 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z611,Z4492,(R Z7811 u64 64),Z611⟩,⟨(R u60 Z1428 60),(R (R Z5303 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2306 45),Z6192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,Z6987,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7288,(R u65 Z126 65)⟩,⟨Z972,Z4942,Z972,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z4052,Z7544,Z314⟩,⟨(R u88 Z1137 88),Z5071,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨Z531,(R Z4228 u106 106),Z7742,Z531⟩,⟨Z1358,Z5196,Z1358,Z1358⟩,⟨Z2146,Z6021,Z2146,Z2146⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6835,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z688,(R Z4548 u96 96),Z7834,Z688⟩,⟨(R u29 Z1469 29),Z5357,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z6230 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,Z7032,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7145 u44 44),(R u65 Z27 65)⟩,⟨(R u16 Z780 16),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1496 93),(R Z5401 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6365,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3758,(R Z7370 u44 44),(R u72 Z178 72)⟩,⟨(R u88 Z1016 88),Z4982,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1811,(R (R Z5594 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4102,Z7621,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1184 88),Z5103,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z5781,Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z6708 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,Z4351,(R Z7769 u44 44),Z558⟩,⟨Z1393,(R (R Z5231 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨Z3208,Z6859,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7206,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4715 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5458 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2487 u80 80),Z6412,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7493,(R u65 Z232 65)⟩,⟨(R u88 Z1034 88),(R Z5007 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1837,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1837,Z1837⟩,⟨(R Z2651 u56 56),Z6592,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z471,(R Z4146 u96 96),Z7707,Z471⟩,⟨Z1307,(R Z5131 u106 106),Z1307,Z1307⟩,⟨(R u39 Z1981 39),Z5942,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2979,(R Z6763 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z579,Z4447,(R Z7793 u64 64),Z579⟩,⟨Z1415,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1415,Z1415⟩,⟨Z2275,Z6140,Z2275,Z2275⟩,⟨Z3320,(R Z6880 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,Z7253,(R u1 Z92 1)⟩,⟨Z933,Z4923,Z933,Z933⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5515,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),(R Z6448 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3877,Z7531,(R u72 Z284 72)⟩,⟨(R Z1118 u24 24),(R (R Z5047 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z6636 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4184,Z7728,(R Z507 u106 106)⟩,⟨Z1345,Z5159,Z1345,Z1345⟩,⟨Z2067,Z5996,Z2067,Z2067⟩,⟨Z3045,(R Z6805 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z617 u80 80),(R Z4519 u96 96),(R Z7818 u44 44),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),Z5317,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z6200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7310,(R u65 Z130 65)⟩,⟨Z984,(R Z4955 u96 96),Z984,Z984⟩,⟨Z1723,Z5549,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6528,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4058,(R Z7549 u44 44),(R Z321 u8 8)⟩,⟨Z1148,(R Z5081 u106 106),Z1148,Z1148⟩,⟨Z1925,(R (R (R (R Z5734 u56 56) u96 96) u106 106) u120 120),Z1925,Z1925⟩,⟨(R Z2782 u120 120),(R Z6672 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z537,Z4236,Z7746,Z537⟩,⟨Z1363,Z5202,Z1363,Z1363⟩,⟨(R Z2158 u44 44),Z6032,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6839,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4576 u56 56) u120 120),(R Z7841 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5364 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6244,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3465,Z7049,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7087,(R u1 Z5 1)⟩,⟨Z724,Z4599,(R Z7847 u64 64),Z724⟩,⟨(R u93 Z1485 93),Z5373,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6270,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3719,Z7323,(R Z162 u8 8)⟩,⟨Z991,Z4967,Z991,Z991⟩,⟨Z1750,(R Z5567 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z6537,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4078 u96 96),(R Z7563 u64 64),(R u72 Z334 72)⟩,⟨(R Z1170 u24 24),Z5088,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R (R (R Z5743 u56 56) u96 96) u120 120),Z1937,Z1937⟩,⟨Z2787,Z6681,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4274,(R Z7752 u44 44),Z544⟩,⟨Z1375,Z5210,Z1375,Z1375⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨(R (R Z3180 u61 61) u64 64),Z6845,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7161,(R u65 Z34 65)⟩,⟨(R u16 Z789 16),(R (R Z4679 u56 56) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1501 29),(R Z5420 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z6372,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z185 72),Z3765,Z7383,(R u72 Z185 72)⟩,⟨(R u88 Z1022 88),Z4989,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1817 u103 103),(R Z5602 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6568 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4108 u56 56) u120 120),(R Z7690 u44 44),(R u1 Z415 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5111 u56 56) u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1963,Z5805,Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6738,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,Z4400,(R Z7776 u44 44),Z563⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6864 u44 44),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7240,(R u65 Z66 65)⟩,⟨Z906,Z4909,Z906,Z906⟩,⟨(R Z1552 u96 96),(R Z5466 u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2505 49),(R Z6422 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z257,Z3859,Z7513,Z257⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z5653 u96 96),Z1850,Z1850⟩,⟨(R Z2677 u120 120),Z6606,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z481,(R Z4164 u106 106),(R Z7712 u44 44),Z481⟩,⟨Z1322,(R Z5138 u96 96),Z1322,Z1322⟩,⟨(R u39 Z1990 39),Z5968,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6772 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z595,Z4462,(R Z7799 u44 44),Z595⟩,⟨(R u60 Z1420 60),Z5283,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6154,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3335,Z6913,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,Z7266,(R u1 Z103 1)⟩,⟨Z959,Z4928,Z959,Z959⟩,⟨(R u16 Z1612 16),(R (R Z5528 u56 56) u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2522,Z6502,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z289 72),Z3882,Z7536,(R u72 Z289 72)⟩,⟨(R u88 Z1125 88),Z5061,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1868,(R (R Z5710 u96 96) u106 106),Z1868,Z1868⟩,⟨Z2754,(R (R Z6650 u44 44) u64 64),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4203,(R Z7734 u44 44),Z512⟩,⟨Z1350,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1350,Z1350⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R (R Z3050 u124 124) u127 127),Z6813,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4535 u96 96),(R Z7823 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,Z5342,Z1453,Z1453⟩,⟨(R u109 Z2320 109),Z6212,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7016 u44 44),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7092,(R u65 Z20 65)⟩,⟨Z767,(R (R Z4607 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1489 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6284,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3733,Z7354,(R Z166 u8 8)⟩,⟨Z998,(R Z4972 u106 106),Z998,Z998⟩,⟨Z1761,(R (R Z5577 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2575,(R Z6542 u44 44),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z383 72),Z4087,(R Z7587 u64 64),(R u72 Z383 72)⟩,⟨(R u88 Z1177 88),Z5093,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1945,(R Z5769 u106 106),Z1945,Z1945⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6688 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z548,(R (R Z4300 u56 56) u120 120),Z7757,Z548⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨(R (R Z2211 u44 44) u47 47),Z6072,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3195,Z6850,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z7166 u64 64),(R u1 Z38 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4693 u56 56) u120 120),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,Z6386,Z2475,Z2475⟩⟩,⟨⟨Z194,Z3793,Z7390,Z194⟩,⟨(R u88 Z1027 88),Z4996,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6576 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,Z7694,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R Z5841 u106 106),Z1971,Z1971⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z567,Z4415,Z7782,Z567⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6870,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7245,(R u65 Z70 65)⟩,⟨Z923,(R Z4914 u106 106),Z923,Z923⟩,⟨(R u29 Z1556 29),(R Z5474 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3864,Z7518,(R Z270 u8 8)⟩,⟨(R u93 Z1088 93),(R (R Z5025 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1855,(R Z5658 u96 96),Z1855,Z1855⟩,⟨Z2681,Z6616,Z2681,Z2681⟩⟩,⟨⟨Z488,Z4170,(R (R Z7717 u44 44) u64 64),Z488⟩,⟨Z1330,(R Z5143 u96 96),Z1330,Z1330⟩,⟨(R (R u39 Z2003 39) u47 47),Z5986,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 Z3003 60),Z6793,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z605,Z4479,(R Z7807 u64 64),Z605⟩,⟨Z1425,Z5298,Z1425,Z1425⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,Z6982,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R (R Z7277 u44 44) u64 64),(R u65 Z117 65)⟩,⟨Z968,Z4935,Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6510,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3886,Z7541,Z293⟩,⟨(R u88 Z1134 88),Z5067,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1879 45),(R Z5715 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z6658,Z2769,Z2769⟩⟩,⟨⟨Z525,(R Z4212 u96 96),Z7739,Z525⟩,⟨Z1355,(R (R Z5183 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z6014,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),(R Z6832 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z7830 u44 44),(R u16 Z682 16)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5350,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,Z7022,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7131,(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R Z4652 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6350,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3739,(R Z7363 u44 44),(R u72 Z174 72)⟩,⟨Z1005,Z4979,Z1005,Z1005⟩,⟨(R u39 Z1770 39),(R Z5591 u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6550,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4098,Z7608,(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 Z1181 88),(R (R Z5098 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1949,(R (R Z5775 u56 56) u120 120),Z1949,Z1949⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6700 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4335,(R Z7762 u64 64),Z555⟩,⟨Z1390,Z5226,Z1390,Z1390⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3205,(R Z6855 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7181 u44 44),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),Z6406,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3801,(R Z7396 u64 64),(R u65 Z221 65)⟩,⟨Z1031,(R Z5003 u96 96),Z1031,Z1031⟩,⟨Z1830,Z5615,Z1830,Z1830⟩,⟨Z2626,Z6584,Z2626,Z2626⟩⟩,⟨⟨Z455,Z4135,Z7703,Z455⟩,⟨(R u93 Z1293 93),(R Z5127 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z5853 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u60 Z2959 60),(R Z6757 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z573,Z4435,Z7789,Z573⟩,⟨Z1412,(R Z5259 u96 96),Z1412,Z1412⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨Z3317,Z6876,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z7249,(R u1 Z89 1)⟩,⟨Z930,Z4919,Z930,Z930⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5495 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3874,(R Z7524 u44 44),(R u72 Z277 72)⟩,⟨Z1114,(R Z5040 u106 106),Z1114,Z1114⟩,⟨Z1859,(R (R Z5668 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z6630 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4175 u56 56) u120 120),(R Z7722 u64 64),Z499⟩,⟨Z1341,Z5152,Z1341,Z1341⟩,⟨(R u39 Z2035 39),Z5992,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z3009 60),Z6800,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4495,Z7813,(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5305,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6194,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3359,Z6988,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7289 u64 64),(R u65 Z127 65)⟩,⟨Z979,Z4946,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4054,(R Z7545 u64 64),(R u39 Z315 39)⟩,⟨Z1138,Z5075,Z1138,Z1138⟩,⟨(R u109 Z1917 109),(R Z5723 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6666,Z2779,Z2779⟩⟩,⟨⟨Z533,Z4230,Z7743,Z533⟩,⟨Z1359,(R Z5197 u96 96),Z1359,Z1359⟩,⟨Z2154,Z6024,Z2154,Z2154⟩,⟨(R u60 (R Z3076 u44 44) 60),Z6836,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z689,Z4553,Z7835,Z689⟩,⟨(R u29 Z1470 29),Z5358,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6232 u64 64),Z2329,Z2329⟩,⟨Z3452,(R Z7033 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7152 u44 44),(R u65 Z28 65)⟩,⟨(R u16 Z781 16),(R Z4666 u106 106),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1497 93),Z5403,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6366,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z179 72),Z3759,Z7373,(R u72 Z179 72)⟩,⟨Z1017,(R Z4984 u106 106),Z1017,Z1017⟩,⟨(R Z1812 u103 103),Z5596,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6561,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4103,(R Z7622 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1193,(R Z5104 u96 96),Z1193,Z1193⟩,⟨Z1957,(R (R Z5784 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2916 u61 61),(R Z6710 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z559,(R (R Z4354 u56 56) u120 120),Z7770,Z559⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨Z2223,Z6088,Z2223,Z2223⟩,⟨Z3209,Z6860,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7207,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4904,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5459 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7494 u44 44),(R u65 Z239 65)⟩,⟨Z1035,(R (R (R Z5008 u56 56) u96 96) u120 120),Z1035,Z1035⟩,⟨Z1846,(R (R Z5639 u56 56) u120 120),Z1846,Z1846⟩,⟨Z2664,Z6596,Z2664,Z2664⟩⟩,⟨⟨Z472,(R Z4147 u96 96),Z7708,Z472⟩,⟨Z1309,Z5132,Z1309,Z1309⟩,⟨(R u39 Z1983 39),Z5956,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2990,Z6766,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z582 16),Z4448,(R Z7795 u64 64),(R u16 Z582 16)⟩,⟨Z1416,(R (R Z5273 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2277,Z6146,Z2277,Z2277⟩,⟨Z3323,(R Z6882 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z7257,(R u1 Z99 1)⟩,⟨Z934,Z4924,Z934,Z934⟩,⟨(R u93 Z1590 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6494,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3878,(R Z7532 u44 44),(R u72 Z285 72)⟩,⟨(R Z1119 u24 24),(R (R Z5052 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z6640 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4190,(R Z7729 u64 64),(R Z508 u106 106)⟩,⟨Z1346,(R (R Z5161 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u72 Z2069 72),Z5998,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6807,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4527 u96 96) u106 106),(R Z7819 u44 44),Z618⟩,⟨(R u60 Z1433 60),Z5321,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2316 109),Z6202,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3713,Z7311,Z139⟩,⟨Z985,(R Z4959 u106 106),Z985,Z985⟩,⟨Z1729,(R Z5552 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2551 113),(R Z6532 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4063,(R Z7550 u44 44),(R u72 Z328 72)⟩,⟨Z1160,Z5082,Z1160,Z1160⟩,⟨Z1927,(R (R Z5736 u96 96) u106 106),Z1927,Z1927⟩,⟨(R Z2783 u120 120),Z6674,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z539,(R (R Z4238 u56 56) u120 120),(R Z7747 u64 64),Z539⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨(R Z2159 u44 44),Z6036,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6840,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4584,(R Z7842 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5366 u96 96) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),Z6252,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7088 u44 44),(R u1 Z12 1)⟩,⟨(R u16 Z729 16),Z4600,(R Z7850 u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1486 93),(R Z5375 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6272,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3721,Z7328,(R Z163 u8 8)⟩,⟨Z992,(R Z4968 u96 96),Z992,Z992⟩,⟨Z1751,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2556 113),Z6538,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4079 u96 96),Z7582,(R Z352 u103 103)⟩,⟨(R Z1172 u24 24),Z5090,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1938,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1938,Z1938⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6682,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z545,Z4276,(R (R Z7753 u44 44) u64 64),Z545⟩,⟨Z1380,(R Z5211 u96 96),Z1380,Z1380⟩,⟨Z2204,Z6064,Z2204,Z2204⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6847 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z7162 u64 64),Z35⟩,⟨(R u16 Z790 16),(R (R Z4680 u56 56) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1502 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z6374 u44 44),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z186 72),Z3767,Z7384,(R u72 Z186 72)⟩,⟨Z1023,(R Z4991 u96 96),Z1023,Z1023⟩,⟨Z1818,(R Z5603 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6572,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4114,Z7691,(R u1 Z420 1)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5115,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1967,(R (R Z5807 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2934 113),(R Z6741 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4403,(R Z7777 u44 44),Z564⟩,⟨Z1405,(R Z5247 u96 96),Z1405,Z1405⟩,⟨Z2231,Z6106,Z2231,Z2231⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6865 u44 44),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R Z7241 u44 44),(R u65 Z67 65)⟩,⟨Z907,(R Z4910 u96 96),Z907,Z907⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6424 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3860,Z7514,Z267⟩,⟨(R u93 Z1077 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5654 u96 96),Z1852,Z1852⟩,⟨(R Z2678 u124 124),Z6608,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z483,Z4166,(R Z7714 u44 44),Z483⟩,⟨Z1323,(R Z5139 u96 96),Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z5974,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6773,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z599,Z4464,Z7803,Z599⟩,⟨(R u60 Z1422 60),(R Z5293 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6156,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3339,Z6950,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7268,(R u1 Z104 1)⟩,⟨Z960,(R Z4930 u106 106),Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5532 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6504,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3883,Z7537,Z290⟩,⟨Z1131,(R Z5062 u96 96),Z1131,Z1131⟩,⟨Z1869,(R Z5711 u96 96),Z1869,Z1869⟩,⟨(R Z2755 u56 56),(R (R Z6652 u44 44) u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z519,Z4204,Z7735,Z519⟩,⟨Z1352,(R Z5176 u106 106),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6008,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3051 u127 127),Z6814,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4536 u96 96),(R Z7824 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5343,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,(R Z7017 u44 44),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7094 u64 64),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z4608 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6288,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3735,(R Z7355 u44 44),(R Z167 u8 8)⟩,⟨Z999,Z4973,Z999,Z999⟩,⟨(R Z1762 u106 106),Z5579,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6544 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4094 u106 106),(R Z7590 u44 44),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1178 88),(R Z5095 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1946,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1946,Z1946⟩,⟨(R (R Z2835 u120 120) u127 127),Z6692,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z550,Z4315,(R Z7758 u64 64),Z550⟩,⟨Z1385,(R (R Z5218 u56 56) u120 120),Z1385,Z1385⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6074 u44 44),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3197,Z6852,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,Z7168,(R u1 Z39 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z4694 u56 56) u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2478,Z6393,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R Z7391 u64 64),(R u1 Z195 1)⟩,⟨(R u88 Z1028 88),Z4997,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1824,(R Z5610 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4123,Z7697,(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),(R Z5120 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R (R Z5843 u56 56) u106 106) u120 120),Z1972,Z1972⟩,⟨(R u60 Z2947 60),Z6754,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z568,Z4422,Z7783,Z568⟩,⟨Z1409,(R (R Z5254 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),Z6872,(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7246,(R u65 Z71 65)⟩,⟨Z924,Z4915,Z924,Z924⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5477 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3866,(R Z7521 u64 64),(R Z273 u8 8)⟩,⟨Z1091,Z5027,Z1091,Z1091⟩,⟨Z1856,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4171,Z7718,Z491⟩,⟨Z1333,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1333,Z1333⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6795,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z606,(R Z4487 u106 106),Z7809,Z606⟩,⟨(R u60 Z1426 60),(R (R Z5299 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,Z6984,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7279,(R u65 Z118 65)⟩,⟨Z970,Z4939,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z4050,Z7542,Z298⟩,⟨(R u88 Z1135 88),Z5068,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1880 45),(R (R Z5718 u96 96) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2770,Z6660,Z2770,Z2770⟩⟩,⟨⟨Z528,Z4219,(R Z7740 u64 64),Z528⟩,⟨Z1356,Z5185,Z1356,Z1356⟩,⟨(R Z2133 u106 106),Z6016,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3067 60),Z6833,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4546 u96 96),(R (R Z7831 u44 44) u64 64),(R u16 Z685 16)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5353,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z6222,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,Z7029,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R Z7138 u44 44),(R u65 Z25 65)⟩,⟨Z776,(R Z4655 u106 106),Z776,Z776⟩,⟨(R u93 Z1494 93),Z5388,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6358,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z175,Z3741,Z7364,Z175⟩,⟨Z1009,(R Z4980 u96 96),Z1009,Z1009⟩,⟨Z1789,Z5592,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4099,(R Z7612 u44 44),(R u72 Z392 72)⟩,⟨(R u88 Z1182 88),Z5100,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1950,Z5777,Z1950,Z1950⟩,⟨(R (R Z2839 u103 103) u127 127),Z6704,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R Z4343 u106 106),Z7764,Z556⟩,⟨Z1391,(R Z5228 u106 106),Z1391,Z1391⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨Z3206,(R Z6856 u44 44),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7184,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5455 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2485 u80 80),Z6408,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7490,(R u65 Z226 65)⟩,⟨(R u88 Z1032 88),(R (R Z5005 u96 96) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1831,(R (R Z5621 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2628,Z6586,Z2628,Z2628⟩⟩,⟨⟨Z459,Z4138,(R Z7704 u64 64),Z459⟩,⟨(R u93 Z1299 93),Z5128,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R (R Z5858 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u60 Z2962 60),Z6758,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4442 u106 106),(R Z7790 u64 64),(R u16 Z576 16)⟩,⟨Z1413,(R Z5262 u96 96),Z1413,Z1413⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨Z3318,(R Z6877 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7250 u44 44),(R u1 Z90 1)⟩,⟨Z931,Z4921,Z931,Z931⟩,⟨(R u29 Z1567 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6444,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3875,Z7525,Z281⟩,⟨(R Z1116 u24 24),(R (R Z5043 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1861,Z5670,Z1861,Z1861⟩,⟨(R u113 Z2714 113),(R Z6632 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,(R (R Z4176 u56 56) u120 120),Z7724,Z502⟩,⟨Z1343,(R (R Z5153 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2041,Z5993,Z2041,Z2041⟩,⟨(R u63 Z3011 63),Z6801,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4498 u56 56) u120 120),(R Z7816 u64 64),(R Z613 u80 80)⟩,⟨Z1430,(R (R Z5308 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2313 109),Z6196,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z6989,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨Z982,Z4947,Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z316 39),Z4055,(R Z7546 u44 44),(R u39 Z316 39)⟩,⟨Z1140,(R Z5077 u96 96),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R (R Z5732 u96 96) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨Z534,Z4232,Z7744,Z534⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2156,(R Z6026 u64 64),Z2156,Z2156⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6837,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z696,Z4566,(R Z7836 u64 64),Z696⟩,⟨(R u29 Z1471 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R Z7035 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,(R Z7154 u44 44),(R u65 Z29 65)⟩,⟨(R u16 Z783 16),(R Z4667 u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2450 16),Z6368,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u72 Z180 72),Z3762,(R Z7377 u44 44),(R u72 Z180 72)⟩,⟨Z1019,Z4985,Z1019,Z1019⟩,⟨(R Z1813 u103 103),(R Z5598 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6564,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z4104,Z7625,Z406⟩,⟨Z1200,Z5106,Z1200,Z1200⟩,⟨Z1960,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R Z6712 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,(R (R Z4355 u56 56) u120 120),Z7772,Z560⟩,⟨Z1395,(R Z5236 u96 96),Z1395,Z1395⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6861,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7209,(R u65 Z63 65)⟩,⟨Z883,Z4905,Z883,Z883⟩,⟨(R u93 Z1534 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6416,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z244,Z3833,Z7495,Z244⟩,⟨Z1039,(R Z5010 u96 96),Z1039,Z1039⟩,⟨Z1847,(R (R Z5643 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2670,(R Z6598 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z475,(R Z4148 u96 96),Z7709,Z475⟩,⟨Z1310,Z5133,Z1310,Z1310⟩,⟨(R u39 Z1984 39),Z5958,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6768,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z589 u44 44),Z4451,(R Z7796 u64 64),(R Z589 u44 44)⟩,⟨(R u60 Z1417 60),(R Z5278 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,Z6148,Z2286,Z2286⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,Z7259,(R u1 Z100 1)⟩,⟨Z936,Z4925,Z936,Z936⟩,⟨(R u93 Z1591 93),(R Z5521 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6496,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3879,Z7533,(R u72 Z286 72)⟩,⟨(R Z1121 u24 24),Z5057,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1865,(R (R Z5694 u56 56) u120 120),Z1865,Z1865⟩,⟨Z2731,(R Z6644 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R Z509 u106 106),Z4191,(R Z7731 u64 64),(R Z509 u106 106)⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨(R u72 Z2071 72),Z6000,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6809,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4528 u96 96) u106 106),(R Z7820 u44 44),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z5323 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z6204,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3380,Z7007,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7312,Z141⟩,⟨Z986,(R (R Z4962 u56 56) u120 120),Z986,Z986⟩,⟨Z1730,Z5553,Z1730,Z1730⟩,⟨(R u113 Z2552 113),Z6533,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4067,Z7552,(R u72 Z329 72)⟩,⟨Z1165,Z5083,Z1165,Z1165⟩,⟨Z1930,(R Z5738 u96 96),Z1930,Z1930⟩,⟨(R Z2784 u120 120),Z6676,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z541,(R (R Z4239 u56 56) u120 120),(R Z7748 u44 44),Z541⟩,⟨Z1369,(R (R Z5204 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2160 u44 44),Z6046,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6841 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4593 u106 106),Z7844,(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5367 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3471,Z7084,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7089,(R u1 Z18 1)⟩,⟨(R u16 Z730 16),Z4603,(R Z7851 u64 64),(R u16 Z730 16)⟩,⟨(R u93 Z1487 93),Z5376,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3722,Z7345,(R Z164 u8 8)⟩,⟨Z993,Z4969,Z993,Z993⟩,⟨(R Z1759 u106 106),(R (R Z5573 u56 56) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),Z6540,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4080 u96 96),Z7583,(R u72 Z380 72)⟩,⟨Z1174,(R Z5091 u96 96),Z1174,Z1174⟩,⟨Z1940,(R (R Z5757 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u39 Z2803 39),Z6684,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z546,Z4280,Z7754,Z546⟩,⟨Z1382,(R Z5215 u106 106),Z1382,Z1382⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R (R Z3182 u61 61) u64 64),Z6848,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z7163,(R u1 Z36 1)⟩,⟨(R u16 Z793 16),Z4687,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1503 29),(R Z5432 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2472,Z6378,Z2472,Z2472⟩⟩,⟨⟨Z187,Z3773,Z7386,Z187⟩,⟨Z1024,Z4992,Z1024,Z1024⟩,⟨Z1819,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z6573 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4115,Z7692,(R u1 Z421 1)⟩,⟨Z1254,(R Z5116 u96 96),Z1254,Z1254⟩,⟨Z1968,(R (R Z5812 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2939 113),Z6742,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,(R (R Z4406 u56 56) u120 120),(R Z7778 u44 44),Z565⟩,⟨Z1406,Z5249,Z1406,Z1406⟩,⟨Z2232,Z6113,Z2232,Z2232⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6868 u44 44) u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7242,(R u65 Z68 65)⟩,⟨Z908,Z4911,Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,(R Z7515 u44 44),(R Z268 u8 8)⟩,⟨(R u93 Z1082 93),Z5019,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z5656 u96 96) u106 106),Z1853,Z1853⟩,⟨(R (R Z2679 u120 120) u124 124),Z6610,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z485,Z4167,(R Z7715 u44 44),Z485⟩,⟨Z1324,(R (R Z5141 u96 96) u106 106),Z1324,Z1324⟩,⟨(R (R u39 Z1999 39) u47 47),Z5978,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2999,Z6775,Z2999,Z2999⟩⟩,⟨⟨Z600,(R Z4470 u96 96),Z7804,Z600⟩,⟨(R u60 Z1423 60),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2293 u124 124),Z6160,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,Z6951,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,(R Z7271 u64 64),(R u65 Z115 65)⟩,⟨Z962,Z4932,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6506 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3884,(R Z7539 u44 44),Z291⟩,⟨(R u88 Z1132 88),Z5063,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1870,(R Z5712 u96 96),Z1870,Z1870⟩,⟨(R Z2757 u56 56),Z6654,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z522,(R Z4210 u96 96),Z7737,Z522⟩,⟨Z1353,(R (R Z5179 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),(R Z6817 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4538 u56 56) u96 96) u120 120),(R Z7825 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5345 u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z7018 u44 44),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7124,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z4615,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5383 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z6290 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3737,Z7356,(R u72 Z172 72)⟩,⟨Z1003,(R (R Z4975 u56 56) u120 120),Z1003,Z1003⟩,⟨(R Z1763 u106 106),(R Z5587 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4095 u106 106),Z7591,(R u72 Z386 72)⟩,⟨(R u88 Z1179 88),Z5096,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1947,(R Z5772 u106 106),Z1947,Z1947⟩,⟨(R (R Z2836 u103 103) u120 120),Z6694,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z551,Z4319,Z7760,Z551⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6076 u44 44),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3199,Z6853,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7177,(R u1 Z40 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4695 u56 56) u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2482,(R Z6398 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7393,(R u1 Z200 1)⟩,⟨Z1029,(R (R Z4998 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,Z7701,(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R Z5845 u106 106),Z1973,Z1973⟩,⟨(R u60 Z2949 60),Z6755,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4426 u96 96),Z7785,(R u16 Z570 16)⟩,⟨Z1410,Z5256,Z1410,Z1410⟩,⟨Z2238,Z6128,Z2238,Z2238⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z6873 u64 64),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3635,(R Z7247 u64 64),Z87⟩,⟨Z926,Z4916,Z926,Z926⟩,⟨(R u29 Z1564 29),(R Z5488 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3868,Z7522,(R u72 Z275 72)⟩,⟨Z1095,(R Z5036 u106 106),Z1095,Z1095⟩,⟨Z1857,(R Z5661 u96 96),Z1857,Z1857⟩,⟨(R Z2705 u61 61),Z6624,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z496,Z4172,Z7719,Z496⟩,⟨Z1335,(R Z5146 u96 96),Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z5989,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6798,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z607,Z4490,Z7810,Z607⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R u45 Z2301 45),Z6184,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3355,Z6986,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,Z7285,(R u65 Z125 65)⟩,⟨Z971,(R Z4941 u96 96),Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6514,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z4051,Z7543,Z300⟩,⟨(R u88 Z1136 88),(R (R Z5069 u56 56) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),(R Z5719 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6662,Z2777,Z2777⟩⟩,⟨⟨Z530,(R Z4227 u106 106),(R Z7741 u44 44),Z530⟩,⟨Z1357,(R (R Z5188 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2145,Z6020,Z2145,Z2145⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6834,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4547 u96 96),(R (R Z7832 u44 44) u64 64),(R u16 Z686 16)⟩,⟨(R u29 Z1468 29),Z5354,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R Z7030 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,Z7139,(R u65 Z26 65)⟩,⟨(R u16 Z778 16),(R (R (R Z4658 u56 56) u106 106) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5399 u56 56) u106 106) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6362,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z176,Z3756,Z7366,Z176⟩,⟨(R Z1014 u24 24),Z4981,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1800,Z5593,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4100,Z7618,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1183 88),Z5102,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1951,(R (R Z5779 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2893,(R Z6706 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z557,Z4347,(R Z7767 u64 64),Z557⟩,⟨Z1392,Z5230,Z1392,Z1392⟩,⟨Z2220,Z6084,Z2220,Z2220⟩,⟨Z3207,Z6857,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7187 u64 64),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4714 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5457 u96 96) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2486 u80 80),Z6410,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7492,(R u65 Z227 65)⟩,⟨(R u88 Z1033 88),(R Z5006 u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1834,(R Z5633 u106 106),Z1834,Z1834⟩,⟨(R u60 Z2648 60),Z6588,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z469,Z4142,Z7706,Z469⟩,⟨Z1304,Z5129,Z1304,Z1304⟩,⟨(R u39 Z1978 39),(R (R Z5864 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2965,Z6760,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z577 16),(R Z4444 u106 106),Z7792,(R u16 Z577 16)⟩,⟨Z1414,(R Z5263 u96 96),Z1414,Z1414⟩,⟨Z2273,Z6138,Z2273,Z2273⟩,⟨Z3319,Z6879,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7251,(R u1 Z91 1)⟩,⟨Z932,Z4922,Z932,Z932⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5512,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6446 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3876,Z7527,Z282⟩,⟨(R Z1117 u24 24),Z5045,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1862,(R (R Z5676 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R Z6634 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z506,Z4182,Z7725,Z506⟩,⟨Z1344,(R Z5158 u106 106),Z1344,Z1344⟩,⟨(R (R Z2056 u8 8) u56 56),Z5994,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u63 Z3018 63),Z6802,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4507,(R Z7817 u64 64),(R Z616 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5316 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z6994 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,Z7309,(R u65 Z129 65)⟩,⟨Z983,(R (R Z4948 u56 56) u120 120),Z983,Z983⟩,⟨Z1712,(R (R Z5547 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6524,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4056,(R Z7548 u44 44),(R u39 Z320 39)⟩,⟨Z1146,Z5079,Z1146,Z1146⟩,⟨Z1924,(R (R Z5733 u96 96) u106 106),Z1924,Z1924⟩,⟨(R Z2781 u120 120),(R Z6670 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z536,Z4235,Z7745,Z536⟩,⟨Z1362,Z5199,Z1362,Z1362⟩,⟨(R Z2157 u44 44),(R Z6028 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6838 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z714,Z4568,(R Z7839 u64 64),Z714⟩,⟨(R u29 Z1473 29),(R Z5363 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7039,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,(R (R Z7157 u44 44) u64 64),(R u65 Z31 65)⟩,⟨(R u16 Z784 16),(R Z4668 u106 106),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6369,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z182,Z3763,(R Z7379 u44 44),Z182⟩,⟨(R u88 Z1020 88),Z4986,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1814 u103 103),(R Z5599 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6565 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4106 u56 56) u120 120),(R Z7629 u64 64),(R u1 Z408 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5108 u106 106),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1961,(R Z5800 u106 106),Z1961,Z1961⟩,⟨(R u113 Z2927 113),Z6720,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,(R Z4379 u96 96),Z7774,Z561⟩,⟨Z1396,(R Z5240 u106 106),Z1396,Z1396⟩,⟨Z2225,Z6096,Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6862 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7238,(R u65 Z64 65)⟩,⟨Z894,Z4907,Z894,Z894⟩,⟨(R u93 Z1535 93),(R Z5462 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z6418,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3854,Z7496,Z247⟩,⟨(R u29 Z1044 29),(R Z5014 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6600 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z478,Z4152,Z7710,Z478⟩,⟨Z1315,(R (R Z5134 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u39 Z1987 39),Z5960,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2994 u124 124),Z6770,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4454 u56 56) u120 120),(R Z7797 u44 44),Z593⟩,⟨Z1418,Z5279,Z1418,Z1418⟩,⟨(R (R Z2289 u106 106) u124 124),Z6150,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7261,(R u1 Z101 1)⟩,⟨Z941,(R Z4926 u96 96),Z941,Z941⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6498,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3880,Z7534,(R u72 Z287 72)⟩,⟨(R u88 Z1122 88),Z5058,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1866,(R (R Z5698 u56 56) u120 120),Z1866,Z1866⟩,⟨Z2734,(R Z6648 u44 44),Z2734,Z2734⟩⟩,⟨⟨(R Z510 u106 106),Z4195,(R Z7732 u64 64),(R Z510 u106 106)⟩,⟨Z1348,(R Z5172 u106 106),Z1348,Z1348⟩,⟨(R u72 Z2074 72),(R Z6001 u44 44),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6811 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4531 u96 96),(R Z7821 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5340,Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z6208 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R Z7009 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z155,Z3716,Z7314,Z155⟩,⟨Z988,Z4964,Z988,Z988⟩,⟨Z1735,(R (R Z5555 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6534,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4070,(R Z7556 u64 64),(R u72 Z331 72)⟩,⟨Z1167,(R (R Z5084 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1935,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1935,Z1935⟩,⟨Z2785,Z6678,Z2785,Z2785⟩⟩,⟨⟨Z542,(R (R Z4240 u56 56) u120 120),(R Z7749 u44 44),Z542⟩,⟨Z1370,Z5206,Z1370,Z1370⟩,⟨(R Z2162 u44 44),Z6052,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨(R Z721 u80 80),(R Z4595 u106 106),(R Z7845 u64 64),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5368 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3472,Z7085,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34082 ok34082)
