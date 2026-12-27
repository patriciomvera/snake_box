import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 936849882931986480) (lf 57349)) (node (lf 31339370061861) (lf 7896017195049270280216) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453701) (lf 85221546786828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 882780298319101960) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 8781713136357328388164) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 14227767336) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449665551) (lf 1130537656955863062) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 1153052356020912142) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617518104) (lf 954858784151683112) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108007568553853078) (lf 138001863180336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 127553416003606) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101165338640532) (lf 1144019866924638272) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323032608) (lf 1107999867945271376) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3424537) (lf 828752495148138532) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3440993) (lf 13959299120) (lf 1335443)) (node (lf 15772016811) (lf 98966515908636) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 698140415144149006) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 130855843250256) (lf 13624270987)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 127553751547936) (lf 15101206729) (lf 15101206729)) (node (lf 9298262528114529304756) (lf 738671705970737172) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117108525703317) (lf 105564055535656) (lf 117108525703317) (lf 117108525703317)) (node (lf 499739) (lf 963875879145439272) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 11140382752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990878240020267148) (lf 1144026463994478659) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744825) (lf 9298122889031309770816) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 140753461166128) (lf 13221568645)) (node (lf 61026184060967) (lf 1008892084880736284) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 107761535320076) (lf 1040495) (lf 1040495))) (node (node (lf 1286285) (lf 1008895937198424092) (lf 17181802604) (lf 1286285)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 1130512369127571492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310421687) (lf 8781532965983954173972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256632912558071889926) (lf 1144021519413788718) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1130517868833275972) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1071957873766367264) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 82472499068936) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 1071947978161651750) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 17181376568) (lf 4764917767)) (node (lf 35737416622121) (lf 7527172387765978988572) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323589) (lf 1130531059751780372) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 936826793187737614) (lf 7449944113) (lf 7449944113))) (node (node (lf 14026924169) (lf 12215148598) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925142) (lf 138552156323916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 936839992360697894) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 8781397859094644441110) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13745439023113) (lf 1008913531129298998) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 7527136372163099492404) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 1130533262130511942) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 15972810784) (lf 3260681) (lf 3260681))) (node (node (lf 127005875298439) (lf 112160387203096) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 10402988040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 6789140484234552836104) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 114360350015526) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1071957873766367280) (lf 1106053)) (node (lf 57728185999397) (lf 9297978751853001097240) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 891797947766325260) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1098953083654111240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778631) (lf 963859940656201752) (lf 129755660517446) (lf 10268778631)) (node (lf 93089501971846011145191444) (lf 17046683688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 91269867290656) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 82473304375316) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 819754091852234792) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 138002668585008) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 8781695096670051434518) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 7822338321638029361206) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 15838961772) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 1071946878650023972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3539297) (lf 15570108464) (lf 872488965)) (node (lf 15906152589) (lf 112160655638556) (lf 15906152589) (lf 15906152589)) (node (lf 114912455598217) (lf 1130494775464869902) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 129751499767816) (lf 8389501035) (lf 8389501035))) (node (node (lf 42333143932939) (lf 864780749122306076) (lf 8707908152260916215888) (lf 42333143932939)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 138004682096672) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 91269397528596) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626117) (lf 117660831105064) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 963880277192015912) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 140748628738080) (lf 17249067261) (lf 17249067261))) (node (node (lf 35736342732825) (lf 1008922871206674499) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151800) (lf 9372081002112122585152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 8707908128071660404772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8781532985775163473976) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 7084360458003596869660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921869) (lf 1130538755930636302) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 17181016076) (lf 8523735087) (lf 8523735087))) (node (node (lf 112710479093893) (lf 1135014318951071772) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 123158187999296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509764628) (lf 1130531060825522212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372058511608756486326) (lf 129752305074196) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879239) (lf 918833285130903604) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 7822284274044454305838) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1044942876092203076) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 13153894432) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927598900822020) (lf 6420169582758764707864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 1130494775062216712) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 747672307484590088) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 7231952430489609371686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 1153052358839484472) (lf 11208302727)) (node (lf 1369129474381430824) (lf 8265060165114212745244) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 130305886822541) (lf 738675561106538518) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 1107963581577953294) (lf 7315529777) (lf 7315529777))) (node (node (lf 13959807116) (lf 12886237248) (lf 13959807116) (lf 13959807116)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1130531060959739942) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753864818872) (lf 10066722838) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 31337759301641) (lf 900825489529700416) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 7527172400960118521908) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 1130538759688732742) (lf 1040479) (lf 1040479)) (node (lf 3522827) (lf 1071984262045827104) (lf 3522827) (lf 3522827))) (node (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1130531058946473992) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9002749773083725561864) (lf 7047274535) (lf 7047274535)) (node (lf 3457353) (lf 129753513033766) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 13153894448) (lf 1597573)) (node (lf 57727649128457) (lf 7822338305145354944536) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 16845471756) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 7305739390291907379208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490004101) (lf 1135014318682636312) (lf 17181491270) (lf 13490004101)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 794705) (lf 101165472088096) (lf 794705) (lf 794705)) (node (lf 16980549861) (lf 828743699054985236) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 17046986878) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 954862082686615592) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 138004279394352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 90163174998048) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 954875284275494988) (lf 1269899) (lf 1269899)) (node (lf 35738221944865) (lf 7822338327135587500096) (lf 35738221944865) (lf 35738221944865)) (node (lf 843877) (lf 16375832692) (lf 843877) (lf 843877)) (node (lf 3277089) (lf 101166076067876) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 2097200) (lf 1409392645)) (node (lf 129753781928076) (lf 138548935098396) (lf 129753781928076) (lf 129753781928076)) (node (lf 936859236700815496) (lf 882790748645785614) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726093) (lf 17180983304) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537246859) (lf 900827138327379996) (lf 1153051260938453072) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 747687708499165220) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 9932505108) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 139648916504616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 1008918473160097832) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130534360702631992) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 393248) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297071879269613592) (lf 1135023667417153620) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 140753998405750) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 1153052357497307172) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 114361557975096) (lf 1006706695)) (node (lf 131404458746023) (lf 7527091322972686172188) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 85222083657748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 9529720846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154239499) (lf 1597480) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 91269867372582) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001705) (lf 82466593570838) (lf 17249001705) (lf 17249001705))) (node (node (lf 819738705199775878) (lf 1008905283517022260) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 140750776483872) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682161262724) (lf 8264843990133075312664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 1130504670667014152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 936823494652723208) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 878287699444989976) (lf 1153035866970128452) (lf 13355835527)) (node (lf 12148170899) (lf 9298167905236374257692) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 891797948437413910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 108861181181966) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 139652339056726) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1098969578946330662) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 7674674279463350894614) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188937) (lf 954868685058244672) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091037) (lf 7896125296833490157620) (lf 16980091037) (lf 16980091037)) (node (lf 139653010940118) (lf 13959913552) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260685) (lf 747687701318516772) (lf 3260685) (lf 3260685))) (node (node (lf 22542605918217) (lf 963853888912687128) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 698136016963354636) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 7231871349203642138632) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 17181229094) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 13288128560) (lf 1597575)) (node (lf 1433771) (lf 9298167903037351002136) (lf 1433771) (lf 1433771)) (node (lf 12101532530700077006856) (lf 1130534357749841932) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742795) (lf 8707691939896383438856) (lf 7315742795) (lf 7315742795))) (node (node (lf 80396297311661228071944203) (lf 13087506460) (lf 9076870049835984470086) (lf 80396297311661228071944203)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 114359611818016) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 1062930883167911956) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670547) (lf 107214061027368) (lf 117108525670547) (lf 117108525670547)) (node (lf 864792845495992472) (lf 918834384642424872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 135250333057072) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1098968476816801824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85837127663781805736280076) (lf 1008918473160097859) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 7896161332227578953792) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 2097275) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 140753058463792) (lf 4630814725)) (node (lf 1433647) (lf 864776894657396764) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 936833944174329870) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484301) (lf 882782497342226444) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 954848888547205148) (lf 134155988795496) (lf 13758472331)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 828752501791981604) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7674674278363839266836) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 900815593925050414) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056381) (lf 1008923970718318632) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 140754334187576) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 134148203610144) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 1008923977362178134) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9298122900026426048596) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 936839987327270950) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 129754720993336) (lf 1543626759)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 936833944576983060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 8781388847497343172622) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222791) (lf 12080021539) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 139651399532616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 882796796832153638) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248985273) (lf 140747554947094) (lf 17248985273) (lf 17248985273))) (node (node (lf 963870386017198214) (lf 918841538581725238) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 9371954891426951331886) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 13288824902) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 1071971067906097184) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120682653817520134) (lf 98966247473176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1130512367248523272) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1098953083653980168) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8781532975879558823974) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 89620398538776) (lf 134153572876356) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 12214255656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 16845553686) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 130851414065166) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 810743593928343592) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 140748629696550) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1153022669743390742) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1008911880586788928) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 1071971070926241872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260687) (lf 8707610890496253411364) (lf 3260687) (lf 3260687))) (node (node (lf 57727649128487) (lf 7895990173451506008088) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035937878814244998) (lf 85221546655756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 1153051258119880742) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 12348489776) (lf 548871)) (node (lf 26940786647049) (lf 8264952076524132401176) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 137998104920076) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 9127198728) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869319544422404) (lf 918817891968114712) (lf 1153052359644790852) (lf 79791760605869319544422404)) (node (lf 64325255864341) (lf 14362001448) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054918) (lf 1130538756467507222) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727329415253) (lf 6124994653782087483412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710483300376) (lf 1008901980485435432) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798001593970114710) (lf 108862053597232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 129752439291926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828746454143238280) (lf 918844288233209928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 8265042165009354391606) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 15570108443) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 11006246948) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1044949469739221040) (lf 1597587)) (node (lf 15906201765) (lf 100066027552796) (lf 15906201765) (lf 15906201765)) (node (lf 114912455614601) (lf 137998239006734) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 114358336749576) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 878300893853155356) (lf 134154378182736) (lf 13624500363)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 138004279394336) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 112155286634531) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007677) (lf 1008911876090232872) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 936849887965347896) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 1044926379994693664) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873428) (lf 1144026468625399884) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728441) (lf 9371909865326282195008) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 127554355527716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3211639) (lf 7305793459875714990136) (lf 10000375941)) (node (lf 61026184060943) (lf 7084333436405832597532) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 1130531059349127182) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 8781532961585907662860) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758603405) (lf 1008913529384468508) (lf 135255903092846) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 11007123492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323415) (lf 108861583835156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 7896026214343152943150) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 13153894427) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 1098979471933243424) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 8781325793804024987656) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 1098969576328527910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 8707908139066776682552) (lf 4765048839)) (node (lf 3288719401) (lf 9298059818845317169180) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 1071941933398343700) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 9529851918) (lf 7449747505) (lf 7449747505))) (node (node (lf 14026907785) (lf 12214362166) (lf 14026907785) (lf 14026907785)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 11141341222) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999134904) (lf 828744798566744086) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 31337759301653) (lf 1135007169977540662) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1071965573368102982) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 16375513120) (lf 3293449) (lf 3293449))) (node (node (lf 819750800901554310) (lf 116558433779736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 9127813128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 8560226090190170095654) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1107986671322202160) (lf 1138821)) (node (lf 57727112224777) (lf 7822284261949826400280) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1107960283043069960) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 1008895936929988632) (lf 130855172161606) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663629) (lf 137999849668640) (lf 663629) (lf 663629)) (node (lf 16443662549) (lf 1153003977911222292) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719513) (lf 864790088797028392) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 1269808) (lf 778323) (lf 778323)) (node (lf 9445872513900345131196) (lf 1153051257046138902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 237595) (lf 1144024264971190339) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 8265060179407863906358) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 16846258284) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 1098968476816900132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 15838576688) (lf 1409359877)) (node (lf 15906349197) (lf 116558702215196) (lf 15906349197) (lf 15906349197)) (node (lf 128106595131529) (lf 85221681004558) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 130851011411976) (lf 8389501005) (lf 8389501005))) (node (node (lf 1206980094170578948) (lf 864776894858919964) (lf 8781695128555888640080) (lf 1206980094170578948)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 17181138976) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390070) (lf 9076545763175022510100) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117108525670533) (lf 123156241842216) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007679) (lf 1135017065582231592) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1130531062167699512) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 101158828245024) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53328528777241) (lf 1008922877850550356) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441922748) (lf 7822338331533634011208) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 8781695104366632828964) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 1153029269094957112) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 7896017197248293535772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 738675560972320788) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 1153049057351761932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472325) (lf 1144000075715338268) (lf 1153051262549065832) (lf 13758472325)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1071946881670430756) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001717) (lf 130851816718356) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782161559) (lf 918841538447507508) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 8265006131814288850990) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130531062973005892) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 1062957271447273504) (lf 3318163) (lf 3318163))) (node (node (lf 12148056197) (lf 7084252369413516525592) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 85221278351368) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 74770012176392) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 7305739406784581795878) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 117660831105059) (lf 108864805060676) (lf 13355786375)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 747682760361295894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 140747018207246) (lf 7047094321) (lf 7047094321))) (node (node (lf 13959807112) (lf 12885450816) (lf 13959807112) (lf 13959807112)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 1130533259983028262) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056315) (lf 1071939182068629526) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 918839888039215168) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091061) (lf 7896107282434980642868) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 140750777180230) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 140753058463776) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1130533257969762312) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 1153011673687425032) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 130853024677926) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1071964470836232240) (lf 1138823)) (node (lf 57728185999369) (lf 9298077831044803428376) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1044920335097200652) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 7674674271766769500168) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490135177) (lf 1144021517937393688) (lf 8781695123058330501190) (lf 13490135177)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 107762541953056) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549845) (lf 936830091722489876) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 17046683715) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 1008905279020367912) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 138004547862576) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 828752495148040224) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 963882476215304259) (lf 1286173) (lf 1286173)) (node (lf 35737953509409) (lf 7896125303430559924288) (lf 35737953509409) (lf 35737953509409)) (node (lf 827459) (lf 16846323828) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 8560118002699601379364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 1062977062656868400) (lf 2483134469)) (node (lf 129754989936780) (lf 139648446742556) (lf 129754989936780) (lf 129754989936780)) (node (lf 8560226109437932765320) (lf 1130511268139532302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 8707908112678497615880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155211) (lf 918820090991370268) (lf 1153052360450097232) (lf 1155211)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1130494776941264932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 1044916484390125588) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309074) (lf 139651063988264) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 1135019264605519912) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130537659237564472) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 127550328537120) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1297089471455658008) (lf 1144030864524427348) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 565315) (lf 8265105225299742343240) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 828753594659766310) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 8560226100085774745656) (lf 1543577607)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 828747553519894548) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 738668407435853838) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154239495) (lf 11678277678) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 117661166649416) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 137999849750566) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 828744798566613014) (lf 17249001657) (lf 17249001657))) (node (node (lf 963853893275631750) (lf 1008913530995081268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 9371864819434403758126) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 936857584546742342) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 13959299104) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 882790748243132424) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9127067656) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 8707691956389057855526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 127556503011396) (lf 11208417415)) (node (lf 16308936883) (lf 9371954881531346681884) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1130512368188047382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385142991847472) (lf 114358739402766) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 138553498501216) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 1130537658029604902) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 101165136543766) (lf 2089211) (lf 2089211))) (node (node (lf 10330428900450345598996) (lf 954868679756505152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 16846028880) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241189) (lf 1008889885857480728) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 1130481581190922252) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 7674593206973476683784) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 8707908129171172032550) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1044943972181000240) (lf 1204363)) (node (lf 1400971) (lf 9371954879332323426328) (lf 1400971) (lf 1400971)) (node (lf 114912455614661) (lf 1107970729880502284) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8781478916191355863048) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 89620666974236) (lf 1153052359779008582) (lf 9597722763)) (node (lf 103916265447573) (lf 138550143057966) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 262171) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 1071938082556870676) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 98966985670696) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 1008906378532012072) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 17181138992) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 140748494503968) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663780156267462668) (lf 1008918479804039244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779502624) (lf 8265096213702441074752) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892581) (lf 2097403) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8781532974780047196196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1071986461069115440) (lf 9463472261)) (node (lf 26941189349415) (lf 900805692213231644) (lf 26941189349415) (lf 26941189349415)) (node (lf 630859) (lf 1130517865209397262) (lf 630859) (lf 630859)) (node (lf 1135037413930598604) (lf 936825693675978764) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 135255500439656) (lf 10537246853)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 1130504672546062372) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 101165002326036) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1144031961552699432) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 17180262432) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 1135024762163740739) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 114359612170320) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9002677715489687502856) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 11140464678) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 130854232637496) (lf 2617368583)) (node (lf 1071952929991475342) (lf 7896071240443822080028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 10403086356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 747675606690611214) (lf 7449976913) (lf 7449976913))) (node (node (lf 95667109314694) (lf 12080930868) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 116561923440716) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443580601) (lf 738672805482364950) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 954870335600754742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 7379517383576880857140) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976408625308) (lf 16845946950) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3178761) (lf 140751447654432) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 936833943771676680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 140746615422984) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 108862791794726) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 135253084520516) (lf 1122313)) (node (lf 1482805) (lf 12885426216) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 1044920335768289302) (lf 5436399631) (lf 5436399631)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 14227767363) (lf 14161207443) (lf 14161207443)) (node (lf 31339638497305) (lf 819750793317302312) (lf 31339638497305) (lf 31339638497305)) (node (lf 999917328870719638) (lf 101165472088112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347548) (lf 107762206408726) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 1008913531800387648) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348640) (lf 1130534362313244752) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 8781397866791225835556) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174537) (lf 8264925054926368129048) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 738675560435449868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 9002758780282980319240) (lf 15638257831) (lf 15638257831)) (node (lf 3539279) (lf 9076870032243798425638) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 1044936275599491120) (lf 155659)) (node (lf 57727649128485) (lf 9297969744653746339864) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1130504670935449612) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1044909887320358920) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152083657170950) (lf 918841536568459288) (lf 114362497499206) (lf 9740205152083657170950)) (node (lf 64325524299813) (lf 15033172008) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920488879407054862) (lf 140747891458070) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329169461) (lf 675621311187435540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 1135002771930857512) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 138001997414448) (lf 778333) (lf 778333)) (node (lf 141304224653533) (lf 130851950936086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101165338640520) (lf 1008916280780783688) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114341567) (lf 9298059833138968330294) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 15570526312) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 1044925280483147812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1062963868517138480) (lf 7158066364012550996100)) (node (lf 12684927117) (lf 105563585773596) (lf 12684927117) (lf 12684927117)) (node (lf 128106595147913) (lf 738675560569667598) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 8560226073697495678984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 819740898585133084) (lf 135253889826896) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 112162266251316) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 138004547862560) (lf 1728595) (lf 1728595)) (node (lf 69826975260727) (lf 9076536755975767752724) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108257235077) (lf 112163272884264) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 918844280247222312) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 12349300792) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 1071947978161569824) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282651873420) (lf 963886874261880899) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 9298167925027583557696) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1108013062084804712) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 130852890460196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7674728341350577111096) (lf 11074117765)) (node (lf 61026049777679) (lf 7527055294175667142684) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 1071941932995690510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 108861046964236) (lf 909359) (lf 909359))) (node (node (lf 1679501) (lf 1134996726765027356) (lf 17181818990) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 116561118134336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 16845668388) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310323383) (lf 114359142055956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 864790095440904244) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 8264961095818015064110) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 13154607172) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 140749836845088) (lf 3219847) (lf 3219847))) (node (node (lf 10773348921001831055364) (lf 1144052856904466556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 1130493675550572552) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1153003977105915912) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1107976775717486630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 8781695115361749106744) (lf 9597689991)) (node (lf 4362477615) (lf 7822338307344378200092) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 1130534358286712852) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 1044913185855242254) (lf 7315726417) (lf 7315726417))) (node (node (lf 9530605704) (lf 13087719478) (lf 9530605704) (lf 9530605704)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 16845684774) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306679992) (lf 891795194289455126) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 18143619768329) (lf 1144014371850010678) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1130534361642156102) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 16509747232) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981531652258) (lf 117657945423896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 16845438984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 8560027915313891016712) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 8781587019075087368230) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 140749836845104) (lf 1204357)) (node (lf 31339370061833) (lf 8265006119719660945432) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 936833944040112140) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 140746615554056) (lf 7047274569) (lf 7047274569))) (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 134153707094086) (lf 110511187370119)) (node (lf 93091568025196665124454420) (lf 100067235512366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 10402267168) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 738671705165398036) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 900818886352863272) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 2056240) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 1153052356557783062) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286299) (lf 1144024269602144328) (lf 1286299) (lf 1286299)) (node (lf 1144019871287656622) (lf 9371954895824997842998) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668560) (lf 15973179502) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211553) (lf 1107975676205858852) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 15972810800) (lf 2483101701)) (node (lf 103365502861452) (lf 117658213859356) (lf 103365502861452) (lf 103365502861452)) (node (lf 128107132035209) (lf 137998239137806) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 134149546344456) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006482449645572) (lf 878307490923020316) (lf 1153049061915164752) (lf 1207006482449645572)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 17180876832) (lf 14295916691) (lf 14295916691)) (node (lf 17114783987) (lf 891794094777827348) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136348821) (lf 123158389325864) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007659) (lf 1144024264971190312) (lf 1007659) (lf 1007659)) (node (lf 1663131) (lf 1130533261190987832) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 108856349163552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53330676293661) (lf 1135023665269669972) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922744) (lf 9371864833728054919240) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 1153049058962374692) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7674737348549831868472) (lf 13221798021)) (node (lf 131403384971431) (lf 8264952078723155656732) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710733) (lf 1130493676355878932) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 675618012652552206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758603405) (lf 1144021518205829148) (lf 1153052362060709992) (lf 13758603405)) (node (lf 101717107957911) (lf 139650862661696) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1130537657895387172) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896681) (lf 17181081620) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782145171) (lf 954862087988478004) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 9371810776238875213870) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130533261996294212) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 13288128544) (lf 3326211) (lf 3326211))) (node (node (lf 15369412773) (lf 7526974227183351070744) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 137997836484616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 828737101985218568) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 7674674288259443916838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 139651063988259) (lf 8781541999571487998020) (lf 10134610055)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 85222217875478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 107761669537806) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13959790728) (lf 13087801408) (lf 13959790728) (lf 13959790728)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248672278) (lf 1071947981182058534) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024123) (lf 1107967979624464406) (lf 1024123) (lf 1024123))) (node (node (lf 31338296188949) (lf 918839882200670272) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548445) (lf 9298059832039456702516) (lf 1548445) (lf 1548445)) (node (lf 17114603743) (lf 140754334302278) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 140753326932000) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663461) (lf 810731499300388888) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912811079) (lf 1130534357481406472) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 747672308155727880) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 134151559610406) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 140750642249776) (lf 1204359)) (node (lf 1400875) (lf 7896161310237346398232) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 1130531059214909452) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638241481) (lf 101164197019656) (lf 15638241481) (lf 15638241481))) (node (node (lf 900803497552822404) (lf 10940022812) (lf 1153049061244076102) (lf 900803497552822404)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 108862053597216) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 9932374036) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235091) (lf 17047249022) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 864791188308672552) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 130852286480432) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 11006148640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888187405) (lf 963882483530252364) (lf 18143888187405) (lf 18143888187405)) (node (lf 96716463925156082222497824) (lf 8265060184905422045248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 8707691955289546227748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1071984262045827120) (lf 4630618117)) (node (lf 1062952877562298508) (lf 783712100156768284) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1044945627757707400) (lf 891797947900542990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484325) (lf 1153051256106614792) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 918841536836894748) (lf 129757942218856) (lf 13758472331)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 90170355744804) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 1071938082557001748) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 819750800632234030) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 1144026463994478632) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130538758749208632) (lf 6510321741) (lf 6510321741)) (node (lf 17249050849) (lf 129749620228128) (lf 17249050849) (lf 17249050849))) (node (node (lf 1297089473536073752) (lf 1144030862041055299) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 581699) (lf 9371954905720602493000) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 666607513789169672) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 882796790993518630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 8781587028970692018232) (lf 2617319431)) (node (lf 131404458745999) (lf 8264961085922410414108) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 1130504671472320532) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 90169483231246) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1215997189164187654) (lf 11677491246) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 828753601303609382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 936831191234117654) (lf 16577798329) (lf 16577798329))) (node (node (lf 963870386017198226) (lf 1135006073083625524) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575901) (lf 9298122879135705120814) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1130517868967493702) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 1044949469739221024) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 10200875032) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1044909887320227848) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 1153022670817132582) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 129755526299716) (lf 13355901063)) (node (lf 12282388627) (lf 11677319208) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 10066550806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 8781587005880947834894) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12013707411) (lf 13690830915) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 139653010145376) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804653068487) (lf 1107976778201088038) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 8560117995003019984918) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 8265096207105371308084) (lf 4362592311) (lf 4362592311)) (node (lf 53332555735073) (lf 1044949473161969744) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 91270471270436) (lf 3162383) (lf 3162383))) (node (node (lf 31339370061863) (lf 1134990677302902808) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575462789314) (lf 698140415009931276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (node (lf 3359055) (lf 8781695105466144456742) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1071965570347876400) (lf 1335435)) (node (lf 1925291) (lf 10469310492) (lf 1925291) (lf 1925291)) (node (lf 128106595147973) (lf 140747891376140) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1153022668803866632) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 107212853018652) (lf 127557308317776) (lf 13624254603)) (node (lf 134702859493557) (lf 139649654702126) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 1269792) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 1098959680723746836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657349) (lf 107214463729704) (lf 86321931657349) (lf 86321931657349)) (node (lf 499763) (lf 918839882200645672) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 882806692436803640) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 91262686642208) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 121506572181645) (lf 1135019264605519939) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238511067168) (lf 9371900858127027437632) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 108862657576996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 140753326932016) (lf 10000343173)) (node (lf 34637904994343) (lf 918820090991149084) (lf 34637904994343) (lf 34637904994343)) (node (lf 614411) (lf 10403037198) (lf 614411) (lf 614411)) (node (lf 1957999) (lf 1062926485121400844) (lf 1957999) (lf 1957999))) (node (node (lf 1155205) (lf 963856087936163868) (lf 17181769832) (lf 1155205)) (node (lf 30239992635415) (lf 138550679928886) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1153022669609173012) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 1135002774548742190) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 1135030259721961512) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1130512371275055172) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 936849882931986464) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 2056219) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1153002877594271752) (lf 7852597349) (lf 7852597349)) (node (lf 3277113) (lf 1044926379994775590) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 134152767569976) (lf 4764852231)) (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 16845537300) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 7674593210272011567118) (lf 7449976881) (lf 7449976881))) (node (node (lf 9597722761) (lf 12080144436) (lf 9597722761) (lf 9597722761)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248886969) (lf 747680004737122326) (lf 17248886969) (lf 17248886969))) (node (node (lf 1253401) (lf 963877534855512118) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 7527091336166825705524) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1044943975603830854) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 15570108448) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 105563317338136) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 1130517864806744072) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 8560181054193896308774) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926082057) (lf 819744752580083736) (lf 17181474884) (lf 40134926082057)) (node (lf 64325255864371) (lf 13422362664) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 1130531059885998102) (lf 7449747471) (lf 7449747471)) (node (lf 16577880275) (lf 1153049057485979662) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 900815587817930792) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951382) (lf 138001057775664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675216444) (lf 108861718052886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828746454143238280) (lf 1135012670153392192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 7527136373262611120182) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 1098992668690514000) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 9002758795676143108132) (lf 3162391) (lf 3162391))) (node (node (lf 57728185999399) (lf 7084360455804573614104) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 747682759690207244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1153012773199069192) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 1153052357631524902) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 1062950674377408560) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 8264961083723387158552) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 882790748511567884) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1062924286098276360) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152083657170948) (lf 954852741401444376) (lf 127556637229126) (lf 9740205152083657170948)) (node (lf 64324987297813) (lf 16912449576) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 90170355646496) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 6789077440436839301140) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 1144009971319816232) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 114359611818032) (lf 761939) (lf 761939)) (node (lf 139104664527069) (lf 17181098006) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165338624136) (lf 1135017065582231619) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 16846225512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440925) (lf 1062939679261065252) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1071971067906097200) (lf 1089541)) (node (lf 15906349221) (lf 109961632350236) (lf 15906349221) (lf 15906349221)) (node (lf 128107132035269) (lf 747682759824424974) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 878301993364799516) (lf 17181573200) (lf 1155085)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 130852286480416) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 747678905225494548) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 116561319460904) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 954873077803057192) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 16845832248) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 1098969576328445984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 963886881576763476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 9371954901322555981888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130538761970434152) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 17181212708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3309943) (lf 107764488110136) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 8264925057125391384604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1130534357884059662) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 127552744914956) (lf 8523735143) (lf 8523735143))) (node (node (lf 10537246853) (lf 1134992876326379548) (lf 17181868148) (lf 10537246853)) (node (lf 93696104703966975552176150) (lf 117660629778496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726246480931749908) (lf 1044925283906158628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310192311) (lf 127553281785876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 900827139937992756) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 7527136368864564609070) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 16845930564) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 936856480001851424) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 85772107743256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 747682759421771784) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 738665108095631368) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 140748628820006) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1153051259327840312) (lf 10134560903)) (node (lf 4362477609) (lf 7896125283639350624284) (lf 4362477609) (lf 4362477609)) (node (lf 130306960629957) (lf 1130537656821645332) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726385) (lf 1071934784022118414) (lf 7315726385) (lf 7315726385))) (node (node (lf 114358739894408) (lf 12885426211) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1044926383417786406) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999036600) (lf 936831191234248726) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 31338296188951) (lf 1144021519950659638) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548469) (lf 8265006135112823734324) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 1107994370387132486) (lf 8523604055) (lf 8523604055)) (node (lf 3490059) (lf 2097184) (lf 3490059) (lf 3490059))) (node (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 1044920334828765192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 8707601867903835865096) (lf 7047274567) (lf 7047274567)) (node (lf 3408201) (lf 127554489745446) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 891820483057057840) (lf 1335429)) (node (lf 57728186064937) (lf 9298023787849274884120) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 10403020812) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 7231952413996934955016) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268778629) (lf 1134996726496591896) (lf 135253218738246) (lf 10268778629)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 663625) (lf 16844718112) (lf 663625) (lf 663625)) (node (lf 139104664576181) (lf 747678904554356756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 16913031292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 918833285130780712) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 127553751547952) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 747687700647411744) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269907) (lf 954875276826345539) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9298059838636526469184) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 16846274670) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244321) (lf 140748494602276) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 16509747248) (lf 4630585349)) (node (lf 129754989936804) (lf 123155772080156) (lf 129754989936804) (lf 129754989936804)) (node (lf 1044949476249747652) (lf 828747553117241358) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484331) (lf 135249057988616) (lf 16980484331) (lf 16980484331))) (node (node (lf 1207006483456303108) (lf 900805692213452828) (lf 8781713142954398154832) (lf 1207006483456303108)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 17181925408) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 936830091722620948) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 138549404860456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558540946620442) (lf 954875276826345512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1071957876786708536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 114354578391072) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293657) (lf 1135023662652096579) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441906360) (lf 9298113886230101524552) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 1153051257985663012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3375485) (lf 108863999754296) (lf 1105927)) (node (lf 105015105872015) (lf 9297969746852769595420) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 747682760227078164) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663206) (lf 891790796242812942) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171471) (lf 1335336) (lf 1153052362329145452) (lf 1171471)) (node (lf 105015777091751) (lf 112163608428616) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 140748495478820) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896633) (lf 9076843000750429503508) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782145159) (lf 963877534721294388) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 9371846805035894243374) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1071964473856475204) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1071965570347876384) (lf 3416479) (lf 3416479))) (node (node (lf 15369281669) (lf 7895909108658213191704) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115941660810297348) (lf 828747552714588168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 891787497707929608) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 101166210285606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 734172511369134104) (lf 114362363281476) (lf 11208351879)) (node (lf 12282405043) (lf 9298122869240100470812) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 828747553654112278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577299093589848621104) (lf 8781532962685419290638) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 138552827412566) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 1130534359494672422) (lf 135804116164807) (lf 135804116164807)) (node (lf 1040507) (lf 140747555078166) (lf 1040507) (lf 1040507))) (node (node (lf 31337759285257) (lf 918841539252813888) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 9371846808334429126708) (lf 2072765) (lf 2072765)) (node (lf 17114587351) (lf 13959299099) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 140753461166112) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174565) (lf 918817891967893528) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 140747891343368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663)) (node (lf 3440973) (lf 135251071254566) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 936857579513495600) (lf 1335431)) (node (lf 3154468875) (lf 8265096191712208519192) (lf 3154468875) (lf 3154468875)) (node (lf 12101424440460528091144) (lf 1071941932861472780) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 128108541542600) (lf 8560117987306438590472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 10469531676) (lf 8781713137456840015942) (lf 1006739467)) (node (lf 134702322573477) (lf 117659421818926) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 138001997414432) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 1044916484389994516) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626131) (lf 95668450738216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 900819985864507432) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 138004682096688) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1044925280483049504) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85837127663781805736280084) (lf 1008918477656555596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568176) (lf 9298077853035035983936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 16846340214) (lf 942147) (lf 942147)) (node (lf 3227941) (lf 1153022670682914852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1099005860212703280) (lf 4630683653)) (node (lf 129754989887628) (lf 810733698323644444) (lf 129754989887628) (lf 129754989887628)) (node (lf 1044949476249747592) (lf 1130512367651176462) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676941) (lf 1153052355618258952) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537246859) (lf 954852741669879836) (lf 130857453863016) (lf 10537246859)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 137999715532836) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 140747420860436) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 1135023662652096552) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 140749837656120) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 130849266073632) (lf 17249050817) (lf 17249050817))) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9371954907919625748556) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 6789068426640514777096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 891803990382477350) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 127555697705016) (lf 4764803079)) (node (lf 855780147877691534) (lf 7527136358968959959068) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 1130512368053829652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630382) (lf 8560027918612425900046) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 1130504672680280102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985321) (lf 10066591766) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026202252887867526) (lf 864791194952532022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 13288128539) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1062963868517138464) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 891797947497889800) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1071931485487104008) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 107763280150566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 130855037943876) (lf 13356032135)) (node (lf 16308953267) (lf 12080021544) (lf 16308953267) (lf 16308953267)) (node (lf 6376005703) (lf 10403102742) (lf 6376005703) (lf 6376005703)) (node (lf 7986913395) (lf 127552879132686) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 13691805772) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 139654889193596) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 8781478923887937257494) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 963877535526600768) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 8265105214304626065460) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130531063778312272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663433) (lf 7527055291976643887128) (lf 26940786663433) (lf 26940786663433)) (node (lf 963880284776317062) (lf 1130485979237498892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375)) (node (lf 3408207) (lf 1153049059096592422) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 140750776483888) (lf 1597579)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 698139315632504846) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 129756331606096) (lf 11476787339)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 2056224) (lf 15101206733) (lf 15101206733)) (node (lf 139104664330421) (lf 140747420729364) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339658901) (lf 100066497314856) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 954868679756480552) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 891813891691561016) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 828753594659684384) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 846763051944411276) (lf 1135019269370642508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208974138999439392) (lf 8265105220901695832128) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 8560181053094384680996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 1108016358136594480) (lf 11074084997)) (node (lf 26941189316623) (lf 954848888546983964) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 16845488142) (lf 15772262603) (lf 15772262603)) (node (lf 909419) (lf 891789696731316236) (lf 909419) (lf 909419))) (node (node (lf 13758472325) (lf 963877533110681628) (lf 130857722298476) (lf 13758472325)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 891802896575283236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310421719) (lf 107762072190996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984211) (lf 1144009973803499566) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564827) (lf 1144037459110920232) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 936856485035114564) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 12348489760) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 1144031966183538774) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 130852286586990) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 6789077433839769534472) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1062940778772693030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 135252279214136) (lf 2617434119)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 1044920335634071572) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944145) (lf 1153012773601722382) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026924173) (lf 13087703092) (lf 14026924173) (lf 14026924173)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1130512369261789222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999134952) (lf 91269531746326) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 18143619768341) (lf 1008906383028650038) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130531063107223622) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 15838576672) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 9127026696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 738665108900970504) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 8781541983078813581350) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 864780748853870616) (lf 1153049061109858372) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 13690830888) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449862215) (lf 1071941933532561430) (lf 7449862215) (lf 7449862215)) (node (lf 9224480056519836713138) (lf 8781713106670514438158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 918829986595848232) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108003719927611542) (lf 107762541953072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050138345532) (lf 114359276273686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84122707067016) (lf 1144019869408149568) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341871) (lf 7822284278442500816950) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457250336) (lf 1130537660848177232) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 1153012775078117412) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241161) (lf 7379508360984463310872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1130494775330652172) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 828737101985349640) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 882806686598234160) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a41f144ef89de14ba918c14b0309479e30d87d98c9e1d2e35685b68be3107430b41e9837a07a2043c74b0fb102162f891e6800302140008086a45f0b4c0f4522d876600bc1e7522b8c36194a8eac221069d1f568ea87d4a45306e42f981d8a44f17ec8cc5225847e075a911c8330c21488640d87a0a43f147c23545bb8b7618428e5c24103ad14061de841f239513fe27f851d0a0119ee03b867aa43b12a427e46798cf2176c2db50f1877643c2908c2bf2421486e2f784e707dd486690180571066020c3b1c81b0ec50b96033809485c70b8c19d82e4a42306e49085217847219523cfc1b9047e075c06a879f0eef21143bb5215801a00240a852138012054a908c5e900be07621fac3bd07e9483e03883f885671ad435b8154855f0acc19982aea283151c421c56b0b0d20b603b91408d5304842a984d88b331664354882d109a210a906c5190a260e24391520b9e7e05660b78e9482ab056400a8154a32b1adc8ca52099d2a3cfc0b18ed6a40f03cc09752058a8e161a901c5e70c214806266852ea3ff03cc0a951fd8b36167432841c5836e00cc0e251fb81e604d28fcd025204e196481141eb8c0a07aa8fbc73b0b1947d61c1915ea3e71cf436f458f8776151c2a483e68b1b163c289858ca3e30b148f7c8630f6b21243da41a5831a06928f6c4ab0cfd47ae38e864ea3d306fc10d8024a3cf0ae40ec51e587060e928f1c3b500c60fba8f0c26f069d477e19b8349045947760258130a3b706f430085b6a3b3195c3ad51d781021e563ca91d5909a1d723d4c8450f51474e32b882ea3a3086412b4c679a6609fc63351cf897e473642a88019092200241cc6ed1071472e02083e4839306dc89a81c890a30ddc1cb474f90a21d3c40f857aa39314dc37d43cd87660f323eec84b0fb9471e8e391c91e4607b478b51c9840a07e478751c79e223ccc0f98f1ca38b0ae458b4e87836e07123dcc16b02ca05c474346fb8dda1bea3cec2ff0f3a212c3dc51c38d3e1c328e0c0f3026146fe21d853508b146de8db857aa37b153c1e9846ca3771bcc2b786c70e45462e1bb918aa37315f48dbc39b236b209441387cca35b15b48d651b38a6615da8d8c6f10aa21a4c38851af8a8218ac41c51ad8de61ccc1c287248e1f155438741398de21c3438786790baa16da099c133001a04e21d7c1bb007e177415081d0875b0ebc19883ac8e8b012c1f04743800e1d143a151ab8c4211128d4c6f30d5a1c8c28e867ea34f15f438c91a5a1ce20723c0c8490f01468e1c58726a34317441ef519f8ba6185a8cec5c1038946660de9198a33706f430381e6a3330b440f45197861e1b9a8cac3890e41464e0de85fb03cd464613b834ea31f1a6c372518d84de0b7a8c5c35707351eee8bd87baa313006c0a947278de61c9a3dec8350f79078e0de81e2a30f0eec0dd804d00494616254852ea30710748bb44678bae119c1f34841843208b23a5c74b108146066238c450a5d45fe2ef804d07c545f640d87d8a2f721343ca5179884245de2fc9172a2eb03d41a740a5832202921fbc3bd07ed45ce1de83f8a2df17fc877c60704b119ee1de916e852f0a5c2ee867b0d411fe687787f8a2e3186c327516f8c0e0fe28b6c60503d145ae0de81eaa2d303cc0a851678936161a8b2c36d03451fd63fa885f1039458e09581190049458608a81250049457e10c825c8347154c0d1515d8a9e135a8adc60307fb0ef41fe5159a27615f28abc3bd0c0e0ff289cc18d227145560de860703d5454e1b183aaa2a3152424d846ca29f0d841d4514d8e5e1cc43948ba48edf21143b7514b86ca0eaa89bc18d226d452642f87f48ef720d43bd51478a9211b28a2c6f10e1d450e42687d4a283181c0f4513f903a201642f8804a27b1e1440f47538ea61fe289dd0e9103d2036413880c8ea31d4440447b7901a209c3db512d831a44b289cc557226f0d8c0d251358fb2206c3cd51338aaa11ca898c36122291e262ab8788a25f1ebc4248786a25b156489647218de61c82896c3710349217642e8670a2571ebc4248854a253086412c51278b4e16b432751258b36167432751238eaa2162890c0a70c4e445242ec85d10be20da41dc7531075447e873884ea23b1bbc2b486410e29446e1b083a4a2330c448715117837e07041a75115843208ca86fc6ef0c82437a889c6f106de18e438850f58dda43d2888d0fb0731443e3e4878590a61e12886d0fb072d1eb642987aca2170efc1e0852ea213129c2615107894e13b2882c0ff0d021362881c3bd0bfe01d41fc510184de43fa531c35706aa298a87fc21906ce0d3a87ec18b0a8a065a87dd0e90f9143e61b4811f073d43de0d281a106d204d287ac5450df943ce0938186a1e3176c1f2482b8f26195e425879c8cab19542d286568f9f21a41cb87578eae1f3a3a0c74110561662877c83d10c91e9e41e87a68f4b217c3d250ed81e60092875c4a909b120e633886ff107243a64298850a1cf217c42e50e5814e08ca3acc85d10ca1d643a9884f0ff21bfc2848484a1c70d7c1d250e186ce08ba86fc3790ad21c6486ec39b21b7217442f87c68f130634066836d03491d563aa8788a1b3124486bc5610af9068e0c6812103450e7e0c681a2873b0e7c18d839ca1ab062c29c8355035a065a869c2650c8a19ca2c0c43f08d515fe2c085050afd434617983750739) (ReplayFast.packedGroup 6 0x914977c08125db47640eb52eb8842483a974c5fb06120792973c5f90c2d4b962108616a5c701a404a52e1806e09fc0e352df812e1e7a408c80110214b762ee81d0a5b7144c27e52d98b3645ca96bc36722294b46062846e8efb049c8754773828a03f23b8c06702f202522c9c03f00d24b420dbc097006601640db80f1032a02ac3b587710ee61dd439f87910f3603542c981b104c23a1a002c0590eea1df400280d4a5ab14742c352d38d36136a968c5fb0ba64b3e0f481e722020742966c5df03a14b2e1b083a525930cf4119524580d64912963c11f258b0da4961c557073d11d62f481ff03ad11be237851708e943de12990f6828303c40b18140a5831a242db52bf86160e9295ec4470c750e9e1c083a6a57715ec95cc769103d3e26335865f1f114ade30281e6a56b08842db52b38baa1ba2958c0fd0049134e26983e6a55f169431d52a58da21632947c5f52455395e28e84d69cab3954952928f1cae10947ce4e579cae3952946c389069d395e72b928ca467449c3644fa58a961c2272cc78521a9395e0358fa11f4a395c32f92ad1cb1017e02f92329f4b01ac7d0847d07fa17fc7d252ad8bfe0ff2955c54709ad4aa62df86108237046c07e52a78b7a1842952c47b1f414a8e2e383cea5432b4c09e8ab2a53f08fc0eb529d835e2b5294dc041253317441f1529786c60e7a8ced19d1f263dcc0fc8f80a52b135c292846ca527147c2c3528fa51e3952948c3e307c2176c26c528fa5164a367d0847b1f3943c626990f0a51701ac1fb528980d6214a943c5fb0c2d4a1622080a4998332fc660852e8e931d243d052838b9a185a940c06702a549fe02d823f0bd2075a7d5c66b0cc63eaa93bc5d707c5496e1c382dea49717d430b872f22494896892924ca43702c401252198e760eb28e9c5f522e1470e397858ca37f15340d051af8a3a13628ced19d1f0a07d47bb519d83fa083c7b850f78c02079a3bdc5bf2405001e3bd800690bf181c1fd48538bf20fea426c5390af51d663768758909701948b9479f80b61e7a424c40b2431211637691ae907b063487b48358bd2474a413c055249520961dd92769037014492d481980aa489233cc3bb0cf11f8e03187e2902f0ed490d4815836e46720acc17102b1204e37891c28fa312248df41978316065a380c6ed0e01071e0db81c68333062c0cc419b8316066a1e5c3b307950f461d983d083b706e40ed43ef876a0fba0ebc1b903ad1c6e377871a8e2f1bbc38b47158dde1c5237ec6ed0df91bfe37686fe8e331bbc38c40998fa202623c5c7d10f151f0641387c08e8f209c3a347f3904e20923e2c8270fe51d363e2874c8ecb1f143b2474990361d223bfc81b0efd1dce40d87728fe320f43f847e9907a1fa23d7c8490f5d1da642987688ecf214c3b347ed90a61fb23e1c85f0f851ece42f87b28f2320d43c8478f908a1e3a3b6c84d0ed91cfe425873e8a232064288481190261442407c8150a211f0e40785108f83205c288476990221442197c7c3065d1d9e3e0832e81331da404c47478ece0262003c747000d1cfe39f80068e931d24003474d8e9a001a91ec18d247949f62ff83f4a453018c914520f877a483a8f6c6f523d946ae1df91aa8e1f1bc4387474587761d1293dc3832235119e1dd8466a3430eec8d0519980e6466293cc5fb233d03f60c780fc8cff1bd433f471f8de61c7a391c6f30e451c96379872483cf06f40f341e5837a0792222c3bf0889067e0c6819e834306340d041a7831a069a0e8c1bb03a10f861dd83e087cf0eec1f346258dee1892386c6f10e191c2e378870a8e131bc438443fb877a0fea13cc1c104f112ce1e084b28e231bc438850f586ba43d21f1c3bb07c50f7e1dd83de85b701cc16d44f78c0613da913c073244d46ee1c491baa2ab01dc8aa517f877645fa889c555222549de23183e2a4eb0d0c19e82dea2db00942d481e6846f1a4c39e41d98bd206e48b681d8846308c419a8236a4e7180c8b9527180d649be2ff9172a4db186c31d429b8bae0a6a880c387220149ae300864ea4d301a491747a38f8a1e8a919c1fd2465499e28a84f8a4cb1104238526385960d3a930c56f2345469e2b191a69013144440484eca3a707f4042916da3a6184216dc1bd05b645b2169c1bd05a618140f2522f837a48ba92fc81f0fff214c3ff525da21e0e52900c07722ad13462689200879f0ecc1e75233837217a491941eb80e606f416d81ea905b06f441651cb8372472a404c8091092204a416c2d11059496e2f49224a4b301c41fe525789821ffc429881f0aed49562de9202a45f181491751eb8c3647aa924c61d0a5d13d60bd924889df13d427752538bf20ffc8b944f7877a01d427b83faa4a3153c26c524f8bf20fe61de806b07f149362fa861686030e4c18046878b8e12f4343524b83f61e7615c879d01091dd64258774a49300f404a4005800a05023dfc85f0f7e0cba912c1b903ee4892923c5ad0ca549161de85f9084a0fe2921c1bd1059490635e82e289bf05d404a44db89b6145426f523f86c208b23f0c6bd09fd0f961dd83e48eef1ddc3f0523d8aa6068291dc59d0ca548e61a18256a46f0cd412b477d90961df2919c2b703b10a6e1dd804724650a4e14d8293069d02160dc8084a44316a42d580248fc70ed415f921b245248843f15235877a1734023841d2467)) (q (ReplayFast.packedGroup 6 0x30c89c540986e24512a00c56d0e5e16229f8c37103454ee636984fea70321643f9937f892215da95fc0ff09814a8621d845aa53b15b42c44a638e6a4d52225d2a1109d0c6e18d838f08964e044ef93b72539112e53182e906360c3c18a8ab314fa2a8c1ba835326fe2b549db8a2704ce112c56b854b279a4afc56c444ba76e289c2a2844b27bd4dfe531831515460c3c559826d05d20c6c0d68a2706da459499c80c127422b44298819f15ae03fc9e844c39002130a9bcc3970f8e4a868738f0ca0d30de438b4a63863623cc5318ad5035a4ee2531d37915b20c6c2b6872f0b1216342a4854d0a96121c5678a6315ae4dfc950885710764fc4422866d0726182c83390690dd2186c2ea863aa7e318f4322872507162a4295fc6ef0ad23c34430886721d24afa9bcc8f326f24ee6513878906da4edc060819f023e50029bcc31b06f21bbc1aa81ad15aa3c34430886721d215a495092bfa6f22b3c9f88ad70a8a4afa9bcc18b0a8610ec3e092bf15ae1cd49ec93490d262b4c2538ad0a57f112c37f52a18a6215242a58acf15ae18ac37f4f0d8ad24ee2225c62727f24dfa18dcac106c20c6c513940915b2112c56a81ab0a72158c4ef87b115660df418b927b075a2a4439b8ad70c860d74a0687188f630e0495f444ba8122b6418d8a2715820d843d88ad70e72152c9d2914515224de43218639159e150c39c854b0e1a1a04377818b0d2a4df49a4869315462acc5698ad106b2159c25386a7021a1c6c43087850ffe1da40cd844b098d1ec6a048ad90636289c56083610a8a1cec9be940b274a0eb41d58ab313be0ba4189833d154609b43d88ad10a8e4d240aa92a10caa1904786540d90c243a437f862726fe0314965540b862e4862a04cac1101b0e141b0938886372b041b08789101a14c42a685590aa62b5456b8ad126fe0c6c9c58ad886371e2456784970ac650242bb881f21d2500c37f8aa306361c64189864324f62a42a04c563280f219c3f99405891215daa01c35b0d0a1bf2406c361267113b640684eca803044425180eca7ff190c42253fd8182067a088c36d0182067c088811d011247a49da53fb893e15242c353f7817a4fda9f3c2f727cd4fe624f8549018a4e6a9fbc0b300494fd613782aca7e71a4c9ec53f1893e031431c939aa7df147c23853ed88da4fae2eb83e4a7d31f0442c53e784ce0e5a9f2c26d27a14f8e3ae807ea7c318ac9efc39727bb43ec37f53db8a4a11c29ecc36f0e6a152c38653d78dfe1f163e28456a7ab031407653d38876115a9e8c68526d94f3e09384d8a79b15b43958588a79718ac22b536d86b64db437e53c98c0207929e3c06f04b94f1624590d2a76f0db49db53c3a1ce1c629e0c49f0b0d4efe25680fca77b07c47de53bb83ba036412b53b98c821c629dbc54d26714ed6060819f046608b408e93b0a76708b49d8c5d903a14ebe1c2856d07521b3c39153ad870a1cc41b0831707514eae1ae85452753189c37f53a7823e0ab29d2c36126a14e8e25484faa7430304896539f8d020ab2161c1d505854e762a59348890b10ec242539ba52611c29ccc12705594e5e0378024a72b190c42e52e18b3e4b829c9c31707591d663ac8718a723019406d538f90b21fcc2bb534181d203b4116806526814e360628232a7170e149c4c73107554e1e03a916890bb217438c52338bfa48ca9c2c38127070c341d25381944e2b040d489dea6ff18ac567537d87024dee18683a8a6f30dfc548537786ca4d423fcc7f909054dd62b4843b26d54dce0e1822c8f630d6c342810d05161ec43d7875510aa066c38080a70c4e08ca9b8c6490e314dbe0828196a6db44ac145536b8e321fe424246238466028e051862308894da61589367868608ba9b2c4a909a94d8e19e822ea6c3029c0cd535f870a1ccc1d5535d8e764d5a9add11f21e94d66096839ea6af0c4c1d653558d2a1c329a9c6930e194d461c183aaa69f1a9c38b534d8e764d129a5c51d09a94d262b58588a68f04340cd53458a8e16229a1c5fb03c94d0601f8094901b2034433533f8c060fe23e2c7c510b14cf6222852ea677215c3f8845aa67303040d25337845a4cd610e863aa6671364998c4d5265f012c93b52e18b5a18ea871c381060a438a944c07507ed43b60ba91fe838b08040e247fb884a4a2217fd2f505020bfa3cac16f25c21e54000419d808604dc0c6819d0a5d1d1e03690ec8aeb17cc0eb4391a3ae0712197c0f504f1026621e80990e8e1fec288832f090a15d41c881b4a65b026c06d532b81ee04ba994c02d23ae4c3a993c25301b54c962b68722a64701c493752a3897a4a8a87bc06f21ed4c862f48610a63f025c06a531d805a1d748bd8814a48f169c92345f18ba217c2983c5df260d4bfe02492fea63700240e853198bbe0134967531783ce44040f453158092177415381d0a627201c2745311808e0f82987c5c103894c362ef804d07cd4c2e04e91aa810700bc04145e38bc61842984c02900a20202983c04d07c9488e3b19222a60b106c41253038ba2109c41250f1809643c2412c04710494c061e783cd0a76129c22d880f8fe2203a8e5c5ed23954bfe2e992fd853e074297dc5ed10314bd614092f4a5f301d48bb52f78b960f32975c5f925d54bc62f6802925e14bd62e481c68c4b10fc31247bb84de0b8217fc7bb05fd4bce2f6805525e3) (ReplayFast.packedGroup 6 0xe466098be71aea35742458057081200a4296818f031a146c0c88391198e06ec8c3846d086635245308983004a01240e58c5f16d20414086807f0faa0f2a1c8c48b00ae10240148191040611e404083911b3e1d742c8876d2912310497780db04a6339a2f8c30117a6342c2f88d750fb2198c6cf47d986021f6487b80e696031a2438645f18fb20c04a3c8b010b9a0ef430d91db0c0e14b428d83450a52490c2f886b108da19fc344863aa30706f457c4d919a8a103c6b84b01860235c468586631b191f663ec8be095f317341a285290c3616dc36d86d50cfd1f6668587d903ee338a48cc08123b2472a3eccc0f0fb2494c68583010fb217e4a3c85cd077a14b41a483370a360d14294891908da2be430d863b045a06ec2db86890cfe1b443864af98052338c02a80810eb6195c8e58d8c9233460c3ecc30117a6342c1a4818f066e06446098be71aea339c3ec94b11a911f6602a81f70052114420780810eba1d6c8a18657079a164440c81d729523102180cbd3060236123d0c20d1a510c065f08d0b06020d243ec833f04ba06440c78337045a461c603852d0a46146c29489190bc217ec2fc85f728ee530439381f70f422c1c320918092333644685830106921f6419f825d0322063c19b822d230e301c0dd94790b9a063428d852925ca079ca3b8919004a072c02484d7298207dc02a8a3515f20204580875b021a195c63192fb183d2466a3b891903ee53066768cdd297f12046135475a36a43626c8c191031e0cdc1a4822d230e51e42e683ff25ce488a180c337069208b43ec833f06020ffc93c876184b251d2180d2eb0322063c19b8349045a461c60387d91a160cfc64e947504b217ec0f482b5298a52fc294851b09aa35142fd94c30ec21ef43ae91431b22530497f949f1a4a05741068300a98b17ec0f4818f0a460cfc1a285290db61b3498a82e109f2061c0a94c07805200bc60354c3810201fc106816518ee466469254c1a546316aa5fc0571ab132e6101820d197152f618d8c9c8f43014440c87a10ec645e49118080a97709740f354b986120ab2a5bc02d00522feaa5ac64f0e5250523eccbd30fb23612a59c5f50c9d1f662fa94790c36148c19f87d9294a17d4a3c861b0c9e17d4a3c8337069208b42ec861b0e5218ec24e86168fb317d4a3c861b066e0d2411685d90322063c8c3851b068a14a436a86cd09aa1f640e882ad293e193c0c286b50d6e056a3ecc5f5037600443ec54ab97c2488e6a284051ab12f4e1a4818f066e064491194ab29620ffc9378bd317af10446a24bd397ae100c5e954b1a30e08b2a57c6611a9d43be1a4833f0322036c877920ea95b12046185223a44652ae68586611b1952660288c3ca65319846b15223a8f2342c5f09329295652b40c8818f230e35142df81bb0422182c6ac83bd0bfe49bc01291eb293201246ca8d2518b617940b79223000152b630d85d90376148c19f8d59077a17fc2db83fd0c9e1afc39154aba65206440c791871a8a2f846858c0f042200a4a365329981e2f846859329198552a611c9474a6530844994866100aa01446c68ce3264e30f2a53c5fd23d55296391864ea61f08149875499a8f217640dd861b068a14a4a4c84350bfe16dc8f586d90cfd481e0259206a947528c30085fd19e9528e6d6860519d9528602b83eea93f063c0c680490261527630d91daa93707cc65a549987760ef421a54978bae524aa4ac1cb0459524e23083e2a443063c0c89220a8df1ab4a37867ea9231204615548da91a340aa47c42d0c2d5236683847b18552c2615c8b08839307241e641b782be06daa45c30903d1522604b80aca90f015c0c880db04a62ff40fb94858be64bbaa41cd59081235c2667c6dd199d4c9e0c89326a9031a34156547f85a24852a3ec055239551ee06d9180a8f30cdc1a48232a8ef51dc121823f19d951de29685230a3614a46138241230151d60c880daa5df064406d823925dd51ce8ec8080978f51cc0f68203178d51ce65881f7178551c6a38820503f232c2a38ccc703da339aa37c6d70e4551b602b85e70b7e488c04048138aa20dac409546b8bae175426a54698a6e444437f54678dee18842975465837e06f412b54638a724dbaa30c5630dde062c29c8768a8bf087c12e545d87760efc235545b8a6a4a8234ec68f0d3a16daa2cc55f0ac62e8aa2bc439086217e41fe54558ea6202aa29d13d0af5514689e857ca89f149428f84fca89b158c5664e118802103c708544b8aa61cd43499446a7d31bb49f454498c3a1112a23c3710e1950262ac9408a8631564a18512b9bce3ea40ff8f78851f44ac14754458c161b92a21c5ad0d4150de2ac9436a8830e2c12fc6b50ade1c8a12dc25f067a096a91ec121247950861b49420a87f129c3e153e9a7d21bfaa11c6c7284550f609084d6a4eb49d412c543b8ada1cbca1cc38b0e4950de08f9430a86b030c89654338e6a1632a18c371073d436e86d8716a83b152ca0e542f8c0a0792a16c4b101f94ebe39983650a964ebc38643a9862e1cec1d4542b86ca4512a14c73b0b11509e03781e2a84b075412344c389862152a11c14b05c11d663208758a843047c0cf539f81fe4e7aa0fc3832231507639c9144a837150437f541986260ea2a0bc07303c5505635b8722a8270d8c9be54118a8e4d22a07c84f21ce50361be8f0ca273))) (q (q (ReplayFast.packedGroup 6 0x526e2408c7ea91b148c294842509f14d06291851b0b0d4b9e2e692e686030c04629c009007602ba618cc59297927260c7819118a51d960c781910b5e16c401243cb8eca0f2c4e4847b299a33724e4cc4103e6309a3b2c5230a5a146c2948fa10eca33021e5cce103e635d2180d3411392526c9a089c90276148c2948095079603741809471084a13ec6718e5503da342a180d22102760d240c78523067e14a40c881bd245e079c012825d077a16bc2818e55291a08141808c30a93704ec291852900ca01a4035947115f21b542818e55293607b46709383184d526e6839383185551c6a388d0f293633429a0c9c92681461e8c38c2aa99f17f43295341845202bc0458349066e4d024e4c0e323be17640e8829f01c602bc03480e1067e0d2412b818d19c6316c6858c3d181e327411f819502be2722a66cd5d03e632faa65c2390cae075aa64d309012e530ea61875aa98f063c0c881bd00ee00928ebc5cb0072475c74354c583e6233aa61c77501a952de00480daa96b01bc06d54b19a0e35e48e58ce0a95315141ae86fea94b346c0fb8cf8a93f34540fb8ceca927343c2058d02a9172fc40358c58a90f4e0c8ec5485831e064418d8091012600940c6947ba8f622a443781af118151ee4749479835221ca8cdc07723354e0e23e92e588f6358a8ecc52d0a46146c2948c39230211e461a5187988207e46134c31988230c46ba4ca1991a32840fc8c889a933524668821119cd35260fb81ff1a1d32661068cd495f747ac09c4af9802e00642fa8af8821f0b740fa82b715f5001e003810e992b17fc9154c9188aa522251ec6b509f102bea3c80af07962fc451e4c6f863631666a28d8508063562629c5a10b460092627cccb090230925f8c5d7008210a4a494a3d86920cdc51e81bb045928f60578bf1066e0d2451e4bf198de342c0c8818f004a23440fc820f0b420ef49108c53079602bca3c8349066e0cfc0708bf10942024c11681d118b2313c64883a510ee06a40d58ac8989f0a7c6278c952916322264ac195181d313ea458c4e97e307e4102820f2442025464c831b17e207446a4840319b2325468e4d4999ba325468f4bf1840a2fc42018cbe993348846438c891922074464ac30703d131be6298d8498b30d240c7818d067e06442ec803f03a24884012826304ce227c456825721c607a2629c3cb015e51e41a483370b9a10b430b9221147b00fc11644338e6e0eaa1e5c0af28f214b428d83cb037a1f6423684330c02314c62c8d75147a07a262cc0af079606f462984330c02342ca3c818f032207a48ef85d9007e074401288d1041e0c246914c539a1619aca3c83cb0a5a146c05781bd0fb211b4219860103d228f46c24c3188f6357251ec6010c36148c19f85cd296a18ea425c661182d10ce4258d0b086635e43308d74886702bc1e581bd0fb2063c0c891df007e00941de8c31147a11442194a3d877a28f2618c52d0a3611b447b4bf19a92081465e4a3d947a34ea5f3c0930c2d2f4e187814b0d7a0b82425c349067e0f2c2fd80af03ce09740f481bd031e06444258bd30122024c0128bf117ce23b45fd81a910ed2fee64c8c9508f2329a5f8c337067e4e0a5f3c18d11312f4e1e585fb250651e2425c42510952c3e467802494c3310411f8ce68fbf32c411f8c248fb3063c0c883bb008200923eac7290e191d9623d8c248ec30d2419f876087970cdc1a483cb045917c623d8c3087970f2c0c8818f230e14b428d846d015e303c0c8818f037600fc01291871a8a114447b43cb99c230340578d0b031e063428d852903220f2c0fc81ed03ea35d47d08d230376461c01f92ff075e009469f8c591afa137425e88bb032a32621e5c0af031e06448ef81bb007e0e4646880248603193c36e8722815f0d2419f8191060217c40578d53072235e43ea825901b6120461c4391860202bc5ed8d0b17a617c41c8818f03220f2c0fb820319c229847d043cb8eca51e430d8d0b17a60c042f883910bea194c0578bdb1aa6015c1e58349067e1f5412b948519c11f566858bd3060217c41c88349066e2c3c1164765860217c4057948317b502be24580ae886710cc60443cb831e0644a5b9187180d02be5f083010be2520c2f880af07963022219c479182d0f2e685818f03220f2c5fd9187180e11e460b847b290e2fc2057c0af07970cdc1a49372815f0d2419b822d1a160c045e985f1072214b40c7851b0322461c23680af0322063c8c38c530322063c8c381f70fb23372057c3010322063c8c380291a162f4c2f8839100ae1f543ef87e522861db43b29489015e020403f81f7041a057423c8be7079612d4083949f08652f9e6a78be7186110ce2198c4f21ee307a3eac52d0602146c0c8818f230e11b46858bd30be20e44a3c87d5041a14b4180851b08da17c4629c43116492f9e87b8cd88fab1f545878523067e11e423d8be70c3617d436e86d529492f9e29683490a460cfc28d852903220964a3d4b0f8322063c530d1870fb128f623c8d4e8fb310c493c47d580ae00a43ea81f719aa28f43ae807f14c21f5c3b787d894c305740c8818f230e34741e683cb0b2212d4a50949f09c2314c0a9816118dd28f63b687d9a91230bc87b84791a5d1f560c8818f230e34740dd818d010228f4492875d004a450c02481cb0796314c0868b0e8867332c69792ff18c5) (ReplayFast.packedGroup 6 0x304c6738c7b005217cc3f180811b4a1d6ca6594ce8e3b304c5fa8bfd1836102c3f146798602477c33c871d1ab91db6291833f068a14a433f87030e451c7661a8d03005630246c4877b26121d6c32b927f19ba1d743b68029012e17640578017001200641a285292652186c30091db0c9e074405684470c761c746b5477b8826354c1ff841100fe34ea33cd1df015e013c015881908162fbc607802901021d743ad87630eda1f74419877b185619e43308c448cf301cc6108c2b0c7a19ac33c477b815e01cc6c485d9002e002400c83450a52025c23d84810cf231fc30d860123b6193c0e880ad088e18ec642871d8d3a1c7433f4679809e074c6c485d9002e006419b851b102e528c3bd86791b1a35146ca861b08c22f3a33cc1d3294600ac6c48d3f1af2360430d867924aa35f23bdc02b0ef52fbe5f78029181d2fbe61e840b015e013c01580810eb6195c685802b24fe338a5ebc5bf07992066057804f0056343c6098c4100522be4040875b0cae2f5c63d807319ce17cc40c4bd79882304c05791df060201ec09d80791b122be42408d9f0c02013c2ec80170032362430d8097005200ac19b851b01021d743ad876d0fba02b440b84471b4a2f3e57d863a95f3102c6c243018602477a3d0c41b292d17b62f691cb03ae09146154301867e02bc038834900ee095c03a804f005636243d08c9517860c0468a8cff19a230ac6878c0108224bc2180c02b15f20c04622866118810c06180875b0cae2f2c40d92fb1b3d2f2e673866119d92f0e20d807e95f336241ff807f14c32f5c6c247a1815e1e845308d85082635c2530c07100ee013c0158af91826310453094c895f300ac027807700ea01c433587d9987230346708301012e08fca61430180024c2418047a1867e02bc038834900ee095c03a802b1b1233446158d0f180231b4683802908264bcc9848d150eb6186c2ff865724223464328871d1a351a1e8ac86fe80ff11848bf402b9b1202343ec8d490f4208a40578077011a1f643d085d9045202bc004868703a20a8414f8d4900de01cc027801900fe084462f8c1318f631040158161012e35742ec83370a360d14294848108f6367c6ba861b0c02476c33f91eb0e1a18ec2238461015a488c3b693e280ff02343ec8d490f4208a4057806f0bb2002434381d105420a7c039804f00320cdc28d83450a52524c6818c2b18a230046368097090200ac0b08d1500fe186c30091db0eba19fc8f5876d0e1a4af405647a18f42343c1058cb48f4308441018cc68d0f1a1c109821119f51a1e3d08d0e811b173434381bb045202bc00c8af90bee479c0468be117962f0c68a820d1a5d2f0e046868704522f845e580af178601dc5f7806f09022f3a5f7cd03041a347a5e7cc2f041a30aa5e5c6d515f32f2c046868704522f84057807300ea01b45e18af9293e2f3c2408d0303ee33725e7cc2b03ee309a5e5cbcb011a2f842fd8bc30dba52925e5c687045202bc00485cd03a202345f08bcb0dba2be418494a506920cfc037825d03c92f2e2e68687045202bc00481d1003202345f081bb06920cfc1a2852905c22f0c03781e504ba186c2db868d0cfd2f0e5e18c9919a12f0e0fb81fb19f51a1e0468bef17962f0c04682010d0e2f3a5f7cbef196a333c65c4bef840e080c67d86dd1a352f1e1a4833f05a64f1c91749c9978e334465a81f117951f660468be08d0f1b745f74087810e1a1a180cbf902ca2fd216ac60f063502364e48089139201ac0348065011a33543ec918705aa0c042408ced03fa367a16acd2905aa33ea3ecc9c900d6019466a808d0fb230bc68f84811a5d1f6629187d9139201ac2948c6b085a4a0c2fb8503193a30c418d4cd58c36327419f89c900ca0d24034825700d61f6429185290ca6533c2fa850319aa022c18d4cd5939231ac5f8806b011a30c46948d1f08063472618c9c900d601a43ec8c9d060230c41f5816713c931ae19f89c900ca0d24034825700d60234074822928e231ac947948698d7338469181f51a0d272664e833f011a0cdc1d285230a3602bc01d89c9012a0ffc0718587198252124e4c0af007627249108229031e06446358025037a2f9ca384c6fa3b24e0c2408d7898d702bc64e833f011a0cdc1d283bd01c6024c18d8c6b07d6146c6608843120531ae0468c6b1a3d1f6664e818f0322019c057803b04523354a3881bd05b61f6401283bd18de0ef4033818f0a4614a427c815298df024c6374cd580ce02bc01d818f19aa054c0a880950d7a523266ac067015e00ec4e4922117cd33060c68ca191da22640d6890898d714b4291851b0a52340c057820104523302618cc6b03ea31b2180ccdd03ea340a16ac20f03f23352046c5230a520b540bc808d060206f491787d909fa3284049885f186132862fd830f03d10f2e06e80ae8603023416a83010126023c910928286030234a388229015d023616a8179011a0194034806b0602328418d82d502f20234032806900d60c04004817b0a3614a4a458c5907964fac1d784d88603148c29484fb067e0d1457c86d505ce0c04a608d5918d236b415f84e7157131a62408c3c86033084a4d8c7085ab0c0416a806500d201ac0338c6b18da308463881f929790b56180818f015e00ec04a9221045231a463b815302a20b54a464c69a8e246646348c6d040a31eaa5ecc7b15f2)) (q (ReplayFast.packedGroup 6 0x14404cc0991ab101460c48027000200ac6c483bd298e48d41348051047a35141de94c70322063c01281bb060200bc040875d22864bbc2c883cd23ae122c7d043018602336211ec05519c501461de8027298e08f402a8051184d08f619f83bd004e531c1a482571a1606440c78269004a06ec3b281890002362491a85f90056194c11e4301a3ae32c2134c1890002362491a83bd004e531c685802b06920cfc027807104ae09a4114823c84d317e4915423d847a198c69f94b1005e51ca11ecccb23ae353a0c4c02b004e342c04c80af0312013c00c8d53298e01d403887d8831302bc03d818900e2039a0c4c0af009e0264685800100563624604877b005202043ad8657009e358c8e58cdd00de521a04cc0990052303c4258098827f00b401780cb102e301a04cc057004e00040158d89068a09a404c80cb01be08a462791d706010266134834507d2342c013802b013231bc6c48229037a029c0c7819100de00941dd813f00ae00ac040875b0fba1d748a181891af22eec69f8fa10bd64bdc2e583ef087611fc980413f8322063c0de802507760fa403d8479194e10c418d4099814e015c1da81890f421194067876100da02043ae875b0ebe195c3ee878f0f2a52c41f7847908ee2efc6768c7f037215d4914816509ca08f411d82bd027e02643a1446587d24764a43867919c109a61a28d8900021734015861b0bea09a431d8465045217246c4846908ca17d430d80570056194c11c871d04a6475c2f88d3e8e3b3624234802b00ae02048eb875b19b2195c2ba45c980ae3e84040875b0cae11ec3298c250472094c2ba8cb084d300042fa8d890c360d1402b85cd00560d2419f871d01021d743ad917b0cae194c11c85750b92095c8ed83bb00ae00ac6c4834501021d7c3d48d0b045209a41c787df0fc6205664991d7190d1f8e18d84a119811f7e03d80ea8b9336240158253045232c47438cf90b921c0c678471d8bea186c2d985b50e390d166c48001004e1f7c05780170b9a17d400c861b0b6e0d1429487e30cfe1a340e891de8fc7005c2e685f50032479a3efc02b1a161f7c6348d8c8fbf015c040875b0cae02bc0378d8d2396338a3d0c5eb0be633b23cacca7239632223bdc0170032173430d85f50b6e193c291833f068a14a4a3741d7879a44d474340cb884e525a013cd0b001200041a4833f004e17ec06581d729750c06a568d4e83af0024057807b008e0c0406581d701be10c418d8bfa8edb06b44e341d7801202bc02392228197000401385fb001202bc0088d890b9a186c06591da804f009c1808009015e003c0088d89000217343b6800919ba33b43b094be804f0c0400480af008e00040158d8903a60154911877b0ec251dc013875b0cae472c0eb85f31ac5009e01380808ef70024057800f002217343b6c61b0bea16dc065c0cb0c36003c008871d866e146c3278afb0ed919e602a81d301021d6c32b91cb25ca52c2180c009015e00046c483010cf2011c6a280471b220154022802b23ae330a065c0cb0c750c060008009015e01141808ce3008e00ac3bd871d1a8a330c69285cb0f291c7629480090bf200446c485230e391dee00480af0086316a38ed22723062f1c27e91568cf317e421092828603002492980019b120c0400083ff0536298223ac1bb008a0092000cd85060236243f1871d000200bc01688170cf21dea000c71d0fc60c046c4800108ea1e8448c83bd298e011c6a247a186021f8c00083bd102a531c02394af19fd19e62eb930488eb36240158009009e01dc038881b04521e8433c8cbc80031f8c180802b1b120d2419f80011032013c0388257192a08a404091d7196a1f7c23a481b9a0e206c670481980021c743f183011b12206448ccaf919c2015448c4af986920cfc64a80df04ad24662f48918903730e4a39881a923300ac6c48349067e325497782569033000440ac71d060200ac685881928ee2054028808108eb1d6c32b84751795206606788158cc22052000c3010fc60ef4a638045008601dc015800118a2312c3308c63264e307c02891d6800300ac3f183bd298e0c04022871d00021d748bd802b1031000603b8081000201440b59499264e20543308c8c902b14b4291851b0a52460406f8d788e3b19ac38e8301008e121c03d8c8d08720c6a38ec7e3077a1c74180802b031e064448c88150f361d8c040804f161d24666c482290cd632d238ec3011b1219ac38e4817845232f23f1c3010fc6205c425c02d1b1208a466148178cd6205c015805701021d748bd8d890452206640a8cc2902f00ac6c48d5301be30d411480510cf232fa3f1c02b1b12340c02b871d01021d748bd802b1b1208a440a8cb48ef708a47d0471d805a08a465a4679a63a0202180c0af0cf201bc38e830117963342180c02b015e19e4037871d1b120c043bd87e3102e00a44258c00902f02bc027802b01021d6c32b84750c8a36323f1c0af009e343c6098ce71b3e00a448c471d8602362438e877ba3be2be43bd8d5c8e3b19e46c4861b015e01b40378301009e00ac3f1871d18123374638802901021d6c32b8475242208e4a678d668e3b00ac057804f060219e4037806d1b12186c3f188170e3a17f48f58c1c902f00ac01480810eb6195c3ee8c771b12186c40b881908ea08e4a678d94903318f46c494a319ea47ac67c47e39aba) (q (ReplayFast.packedGroup 6 0x4b96353871aa3ab1bdc8ea52bd89524ad62a783d309a94a8e94d807304ad4a7e2a790eaa537097412b92878c0207a293fc5550fab0dac34a87d4a30b153c8c24dc79baa37240f98dc6a4c31a543948816932f265c4cd8024a4471a6c2a99222a4ab0e24a0a52538552177415652358fda1ffc22c850f097d488e09690eaa44300f4098521186f20e6a8f5c8611e19479e87d839aa3bf43ec87a51d98a9e11aa8ebc2091f791c063c58700a39b0dfc57a4ddd9bde37741048df6a34f443c1cc51818a7e4602743ce871f0a4ef47024e879d0e07fc1058f70a30f15a49b551838a7e0d548c0c107032d4566032806904ad455e17e8a84a1db38347e381f11f1d36061b382911b013a1e6ef81f31bd937c61f3930d008e08b26d6c5a90b5e193a6d2c011004604c26cfc20d042207dc7e84d9583ea37c2346c35d21f912be25786af0d1a31fa6c8c6411edd33661ae8cd89b1b09bc16e4d53814e354a380c85b0e013606111834e9afb0d9c09480c7033d35e687387748df7473437d4d759ae22f441078be89ae32f3467e82131a2135ae03381509acf33f466981fb1799358e0ea82f51f6535761a1822c9813154c6044d599ab2081c0fd8f0e9ab337240f78dc69aa71d5423b47b584de1adc16f42c78f6a0b1a6a7d3c9285e1c826a4c25d04ae180469fc06903d134ee81690290cb240aa635c38b18d5309e2a98c269a5f1f1c8738cf49a53150422986fe9a4b50bc8aa81e300e613fa35dc26f1996440437a86ba9a470dd417983989a3f0d5486f46c581fe1b1268ecd1d05fa0bcc58d4d1d940e0bc44f94d1b84e203cc1544d1986ae1bf268ac6c70e4d343e2b38bce8d7709bc88083870dee1aea683c69b024e0aba681c64d234531ae326864b18d533fe39486b7241a1c3267dc5f50b6d33e6053823499eb15a49b84cf1982221a2676d24309fd0fce0a483f309fd339e28a852508e5338e0e08c70995732ac657910099c343a49d44cdda24611da66cd0e90f0a151423b86ff014e189c96b4cd58a264fba668c35721bd333e37b821d069d332e1b381cd0d320aaa663c6a32889330e0e68699055d33062a286fe997f063c13890fe997b15141ae8197224643d265cc1170252009265ac513034d32c61bb8a98994f0d9c1a18295045932662cd923a992b1804649c07303cd32360ea82f11f6532261a183350692316a643c343066a0aaa642c113004931fe139867e98db18546364087810e24e263dc5410a8a29a263bc6b524c131c6138802498df2584178892c98db1a643724c6b86ce43fc88b82730b6d30362a783d3181a1352634c22905611b1634082b08d831b143604c6384b2314412e4c5f808e10e262dd117256a0d3a629c3751575312e1bb8c4a98a301bc0f44c4fa21e0e72625c375168931161c5915e98830d3c88b821d0b6d30f602383e6987307547e34c359b963c74618c06903c530be0e5823098570a441a74c27825a069a612c3670aae03340d38c21853e08c260fd0e9183b0d5c6034c1b8c9a16da360c6c10b6d305e10e862498270dd48884c118eae0e62607d0f501fe1a0426d485d86d22172606c52508d530261b3812d019a069a603c62b2835300609384da97fb08648704bfb85fa0e7235dc5b70d62077c16f46b18d621aec2db4bf986d20e7a088c75d02212fd637791a697df10b49434be186ae51a23cac69b0f292f3e1bf937097970e24a114bc78912516a5dfc1ab28c52eee1b493a6961f0d649b74afb80b64a7a3bac37d0ee913961b584e488ef0d7423b4af980724bda2bac0630ae9298629e9402927300dc951491980ce43b242fc36d267121762a993589097152c9e6481b83f249fa0d1c36303450e462ed839090330d94a0e48178ab2511a40ac42b25351f8e03b885e8fbf14d43ecc4970af91ea68bf829b04591e8609581a68f2b09bc09694b88f1f0d742a2878521d2065c9cf90f48ef714f4083835d032d1dd62b3934e8ecb15b41c487228ec3158c2bd475f8d3613623aec0c128411d2e061923c8e871adc170471d8abe21322f6c4910bd919e66088c0f0a5d17c6178839c800f025c01880068bdb06bc2bf45eb86fa2aca2e4c57b234a1c5a2c8c3790c86099442e4511887614ec288452d8a261474294c69b279d139634a870a89a7096412e809b272d11fe1b39367055511de2a2819888eb1ad437144658aae0692210c6390e1d0f2e359874a85931754a4e42c785920c9416343918096134a1a2c06701e605d40ab430180d2181498c4269831e064423a423d8c36075e2ff864e83130adc0ec413f88c218ea013c06d01b500060008be1004e01941e54027805636241a4833f027e0624035806904ae075c1e18c590ef6009ca3b8a7483af362409f818900d6356461e8d4517e211ec6b8418987fe314c057922101c60a6c8b98d591a8a10046b8413f805604fc629818f0322233c1c8413f811629f2013c06b004d01462e580508197056c0c04099818a18ea028c03903ad013e01c85cb1d0d009e6818d1500ca5242000cd89004e013c02880012446032ca414051809e0ffc6c492e70001013e68580271b1200040158349031e0cfc0c88051019604fc04c83bd298e1084975825706363254a3b8939004a013c0c4822910290626a3b80810eb6195c3ba81890bda2ff498f8c26831314b4291851b0a52305c98f918080a3) (ReplayFast.packedGroup 6 0x158c9e1857aaaa7387c2068e26aaa30aac87882a8aa9f14dc29c88c8aa9b052c3f0550b8ac62a220f5c1eb0dc945b6a8588e89a0f0c546834fff837a45b27e4d1a703311dce08987729f6b23b40d688989b2b36547e481f71c1d36561068d949c0338047da81fb1ffd552e2b1855f15e1552603991feaa8f1e3c23b834321c9551630385b6aa87011c1f14c3d88d230f2aa0c2db09f154fe10581f11fc5546ea8c951aaa7b0d548dc551b9c3e546c71343fb8b360feaa9dc5250a2e1362a9cc36b0e2153eea7d8866a7874f0c40e553786760cc41555535823e061aa99c56306f246e2a98d1b5073938ee22a8e3aaa5f03dc098551f8376547aa96c5590e2154ae7438c2b1a222f340ff8cd29aeb0de45fa4d719aea35c2a94c35f23c9309e1b48c26823712b408d5527895a056a6e5cdcb1e6607fc78e5525882241ba6f6c15109f535d66ba820d042234aa6cfcd9f1bd9548e053952186aa0662a8cd51920e61014843551f837e08baa8ed5191c3e546e2018e20aa33102c208906a936314dc29989b0a4230d5c90855178c4e00023b9c4b10ee554562e785d30555544e2e883e49c2f3bcc82f82bf1f9d299629c85350a6629926fbc5350a66264234ec36b0d3a1c422e4c5630b91367e6cf8df703f2083c6f74df79b3e37dc0fa8e16817f02fc012411b84e2046a3b9c2710ee554468bf951094d714dc29c853514d5544626b82a709a9543e1b382ac98830d9c620550d94f606b450e550b835a2252a84cf311ea619ac7ae550786621c9aa82c33b01f94da6842909d0816388a946cac3035a28a27dec36726d11db63b689dd035628923b6c1af0ed93e4e2eb83de987b175c61e4c85807a321404a4d8d82863632615c29918553dde379826f251938162af857a9bcb05fc14f81849bbb37947bb8e0503e6082c6ee4f779bca084c0fe8ddc9c0b37840ff8f729bcb379470281ef040e3772702cfd103e2385a6f2cf931eee07ec6f24ded9c0a3ecc7de82131bd93816a828e0503fa37faa82c1ff03f64012a81c271022603f2a80c06d00de3632788c1ef1e2153fe29b853515c12e5e29b8535172d31c688b8c71069d53f603580eaa9f71fcc2be54f9848608fc7f551e786ae479c68c446581861192a7bc2f317c153d653a82f115190b0e1bd82c2a9e71fcc2bf54f18abe13a2a77c55310bd53b600a8009026d4ca63459328a8071544a0154eb86f22bd2144c19505111c261198049276100ae28d8709005533061ae878521d211dc66080a7291953a65e7911fa23e301aa21c5d5288618eaa73c14703ba0b8a978d2f1157553962a981a4a2d701cc8b554e3856e3bba978d2f113cd53862a984d6818f031c08e819e9b771a140868dbaa47717d491d54df8382008400b815305cd35666ac8f3ea9bb18d4348870aa9b7189c2c852e586fa1a9c97291ef05854d1e1ac853f268d53660f18c3100e605f2a6bc18b145d53562a884d4a9a7218425387689a5f34bc1cb54d18baa1a82838c3c520e103262ab811d0191533e3e78774a99b0d5c1758a6121f62142a65c69b273153261b692c28f43154c1b680c70f41531e0d39315045938960f98e24a9870d849be546f820a51baa60c1071d3d52fe053912ca97b1af40a9537b86ca0e049bd54bb86ca4d4aa5cc2451f8d0a2e1a9828a8343070c14440c981920682a58c7c7295f439c98454ad86ae1bfaa52c4b101fa0d1c297510982124422a51d12524d910861b78420989f0be46278b0e96030dbc580538386de0d3a87ed38321f9527e116949b8c3652662ec863aa25f0d648979370a92f1ad490e54938d6e1c9a162c2ef05895246398937ca91b189c118548b81fe1372a43c359020a4ce458754858d8e4872a41c387225133c61bc8cf0a3e30df497286a7027a47c2a3bc4d709b21a5c1f154738b5616c4327536d8d0a14f4084936ca8e30bbc14452e58ace4b929f1d0fd21ea03fc9f1546f821229b2a34c35b180d518e9b8912314c1516e887937098230d74608544785f2469c5874c1190c221a43a68c10a8571af4373537b8e6e4dea9a9c55126a5508e320864516b144be086912ea83b166c328410b827a042aa0dc27505c11d261da8748971b0dd41bc8b8c8c67155431952c18d261b8a384c627285518ce31986910e1134561c48d148e1f1554387870d0c5a18cc96054158bf216daa01c6930e114fbe8738bce8e93018c3a48574a7c71a04875539f85d62aea3a6c35d273d042e1be86a723e21dd2080c10102161d329e8c22d279f176412553cd83ba095a9e3c275069d4ef610c9115045e0114193c5d303a1092e01f81d08493092c1938248a7531af40a59241233613fa9d3c5d304614bbe977852523794e7e3c290e921fa0a0c87a53978d2e1a2c60d4c518bf631429c1c28721e94dc61ac853f021a065a9b7c545021a4f429b5c7c926cf0dd41cc535986ba15143c290e908ee448437f53558d66185a5bbc77516ed4d3e02692cca6731e1c3d78288a25f44bc14553298d2e16da380c54506ba1c0423b53278a3e11b298fc3c10776135298ec36b26a94c66022804305514c261bc8f0c9837192c60d5305801204c2980c36b0d3e154438852fb8a9e11cc29284dc9a3b34745c08a0d05ea2c8a97bc84f21e94bce2e985cf055d4bc609e8aeca5df0f4c8ae501787d6405a678ccf10e314b9e0df81bd04b1))))) (q (q (q (ReplayFast.packedGroup 6 0x19e65e183ff0cf20eec2d085a92b0a185c6c34679869614ac33c8bd50e93038c07080a48cf300fc1ff809517861bdc1a5852b0dea0ce429083410a320d1c29381bb004a03bc5ea80e301c2560464280fd02f2050c929929b046616dca6c8bf12b0a356c6c38d0d0cf2351c61f8d2719ca17d4a7c8035012e07d40dc8748ab0f025c0dc823f03ea1d225eac3ff007e02545e185190a4e2f549a78529260d4b666ad8d87080e493a5eacd471ab610046b94bc387fe2f545e1803f00d602541de834b0a5606ec96c80e301c2029401295810ee64a2aac0c34b067207442ec8232a5b30ffc96c8bd51786560cac083ff25b22f545e19583255217fcacc9586ab07020c1a583391a964aa48bf85ff018a3684688823317e256525eec0832b052f56a0a92d908262f5495485ff1b1e177c32c86612b352f56ac9957297874b645ea92a90bfe2fb41ff808317d2197c5ee85df06960ce45e195a3904a08ca96cd41525b206ec37a86f7077a16dc2ff95a19b1e567e3308d0ca5b3505420883ff25b201ac5f254159b0e020e0dd85d32829014e02981690105412e33b904aab3b19ac68255458dee1bd41de9544aadf14dcab745bb8dee1bcc935413f8dee1bc42dd95992b3619846bd813f1b51566e37b86f11a2604fc68455998cd6197c68b4939880624e2acbc6f70de219ac3338bdd027e2faaac1d2a91a2217fc6d09597182a08a4ac15597a55217fc6d08d1106960ce40538233178656563318d76a82b1bdc37a83bd28292d3e3208b4e9b5b1bcc6d655938dee564637981d6810710440414d359b0e102c5f24b43857e139c5a14c838d4e34d467b82b71905563e5f28d5b080a351aac0cd47081a35ca698ccd71a6256048e54b4384822d0aac6c76d13ce562e56481a9145d55ceab98d00ab1319846c755879a1219846bd55859ab6100c6a355838cba3672ac0cd2100c6335aabfc4230636322a954c6f70dea06ec1dd85df0b6d33ae1de86f70dea06ec67585b70bc217fc95495738cc23542a7dc6611b5133ae2ec85dd29f617a43338ceaa9f7199c9538daaa60b19846b2524f9b162fc46b951e399ca343440d8c3e95f717cc0f68afb1056013a86dc3652ae5431e24b862b07ad429e1b1819ea0970a0c0434fa79b8e082c0ff8f0e98d7190c5fa4b5b8de631aa028c05116b5298e1b5854b14c539ee08381ab0d1a44f438e4e4986ce43fc667865289bf019c01e84de971f2e3c8484c9187fe071c5ad4b8f9c62101483e40f1887e11c2003c0f1000d2dae0148b6a970b01545b5c1f701012d6e2fb86168f3717cc8f141c785fe071c3cd86d121211e6e36885d30b9a174402882ff20fa1e6c3cb876f16b515d611c857496b743047d384010072429c07180e11c92324473d479b8da2174c2e8879b20fa013c7d342ff8ba21b4483e86d11c621b4436a861500a241843cd85d30d9a00bc2028fa72afe431c17f82b5260916e61f58e2083931b543689060838f18549274051838e1854368805103924fa45c741c980a2185436881c927d22caa0e4c6d10daa18542e6805121b616e4272906116560bc4a7d81c88b734fa45b641c9970a13945ad4051838e17442e685d30c2a16e436a86cd0da211fc5608b6b00a22c340e482f116b501465b586d10daa18542e985cd0ba2071c5609581162e0bac82590671f2e18ac02855818da21b5430a81c71582436e13382f720192dae35b86bd0d9a1b5430a85d30b9a071c23f8ac10d460c6cac08b6f161a2dac13390daab03185435b86bd0d9a1b542e985cd038e11fc56086a315b20c6c56990db2b0209941338afd06da4ef2ac0c3790ace436c8348267182228ea0e4d04b20ce3e5c3158039039155f63c29577903e4362a7dc26f1995436e1bc856721b64842a2dc54928014c1684884f724863c1c15b8ff0a2fb53ec8345135a8a243527e9d45b07293de62a384d49d9b03fc26d4e198a4a145c26a4de79d9a379c70c81ef1bf13b36766820703f63de2766cf9503e23f4a57cc54f09a91ef603481e6838f071c3cdc6d10ba61b548308fa7040240c23ccc0152609071e36886cd0daa18542e985cd0ba255dcabe85b9038d0c0e0628230838f111c83e90c7226a12d483e8685097a41847d38447071e00e40e387990f361ef48be8af906060574766957f1c6200f404a8015227204c2abfc40502d2424427b8f06a26b3e9c863906100724bd489a83d0aafb29fcabdc62b218155e62a39578aaef1b342e686d12aee2a1aabcc4d50a3a1622abbc3650e1555d692f8578aae71ce4386546b8a8e43aa89dc5450aee44ec87a5249a8d618ec37b9248821709b4085557186ca1ce41d5556f8ac60d5c1bc857d103a207c41490e721d21d5c83486fd07321a8c34082e90dc94e661378307273154e634a9538aadb46d42bf556b85d60e5aa5dc737297555a61c58720aacf17e41fa46258c5a1892261ca610d0a130aab2c359032d558e0379192aac30dfc2e4531b83ca078c2cd931aa9bb1d5c1ce47b586121ed2a1ec553287943be99190eea7d30dbca6e4c7b8a6e31ea67ac37f19e91e561b48794977f0d645df52e78692000431383370465134e97384d2a76b0d5c9f4468786da4ed21ebc5370d0d046e1eb811b00493f261aa8fc8aabf08140f68fe2aabb22640d58876aab728ccaacc1ab13d5555e4ea81ab1439555635e84f8a787) (ReplayFast.packedGroup 6 0x6246c381ff068a1bdcac88da8868b0154243846b078d07fe32f80548313361c3328055805e35cc02a862703fe0f242df8d5f17d2062432e83448b7f020c33c8bd8879307fc6b9802f0792357c2df86dd1ad916fe01785bf0c2600bc02a86f70de6341432e864f1ac916fe087919f1a420d041a385f70bf635a45b58cde879307fca0a4345821e108c9388c2283ff07fc0178d5a83ff07fcac98d8e83ff35cc32c80548313043c2f14055805e062469e8d610452302c682803500aa357c9828229181600d402a8d5f0b7e341408783c7088e2f5c3eb91430ede20c4a448c3721ee337c0fc932080ab34142ec810f104e07fc5ec805519be127493c40558dee1bcc0fb8055170a1d6c32b91cb296635920ffcd05021e0d2c1a086f3085a2fbc9268cdf1aca096457e81f51ada1b746904189810606246c341d783ee01549768b8483131bdc37981d7037606240ff95450bb219ec211834483ff043c1e48cd303fe2f342f1c4230636323a1e4c10f03f20844abf8bc8831355cc08781bb03120f24a7d85d92a8a33aa1e4c5bf021e178c68b4189821e20c48a195891a2608a4601803517ae111c1e3402f8ec61bdc37983c9296600bc23583c7031236743348d10831300bc23583c707920d2c19c83cd21ca06221e6c6f706960d04379864f0caa180412b4189831243dc1e686a519a6084406e8bc88d4b06240ff81f901ba2f321e6cc0303f22ffa1e4c4791b1d0626017818908d61bdc37883c9293235321e4c02f031235041e486651a950f262e9802f0312350437b86f50376196c6a885f51b5a16da0c4c02f08d6043c37b86f503761f740c485d30ec6113c3cd8b2483131f740c480ff005e11ac28c86f10a4e0f342ee84dd0d4a19946bf84bd07911a966bb8da3089e12f459743cd8fba17140c48037005e11ac1da810f0dee1bd437886f3037620246bb844f166624944918b35079a18a42db87d30cb6178432b8da10e82476c2fe8ce91b4e1a9491448098fba19943ee802f0cce34223eec02f08d60f1c6c541898a32149c62e931509aa06223cdc925168506260c48763805e35ca1e4cb370c562cba1e3c6f70de252620c4cc5d005e11ac37b86f10f36113c0c485d30c76362a0c4c451089e043c3b187dd164e0f1c1e4818910123054a368bc0901308a46968d9d17d621246524189821e137c18d8189045232920c4cc05182a06245fb47dd805e0fa4217418980c2062423c87dd17fe43dc60c47dd88f62fca3b1d315005e0fa408786f117860a7c2ec87631b551e6e017846b124a043c59283e90dee1bd40dd842f0ba62d0a3b1c42f16551bae3308bec868b2fac1088d1283b301a416880e1253630c2017c10f106a30b46198a3b1a8e349c017820f1a1900be6938d97177a16f42f386eb254e20c441788332286195c3ee8763127200bc62e8be503b2339430286f70de6193cad041d980c6017c0ec879b18f20ad4270834480a744fc2bc402f8bce00bc916805329420f342538565087614ec4044c33906a365c6c986cb1b3530b641a8d970da6366a595cb2b164e1a145864835906a043c614c31b193d308e18d8ca8947728ec6c34b6b85be07ec8e2483596d628ec1f4810f0de6361c6a38d8f086a00fc41a83af1b2619dc8928bc303a2317413d8086906b16fc08786f70de6349c41a926b19c920d603188349787012497e4849842600bc0b8884896d728ecacf8d869477174c51d849d104e184c37986f70c9e363c0dd86f50b6e190437886f3134627143158d8a95fb2cb43218afc9477174c9268c2300ae0fa408783390a322f0c06f81a5233e17ec2fb8c291a2e33bc6d78c19195207dc5b58a3b0eb6065432b8c65010a4bfc6984c2986962f0c2e9924d0682467c2fd82591846043c18d8c8f19160904ab18afd03ee322a5e1c5d3249a043c5e14c238ba6043c5f2842d249a03845e1c31b19521204611467986960ce433c4b438c2616da413c6f70de218ea087cb4317864aa42fb85fb269e09ec1ff9307021e30a497f8d9717ca327c6938ce502e2209a5e1c10f1786563a235c52b0a3211b4114846a98531464293875e96872d0c0878bc31a6a357a5a1cbc3021e2f9415ec40b1ab5043e5e1803f021e0c9c9a782bd2b0a357a33cc0e304650af6087934f007e0c9c33c806500d22d0c15e8d4a9687100c6c3410f978619e408783410696019403482570de619545a18d55186e11f46b24b4386820d2c12b86f30caa2d0c61d8bd588f2311a5a1c6f30caa120423d8d7a821f19e4032806700d22f0c1a5833917aa038c61f810f08060af45f88232857b0d041a5825719b630cc680823f03f229d2087cbc30cf20194034806717aa038c00c8c79187e1bdc37a81bb021e33a461485d30b6e17d42408cee821f30fc1a0834b04ae1bdc37a8521068e149c0dd810f188630b42e985b70bee17d4173850318922d0c623410f8dee1bd40dd810f047e09146888d170ba633ea087cc3f06820d2c12b89d7021e344464781670579043e53a85190672069450f81f5057a30540878ca3032a0a7c63042bd8de60d042908a9d0dee1bd41a385270376174c2db85f705ce140c5468a9709020af48f84c3f8a320ce40d283410696095c61b8cdf18e6302c6828c97047e287c4eb8a75032a059c0fc8c571a424bfc6af4bd5811219e2087cc7d19d20d041a3810f1a55)) (q (ReplayFast.packedGroup 6 0x193c3208e2a90670ef41dd88331c3e38842008e2290670ef41dd88330812103c8354833877a0eec8378405210920ae1de83bb29551e4604984348ef30ef41e0955488c7116c37c85af0b4220ac23185490a9a18ec45a862b09163d5a231c82b08b61634231877910661e447a985af0b52193c4c885af0b52193c1de8f4f08fa393c44686411199264623c8f60911b0eec1de842f0862008c008809301ba20f436b931e9067118c479482b8942118c22d8779116215343c8898d0b5e16a441587d70c9e3642415c4a108c6116c3bc88b10a9a1e444c685af0b52193c3208ca88ef3063445884a12681118e3bc882b193a118a415c3bd192e100c3e28ca288c73d9c3eb83bd0f8a118a3ebc3bf0782160c2c2852e88b70eec7a4845b0f8a1f5c2018f5c8faf0ef47a647d390564bd23e2c3ff0b52168430b479f8fae1a323b1c2652315156e2a287c5295112e641d866c88b723cc3b187d308b61e7c25c89ab03260ef40118011077610c4049888d0262041c76244b98fa61e7c22d89ab0ef223cc1ae85450326062c37c86ed0b5e168401180190022007c24e89970ab618ec21d8c070c56213c42c8d89194a1d54885868d0aba12e43e1479f8ec623cc2508f5288b71e7c22d46eb8c8242ba22dc3bb0fa61d8c479835d0a8a1be42d785a100460064008801f0dd612744cb863b0876301c315885710b21fc43aa845b0d1a029c07f84db0d364b7411846eb8fa612d43b186f90b5e168441986eb0c7618ac84f4809877a0f0451e47d38ec6151486b88090fa623cc1dd881f0f0a43a423b94a9014e189c24e846e90131de4404881f0f0a43a423b8455295120263b1854521ad1f4e3b185450fa615f42ae899a8fa71de41dd881f0fa620244c8499b877a0f042be855f0ac6265451e89a29273153c98f4925894e23f23b1c76311e50eae1af83aa906726ac375899a8fbb0de41cc47638922121c41a87dd106615243b148338df216bc2d0863b0326008c008879f02620d74419878b10b6301c4c888851247041c74a483388ee029c491877b10662212491c83313211f7624386f90b5e1684011801900220eec00f888d124618ec4cb87dd0c5641d2491c3bb0dd626ac3bd878b10b652a4424c62725a120d624383bb077a024c21848338fba0eec419845388a63d2a419c3bb1c71209e1ae878521d234a423b48098f0a43a4607868c8fbb114422787008faf448ca5447d38f0a43a434684bd21e91e7e1dd83c10a8e1e6c26b868101fe32f23cdc3bb07823de2288c78b0a211e46379856d22151de61dd8f488ec70efc1dd945d08da189c3adc0a70e033374a5446eb877e0eec1e0854f09aa476423686810c4e029c38046a59b2a380233cc03b18bd179e81784e71dd10b3e16792628bc7186c30f825c8b7f04240828a3e8aeb2c4451b810713d913d603484f48793179c01f857507fe101c83780e301c239048088e6d25be3f5c1e485bf208d0f261f4877124d23bec83d84ff079116fe01f8069012a3d2480882e9072629ec1b0927b0f6230c22bac60b07d216fc21785748b7f40440718e4101c239b42409077012e179c01f8575011616fc3cf8fd68b7f35146a38601259e176433390748aeb0c6c7a444cf8d3e4e62265c1a913a90f463b787d707a1118e7ae8f53080e3d32214cf5d1e62083c79f41d7840a075a1e4c4e715050f1e33490b4868b12b4a8241ffaa1a2a120ebc1b5041240020dad0530402408a0d9c4610baa0f7c26784cb0e0649242c184a280b3057473b80971eba3c0402c80d50ef21e440d981b5032a0e4c763817b20ad062603481d7012a00f40c48331033d075ea1082190d0d06de1009056831301a47238e771eba40a401f803d1f463b1c0cf8201036e0cd482b8f0105a24a6a09fc61b283a18ea087c263272900be2a590da805300a40178d7280af4d3c34d9306805f00bc9a780570d36043c0174057805e015c2ef8bc30a32149c26c9307093a4c3202bc02f00ae043e986846306960ce4230823280af00bc0c484271b0e00bc0c48429084e35c495481d70c0a17f420d85e10bbe043c0ff813f105e195c02b8cdf1aca51f468240579a1a20bc02b86571b1e472c67241ff8dd62f320ebc02f0312109c1e34189805e0ce403f834b0bbe568a041c35d222252a202ac05519a607f467e4081883e4a2a032c309231d00a6014866b1a1901560fc820f19ad00a6014802f00aa10ac6c340558052015401792a9269e0134983808301020624093809500ca0f341e4418986720d1c34d82ac810700bc983917f0052177c29383af03fd015601783c3083e560a014c029005e4aa402a8bdd0103357c68285f50cc6359202ac0292b3a00bc95485ff2b3100a637b802f07761bd42ef802923b64aa42fd9599010500a601792a90bbe00a45e695970cc62fa42fa8bec80530d1402a866b0cc6363c01792a90bc2043c37985f51b3a33a41148c150052075a02ac057068a00bc954934f021e1bcc6898cd30452300c01480551a2256640c480810eb6195c2ba865480ab17d402a41d7a42e075a235c0c522fd0f2623d8bd4878f463c9a74345805e4aa433286690cb634442fa8d1683ff2f0c928418980f60d2c1a683411ae20844a95408388f2368202ac4791a2d00be01781890106341402a848708d619a41e38d608313015401781891abe0d143328d608313) (q (ReplayFast.packedGroup 6 0x443453048a78126061a451c55109ad227e378818d0ab2442a44ed10f032d22361378305055921b61ab8d22906b07dc71a482b87020b7240dd13d0afd1f4e40f87ed27a517ce1bf93c28b671244aba40cb8196118c2d9897b0a6e1f4c1dd83c108b622b4a1e897514c221643f990d912f516ce3e9827b0df2118c2d080110b660eec1e0831703a217cc496845b118650f44d586a10d0a3d0c78c82011e7117ce18b85f3070a1cc48a745f38a6e17cc3e9835b103620ac2b1845b106a15f440f90e914c21bf445d86811272301c45a482b88b6233240dc5a100221f4c13d81d1062e1be42d983bb078250f43508f631e7e0a0478a47d3800a206c3e980051036251c963800513061be42d785a10c7618ac7af481b819623b422d83171036118c4a9886d1185206e2488f5308b6206c18b85a90b420064008888d01264794a9a81e71055223637c85af0b42228c44e941f093a227c31d88b504c618ac79a482b83a2356448e481b86c60d7c45140cb81960d5c23183bf077620ac4a9853708b6206c451894f0abe15ec40f90e90dfe189c863894b0aae0334239482b9056116c44c482b905621ac29b881b07760f04a1e88851252249c2af874f14c1221617b8267073921ae23189089057032c23183bb07821f24874882b10d6254ca1e8a61135521ae41587cd0fe61f2487480cb10360f0429b8d190d021aa42bd855f134e29844a7482b8f9a1fcc40d845b08c6230c45f85371c09032e40d845b08c6032c46188bf0a6e157c43580cb08b622741ab882b05e24d9a065c3151036008c00c811f10da22143408bbb04de032a436c463000a21b44c2488590360d5c29b8d1910b2216c3f9875710564d9c1788e05125120ae18a845b10562214908875d04ce2272442c26f08b600142d485a10032004444288b1131a06341b4811f0de61ed496782a8910b206c1ab845b08c60ef41dd80932a6a10c446188bf093a157c86388b48f6b0e243da482b90360d5c22d846312c2229c4ae811f0abe53248638958903720ac1de954d1012221440d8914910b0d5c22d8463000a0eec1e08985118650f463789ab26ce1f248748a6112a60c54436c0932a69206e40d886d05d60bc448e486d8ac614dc1ab936710d71f343f98833892215f240dc5630a6e20241ab838f08b61be4231831510363464340883326ce1f1c87390690d461cf4371483385e2234240dc3bd2a9a2024427885b0eae206c41582f11266439c1de83c10ac641a435184f90a2643e444c482b877a5534472481ba6ce0e641bc89668faf158c83446eba34a15da231c4630e6a1bac2c647978a4616223b7c4e71de5118e23191c30dd712842f94463800a1bac23184a11311118e00286eb08c6128418d46eb921e17cc2c685af0b52193c2d086eb0a9a22343c4863b077a1e5c3b790af212e11ec73f46eb877e0eec3eb86eb0f37031423647978c822452375c5af0b52193c2d0863b11ee18ac3cb86eb11991e5e3eb85870ad61e5c2c688f70a8218ac2ae86ed031652a442786d712061e6c21d89250f851f5e23183bd077617cc218858d0b5e16842a4863b01261cec40d87d712de06a4442481b916a1f5e315848b213d1bae24586ea8fa7116c45847c58ad613e23cbc3bd077617cc250842e8edf18ac47b45f3800a23ca2f4c20503da3f9a2f3c5e7203116662b584fa87930e0c8e840858fa602121d8d077090239b20dcd55d121100161ff85a90b42185c002400783ea3f82002c76f000a00a400880190b3216a42d083bd0776316496785e9000e41cc7eb81f90791001e2cc801100320ffc1dd85e90fae03840718005005216842d483bd18b24b3c3b7809503a209ec0ae83b108063f9c7238e770372018c2f9879703ea415c0bc83af053e3c0485c8ec7097a001a3cbd2df1ced17a60088005005200642d085a907760ef462c92cf0ede166483590871fb610340fc85e9210a038c0708e4525be39c23b7c3bd07761f1441590188157398c02cc481205900161ff85a90b420ef402c80050c2e421a002c3bd00b23e741dd906b0072004400c859907fe02540ae85a9081a421407180e11c8a40647a68e71261e025c3c987970cae1dbc40d80ab1fb606540f481e71d860ad411c8175000a3bf202cc3bb00b21f14415d0290806404202cc3ff0b52168430b805883131204739405991a21664008801907fe0eec3eb80e101c602542d4882b1f46391c7ae81ed04023f9c82b81e903ce05e4185823903123ed402c482b880608147cc47d78fae41bc201909c8faf101c20090728b330ffc2d485a1077a0eec2cc86172a3118fe80884052031186692f84c08b8f04f448145b98d2616e22ccc3bd07761664a8e89951c4d16e61dd83c129a916661de85b913361f5c1de8e211c5a171c415863f1372269c25b886d0ac20fb438987d7137214cc4358833090e0eec1de951d1c4e2f7c5f183b1171e32448d987310e5238bc40e881f12ee26f433b85990f8643a41ab86190dfd21b64df85af0b52264231fc5a9077a38b4710899b0b5e0f044d18e2f09f215bc3278e2b0cee17bc2e383b10c8221b431f859893470eec1de951d1922389a415c5a107760ef4a8e8e270b5e0f0449c84d50a26154431d8e291056324427c499b8776387a4cac6d7171d20ae4ca862b137920262b788088faf0eec1de958f105620cc3eb8b8e9323) (ReplayFast.packedGroup 6 0x118c48483bd106614cc06588bb1362227c011954d0ae1032e008800501960eec1e0943d0b71008e0088023124e256c13385f090671f7440e8463121221dc00888328fbb008ca5789148f2305e4373477986a64f9a2dcc5b9119100462318005121200444098914802324240118011000a1e241de83bb06f2266c4cf8093086a182c786864110ca20ec339826711a10046008846319411d8695f94308b8f20043f745af8ec24f0c40f90e90cba1bfa2d0d0e719e911ce72c881e88b70d4c17c8398877f158c0ebc499003f1bac5e74005800a007c43541b98ada1c7a00fc01f00470044476401f804623cc00f85b9077e11cc43b81b90ef2144c0eb881d21ce4c242e341d7877e20ca0dcc4730ae615c444f81d71229007e46f87910a2606e4239801110ee16bc2d0801f0c76116c06092d68f23217c46f45c788e616e44db8893103e1e1442f91831199075e248864103ad0efe6fb801f11750c2e32093c2837311cc0dc881d1052439c3ab830b26122502185ccf5138a462c1308932837311cc00885610ae606e400f954f0afa1cf451b41b9912220ca011c01108c62204484401f893a0efa00cc3550fb90046231890908e6006423189090ac2004200cc5c708c621c4597830b0045004646b801110e2006400f80db0c8a399c13188d080472424aae85af0b42030489c93a1214e18ec9658bc30461004601180190022007c7ff88d70f2206e440e90e711ed06e62e388b508c624240dc9139133615da3c8c5c7077a0eec48a8bcf10c21e149c988990da200143c8831a91334e4c39b890f0c860d842e387b111ca033c45a8871077a0f0459386a71206001427c831b0a26024c458885f01ca03fc44c80a706ba066a2e3c5c7117e237c4a5c737272523de48a8bcf11ad22fe2e385af0b42030489c93a10c760c5c96545c786c216bc2d085c7018244e4896863b2592252a2e3c899130a26fc45a84631212171c43b857d103a45248738871117e245447b8bcf11ae47d40678b42916b118c48485310a6e14e429a885f116a22fc4644b6b8c7608c24a5c5af0b42030489c85ed1296429c31d8c20968719042424b378e6e108257ec38115f90c16182918c966b158c5e745a986fe31aa185c8710b522cd41c182190616318a59ac0230032004400f8ffe966739aca5c9040965f0e0c8944b27a07e08fc7fd4b11818208b257ec3050f7528fe6f386dd1f5e38d4101903c934746744d18201040a07b47e849a3934607bc8eb4a3d870a1c8251dc17909fd28de43883bd1ea211e47b7474f8e9e1bfa4f6d0af2152198481249bf88c6124448449bd8052331247ec34b11f926e63c4863a935714f425381090985269e7b98f8103ee37824d1cfb303e640120ebc1d71ae9267e002831a86170c2c93d499b891223da4cac135034d0e9e1af83a6931b3e3c4c4cfad03f23dfa4b7c81f21ad259e1be8bf4901306ac40d8bbe88a31cb48a5444f88a2113c71e43bf877e0eec404494f86c24d7a494cf471c763d5a47ec029045d237e4c28898912324a4378896e90ef158c48a48718b5e16a42e3864e9013155c4a745ed86c60e922e3c46308e62422281c093094513760b78e8888e7137447e8813110221dc46f88ed11a20be42f682672a61116e440890f11be116c1ad8899218e23dc44083bf0776030c2ab847308da189c24383d689bb204c01180191012204c47e888109ba0dac1b48871004600640a885030b8e2622438c89108b621c226ec81311fa220426e872912ce008c00c880986121d0c40481528b8f1ca440988fd1102259a26ec81309ba0c2443b80191026008c0a885030b8e0064409802302a223f44408ed889bb23f44098023003213741c481510a0621dc4408019004605444c4c5c71db1140e1de83c10ade1ad4281488190ee06bc47645c78b8e239226ec8130046006412f81530e8623f444092610eda1372440c0230032054c2d785a112ce5574487846511ee18ec3159067207a3c2c1c981671101259e2488561121e14dc2be88290eae21dc472886d11d923f61c2873107561cc41d683850e62204c011801904be054c47e9153002204bc4b385a905d207a44688877113223942e3853911be041413694871d0a07b47414967a2a65572494c53112ce063488548fd870a1adc18682e10666524226ec81310ee226422d8989121e13746d294c111f9204e002898d063616bc2d083bd0776024c218849d10264e4c7da88f72742243c31d957a902700144c6831b07760ef40498431093a10d440487310e521b747da890f12de061c409953501fe240c47e892911bd2646a289370931b032c7b38729121d22ee29c853311752626394898588b6243a4c1c72908411376011801107760f042a8869309b925ee3f8882292ef029c5e347f58fea15da4bad1b50731075e0d781ad10e106d60eb81b492df14dc29a899e92cf14e429a88b492c3122c21d933a92bb00a496749598d2a1cdc40b49538d363002494c4a70985204e090892889bb204c09784dc9297008c008836d1295253e061846c92970304a778135033d251e61092ca9273122c950492d8352313a3bcc3bd004600641e087791bd924a61dd83c129c124961b881a6874f0c141d3488d86be223248ec36b05591d0e13783890e85230e7c58f7d03ee37a245fc3bf077618e4062913291630c5c45348ad86b6)))) (q (q (ReplayFast.packedGroup 6 0x236c37881bf03824e0c44a800f00420cc49a9870d11f204dc0868bd7061e3aea5ebc91111fe16ac0de85b5037623845eb86c90d4e1b6c7528ecf298a3aaa1d4c2e911b62f741d48be30e6a152c1c0934917ad0ea65f1836507512f8e47482f7119d2f7639a8765275e238417588e897b30bb417b895697af16ac0078017004216d40ad86c903024b0409b4bd5829649025e8c8671e192f3639a939c97931a4c8754bc586b206a4a234bc1883e13e25dec56f292d2eee5dd82ef05d621fa5ddc87b05e625125c2c00f004207040dd82ab05521a6c0984b5b96562cb25a7d4bd05bd2d0e23c8dce965b06f40dd8f131e3e07b47954b2b837a06ec7888f1c858b09b41624b29870e086412e818d06da0d3c13a827708c60eea242c48b09091df634f877c964f17e492c48fd84ba1ac412b42c984de15d437a802911fa0b24155495392a645fc68346258dda14f43b4450f88b2143c26042218442189258bc3e9094a13e2586c56b16131cd42c44a378abe22fa35fc6c30d7e13d24e2c35727ba0e6a1ddc219077526fe10c915f0777095c88a83bb045926f61f584ea936f15b439983850e4526c631391b0913b0d5444e8018933f1e1487493e29337136490384d48b4316843e3498586f2256e0d483530a8a511a4a0c78521d21a3488286fc827315b42a5872302721c92499c3790b91249e2a6929c9247489c416842e922b0b44618490f8446089c1a749098ada195215bc2bb056e3f12481ceed05723b7247bc48b108923ce38685130a361c8c88b83ca91db026c021800491cb0dbc58093e9228a18bc27a41398bfa451430d81388ecb1adc3b248df843244a4198822e91af17d494148d180e20fda466c61b0bfe13d2464c6b7232d22fe299857a917706ac49148b5894e157c275458b8a92127c2c5443386ca10ca458d1af2689227e0238c3d07ce22662ed87108e8f187404e8444800b00143a3411b800a046a449c00518811a76002869c912300146714881800a31c2438c0051971213600293288e1f00143874831800a306a417c005272d1e4e0028b5a8e9f001462d4749800a322235dc0050d751b0600286c089a7001426943cb800a0f2a358c00529390b2600282c88caf001435845c1800a45822dec00522c516e600293f68223001408845b7800a47a227bc00523b504e6002813889eb00142db4025800a0092261d1730b4a111223ec56f0d6a1c7a1a3c2831cf211ec845428388f211f473841d98a6e158c3a741b3894e017e29e84c280ab01041f0404fa56e0b840f1402d90d6015401685bd03b2351c33d8029198a349c10485c11ab6480c418917b009d015601685bd00aa16f4016867b0c16356c69a92d90cce343202ac67b2b0900b62de81d91b360a0c2dc888119ca349c0168be500520d2c1a683390822364c6a385db0366209411a402d97ca00a41a383390d020aac02a840b198a356c01684f525ea1d243c984f70cae017c63c45bf88c24cba2dcc5bd03b200a414180551b36349c5f28cc519ca16fc2dc882e8fc721643aa8bbe8fbb1d5c293c2eb26cd0a0e435828286834cfc27d428383b2366c2de828300aa1f7436583412b0a564cad043418de62cb41a0834705ba2c5c290852709fa320c59447dd83b20d041a38d9b0b7a0a0c16e802900aa0ce428c86f10a4e0aac26a87dd162e2cac6998cf3056e32023eec1d90b7a182cac2806b0fc50a0e014805506720d1c26f82a9109a21c41418b0d2b0a13dc3ee487180520d2c19c86f10dea0d1c26f82a90a4e146442684d70d421754117484d89be0ce429083410a321bc4379804110e20e949e0873c905f1b2c6cb47e3a4e61b9227ac4f51a4d1f761a3802906720aac4de8749868e0d0416f8d2719ca365c0f78b088b7f00a41a383390556349c6c982070b7d1846014861117a208045e246118052080c1068cba8b7b361c0ec8d9b00520ce41a385bd0bcb1b5c15545bd9b3607646c385bd0bca343464f83931a4d17964de8d0d06820ce41d28d2704022c2a2dec6d70052349c66284f58502364a141c02909ea32ec6668283189913d66338281050e315215ec5fb1a7d07660ec87dd1b0d076668681d9185213d415e41d99a1a076427ad5932b110766686861103b22f942438667249e56120eccd0d03b218446cd86d90da616f429584f517c914ae014820503f232ca27ac5e5105e195c07091e283b318440ec8be50cf60af461441d983b213d43f19585185113d60bc947f0ee1076600284f500d206f41a5852b06820d1c293804103b21d249584611909a34322dec0290b8216f466645e5a64218442f28cf691032f942098d7290ef08140f68ce890e3146429392908fc71484293926909fa1f8a435c02906960ce4116829b11f921363ee8d870cd635ca419c02910270d2c19c822c8fbb1b746cd45f18c8a2d3a2dfc281161916e61a083470d460b7c8e24575800a0e1c10c826f220232fc0c892e726320094a8093cc866b0d0c19a82a88ae3013496b92cc85ff17dc17f8616817f001405a80be88c7001405d921a87830f047698dcd02c23a421e0c7b91b6e057c6df43bd8b7e15d21ddc0050bb25272134c00504d202ba166c00d2425032e0c382cd02fd008e9468ade8023372c0088dd503ee3c8a008c21103f23722002c463121200144098463121221dc00887dd103a213400287dd0f8e) (ReplayFast.packedGroup 6 0x2e12152c2dd0e5e15b42da8021002e49540ad86f30d920e3c44383150b56168c2c6818503020a945ff46c9a22e146c3cb45b5871e221c01080170e5e15b492a815b037a0e2c2da831511c2245c4a645b586620e3c443872f0ada003c01081c103762e142da86cf05624d1409845b58e5e15b45f642dd9222225416e890b05d20e3c443835506f21b242da88ff10c11b2644a82dd0d92242a47fc545038206ec87486fd0d020d9c1554717893e3012364c2e9071e221c0de81c1037623fc2b386c905be25fca9b88d30d024d6c5e746c991c20bc446745b58d461c5c2b388fe85bb242c44a82dd071e221c18a854506aa06fc0e081bb06ce0aac154868101fe1bf442c875526c208b216ec38f110e16ac0de8017004216d40e0895f0d920c245c2833102a60b724afc89528f2257a362c3790d8925a60e081bb01fe041c158869b1365257e1c7888712be22541aa88ff17de24441cc87c721ce1dd447046c586aa07040dd854512361b1444e495f837a0c244d682e292ab14dc86c4951a40a151c9a5494d9f8e538c806492b8f0a2efa482c873035e2412192cbeb064a4db2492c26d26d9247e7b58f3b0cd63d6a48dd1df073109161aa91a72305090e12282431f71240e395881691f3156449242b791f20adc4818ee2856f0afc15b8fb291f3402c15b8eec9187396c73482bf1c9921de31e8b330486090472f452b837a06ec2958d11196e07cc669452b837a06ec29588771991230618983a491771c6432d857c90f321e46ef48a1918623e47e181f11c11226e7ba81f91f45222e0de81bb131921ee36882de90f307ec7b8486f9bfe07c47d947b9837e07041b0951f2a2e0d3a15ac63906de547a142c285056a061c43d87b910de2f740ac8e948f7304343dc888b1b6a482c43c488b82b221e23dcc1bd037635640ac8872856b0a1443d8681075206f40dd86db1142226c45d8c0311160ad418c87b910e5222e44581ab17760c344af488b911621f40d6830d10fd22ee450892b117621e244dc3a9050a1a0443d86db114221bc5ee894d113522860de81bb062e228444d88c11805228618782e9037a06ec5f4912f180609b448f487b875206f40dd88a112a2255436d88bb10f60c5c48d8945035a300a4aac3a912a2061c45d887a850b0ea44aa828512d221cc5f4c31717cb45b44824969830e21ca460d16d118123e610181ed1bf50a164aa828512d206ec78a81bd11f23c9c0f88dd892d3246c086889a91f306f4143891b1e4207c46e94285837a06ec7468e8f1d3a23e443c891b11360a0414293711d221e1418789690f924d9c48f4bbb977606bc0d588a8977723040d4897892ab2f744a683a9125622ec44d494d837625544a68db892ab06f4754494d83e23a8a47cce8d03e236d20acc1591c2a05b46dc415982b205ac75d47b99056005c01087b9061a0542415c82b02ca05ac744482b9b72057c6e047b9802e008441581510f720f040b38dc091df05c40b28ef2918b0f8c26b48b7894247da1d4c88706c20ea404cc5b10b4606fc0dd951f013208b2443d3b7118a303c47783a90b46003c01085b5025e25543508887116e2f944a648b791f2042408288b691f33a7434288f892ab0084477800f025e25544778be910e525562a3940128e6303c1d48e9f1d362eec4aa8e969777303c0dd8e8d0a8e23bc0de86dd0dae1b4474890eb1d3a2eec4d6828105c6250a4d6c0170042054a4aac5b10b46197c32c8e931d32127c31d48c5981e23bc1d4800f0042223c4aa93b7025e231408289ad0a8e50044e094730c823a6a4d6cc0f07522f944d64c0fa76e303c44a81a911d1303e477887297c70db41cf488791de2f8c4434bed8b6216ac3918bed0e3d302e1bc94b127cd25ae4a2946912d530162a4939a98073e9c6e38f2303e23c5a5ffd48f0dd12fd61758bf492ff06f40e0925a92d30c5c49048ef92d223bca05892092d30ea44778c030b56168c0078017180a0c5c60589690942163436e84370872163c42183fc92d30ea44778c03180a0c5c4a28c0b0b56168c00780170b6a185c4b4860f12fe1cbc2b69401124e4d142c78bff115245cc35089712a3236ea605c5b10b56168c0dd80930c2e25a4307897f0e5e15b42c6858b01c62daa4bfc5b10b4625fc605849f28e625ac31d86410c564322605cc0b12d130162d585a3037a06ec60280930c2e268a605c97f28e6190424790aa980b16ac2d181bd0376377430b84a123ee23a25ffc00f00422ffa601d40b12f923be47783a912152ffe2a3854d026d23be46d8bf706ae16ac2d188cf05ee2ffc470830f180623bc30b860f20ad300e0de830f17aa23fc17b81c103761284049858d1bba1cbc0e48bef12220b7c9f38567070e1f1c9f788d2980316ac2d181bd0376268c7c08fb30c2e07c40498dfe97ff0bdc1ab837527ce22b43e388f921ce151ca00940d12212fde13388ce922f09941338916969f151ca00482b837a005c01081c107022d3c4154bf599824daa5f9d0e90f0a0d6c3a690fd1f2d20ae0de81c110550b1635382c497df0de44884bed8716194a5f5ca6121f6116a5f4c895020a236a5f2c3a9112a236ca31890a97c70ea443d888f28c621ba5eec107021222821d4d3a1112a008400783a9025e236c2a5940110e6244408294730c823b2a5ebc26721bd0ea639a854b2692162429194010752)) (q (ReplayFast.packedGroup 6 0x21be0de81bb134e234c437498582d2374a426c84d1309263600886dd1e76376c0fb8f28930b154c2de90ea92ff490caa0497da79250bc38f47cf86f23c3413387ce92f31cd47d248918396224216cc2d905ae0d3a4bac5df178525c63718c910dd125a61b8952c92bf0034004815685970b4416580fc92bb28c45308a2a8bc7063c2dc92e68b772efc89e893a85930e1ca32821904ae07744af85bb12d24b9c1a7836114f6178c1c394650432095c0ee895f0b7625a4973834f06a22ca48af82c9143a086453b838728ca2534543825703ba257c8af863d12ba2a241bc89851822275438c8bd30ace2a0a4aeca77070e51944a68a8728c62a042a2915f0e8e20bc54290d9092215841eb881f218e189c3c28cc114fe1a349a7854f19ce522a2f1c38728ca086412b81dd12be16ec4b492e7069e0d84594915f03be03940ff84cb011e257411885e30e8e193a4aec95d0e8e44924b5c3c50ab525a61c394650432095c0ee895f0b7616e40c7834f06a20314053894d12cb2a1c53f89618a8218ac4b086fe899728742658a7a8b770e1c10c82570b76457a0dac1b51f41257e1c3833304ea09dc2dc89be929b0e1c10c825703ba1bc41b7894d0b72063c9e3494d86de1bc41c3821925ce46444df42c986ce0b224a1c355236d24fe2b786b50e520e2c391493d8126061249ac56f12691a1e3ae8686921f00a4487493b83561c72085c2ef021524d60a594848c2318446b3430180520c02498c30f17a924be2a88bc8924306a48c1430587020c1248dc54726c91d0e1848742899f0dac26742b5867a0ad23b2c07121dd164e01485928e8f1cbc3b2445f88be1d1a454c5d3049522563188c168847108c93847598ad21d6243bc36d298d1efe0148d808d770c2435d4749805230aa395c31529951c06187942a856b0d2c3a442a58ade1afc391429d8e524d4a142c3850e62097a13ec4ad09ad08ee4ba857a82731cac09c402b86de18e49c6400f801e00ac0df81bb11162f9413e951f0132189c000823a84fb0d9c1d4423b837e070411d402b86c200ac04c400f837e070400783612a3e189c000891704770a14447401d90ee3a0411f8ffc801f00740df81bb056a547c11890e106a20dbc1b6891b11b6029c44a829d054a0ddc13080c5001e24bc0c580a7037a06ec37684770f061e2c42d90f504fa0a043df823b1e1d0a9614e889503760a9215ac01d056a22a414287009153189c00081bf03821c04447c6f127051c0604c836711b6099404c8367037606fc445829d112a0a9649e893b12160a9449a42b5803a08ae49b8263124100760df81bb17ee223c44588a9003a0ad4062897d045a33042a28367103e43641d48978803b246c2d885a3037e06ec00e822d06de18ea00ec1bb037e222c454891b0c4e00040e080a704561c044be86f10039246e0dd81bf111622a4a8f823121c20dbc05380c512fa11dc3c5885b12d5245e1b08098804306fc0e08020911f06f4597888f0de651ca010c6f106de547c3138001003b0a141a7401787160d3a007c00f002e008400e8fc90f2e14e44cb490b86aa2fd2445c36d16210a1614288ce8f2f150c7e446c98f2e23a2142c331005606f40dd890b27421b24142947b1e523c6c0f68f3a850b16ac2d1888b26a6185c9d0802b037a07040dd809321da245c1428695062a0aaa142c00f00420a1248bc26712e1222e0de888b12223f1c0f99038922307b41028ff692174e84485802b037a06ec36486dd17ca471a485c02b037a06ec36493a117ca2cb45ad820103ea3c3a469c1bd0376269c0f682031bdd00ae39b83650de206fc0e088d300560d3a469c8cf26ee16c42d583850ca20e040de88d3127e25940ea86451ff9234e2d885ab070a1944469864304c64102142c137050923fe175826d0515238634a9112911f0e0c3dc402b8056233a444c785110f207c3ef487397b2251417889428d93298c1d446c5861e4ea22dac5b10b464e844dc42dd86ba06b41788398854b225429c88db037a003c01081bb054a05740828c4f025e3a3474781ed119d0a960de82a505ba2f5443942dd861e21ca152c1bd03820a9435b838929be0c3c16f42a59222236c44a8bef2a960a741c781bb05ba1f24152830f0e7a2fca16ecc110e3214e41aa839907361d3440f86630af90a963e487cd0f0a1fcc5df871d11110a7614e85b50d910a762da82a5112a0e3c47086a3110e0c2414e888f10fa0dd4a3c838f110e0c241748355001e008448b891b02621a0416e429d91c21a8c2da82a5112a242c0d4838f110e0c24174800f0042245c09882dd0d020a7436c8cbd0d8a24c44b448e18b6a2254a3c88e10b6a0a9444a88ff121524c62b58bec91ff0e3c443830905d20d540078021122e04c416e8681053a1b6448d8db11b660dcc88b42dd871e221c0e081bb05620cc416e838f110e0c2447f4917871e221c2b580170a8e12a434d90eb22d213f2470c2a5112a0d541c7888706121ad447088ff125e2f5c4e048ff8a8a0ba40df81bb11fe2594498826706ea27147e483670c4e33e247fc2e906ce1b12470c5b50f2f51e444a45b5912a0d541c785b5110e0c545f78911121623fc8f545b5854a15ac39786b517d90b76397825e854b0b742b6838f001e00840e081bb110e1cbc2da8723054a1e5c367934502620d9c1584797854a1b261c7888706ce) (q (ReplayFast.packedGroup 6 0x15ac06488eb0a9250a2403c3b9076a201a43cc7c325ed21ce0e0802507b6135a064d3b710e50086064802090e72cbc43c858d0e6a24144898873119a22ba439c18b06f2261c2a28872930f261c466c48f11992d6e29e89b311b921e643c8487093e23344d04b2f90f215b4397858b11e92cb629e89c4965700b429748cd8ad20ed41db88cc96530fd41fb859b00120f8a588c757003126ce1d983b914c21a148e7491d90364c4a408c8110981240e1d983b712391fe61da83b7091615a43fc8f0c90f324141d983b711e2125443c891d121921e643c88971206512c47d490390f2225c1b8854d073e03fc0d280a7120a23c424a83b307720edc29d84590fd61fbc87388012612131c4898681120521e622389050326150c43c818b1366244c1bc88738dde0ee41db8872947b099486f48738ad221ca4e4c37917892576315895c9367212c48649a786aa0be492e8b0e92bb0ecc1db84950ab521e61d983b711e223d444b849510f1241648284a111da244c2c68735121a0d5c4ae88f51327301c4afd4af109d2576250858d0e6a243447689130dde24141dc83b710fe15749848861276e225c0c585450ed1255e1328357091625124a6c64119e125163228844926f06a41224933a57e0e7a48ec3570a8218ac9eb47b984de0c1c5e5475b87a61ee43408c0d1c32189c3ad91bc922f122c8c348079036201c2754905916e23aa476c4a1238523a634086ff0c4e3032472c80711b71ffc26048cf8c4e25a245ec993286a22f2466d3090ff319043fc480f901e116245dc54d0b0d22862a0862b1389226e1d983b9076e15043e187eb279521fe2a4916690fb15142a088b290f718aca5448798c56156a439c7c117a121c6243858c89930d7c8f044c5898a141c264486f86d61a5467f485384561eea2f4c5e911352136980869f18d120c64ae8a20905f09bc48e481b876e0ee43b443d786ba0f5a3dcc54f197a43d407f88591aa64a52387c3571826346233bc07110a5114e2a58710889f114c227461188c23e4a2f1c81b0ef50b8e70681fb1f8d0ade18994bb0265021e4af877080ff0adc36b86dd0c22184c2fb85fb0bea021c7dd8fcf1fde08047f58fed1d523dd4331865d20963f847f4807f1fad021e36e86110bee021c81781f520bd021e15b86d70dba184430985f505c6400c0fb81ed1d76385482d8f9120ba198c32e88a90cee414482c827b010e01fc82342e3856e1b5c36e861103de07ec0fa82b90bc6380c7c188a904de543a15bc6dd0c22184c2fb85fb0e1e0adc3dc81fb03ea0ae42f182e309be380a3dcc70f0dba18443dc900303ee38523dcc6dd0c2617dc2fd84df05c6385c2f142b78e1e1b7430885f720be184c2fb85fb03f607d470584df05c60adc2f1470f8bee17ec7f786dd0c22184c2fb85fb1f9e1c3c26f82e30bc60aec76f470f9bea08347dd41f18e1e38540f88f908e1f07bc0fd8de28d9300940978135016e5392360c049064d1afe3e687f30f8e439c1bc85630a6e22ec46946bb871644a225cc4b910ad1a763988a3c8caf1cbc0dc46118c2629f22f2c6a71265178e3098ab28b8319fc8f685150a4a11c498645bd8baa18740dd400f801e21322dcc00f129916c600785e2854b003c15245ab801e23b22d1c00f119915d600786be8a57003c4724139801e04e227ac00f0ae9118e0078462817f003c05f4005801e001208dc00f02350f2e007869c8753003c4384339801e1c3a15fc00f10610aae007882e850f003c35d4281801e1b0211ac00f079508ae00786568383003c2e041bf801e16f20dec00f0b7106ee00784f4804b003c012409987160e240f240218a92161c28f874b01864fb438b400f90fe003c36e800f057e008446781bd0376471c11a86c8801f06fc010887f037a070404c82df001e400c43e8737122d02660de88cf0376268c43f86d7004254dc1d4800f200602644748b2a813321fc1988737013106fe0de88cf0376268c368887e804300845fb82870456400c0df833100420e3c0de88cf03760a1c4d1887f038214aa115c367037f21fc0108bf7037a233c0dd82871346070460086d705ee0aac46d40218b62168c0df822b1366547c06280210c7508ae19c81bf037a233c0dd8287134621fc2d585a3128a1b5c5f388cf037a06ec4e4886f0c22228488b887305020e1c1158878867306fc0de88cf03760a1c4d1887f038217920dfc36706620ce43dc81bd119e06ec14389a310fe168c0df81c10da20b7c439895710de024c926800f04b23ecc0ea89368a5721ec4394287862a0a1a115cbf704550a1e15f800f050d0afe43f88cf16521b74295428790fe1b744d3894510fe1b6458888cf037a06ec743890502f22cb414386d3061e3dc476d8f8d057e255a596c8cf037a06ec7c58fc303e640da594c87f07421ee2588c87f119e06f40dd817b0dba3a1a4d3c87f0dba0ea40dd88cf037a471c1c789a68407080c6fe49c183ee37aa482c8cf037a06ec7508ea703e63aca43fc00f206121f6467887d12ae0bd443f48e9920a23a24dfc49d01d926ce0df81bb247d082e895820b1fe607c4719420b841607cc6fc438d871a22024d6c36908c9269e11a8be48b6b124429b8838846b16d411a444f889e38e211ac1bf0376030411a44539252113c229487d85e20bf443e49978a6e4e3c530423586da08d2469c5371389) (ReplayFast.packedGroup 6 0x1a748a484c480a7017c162853907720ed402994f08a7f158416245018d721b8a22bc2c500be4dc408687871002115a274c6b90d5e06ea236c0ff125d116631a8710883b09944e2441b893a4bba1fdc3d3093a3864236432b85d61c3a064c11f0ee650842318149011205fa02fc89701920b1402f832b07f64ff41b494ef11ba107447d43fb87f623ec20e8875023e23721fdc12110e90cae19580c1227223d489b85530ac623ec24484e886570cac37785370ac60ee41db8500865706bc475405f80be225c06482c5065626ec45e83710ac60ecc1db8535092e11642bb876113490cae06482c5112e0cac486912d014e158c1d983b7227223d429a841a8657243419580c9058a225c30c874b286a0fea22bc3b3077214cc26043fb86f203fc2b186ef07660ee41db877f07f614d42bb881d103e1f0c3f684570c4e25a41c88d4287f7220c0d783fb0afe263c414853f0eae116c4a4477f891223d23a5c0c9058a225c3a5896d0a6a0dc42b183b3076e125c22c857712e61d8640f87ed1362115a3a5c897225a033444b4619a862225a1fdc3b3077214cc30c88be8657032416288970ac61bbc1d9890d28624fc4a1a80ff11f60fec6a1832a8d3f0d4c4a644c58c7a131229fc55909521a7c09684d88193225c02f853f12260324480828511d5032648680c9120e1d2c24b89028e9714dc48088f50e960cc4232474b8ac21ad42b787270c7a12443fa84c48d57158495d453f8a7e1ca4489453f9226240440b940906e24d4c29f8c3d2259116629a83b3076e1aaca5f84588d570ecc1dc87ef10021d8229fc6890baa0ecc1da847d0b4641aa262c3b5076e1244241405f80be225a0d1c77f108e1aaa02fc1a322ca068c02f853f098a0b1447d9431225a03fc05383b30772130440187f10fa223d2262c0c9098a26a429d89988a7f23ec48680c128422d6a262c5330a6a263a02fc1a30aae1d2c06190f9225a532407f890d077223ec02f88dc883b14f44d9432b87660ee41db85331021068e43a81a3112d0c8e1dc83b70af60cac40e832306421f0a0d1c2c50abe068c20e88eb0a7e23ec3db81af0abe131429a890d286a23d23dbc85d11b914fe0d783b9076e1bb429b850199364aea262c35305f20cae1dc83b704760ca419592ba883b157c1d983b7227223ec47a85530a6a44dc053841b8a7e15dc4bd8458882f14dc2bd41a38192068c48343fb86e2156444f88f900960e441f385d712d1068e20b83b30346350c20b81a3096a13841da841b1aae0fec5ef87e71935106e20b81a30652106c2b383b5098a140420e87b71b051f9e29983b307720ed40b2816b11ca22d23dbc53307660ee432f93c30e3205ac46d88608a030ed46ab44c59aae107c5ef41a38a66159c37783b307720edc0d188070ffa13040af92ba87f701ac1fd8500883714cc20b85670dde0ecc1dc87b70836068c40387fd0989106e1d98d431ade0ed43f3841b1aad1f9e3db84170a66159c27083b307720ed46ab925702be4a2463a47b7882e14cc2b38579103a326c0d145b3861220ba274c53307660ee485380ff24ad105e06483b3076e105c48388970abe06bc29988eb227223d4274853f08b2115c053912d0c56243229fc0c90912241a274c3b307720ed43f587ef100a200427584c582be130220bc897082e2434489853d01920ee41da89070abe26cc51b88dd103a2014275813b027a1d0c471441787660ee42ac8371058a157c29985b312650b1648380c990f203243db881b122646b416289b68193206c06483b307721bbc43c8567098a062c29f81a30ffa105c26084bf0d4e03fc086868111c6223446e44c5912e131489c881a898b1314274890d11ea131440d80c907660ee43f387ef1002225c2a692bf252d1f9e3db83b3076e4f2a274c7b7103600bc34088190c4e03241d983b9076e12fc40187f108ae23d2262c8790ace1edc1da83b7098a1ff48a488aa898b21e42b387b7076a0edc262880b0ea622aa262c0c90a7a14c443c85670fce206c1d983b9076a13a435387f906ca00bc34084c501fe4a5c9be88a48ff3231ca0989628fcf1cec40d47b790361cec43842c58c7a1a8c3db41a387720edc37785670f85032616280c9034626045a78972858b068c16289130ada4d323dbc3b9076a0edc2b2848328aa13a220bc3b9076a2472162c1a3136a4ebc4d786ed058a22e4399856d03161fe44d291f7090e16242a4898f0aca226a162c1a30e76249c48941a3903621e420b87e70e760ee41da88fb112e21741b181a311ba4df443a88e3027a0df416287b709d522ae320848290f31fe448047e78ff2159c48044178ff2206c20b855d0ace4d344d24417882e206c18b88fb0e761bbc48294bb03160ee41db88f1121a25c42a2868110f1105e40d88fb03161bbc3fc890507660ee41da83b70e7652ec9a2858d0aba121c48088f110ea24342a288ab0ed204f43f388e3082e0c340b4906091571bbc2b3880690fb1ce421045c788b2171c26047f98ff2206e06488ea8ff31cec7b393b7019223ac2b588af0ff20a144d088cb10fa206c4e1487d920a25744c547f98ad622bc3fc481b8a961ce42c447f990fa1fe4482881a90fb14c443e85888ff3062c19487f91165206e32085690dde0ed41db881b0fee120c247831a90fb032443e87391156150c4b6487d90fa231c2a1899c915f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7488f4c33a7421db234cc4af0d3206ea5e5c6d309f91ede87487b685c70b8c8068fd503ee3872171c2e3041a2f2a616c6c51a4930ae2b791bb12f930a68cd82d305a213fa2eac5d51f412dfe02083e68f6f4eac3db4b2f8a6a2cba2f9c6430be51ea68bf87a9045d2ccea6480cd16fd22364468ef8803b00745994c218b6e08b2328c61b0bea19422ead55f18410ac62ea82b09847394c73281f31cb530867dc81f3204523d627f84f9242a12a447a45eb95b217ac78647058e0a18bc99e4c1b9e423cc40fa8f3e98331d2411648a38952228a60bc1691dfd30562e693a69827144c90f4c11868603f42db4007a042001c8284987a456261a607c1fd1f7130362b78d149807400482981f91f9930063308f5897ff086c052496d8e0625b25fbc041007a135a4c3c9870ca52fd6033806b27452fce11985d90c752fbe32e90a08bd317a47c18fbb03e640a25f6ce03200607ec7dd46afa00640a40fe8fba87933f1c81c81f31f1d0e4638586af0dc5081e0c38391086907c60f883c9040e07ec7ba41f183e23f3a5f5d2f909f12fa610c8361276644c25f3d20b1ba52f962cd92ae97bf46646764bdd99ce13e25ecd1fd24992f568fc8bd3215219848574bd38cba199c8554bd1831e45d2509d3370461231634b88c489ef14dc29a8a12879307c46fa427987060d848fa83c904f2449c89291d509ed09e61c18219253647d400a8278979707d46fe4bc9951216a453a4bbb9bea07d470a4b858a2a24349c384f896ff08b45e185d9846617641164b7b8ac216525add1550da217ec8b584fe932314e44c84b2f892e16a2588c8bf227a1dea3bec5510ef92c065bf8b7d078a2dea533c35d0e1d297e2178041086d15d62b7862f0c6a1e4c2ba91a294971244a794a3da42a4702504c357218d270e3228052937712a427c8075243926de1bc8375157d26d60d18a32936715bc39492548e7f1cfc3b549b1895215441b78693125e46c48899330935f14dc29c8a5e935314e42998a2a934b13f427c814924dd26862b1917c933b4c1c11847918f2213fa4ccc04124ed265685686592161263e020804b02fd262e304863088b30dbc348845891cb239405c8024930f087411940178de6086400b49818cf63f824bdc62b295925ce2cd83e692e31584242496d846608c402485b692c70c24499495d8f26134a4a6c62112930284222493387121b1c1b6818d1afa3ddc3dd821b029e05340124929990e08b2492c3530c820be4678491d8f9a1fcc3ef4913aa9a19ec49848cd86ae0dd4466490d8a2a4b6a483c26f05cd18c631b8631037523964728024920b0de422d490386421892480c6cb0da60ab247dc5b7014923d628a84b1132923c63098615037523ae9a792dd09a91abe357880a91d3519c44a48e58b6e4a12471c67b264644a205bc0b71169149e1a98526916b052445a48dd84ea223a46dc2eb1411235639e8f66919b1584465c2f30475231e299853515b522f60ea82c0917312a42a78528916b051401248b38a6a227a44bc897166922be11682310b9a4cd2455d11f16690ede1bf83b6914b0bbc492489fa80e2cd244dc563166a126444bd1a52365080e1018f7e911b058475e48838c82461a43cc36f26a521d69f4823490e308d4ab4484784ea0b9a417c35506a6292a295c72927d214ac58082bf0d6655a240dc9b10ce11ab635682be8cfb19f407d84b2903314e429a8a66902314d40d1480b8c6a18bc0dd480786a628f2191c5630645200e32284848fbb20a41a987dc84f3449c13c47fd903e20a43a68b10858f0b1c43140518dc625c402886e88ff308641b09131045a17645e1934f09b51fd63138ce68fdf09b49b740c786da031a3f3c31724f51ede3c295468eff15a467847618dea4642080d30915e1000e00181008e7f000c39f474180061d02227c44f12511d2e9888745237d1c562a28b0e8c8f0d5c38745ef8c8e1c542f784828d7f207c414874d29b91aae2b082c48b2f43a49d5459586b6431a2bcc375157114fe47486fc89d71cc49d244bf86c64e2a236c3850e6250621ddc26f0f1d09de88a822d077609dc487430595fa5524182445786c64e22228c38508a10ee61c18432876f1924244937482730dbc09c43b582aa3b421d9c31519850c8e1bc826521ba2f3a16bc7c90ec5055e16b80f902ad0b1613283772371055e0398156857719246ba41a3892219046ba41418d7e484202fc3132a51014e1ab82651089000e02f853f058a14e40c583b9076e000c48083b3121a1bb4355400380be014c47585790a7e0b1429c859700060ee42ca83b50abe1c74191881d103e20143c284eb29e2435415d81a302810ece29f805f058a14e41d990d900be014c47582c5103e1e1423690d4876715e448987290a7e23ec22b88dd06d60b141d98561117d0ece02988eb0af2244c8dd88e306ea14fc22b88dd00be0d54162853907660ee440f88290f0a1ffc3ab90d5097e0e6407f868105d20ab419d825e80a71d2c1c7853f050a014c480474b8af2244a387c561218d1a761b7842107be3e4c2ed870a8c331a6c95e4579858a017c29c853f07720edca3095768a7f14fc02f82c5035606b41dc83b711d6244c43a83170ac651844308bcf24f6235229fc05f058a06ac0d688eb275a21d2262c69b1119014e162849111d614fc02f82c50a72014c2bc86a3103a) (ReplayFast.packedGroup 6 0x222c13b819f0052012406c8bd10d9104660958119120b035c06c802484ef0e1c0c6836d0432030413b915e8f430db410c80c10f42222c9d89114904f0f149e9468f819e16e2213c887084e1db45994427803a221c3b68535103e20a48748757084e5104394868f0aff0fa461d442790521d5c443876d104e109c4db857f120a288c8688267143924164148757103e1e141aa892121aa0e6407f82f3125e2ada2bfc8290eae26dc22d881f21d209042bf8a2310da28c22bfc8290eae207c2bf801905e62a7a213c827003a0864443876d070e109c1b785b9019e036462485b10c7a223c3b0912904ea077c0e7442790521d5c40f90e90ae61cf41208427195e24143888a20904f207c3c2881d21ce0074443876d0a6a2b3434788f50de21c44a068ab08e230c2427a4427a1d21e1429a8921161e548486a80a701fe4b9c1438aaf155a30645538cc1104e1a0426d956f1ea6109c8bf468f8f0a2b2c5128cd911e915d61b7838b043232fc2ba851b00024b9c31380bd21c21c4426981cd0d1e0afa2bac38b043215d496b90e1017a07344ae4887803a0e0c443892b8bda0c4c4954bd3a81a29e2495c2190e11221e1428887003a0e0c4958af714661cdc24b83ab17a524ae1c1892b086628c2495c563070606ac495873726f60eac3ef81ab0a6a207440f90e70f0a2c3ca068a9e925706ac3ef805f103e24ac5564971819e25c2443c01d110e06ac24b862b00020a14519836100be4e141218a2304f21d661be80cf0eb1221e14288871466158c863805f0485221e14286f900be221c2b18bfb0fc62aba443c36126b2221a122c1ab146500761228285003931364f081ab1451007600e8c5b189a2a4a62dc01d15c53136626801d13c1313600e8c4d035628a42b18b3510ce1fcc9d094ff26fd007600e8a9d003a275c626801d048a06ac50f8363092e158c29a9385151a0df42bb881d21ce315e5888718803b007445989ea803b22cc00e824513734e841b180c129de429c9c28abf18ae0c4c4a38ca7199626e42d281e5151230e61318d629167158c459401d989a0074122436584c630e200ecc5b13d6190c59a88650ac61d4c62e83650caa1214067873726fa007262ecc5b13d6271c2b189e906ba53a262dc1ab0a6a28cc24b8c58803b349400e4c598ac6007a62bcaf715d62abc4528abe8e130d8c060888b0e12429a532ca6514d531561b09384989f231ca5d94fe94cb52ec5324c4d989a0914142865516223d82444c5611111313612282850caa19147b04c49903a45244b84c478f1e28ca5f3cbe713d52fee57b9469155d090e1ae8bfa848328cc43d8af6847f08fc1218e6104823972614cc291fc530ee543887b143930a60fa9052983343d437e8bfb86b62882404c9e9155a202451841cf837a202c1198231043a16dc0e781ba97cf28cc5e9c809155d2e5e1bf89d6966715843ef4b118c822a7211fd0271fca08fc73a4a4583562c424e1c36d1665269e0c794a48bc706ac2f143fb8a9e0fea426c1a9134d021e0bc808686d70dac426432585f20c924cfcc291a4926163348bd282b305645f348758e5221d2264c38109910ade18b82b692d3059c4c24905835e2412236c35f08d923ce93d821907064b9c1b08c18919f0d744cf48b18e5223ca087c37f021d0b761ba82dc8fb3151c45843bd82ba0ef227ac36709e919c61bb8379153908ee29b83570475156629c8355047514161798c3a848b124412243e984ce2fea15dc5390a6a2912122c3e9057609144e18a9310222a721f4ca8f057709141f482bb29fe156429a85390a0a231c514869329b625a22acc53515c50aee1f489c3057615622bfc3670f0a006449090d505d20bcc07f87b7157a4fd434d8ae88ab315641f4824513860ddc57b890715c515661f4824513860aec57182650ac21f6432282c510460d4c1aa883b155e28cc3388695119d0fa61f4853515850fa64e18245289a15f440e90e719ea2b32122c3e913860914549855929fe311c570455993c209944d98ab52ada4342122c3e9138615641228647153509164eb89b30e522a3412f837505e60cc414e8a95048a15fc50f882924c21d5c2938a8a8ab30fa44e18559172e09941bb853511a64364414875718822a1a5cbc37713d2241e13288d38c56234a2acc3e9138626cc2b085350afa15644148757188209948688a788ab315f44148757104620ec4ed852704ca191416289d90ce20d5431389c70ab254e21f4c3e913862e5c2b08ac3159612de376843b0afa207c87487ed0c56301c43d8595178e4f4c8e48321144a2a840538769184e12dc56243e987d22a3a363c72908f90fa64d983e8825306341c486c70ade3454379826f1eee04a408b8e490b6e18040a7890691eb28945878aa087d32b0c4e185610a6a15f440e91490876191424183e906de15bc624855901821ad43ea88f49893158429a857d103a2774558864506f6208c41d881f0f0a1e945128b0f15423124338862726022b148c0831f048e075453d4c4984c629ea508c5350a662842623c56106ae0b12621c3670f6d31061308bfa98770d549b34b63820e2d8a4e1cc3b035e1db44f089d72742270c4f44c3b98662e5c5478561187630fe00f8acc8dd71bac38c4c3b98661db44b1cacb12c653bc56249638ade1ad42b089971542258c1b4885f01822e140cf4c3799ea)) (q (ReplayFast.packedGroup 6 0x441c56d457fa9fe05cc2bf845b1c0a2b8440f90e90c4a2b0c1bc8141295a19749e1462582e6381440e90e706da1dd49c28ab48aff29ac0b9845b14523814570881d103e439c3c28775084e2ad4276c36706d5116e0b9801d15b90eee3ba813d09d90dae18483ba864346543da8c950e850aa613682f4848304f455841a7a1a22af20b9c2a902e6090400e8321018244b40d34321835e0c820d3c0c106da06340d7853506d6157c2bd881f21d2116c2bf80171832221c88a864b188a189c0d380d901ae52b44488aad0a4e2af22bfc97b1535116e29a855f035e15ec40f90e9188225ec543436b81820db40d785350ac21f7c40f90e906d6116c88a8627295a2bba0d3c6f307121adc13b80d90e4e144c0d3445b92f62d521b5c26523162bba0d3c21906da030444380d7034e01245e880248643158448e42a9848205cc0d782a90e523d9a154c173035e14d400e82a90abe15ec40f882921d21d5c2bf431d86ee241a154c1af0ac228245774281892e4e3a0f0c26f025a0dac613417382e60784140801d0eda217429a93a1158e2b14565855f094e125c2bb881f21d2301c1908624850305cc0f0876d003a53bc9d08aa1158e2b144d58aca83c32034120417383c205cc14082a9003a06341208535158e157c2bd881d103e1ecc874926115960c7410c838b111630643c985a518c50c76558813d151e301c18e8a7b05eb0dec17a42a983c205cc14082a888af0d9c37987290d2a13949f4862f11610aa6120801d02aa14d4563855f156215ec09e881f1db243a439488cc850311b4120417383c20074140845b158e030429a855f0af620843c08aa1120623e407f8ab1027a05ca140c241097e0904228801d04820a0429a855f0af6207c874849715722022140c38508ae11445168aa90fc62ae457741e184821f740f086f30e2107863ee888904820e24379836704de06341a7821b05020c243a187b50552324c0f083a8850303041c486f306ce09bc0c6834f0436333c0e6828106121eec8c68c9303c218041d48cb50e4d189621d8624911322243ee8241003a22f4120886f0a6a157c2bd881f21d22336565887b144922f652d88bd10de2e8245ec49710f60d742f1862b10b2431c5cc87550a1a1a342ad80ff07864b4a444d0e30fb9116e22d85351199116e29a888908b51f76120801d117a23d4563836d0a6a157c2bd881f0ffe2a84481829d19fe1a043ee49038a6a157c2bd881f21d251a456548f59166090245ec241003a14d445e88b3119b157c2bd881f0f0a23d245ecb330a6a207c3c2845b11670d84a48445b94b62c3c5b242798ce2116a120c2790482007429a81af15e2157c2bd88290eae06bc1f48a8884f309e41204135a3f6506c09a47d797a204d22d9c6950b650bd617a88bc89db1a9c276468f80e6464a194c30d24f5090600e824106521a3ca2c8ba30a6a125c2bb881f087643a49d094ef17522e7460384a712051a3e3eb89b91539191e6bc881c8653191c00e85630a6a125c1948ac68c8f090432385630a6a125c3478577103a439c59a87750fae2a32347c01d11661f5c54b4647848212de1b1938489130bd41318ee2865315dc40e881f21ce4524122c6ef0876190488e8f0d0906138c1948768848300742448af1048a2b34aa585350af6207c87484b702aa090455f813d0e6e3b6225bc49721c62f9a244c01d2a9614d4244876d092215f440e90e722922b1c3ba8ab1166a12dc3208a8f15961a3c24244898dde0074aa58535119a12242bb881d21ce452488e8f0d0c8210ec3234ab98486301a466c01d1632552c29a88cd0af62074873940d15712c660d58a2c919b14d400e954b0af6207c3c290e3145a2c3c55448118216288a3eed10915891e8604580e68c8f120c19484e30f850076095801d13c1186e143834d0e210a5e17c87dc803b00744668c3b003a2334408864702564e8410c80c106da08cc31385730e7a0a5c58b8b1915c10a5e10c80c106da08cc60c861b110e00a40c683870d7a44041a791290f420a5c16786e2963306bc5f082fd05e62c6258bc37515692996abe8bbe919b204400e812b0c8e29945148573004614e4571893f15c22c5c4668ab4962f14e42b9802315c61bcc388957d084d29960958a29102215cc0958647004624ae29c81a29023191c0958ac28fbb0bcc5ae46478c8e00743ebc3831255191e323812b1899191e095864713c11d6639b931c8c8f04ac1428ae3003a0e0c4958a650256124486c8641103e259c3c28ab521c6109e5148b0f154909e629a81af034505ce1778172825709e400e812b084e30ec3b64427884e04ac13c89dd003a24fc32389e8886715843ee87de8257109c13c801d025630cc213827913ba20444f5412b93d627a44ee83570ac614d44bd90c7109e1db487380c106da217c3eb819f0a261a8c0958b8484f30a1400e83830866109c24b89e90c56007400089e913d60d8402f938513b2276c13c835b0eb1257658b84828d9319044b844278d9225743648427003a2fec61dcc77127e192c60cc36d01824454445863a97f720a43ab81af0a6a0fa40d18a8892c7068c55f488b86da086406085d8910f086444546c98a6a1b2424b85610aed1b2636488871562109c00e881d21ce125c5fd893f12c52feea068acc92bb06bc59946c9803a109c095c387031a0db410c80c1050e) (ReplayFast.packedGroup 6 0x18e488a88f908421cdc4708a0d13f6280c1bc8cf510d21d5c3bc89f2851704fc4a5828a858709b438d91ef0585241e2cd912518c5240e039818491f3240c47c8a1b12962e9a481c8f90df245342108451051523e647c84210e522bd247cc38f051522f6232958a9113035ca2f487584ea04549df487185f206a452647598eb205c40b38dc28eb3386c0b28ef68d130c3c91845558aaa1d62319c77903fd18b63948633053a1a4ca018333066246a4316823503761c842fa86de86734af44d2422187161ca4319887106720ccc34482bf044206ea344c7290d1246a2438c5a50c9a21c22d9c54310990b9e91c82e68acf0cec224c34304e623f214bc2190d0d0a2e56f8ac90516112414b8af2899f02cc0de88b501120612224c4491591113606780e488930a2c09f86f1089211341748a850f560bdc27a8aaa889b4e8443a8a8488934e844448a2f150a0bdc1aa854303161bbc54c87ab15561b142d984cf15da03fc5738d0f0ace129c43087850ed2066c224844d0b2122269d0887510160de4520835526f121d651783550f9d20861bc94ce8f270bc43e746bb8caa36421c8c36f072119d64978aec8a03190c132904089a71b040c3428b85162b221e5c36f043208bc88a838b0de632fc0e684d30c9a192c3c9851b07950a2e09f828b0a0218ac579450195ea140410c868715e62a145178357180e099c21d848b10ae156c422883b078618f433a86bb0c16183c56a809318ee480421a47ab950a0bc455d470b8712524a337c0890049140654c895715e50a2e1458af4872314041c845a392a60c5404990f285170a2c295c38b0e5214aa196c38b04320dbc2dc80d90b621c443b081cf03be193435d428ba74204fc4108a9918961ca443c93e906de04fc1328abb145e2b9c1968aab021a0bac1458aed0d8e1ad49238c2b150a07547d9859702ee3aa22cbc4ff121a168c8a2432d95761ca43ea83150a262a144be8c8c85171ca4322848b087628bc2a1887915ce0994a6b836f021a0bac136859703fe075419687ab106e0a2c340870b0c4e18bc33788750c161b7a196c7a511ba0cb412348218e520dbc35b9195241a451494788c88e470e248c687bb192a1c9a089c11302460092295c52b0a2650e4391864b10e9202e133826516051c1e28a862f10161c1c43a867e8b2f0d541758fd315cd0ade2cb8860827f22f44f382b7027e4edc444873b274a2082444c54b0e724d2215bc13f13ce22f49db87130e7631549d28655056e208638986550c8223e482089f704c627ba15bc73b075a0ba49ae94bb056e190444489d713b6276441089d49113273c4fc8a0113e2222450a48f993d2271c61b89d6917b04fc4f3894f13d504fe4f388bd027d23d621d8641122d23762b2943e919b0d5c4b048bd93ba22f44f08357180e213c87388cd261227aa466c357180e215c3f8862b0a8215b4397934513c6122c9e983c511da0c6a45ec9dd13d22784425854b276e1cd49a48879138e062c2a189eb13ca278c21d93090ad21bbca6948b18ad253a2445c1551ddd2226131810d1d69218e49c87f110ae52a2410c26d25c920662a384d8901306f4118439586ee09841ca47e386ba25021cac2f10729191e32383f48a23129c2889370834b0da45fc811708c6069209fc9e7027e1f7639a8f668f03198c7b44751a2e6483ca7e464791a2191a388c219070e237234fc9cb141604344fe46478bfe19ec12d445b887217e4218413f93ce116c4f0873b129e4e944f4862b1e763db409f8f6f0cc619847ad8f6b094218962e6863b0b4a4a0a22dc45b13d10ac650983430561116e4f389e108b61d1c4ee8357180e216c3ab89db26ce0bc44ea45c9831a0db400b457f8e5e5102239c6b50cad116e4f589e913ba278414bc35713250786a07887a825b042c09681e124c20a5c0f0c1e102e600741dd845b15ba157c5618b17156a0bcc11d8ae0884f51d49b343bb825a11b4085412d825a07840858173003a05543948add07763c1a14bc1e1003a05540858173189a1ca456e83bb1db104b60f08173025a2ad45528ae1114a0a5a1ddc13d156904b60b9801d14d6313409641e182e6109c22d83bb03c2042c9308427077607840c6810b0de605cc00e8add15862b84a7f8e0510521d5c3b191011525109e08583bb03c20da4a4843bb83c205cc00e8add154a4e8457089ab052f53bc56d41e182e631340f0810b10de05cc5148173003a14e409641e182e628a4535801d02e62b74702881f0f0a109c2768ae0825b2b74702881f0f0a109a085c17315c605cc00e85630afe18940f08297035e06ac5c98b7d14ae042c1dd943116c2129c0968b90852f05cc00e84730a0e2df44958a51052e068c2998646852f158c14b869f16b9141e2b1837d0d4e0eec28385c88c8f21745c4447397264e8432341e182e618940f0845b835e2b0a0f0c6250afe11cc22d817315861c440f088c71c0a20a43ab83e914fd1c460b98aa50ac62492239c7110c4a15fc0b987510b6603fc3c08a291c0a11cc56147518ea21e0629c8a288ea328a456189c915491c463128173003a2e4c323c819034518960b9801d0e222b742b181730c8e189462646478ac6191c28383bb1569191e702864715691c469bd857f82e615fc0d78ac30afe05cc2b1801d189a2b7425b8625956a1dd4085813d0d4e218c552875110ba))) (q (q (ReplayFast.packedGroup 6 0x1304575854f119e55da260c77b020e29142f187870f16142c243880110b61304a5483c31091139620b8475848e488c0d3445793d206ac51844278ac228cc5158491112d105e2f98af686d705cc4f242498ab20ba420b4217835a28b20d3c5370a7228c2094c21b019303a49c880ec80cb019415d80c9158e2b741bb8265020604a457788d3035a1d745164129862a125c29a826506ee50dc51689ef046a552a081c12d13c9032603282bb158e26b44dc8a2c80cb0aec0818065003a04a406481a7035a4a344ab8a30834f09941bb84e48253124400e831504ca0ddc34a877d042e231c2b0812913de007c5194129a86e0072032c065135a06b42b98a01062a543461686c514460bc40ea8fce80cb019447080c9034d019647080650ac204a424885a9058a0d5c57b41298a72091c42e862e80cb23840328129034f26e4317412986ce4b0c0948491048e09941bb85610afa46e441483570eae069c4f442478a6e14cc574410382060aea032c56f0d6a2ef430c84a9125626ec27c916922ee0192081c103048e2b2c37685370492007456180c90c562894a54818b109e21648739149166a2b3435a856f092e1584322843b12ba1f02124c247159614dc2b08491187e19142b08573140226b451286b5062a14dc2bb913b10461a0441d86e50c1619cc131950c848f115c3b683150ae623840118695042e2b3424b8a250a72316210bc72908e9040e2138a250d362b2c0818a671585040e34d8acb084e2894223853911ce1584248857d0c8a207440f83670f4a1e141b58a7b0d1a11dc558826303aa03fc018837b048e0924495821701a62b1405681030e7d1a6e2138a250a721a6c00e8ac3062a125c2d4823515991a6e2138a250a7249fc2f98acc884f032421344e593721392317c92f1461139651488d314610c8e1aa832288af50dc213c9ad00390aee54581e18e3a078415d42dd812626fa0f0c42705ba11b454e8c55151a1d7450f831508ae07845494457818a4b2c313940f2951109e54d894b05bb2a3c0d6875d143d0aee38e82bb05ba2a742b1842706be0c543ae8c55143e2a343db837d10c2315a213c94b15350b7623682bb8e3a0aec547835706ce14dc16e8a950d364e6454694f5084d0b76547836708ae2a5c51b881f10521d5c3ae8a1f14ea0dac16e8a8c88af032450f83150ac2105e1b38943082d0aee38e8a9b0eba0aea11ac6950e521f5422b84e527d2144c19d862f0e0e08d437085f50e3d0aee47082bb151e287c5498355092e21bc54e953304ce29d2437c3150e5221bca7a8f448f9b068c54e471d95161c744eb83bb0f9a26b450447cd88da2a742b183bb0aaa2a6c29b835f2272287c5228a950a9e43642b18a45152a207c1b588cf152e141c546471d93ae282c50a876d025a2a3c50f8a9b13962a542a78a7507d21f243e688cf0fe61c7454b4a1591c204b2505c789025928260d58a1e940326b4ac64281850221ea4fec561270114fe24e853e911b22340b781691d1527ee1f5908493f3371470e81631b7927de131860f0ce51fd623b94a9014e1fd2391c3090d6e1c8a4d0c6a7092e26824f8c5392af927be0d6953c93730d540d689b89397158452249c984364a124dcc53912f9264e29b8539149d25f62b0896189220b124a1c7b7103d250624b938f12f524be29b94750ec524ae34d929e924b14e44a148cb8abe0dd41ab8537119524762a788ce922f010c01e80e4867315bc63b86b505560ce2439c54f10e50a3e5308685021a0a3a45ed23b249922c61c486b7061e22760a1941a90e30bdc542484d86b622c240bc00d0012056a403c06d2312009a3b0d5531c45012e02583e28e0b491c64c86a08ceb002ca5b428b8122022c012401180222cdc14543b981e64772145c01105160ee41b780c50c724454a118655117a3d821dcc98300210e5605e8c2e80230e5400893570e6e0e56382828b02ba34743828395274214ac145815d2b1a2b245178adf15ea2aec54283b906aa150c1338674872b1c14008828b0ec2057434a88172b1a21e455d8a2f15922a645428ae706aa248488783948ec316cc145815d0e0a347439493a12b1a2b245178adf15ea2aec1dc854306aa19d644e882101fe19d2152c33d043a0a92382c0110e22438c38247118de216e488080d90b611c1600885b306120a2c9d0870522ae2b22382c15d2b1a3caa2d9c80b1696098c59143b9959228bc57394eb126d004600883b900224e84145815d297604cc55594bb28de114432a8af51532190c75a8263150914ee004812e80232b2429d828b274214ac0088b8d0e0a0bcc2d98b7316f229340d485430a0a24dc44e87c716ea03fc873892f16ed16ce14593a10a7614ac0088b8d0b651c165c6870480230864145815d06de16e41c380d701b256342d887110ec206f401281cf045a00fc0ef91290bea0044542470596be295438d8b8a8c4714bc38286228147028c29745b395be1c6c517453b959214ec14593a106f216cc1328807035221c452683531a5d201e13288071a3e29322d9c91716a114ee564828b06de16cc14e8ae715be2aac54c853b04ca0ddc42693a1145d16ce1458bb716f22d641bb8265274216cc5394917948e2d0438dc5431789051e0a3814303790a2e14588e1018a18e488984210db21a4438d823111f34c540e8808f030d1c6e1b7828b018a) (ReplayFast.packedGroup 6 0x143c40f85770a1a142c2e3450f8fda1ffc287474d86ea55aa39fc8230fd2207440294f1198e1052246c48d132d1cde3228b108e3f1fcc327471d830a03cc09b4707828621d2370c7850e9a4dc457441df84ba077c15a46a9891a27ea001c0030fb514be0c8852e8d371adc321433989520ce2326c64d0c6d1a6629c853514511a5640f864f8ac24dfa326c7792a1918de31b8aa08c870c3ca738387113a009231bc1ad144114be2a7852f088221ca302c1210aa61aa426b86972a850f6e09283db09b517960d685268b5f2ac40d68a228aaf155c56645598ac651342abc1ad1465155656581ad1461085e10b8ac6858f0b1c3ba4507843e141a27bc37d11e913861ba8abc88930c5425786b518ee193432582bf0d324bcc372430b936e0e6a0ccc4af0d6a31dc63682be8207490c0f485fb086d01f692184e103d1014613d807d0c36040c185827b00fa0144224801709ee12442b08198889315cc081830b0e7a014479d89dd0247099c4ea410384f601f410c802b06160144295844910ba284409181028893040c23189e113d627744d089da861709ec02f807c833315f440f90e913ba27844bd89e8824727744f585e513b5014613d807d025a014400bc6f3071632fc1b380c502464b9c00b412386ce0864062821f02e608cc2ec84490049014609688e104f601f402f85730e7a32ac09688e104f601f402f80510abe048c0cc89b7119614dc1ab8abf0b5e46da028c57304f601f402f812d11c21cf41b38219018a08cc3138051096a217479d830b136e099c54394f714f10c2ea268acb0ab2289424c83d680a304b413d807d043203142b9805f11c21cf418586050aae270c43b855500a1181613d807d025a15cc02f88e10e7a3cec1338a87143a2a04a858a44861709ec03e805f0615155610f92c501860ea406c85548ab32b145608619158d0c2e5588acd158a0df4299830a820700740814555893a1e8210fc21f01ae110405a80a48a0f127414580eb01da036405f44e5893a46f2224c0d90891138630284fe89bb34fc12d44c58b02193a108cdbf04223bd2244cbd315110f261e4898912220f22231c5390a6a2732226c409210d10667178dc109ce388220bc51527b50e4644689f886d73bfc2739084863f3cbc1028f5485eb34ec17a865d0cc242d217ad0bf0cce42da0b9c21906ce5252095c0bb057601f40958172848f0ea40cf412b825611b44f583131a1e218443390e90fe6091c4e382f513c221ec4f483058e6e0eb217ac9c7062615544f494a9018a189c96542478abe256442e9139048e50144f041738256157c2b98a01186613dc4ee89e912822782095c12b02e606ac18984e118aa05545119557027a12220b9c12b08da44e4085412b835e15cc5008173158501f615d80bb00fa04ac2368305063e0bd412489e913d6271c59785a913c2121c24c875b13bd0c7e42e82f4860b52ec17ac9e3146e20748738d0f13d5092629b853913a508ae26e8dc0825701f415d80bb02560924137812d0aaa0c4c1af84e1045613143ca8305034e1a8c70284172ac2311c40f422b849209bc096855506260d7c27082471c0a105c40e881f0f1e439c1158d0f146508ae137831319960e041af818d2992333c115830484930d7ca48412b825a01f415d80bb0aaa0c4c23681990a6e381440f881d0f660d7c09585f3157e04f46048a330f1e09ac17a8a8883332af42838af68257091c20b85f315d639ec89c8a3280fb02ec15d812b00fa27740cc83770abe271c12489e88333277442e83770abe091c4f4826502fb0d5c8db407d80fa282c2af81a71c0a20a43ab837704ca1d8c4928a3080fb04b450589af1c0a2b2c512881f104639ec1ae878521d21fa4562819703321bfc37e80ff014e189c34092fb14f60f0c1e98ac1093201f4307841882570aec50a812b13ba26e44e3412b90ba278c29985f324c227aa091cab10a0e2b32087cb1913c902ee05d80650576043c56e836b0eba4464516838515e22cd443090e910f6252c577410fa27228b409181ab13ca0c4406292cb05ba44643138ad3070a1264aa58af1021e2a0a091d1390aaa2bbc1af8a2d06261edc4308b3508da2bc205dc06505760c7c0be844702560e44188835f074a0e1405d8463092e048c1ae887b109e439c59a8a8904c62512091c35f088e04ac18883a506760e441c2872b0ee62bdc31b8563166a0c6c43288a701261d4c09184cf089a200a231ca331462158c24b862b021e28720bec065063e0aec0be8391050a2cbc5198a6715ed0e462238391025505f618f84470eba04aa05dc773023e508405880bb08c622d4044817c863f019415d831f0ab213941af87b1156a29fc0ea8263185a3eea1c8c3110e6e1a541c844e5a58e0c4414288b90aaa031496584e50c4e0c6c31b8645135218bc248835d295220e4427826321ce2cd4544463795ee226c574462f893228cc5158563112d15661428559189e17cc57145e3811e19ba2acc2850caa19141888f4106be1ec406292cb112a3cdc31b84e9185a3d9479281f5057229e2272c8a7093a024c16e80eb098316ac0c2431f80ca0c7c15d447581fe24aa18fc01d0aaa11d414283132272130422b955b166a190c1bf886110ca43a43d380c518aa4b2c31395570dfe52a4131831f284a288a260c285003a1554272913908ea17cc00e89eb1466)) (q (ReplayFast.packedGroup 6 0x7e00f80c500a606b429c82bb092215f440f88290f0a43a43ab90d526e2179407f8a95151a153c20d862d061e08d45488a9b07d61f8c87a84a50fea1a041e1873e803f15840298355035a14e44b0853905761244549857d0b2a207c54d878506de4dc414e8a948007014c29c81930ae6000c0628561003e12445478acd0c8a0dfc2d4871910ca0b7441d8ac113ee07fa00fc23700a5000e0298539000602ec0f0855f046e124461f400380a615cc2b0821306b2007c11b8ac3151e2b34322837f076e2cbca7480cf0e32140c4308865014e1e143f68753268e000a11bc539035a26e43e6421384260aea00fc4910ac2014c29c8237003e06b41aa86710afa20a43ab839905ee2f22146cbc7019e029c281423795822a3c1df8acc803f158415d801f155d034e3888a7717ae2aba065c219070e16e444780d701b2070406540d183462b8a01bc0c505b9000e029835901260ffc29c8193035a109c4738a8f1006033c06980d101ca029c3e8819b127200dc2e28003079d08d654b89351529084e0c98aa10c6e0c8c55741c58df2014c0c981ad084e2ac436485b883670394118808f03a106c618384f4834f124c8d983c50a16207c91a84bb101d019624991b3078a1f4a029c05300ca05063ae83170bda0cf43844065834e01940d8827b00a64eb40a08a311466090c45541a7836209ec0328053062e4eb40a08a31034e28a45198243018a2cd49658ce110c105060a08a1e8363014c9d681b10282158429a82bb113e28ca0d8c05302820aec1b08a211452446423680c506760b74395862f144d05063f3805280cb252c029c05300ca1d749d0878902822a845658b7b15850506032805301820db40cf80ff10be14c43c4916527420a5c3ae811102820d4c29784970d5645942ba414185762ab418e8aa480cb289403281a700ca14d4514898300ca14d451485732226108411b89a880cb014c032814102fb0d4c4be8a1e828308640a086990056069a0a0c35304f6050451881a31466158486c90c7103e20a451490e90eae087c4188d190a4e1a0451183db0d35050610c802b1452068c519832d0866288a032c0531442019405d81e10abe0ddc1328141034e05f4518414180ca07844708a29165e08d4519406580ca28c41ab81410e1e28a20a0c01714662874133814080cb086401583cb0d3226d2029c21300ca04449d080c10eba0a5c8b2885f0a620db40cf8053154203fc0ae8acb15862a3c0d88ac506b618aca3484970f1a1a140d9885510ae45ec56387af0fe21a24558826d0f4a0a3432285b5178e4f4c2e581c480a7019410993a101821d7414b916506da067c07f885f0a62144c08882c10a5e15d402985010d12255c577450184ca1584280405384ca125c2af80530aee1404411830f0d6e1c2c41d8705288a4f12280c4970aee1f0441485011579014e2af84970e6e014c44f8af68aeb2a5454d8a610d0a06cc42a8a970f5e1a2447f8a8c8a5f2b845498adb03660994a668add0d122ad2160caa5155a255c15d4065944a14bc31a8a2d0d6a15d450f826506ee084c946806512ae28c41b786c70e5226cc92393e90b5e165c13682eb0e9a04ec3e387b305820754a86457584264a34297863500ca0d4c5168497127e31dc518863d0c9a2112032ca2d0a6a15cc51080650f7215d40ff85af1462099c17883750fab0d5c9f0463584264a3429786350c6e157c24b85350faa287c132895714621ca42bb8823105220ec3ab93c50e9a182c4648a228fab157c29587c1146118d62af87c1046a28c21e5c6f3071605cc65f83cb120a189c31a8567000243fa11ac315046914be2978a248ab302cc10c81730ee606f445a80891bca4382281c0e50a0603a2297ca3304264a3424b85592612219c3f985350aed14063ab874c84271e241098a24842f1bcc2b784a9177a05140a4852f10e5084e3c48573088e109c1ab8217143e191413281ff0922158429b8577104620a441d875721a627dc4288213144e12740498e22842f14042238789084e14dc062801705ba18dc18d835b0fb6158424887d514b20ce410b864707d615dc80c881f21d21bfc37e86270cce1a04118908707b60c9a3edc31b0f121f545158339042e191c1f590190c9b099ca8645018f1228942b984470f12109c37c873d14660de4786886110d243a43ab864d0caa140450f464d86ae14dc37f86270f12031496b864c8fab1584246450f8c26143a163c6a7058d1f062a089408f6f20ac74a428f86b20a3a3d8c38724e91e9eaab8a848f4b14f49f245758de215d23a6c3530e9914160d4850482e702f40b947a1942204fa231c12d08c517be1b087b0877705741dd412b84f604aa05dc27b017502e605c89c883c309ec0f0410b82ba042a096c15d0259155e2898b848aab15a42f74021893e0082213c573084e008c0d68acb08421ca40d68639018a12442b0836f222a2a3c29c801f0aad109e2b980230aaa03141b78639222a287c21091b10e52109a3cac9fd10f51e460708d48832f069c518957d032d1a3e34781848f1f2414951478ba48a13fa35cc6b915451e1e823905d097a3aea3becf5d0cce3d7a260c4c1030d17ce34489312a9a024c33d41d78ac617cc0eb831a8ef70c5c8f246b9944e2b5c568831b28c5171e08681b28a1f1ae41f887910869143617b82eb14f1142e29a8493078a) (q (ReplayFast.packedGroup 6 0x24ec553881f0f0a43a4346847721ea52a407f80a70d02189c181934f25f5091611d83bb22720914140828514590a06140823b177e1e1440f81ab12a90a06122823b077644e4140828514dd0a0629c81ab14c9091612285370c9e08ec1dd91390b76287c40e87b30e6216eca618a1d144604f41544245847616ec1dd9139146108ee9d689d7275a0e1439894c31a9e27541b289da846f44e400e423586b209ec0e1934f1d9a4ce4ab2422588ca5632109c69f16c60426082810914b107fe94583f703c301c407241d7887623743f58826839f181491e41c585f206bc1bb823a81a3013406841ad818a18e41b79114834f4cac26a4183803a01342b9958d144200ac09540cb835e2b2a05dd435003900ae06288f2803b0134096801d13ca157c015805113b22784065804d025a00744f2855f13c200ac02889d90176271c3ef8595103e27a43c293712976278a05dc04d0056014400e812d017627844f289d90abe032e2ca80ca817701340158051003a04b423189e113ca27744ec855f0176275c2ca87df13d220a43ab852713b60cb40d189ea817701340158051025a27641a9801d13ca157c4f084630175034644289f48177125c162402b809a007409680bb0f420344015836313c227942af818326a2125c2bb881d21ce12dc4ed87750e6227aa0c1c04d025a00744f2855f13c627840298497132e032a015c0d1009a04b405d87a1003a27844f289c70abe125c015857713d2207440f845121ce452412289ea81a30134096801d0ae627844f2958d13ba157c3e080cba74227a205dd4ef019602ec275804d017604b44e3801d13ca27844f594bb13d20d74603884f21ce1dd462a89da8197013400e812d00a627844f289d70abe02eca5d89e901960d6ca7489c7097e27aa065c35929d220344f540bb809a15cca77958c80a704ac4ec404d80060d8418b83a5067a013406282330c4e00dc4a593ad0ef6014c24885610a7202ec9c794a8817714e457b81d7153501960c0818501120702026c003275a252c2b08053009a2bdc0158ae2809b000c1b0849100a614e49d68561062e0e941b9877b0e6e1baa00fc0c5003d00c62928517118a54ea015c5390501007e049849d07a60fec272846f08b61a2c2de4003800600c410c801f00562b2c06285610922014c16e8ac1009a2b148d9848d103e2a8487493ab25ad01360188003003e08640158acb00a614e434a835d018a08643c290e921ea52a4340862707b608c42b880ba803f00c402985391586007c3ca8aca803f00c40018ac30ac2124402985390a562b34320801f0afa259c40e8ab1229225c42dc401f8062000c2958acd0dde0dbc561843b0ac2014c29c818b003e2b140268ac1012601943b484a7158e1a24558940d0e3e219a032c8610fee50340e2404d8876014c29c818b00ca44840d3401f8062000c2958acd06de2b0c2b991b10c4e000400f809301962ac41be940d11ea218406787ed12ee140a00fc57309462b044d8801e8063000c0268183043200ac068844700a606b429c803121b212740628053035a207c9ac8cc1044e15c496840318ac21bb402981ad0a72064c0c584910afa207c411878521d24d643f4952121aa43d4a5483670062170c35c81cf154e236434184bb097a18a495d843d015a1dac3a0860d07da10520e7c8290eae207c02981ad28c61b841ce819784ce2a020c1c2190056034402981ad0a7212444b780d38a9e03143c290e926b233043f182270ae21fd2068c053035a14e40d190d915ee20a400b8757039e2ab2026c053000601340688355035a14e42b090d9103e4d641b380d328c61f0455240d3a18e2b6a068c1ad0a7255dc0d6878521d24d6466090d521ea089411380ff0d0215c426d404d80a60d540d682190a72064c0688093009a034c57481a3032e2bdc07f810d0de60e2c55681730c360c5465f878f0305034e295805306aa06b429c90d903c2207440f882921ce1e143ab937101a626dc4b1839905e21222026c0d100a60d540d685390326013486c81a3032e207c4148af701fe1e143ab86f30716548405381cf155a0d9c0b9872b07664b5c65f89050acd073e02981ad110a2a1a026c36f2362189c2a884590d2614ac0498053035a086429c90d9103e20a43c287ed0eae548486a80a701fe08b426d84d9009a0f0c25684ab120a23f42dc80e70676258c243872b0bca4f4c55240d180a606b429c8491039e03445708ad715d2158486c80651322207c3138aad0f0a548c96b40d186de014c0d68539092214ac2b0857d103e1e14a9080a7222a189c86a881d21ce0d540f0810d01a617ac03280d083c3068c57541cf892215cc25181ad043214e40f081cf0ac203fc89a41e183462bdc0f086b50ade31dc25489a483c32b5c32386a915dd073e1b786930f52136a05dc4db1c3203fc08a819b120a029c052866f01c9007e32386a9158d000e0298003003e12445478561017603140e782dd1581073e32285390aee208c41d89f714f502ee001801f0ac22a3c0298573158602ec565887b0c56213c42b91490fe20a3440140bb8006007c561843b0ac21244029857306de1ca414e93e9158a02ec0f08ac70d6a1b1c15283f3248e37c42cb850f028a073a0f0c5390316129c2bb8d99257102ee5628ac309462b0434e9070803f1584029801f09220d540d685390589) (ReplayFast.packedGroup 6 0x1d1c1aa858d0942076424381250876068c56b8aef155a0f141f5810d20d61d1476141a38c5625ac35c4125954e2ba455b8a810a1a18ac1ba812482170344a0085470e5e163425081d9145a042c513411582162b72080d07d1f264302068c1a3022a2bc4068854b0e6a163424f85890a3a12840d681d902020c6c5728add078a190434e82450caa420a080c7dd01a32bc40688aef02022b7460f886081a303140808aa90e2e189c0684115834604542a587350b1a162424f84a10a3a15740d681d9035608dc11d824586de1a7410c9145037e2e3a11dc18b16de0c6c5d68bb1195a144211bc655046e3d447b783eb0be108de32a831b0e6e0fac84d41ab8a961cd42c6849f0b12147425081ad0aba06aa0ecd28907ee4a2ca76817e8357121c1b7869d228a189c2c881ab0432191c0df81d7971e071618d8f66837f038c9e841ab8dde1aec18d8a9303562a5208ac1a3037e0452092c26727bd045655781c515ee0454571849f018a03b416e8a8925162b64133848f202d04562b285450dda08640c58c1d0c56122c21d884f10aa215c2ad93b511ba1ebc3f883c3094a2bac49c8547014e135426b86810d2e1a2c07f8125022a23fc4828abf03660e1c47e41c5955e2bdc33881c5018a1c5c31394a910b61d5c3bc8a88838b2a744ab8ae2837f068c0df8379018a1c5c31381c51e1a03461bc886110d243a43ab94a901a10716556895f295106fe1bc81bf06f2257c0e2930910d21d5c3bc8a7e838b0de460e930910d21d5c06841bf954a2ab4225887a835b1a4c99994028357062c2a181d6834728cc5108353181628720c1c071255905f62a4879a825b0e1c8af412b8ec204ac84e840f20e504ae20995248247000c56a410fa7664b2a05bc0c706da0e7c0cf80b71219042e1f5909081a31de454340cb80062a1205dcf0d10d21d5c3bc8a8480a7000c57a405180062aaa026c00315e500ae0018a98803b2b24001c01d009a0144001838f0ae61e24ac64003809a014406581ab0006034401589d9003a02ec0628361043249ec9d2822d05d2070c36c828f0ff2278a001c051009a032c0c9810b021e06ac4eb800300a604ac00e80bb166a218487494a921ea2984313868113c60c0c254854f269e1352085c051019606ac02689d70006014c00e80bb06ba14e42e389e3166a0efc430831b21d214fa068c04d00a2032c0c9876c8007000c02680512ab2032e02880bb009a0a3406580d102160a04015c02b0039042e02880d1003a09ec4e380c506c2086493d822118aa17641168bc327624f3c90a882a81a301440c1835b00a2271c001810b02562824068810f000628cc2b185370df22f3c43090e910621bf437f854f09521a0431380c509b22be41818975259503460018a3318aa2042065c28d019502ee02880bb01a2013422b40d1848a02ec065c0510ae6048a05dc2370176014402680ca80a30344026805081a305f400e812d01a2068c0d68563037e07145568a45154e08ec1eb848709321d6c55141c5825a06b40d1817d0a721244320896726f62a7a0dfc04d025a27620d1c12d02fa06fc29c81a3154106b609681be82fb04b40be8a20825b04b42b181c50a720d642bd881f0f0a2efc0d68249003a013406881d913d1092640f8785177e01344ee87fd13d1071609681ad038a00740be80d114620d6c0ecc1d90477189c110c0c5226107162b981ad000623520d6c0d1035a0072096c1c50a72299409641c582fa000c51941bf80062aba0bec2a502f906be1b6911482fb04b40be83790176158c026805101a206bc2848537140a0d4c24888830c82033c678827711b506be0be81a3025905f611b82a8825b013400189ea81a3000c02680d105762a744eb8563025a287c29c81ae825b000c0688a9d0ac601344eb82bb046e2a3c1a982f919e2000c39b40d1825a034467a412d809a04ac00189eb155e15840968af70a6e05f451981afa8a62efa0bec003025a2bdc2b0804d02562abc4f58237038a2b32096c0030ac205f4575804d035e28cc29c94bb025906be001856102fa2bac026812b155e27ac11b8371159a1cdc13c826509221f2c41d881a82fb01340958003155e27ac29988bf103e20a43c28757161e09e45198237159904b6095800313d62abc56686711789034652588668007000c068823b0ae60134500801c81a30134068817d035e2762001c12d0476000c028412d809a0344096828d132605f44ec90d910521d5c1f48a76825b14ac096417d81a208ec550412d81a20aec096804d025605f44978aac82fb260c00e412d81a208ec026812b15410346068815d051a08ec2b9958d01a204b44f88bbe825b06fc096853701a20a3486c88290eae0fa450e412d81a204b40be8221051a28c20bec1bf051a0924518853702f909260688983025906fe11d828d14490346146823b0ae60344091c0032b1903460df828d009a034429b89c721b2048c35f40d1851a013400e81bf01a2088414e40d1809a0a34124947501a106fe11d82a8801f1ad42b7818d0de612a48c284f9087e11044dd800f037e17fca8392c2855301344ee40cb8196283a152c78902590a764e389b913ad04665f1811904ed0a363c4801c847713ac11d428193b206ac510423b84761cb4210801c848b2cdc00e423b847605741dd812b227209145108285155a2aa40d583bb1cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c65f89050796005c1b3915f04f6029c3258c190656013463d85bb051d0cae0b986f3071632fc48283cb002e0d9c8af827b014e192c60c832b08b2150431589390fe2215c60e805f065914be2d8852e8ddf1bbc1eb835506451bbe1a9835906591bae04983f9147509e613c86b517bd0fb62a783ec8d871b0c09f464f8e764e92209d3690826193c71046e1a2de45ca364c3e307c2176c3ec41c5aa360712363cf891f091b0e09981588d7f08dc3a746bb8cde024c35cc53901d51ade28380c5001a2fa2356d0330cb640d22a5c54b00211aae79481ed1e35066e355819a8407080c87681ed13811aae08280508d530b3404a469d8d3a1aa47c3820f1f511aa6104820120651a768039063040a3e52173c3872775084e1c382e68213084c0848a488d374004797816d1d5d1a5e76186971d8d1a661ef8f93113116562ca89950cb6197c865469788063afa34ad2670b111a2e77e904f02d23882228d045209a101470943f385e60be4228437f87e60ad41bf82a887e70de41bb82a487b7041c1ed420384063f1a1cac3d7065a10cca3183f28563411c828840d20ad072e1b3839503960ac411646898a8216ea0cace3f032a3ab2342c3e905ee0eca25cc4b929511a0e22b940d054919be04984a101d9188631084708c9f101c713444d9f4254fc7128df28827104c226464d8a7a4f82323c7b50e7918e631c863f8022013231cc551005518de015804d0aa3255c14743bf87f60ecc2a883be8c6b18d43228a1e8c6b06a43228a8e8c5f23b49aa865682fb127c0be462d945206a4561428d851a122c51446298c1a1cdc7b0460d8e6e181682d81671e0917c63158ac28bd7145496a45e5a7d61c5a2e5d05f0ede413a2e3c4950635170e39386d30e49058641581608b7b3cfc4b48ed682c31edc6e981611dad16ee315886283ab074c0ea87b5082916d68bb92f9002a00240c2817f062a04da229c5db08a516ce2a58a63161a034a2d7c6410c8a2d4a2d4cad712ae2b3a2cbc4650039165686790cd0cca42ca0d5c123019600743078003005619142478673106e20fc402875703461104210835503560e5c09d87430949164632086451699028e1a480a28afb4fcc008457b8a2e4a4a2bbc90d1085110e2a4932727f50e360a1838c814b086c05980a508862fca2bac089011e038c07088fb0bc515ce39a93528acf06f460a435f86be23022b2d40d088d158625b873d0ac1158e25b86550ac312ac820455f8dae54da2aec63f1c05156e32a85f11e6d1566133892c8aa30d5c3e7453f9f26267229cc0dd0981131669f890303d108ae1158ef286e345c4262430386060b0427b83708a6f49ec32a84b720a913ae136810528e108860089139044201340d1862709d652a442790e718aa014c20a837d022914d61c582190f1203041b6827b18c514ce06983188a5f0d9c1a78881112202f4280441d809a0074015828f18f618ac001841c8a570ad40ea84468a2326145ea86630cd64322287c04d034621ec147450d8c560aea285c4b1285a3044199822e8a13038c258808f011250b46088333037e08ca281c1d116d514061998d5c89eb000c272c35727bd09ce1398315290112fe04481e687cb10ac02083e4897b15b42c785868007000c65844bb800651ba25bc003284512ae00185b28023000c00844a580061eaa24cc003101504fe001813e892f000c9784493800653aa248c00329ad12360018d1c8913000c8e644658006314a231c00313cd116e0018b5688b3000c538445780062d12228c00316bd112e0018b82888f000c5c0444180062b9a21ec003142d10ce0018b9a884f000c5d9442180062bb220dc003173d10560018aba87f7000c50643f380062e921f6c00317290fa60018a0287b7000c5ba43d780062d9a1e7c003140d0efe0018a1a8777000c4e843b7800628621d9c00313e50e7e0018b38873b000c589437180062c6a1b2c00316450d8e0018b3c865b000c52e432b800629a2191c00314990c760018a6c8607000c59f42c580062902160c00316610aee0018b50856b000c5a542a980062e9a152c00316b10a760018bb4851f000c56f428d800604fc0d4848b15850a2685e907d08064242140cacb035228c213dc219293e445213cc6c31a0509762b5887e8493156488a4245856a097211dc5cd24d908de37a86f7037507ee7df8e0703f6401a0e1c72f038608d61c5932483871ab4a1d41ad86624b220d5c565094e26f2092c0031592034e001810b00222bcc00fc00302162aac08581a30006070c08581ab273e000c2a28c5306ae2aec136936f15ce007c1cc80830f9218ac0698ade803f000c6298abb024a000c136936f15ce2bb42a283570e9a4f7c3e486270c561eb401180c5003e0c0c32381ad15a9070e001810b145e042c0d581c30006518c2a28abb15ce0bac136890b06561a0411a41c380061514629835715da2a6455d895704ca0bac136874d00464f7c3e480c505ba189c3d68ad503fe0c0c0d6c3eb03860a2471f41ab8006042c5558003021621c41878003150a099c80140bb821602ea0d1c003145d04961338a848177000c05d8aaa822b000c7868af48177000ca7580bb15e9042e06894010e5e212c2a485470b1a12840ec810b024a2b6c57081a3022a0c6a0d1d4631ea22dc41f58b68824b042c068872f2802151c2a485311096) (ReplayFast.packedGroup 6 0xd4c250836f093e1a649db82a10ad6033453186db2a360fdc94481d904f31e6413c42a38e6a0042150c0110a962c22097c17f04f1028622f844501420392017c01106a6128424f93b70a960dbc01783052ae20cf43d48427054202f44a59571070200bc39c80cd027e16242b5815502c20a8c097801507ee2e3a21bcf0502ca38aa150c36f06a6004401783052ae20cf4213864f045a0394150867525b9109e07183af0459104e0de890501d10c4683290530cc64012091c2fb0622048a1f5c1bd18410f6e973854b06de1bc400d84ad0c450f2e60b8e228777006c00a80da873b02f4420867486c71304076435584ce099457f88f5160d04ae095843901990d4ea198010869f3ba477f86631e090c8e084826707790c6e24a80cc85cf0c6c1739000863719ac330905482c7058c0b48db8862319ac60042fb9e661e047aa42e78cbe402216ed27708a60f8a16bc52509622ffc012424b807e01ac945856b04960d9c04a93fb0ee6009439a80a484970fe42cd824a858f004439e801709550a761f580cc82130574084426b88a23844707840920850926135868507f507d61e782eb07d107ae21b8413019906aea8d80cc832b0f1406641418eba00dc00e836703460d540a08011002e013430d849300a6151420a84a510424f7c2108627049105060d18037003a0c5401581950022050402641958056068c1c78011009a04e42108957051e031416e81ff019a0fac0ca81270022407c0d5873c827300740088139135a18da09cc01d2b1a00ac1328011009a00ac2a883150056031416e8913082a032c6168c8c82473cbc32f8f36819b033418d8f670e76048a087c4a92491033656081f515b2043c06681eb0245043e4258122819b2a440fa8ad902464edc1c58123027203343e48ad70636048c00b810f0e8e2acc436852713fd043e00b8123071e043a066ca2706361e14066801716da4dc45d78b4f0245033687494a90c4e0c6c3c28477014e0e2c3798017043243a460e87ad0f0a0c6c0918acf1546127c066829d13bd07d60fa8a7d04ce0c6c3c48d1f144d07d653e812304ce0de418d82c703e90b562b687330b150b1e16a813f276e0b1ca058ac0858f289c1c7873510f20b1c2d9813e858f0de4163871b05f224dc5d542d5858e0de41a9831b05f252c41cc42c794c62a8a14ec29d08de113c59282671e5e3cd432d86651e6e3ccc60a924c853b0a7466a82c1a2fe08c214ec0ed011e48149fd83e082770f7c7c9813a84f3058409f42738a3e1622135c26b05fa0bec1eb426b86ca0be41ce4207840e0eec1f4810d0879081e25d83db064507d656b88a1159d07aea2d85a8839b1cd434994030fb255e42df858c83434c1caa8414198860b5a066c35705f21c54513818d29920db406680ff069e08b413581a082771a444bc410f8afe034a043c087021e489c1688073105a040c20981230ad617ac4bf410f821e021c91382d100e605e49348915250e46642cd813b12fe144c2b5921522d21dc4491814106261d7c1f392c52b1a073436c891e839b00448f94141802216942cd83190d6e2dfc26c86d90c76165209dc2d100e605e407d8150821f021c2b782d104f2267a043d201244e0b440e9813b05d2021c087843702820734213844b058e0a720e6c141244e043c21b808705a201cc18d858d0da64a1c7b28ad31ec207343208b86839b1a9c56c4141a44e043c21b808705a201cc94394172876048a087c2d102f20552043d22705a20ffc043841280ff00ac67a8052806f00dc087941f0bde02240f18093011e44641c2833d06760c449c983610caa01fc07180e1094608cc94288e502261dcc1568273120207fc36b898a80ff00dc087911906220e14049941f096e19542f7808903c601fc29b8fe5204e07d4065407f891e048a01bc10f062200dc24382d4806f00dc087831122320e1400885ef283e032c0e68d9f0c1612dc02983730ad21c64432883b0cda19cc13182c0806f043c88c831127260e142f7941f019607346cf86d72a6e061c305833b19960d8439584b7028200dc0628617260e16d44a380ed00fe189c243855d0cda098c41b90e70d0507368aa9343284e081c07280c503d5043e0e6810f062e0d848f285ef2636032c2698d9e83d707ac251420781da03ac05994b483d7081c0f5818485ab1ae407641cd862e446c008833d06c208b4062822f17ca4794053810f0bde05040e681e503e1043e18b911b070a0cf41b091e50bde00440a08089011e024c0f1810f014e031407182c5045e18944d181cc858b22a49e781d119322f54288848f0636156a160c50d08b5073616283630d120b020e1d3b3035905ce25086ba802f1bcc0b9838b002e0f2c65f890522be192c60c81c31462005c1e5838b02e61bcc65f890522be192c60c81c31452005c1e5838b02e61bcc65f890522be192c60c83670656193c0e1827b014e233451241c38656193c0b986f3071632fc48282190796005c1b380a50a5e0b9c8ac915f04f6029c31e81c315962af45438ae109c20bc4245826706aa1e5c1cb87cb01d620ec25082d50ce5070e195864f02e61bcc1c58cbf120a08641e5801706ce029429782e722be09ec053854506ba259422c8ab515862c5c13382f127be189c11781cd0385116600b836707960e2c0b986f3197e24148af827b014e1a22195c1730de6)) (q (ReplayFast.packedGroup 6 0x15d41a28790871f0ffc1f740cd8c1e03321c4c41101990dbe24780cc86d3103c0664359881a03321a5c40b01990ce620480cc866b101c066432d880a0332195c40301990c4620080cc85770aec84342e785ce0c4218ec36712510c167d586c681470d2c05142eb8022191a155c49f08850a9e21b8f60803f0e3c00f410982121a7a14fc02f18310a16988853e84d70d64275424786d2091a069c38f01a504662a98118835f03040d7425f89e619f2109c5d107c9075605e84ce837f177447c4117846e224a073c54d237e00f441e40d9805e189205fc0150a75003e0df800e816f0144109804c801f045c2b782850d6a00440078c770c7e075405f83d7065a02dcac683fb072a0414155921d09521e7c4cd862b07d902de2f980b6817f1ad408b800f016e036414281d50dde18fc63b863d00a2068c065854504ce24b447b8463051e24c44588913043e02fc12985e3093a039a05bc285022e075431f80b7042f007402884650427118c4ad81a2816f0a1400e800f04260ce405b863e84270a1408b81d50c7e0074028828f08ca307442d84150eae18cc29340b7816e10520fac3d7088e10cc3f7832c83ab003c63b864b00221e2460c414f87e607d206cc14f01b20774109400f801e18fa07fc53d0a8a0c72007c00f0d8a0a9c0158415016e085c2a840b7822e0144175826d0d6a11043d2936f01fe02dc0d1400f854e0d5c001811700a2118c01582f904ca256c42888ad03461f2422090e9001e30741474117822e0c2418a82e9037e0044142832b08ca01341ab81d506d2488c12f82250196099c220864d051d097e008804d06ae119417483990f9243a460e80cb08820a3c133853d258a030c4e2829f291907560df81a3060a045a09cc141027d045e0df828504be12ac35a81d50ade1c9c198811706760ab4340825f065606fc1428003002209ac09c804d034615148f341d583aa097c19581bf093109ae962863883ab06fc12f826b0ade0a1439193c9091a3ecc01581d501950cae0df82a7850a0072135c1bf050a045c22481998956050208bc1bf00220a1407f8117033209ac3dc811f0b2e007402681a306ae04e434687850f9212ac1cd426b837e0a1400e81bf022e0a14135819900220134ac6802b0ec618e423187c90c321e142208921034509ae0df8117050a1ad44998557033215bc00e80112446063425781390c72030c24e8463009a00ac132841521a21f248748597088214f468c89c50d02189c372841711d223c208bc11704bf06fc1954117837e0a1412f826b022e19ec3da82a6856319d41dd8130854f56342468f3e822f1ad42b782b104be09ac153826b04be1ad42b782b10f32045c3da83890f763034300814d077248ac05f8bdc854f1ad415342b1866a463a153ca3d09fd09ae4d6811784be06fc2518011050a1ad408b918f0e8a0a9c49980cd091a0ac208bc1bf04be04fc25180cd091e00442b782850d6a0cd43a282a71266045c135924525f20d4e1e5905084d713fc6b5848d04d50cd690e84a917d50a9eac6841c84bf1ee40df825f050a1ad41538b5b0956032c5f684df0f150a9e37282a71a4a268c065425f84be0cc419d847d0d6a1b9c2fa95150c2d0c161428305037f11cc39786b5269206fc476910312190c16184831505d2064c008958d003a10540658463009a0dd42828267126e1f244508441123a0a3a16ec62b16390aee78084e7217509fe07981510d7a47fa115c53d0df6131a0dfc56b0d2905663c4813e81eb54a415d40778a222f5403b86ac81df163c421407797aa197c332903a809f181c03b856b07f900ce2d58158805f00441a984a1045600bc5e6928a805f00441b7857304fe08ac182891900220d4c425836f093e128416e80e101c600bc06693b70a960a8428f858317fe45143868335011205ec2ba8113262a03bc07a81bf01a20cf410c8591009e24245618ac5078a412472190131cde3f648368f9b0066561a19ac01104fe4edc5318132860b08ac13f803d06a60384071801109424edc2b58305066a1e6404a4335807a02240ba82d709f50c1600883530456152c2b5858906de127c25082dd01c62fd448d83db12d909fe0088bcd04fd0a261318b4684ff0c1400883530456212c1b7849f09420b74070802f019a4edc2a582a3228a1c342c4851d0a3e0a240ae8575078205e40a184270432088c19a890929b203442c88ac308721b348618ac5078a41248098e6f1fb241b47cd82011d8209fc02e879c88731a5c4d1810d963e28e40868b0a884f08ac1a980110a960a8c1b7914514c606fa1e0c089011e06046088426851300441a9822b0a960a8c1b7870d228a212c070849f027e0f0421c8289057a1b6c1ce91d304b50a260088353093e08ac151836f09420b7414480cc88730f040088353093e04fc115854b05460dbc386884b09420b7407080cd0b720e7436d8288878300441a9822b0942019c354439d8caa0e72182c01106a608ac425836f093e128416e80e30a960c1426d84d704fa228c38185250aea4454118813f250219541d7839d8c1a482216ec04105b90c168a2858917e2395a115c36f002215cc182801106a6127c9db836f030e0e74531871d0d85061e0c38159027d058e1e0816304550c16008830527b103de07b80fb025d0c16008836f0ae60c121cec049073a245a182c54b0022) (q (ReplayFast.packedGroup 6 0x1cf413b8002880f101c8154409880a128485a902b1fd207e4065424b87f2166c945806b007e074404a824b0ee609cc2ba4407895606bcac64405a0ea42d419590888807420c84d832d1c6d10065f7902087ff197486243fb86624d8a1f9cfdb065a37d21f7cdd31e920cb47a643eda0de388c196908487d312dc82043c18782406211ac585165506e60dc8235193106a656381a9145906962a681a487cb3bf477f83391b810f6e0d59277039903462b580d1282212a40bb8bca839b42d4844834b1c5104ee0e6813a87b31b7409543d79c5241d41c490b4879f38a483a832d21110ede8bc86d109f10ece02a81c103e90df62ce83d908890d6e988805501d900ce06e803286673b240b69058865f3d9c2c283331eb90bb6176801c85fb050409242ed8006003c06582670282034a001c01d0022118c00181a3009a151402885590195000e00b800308c6007417e80ca80070bb431f86f9003a000c05b42ed83460044ac6804d003a0d74001839909da1f22136d58d1e75053e0a782ef07f509ae8738114820f4e1420a407f83460044026835d02ba125c1358207003e041c8c0879f0f06189c31590e7001e0a3c06292d700fd09ae20a81a3002201340ae849704d6014ca0688610f0a43a438a868d0a1e11d4028426b82ba003c24b421586b61bb4136958d0922068c406805306fa045443087ad0ece09ac10a8361018a4dca103c011040e014400f863f114a1052103c207079e10f41f483b70f4a0bb41d942d58b5a0cbc66742b7a02a407c1968e0c82b3118c0ac813f0a92127c16a89eb138e21f432780c513d22e5c0648f0d056e49921e4c219070e44043eb43c593d6118ca2d813e8783380c1969010877340a41cdd011065640621bcc331246d0bbe0a7844705de0f5a1bbc56b2aa90dae1b590a486eb39cc73883351ced0c6e7368e71065639da183ce471c820cac72242f7a8d6549c40c4261813a0982178d12911ae08c2137c72f0469098622e8444834345047a98f5d032e0cd47a64197a516234407540d18ad6151c2c484a928d6135c2ed86d90d96061c5e080d0832709bc1b392e704324b5c1c3890f045904164dd917281a30f8c8788bf7030d007e0c98aa708824edc0178a2b15d21514068894f158a1d1c0078ab7003e0dd45e289e281a300bc22093b71456064c5538aeb01a22b143278a951502098c39d940b13c604cc0828eb6832711049db802f1456064c54a80170c9e2bac0688ac4832711049db8a2b005e2ba42a28a8104c6065c562819306ee2bac2b6826103421392130c44105e21d1c55b41a1805e2ba4220862b27f62b6a0cbd35d0881064e01780d181a22ba40cb8cd081a32ba41ab80d1156e1e4c54040d18352278c0c98ae90a8a0de4389844103422a9c0688a810ad60bdc13393fb09ca18ac56d41a18342186c54a41a18342278c0d48a810b4231020d0c44106ce09bc183817303422a04130844102e62ba41ab8ae908820c6c56d8395a7f6147c0be431b86364ffa1bdc85b0eae462c00e4345ab1a3d121a0c33d27a206b2018c31700610ad615a8f5c86673d241ac8f52856b3d341958f4883eb01040bc83e082f74234851831120f105e62a39476806300bc03e830f03ea0c541a0810b01260ad40bc817b05d22b2c018858d0bd61b4c36e86d91032015408680cd068a0ccc94582ba86672d941368332868b2c04839433394b64dbc5cc403180fa0c3c19981f5062a0d04085808f01260ad40bc817b068a00c42ba8547095a09f426c86d90d910d160708acb05d20d1408680cd06f504360868b0b162a1e9458f437ba5160e5412d9233244a0dea1cad269057a0dee15d8ac6868b038c6188655068a0bd49d885e914f50d1631288a904610cce18a809300fa212c3978b4f068a0ccc36a8657046a22f21a2c72f0d9e195c11a8704866705ec03e872f2802145c28a834501c2038c2b681790dbe49a4359857501fa0ccc19d83430e4a095c4c34345a38601f21a0c09300fa05e41618341012601f40bd856b02f24cfca27890d134e15d21a0c07d0ad605e427d851527724d22162c36704650b0e2b585eb068215da139c51704e50ad60fa807d02f2024c9fd856b25160ad418a80d2856b127c2c693fb0ad629ec56386dd0da6033415d42a98bca0aaa0fad3b700f9070e19e8331038501f6187831700f906f680d8fdd03da3e7a07fc4db0952494440a407d81fe02240bc811103ea0c54069807d001e004404780cb0b6e06f415493b909fe1b5415a85d9066244944838560856b07441e442a9811205e408881f5062a034c0078011011e024c937933f289e15d4209856081ff02240bc811103ea0c540698011011e024c065817b05d250b4284833b06860ad43a8933f0dc2166c48683bb03a203a42858627009a03fc14d827c81ff03fc15442b582f604440fa831501a605e4a16834306761424044807d001e023c04980cb277213fc36a83c903a2241c16242a989ea098401541f5888e0444044808f0126032c0bc82e9062a0f5c0fa8c31024a0ad4295800f06f60aa42b4864905861a8c27f86eb248a49bc2cd8fc11fea07441028f7a83eb0c540088acb022205e40bd82e903ea0d14062821f0a9e178c13e93bf269e14021a2c2190112023c049817902f600c41a28413277e0ccc19d87a92536136c06e83af0a010d1610c817902f6) (ReplayFast.packedGroup 6 0x4c00b803702ba0044936805f0956053c7bb802b02a2003c24b86451dd5017e1b38313074a0c4c01b815d0026006c1b3800b07d600a40c8821b0992054400b80b3002208cc5f281e70bb249b402f80cf00460e1425b83031b3e03841d6812305ce03d40b38eea80bf004405c80a4802f017c00b403788c600dc3c4807d006e01bc14b875d06da030442f8111018e067c0728513017e0614002821b0d0d02fe0e185c3029d01f601b802300220a5c1b680c129de261c08a811109460fa42ff8434806f008c03e8463006e04e41768701024a026600b814e80fb01f404c83c502b21c4c00c4099806e026400b8124813300dc25582fc80fb003c00c806f806e118a011c06f004617ec03e809907020ca418681e7192617b407f80bf298617ec64987bd01aa056207fc3a70da22bf206ac6dd02c5026601185fb03d20024628934300fa00441b0805f23ea2fa49de80c5047501f607f806f01aa092403e80230bf600440e48113068a0db4060811d0f1209ec04c8720823b035407f806f049201f41a288870d8222a41b682191a7234dc008804d0046006416c8391077d044e03780d50492072407f807d0046004439e800f2402044c08e85cb02ae05542e48138823b106c133839e822701bc06a824900fa400a07fc06f01aa092403e84ab2005035601185fb002e4d0c6498743029d005e30d801680fb01f406a8309002f005c00c40d580fa4ba4011407d8dba01f4255903080fb1b7406a806f004649e4443807c81ab01bc18c802303ba16c410c85fb0dba185411b82cf06da01f6ac68f6680df01f4187802302960354037811f0652035c07f8093114e06140898005023a049207fc0ff023f008cab180d5804601f418780d50bf612fc34740d580fa0c3c06a893d01ff008c03e830f03ba0e1c2fd8617038e22742b340d580fa0354049814701c90356011807d028607742fd85670c2d01f601185fb00fa0c5c262407d8032008c2fd8011268614d400b800f0249008e011807d1152035423680d5004601f4454835f070600dc01f831301fe0b945ec81f102b103fe011807d11520354189835f06760d9c1d686d7055a1b441c190e3006e4914216808b22d213fc24b8655069d0356011807d1152035407f87b50c36053a07fc019091a005c255800f023d0356011807d1152022413480d50032005c0cc40d5850e1ed40a7407d804607ec03e80d505da03fc04992252906053a07fc01105da1cf4ac6826d0d56032a06acc5500fb07ec03e8361006e07bc07f86dd26a2035425b86551ede3ec47fe81ed0f4d03fe10181ef00fa00dc1b081fb00460eb493d911b0dae0d041fd80ff018a19440fb420380fa0d7c189855f075907be406807d83f6008c03d80190406024c03e82170956032c0f78f82842f08641c5825701ba0bc2101c01903460044026848d2b1a0d7466087c90406005c10b42038b2e12ac1cc8c350a560d920fdc01106da03043c488ae83ef04fc0f8c4b7081904e600882ed0e7903fe033815522d20abc07f8206823f113c24b81550dba3b8a046c2650895008e06582f303e2080c0fb82e3030e1b04046802304c60b1c02f802a804700440fd840b027e00dc08f8325004502360f8820303ee0b8c0c386c1052a0bcc0468229121e039406780f5081604e207ac263058e1cc41c180f518aa0a9427b845683ef1b748188e3103ee3fc2101c1f10ba60c2c1cb82ff0c2e0d5c2fa85f904061b741f282b70cba100a1f2c46b269e15c40d683130e42053a101c1f10ba60c2c30b85f9072e0bcc171820d08d64c1c9a78789259643ccac641f184061b740f843978b9a0c2c114861701da17e4230820d056e38c483e81f707e5083636e86a507822eec10681f7065a3f2a1abc30b06ae40f436e81fa86af28fc1ab88351ff10d5e2e986170bf21b741e7846b269e4b2c16343258c560132185c49d27a90bce4c68c1a8297244c0a5893c835f17e43a8414180a20c9400f4115818204440764019803a00642138415035e045443487570e9a050402841af803a099c065414f80221cf42b14019803a18fc1ab82f304ca014c015843b10c221a48748757003206bc31383e48033068cac6935900320d9c0a742f388a618fc0298397201a10ec434875708b20074185813f05e6105222cc35700390e5e008873c8617109c1cb830b1402053a229c2e9003a109c31f8357072e1f1c02990e70875114612a80e8889f125c445444b8a821f520f7d00303de3eea224d513088b0104222444781ba08b217cc2f900a110ee9848564884310846e0416991de3cfc0b48ed687d34c3411885d724d9062e258859881ab19541f440a9a24a01da02ec35d180e215c41d87f1109e4524873862b0dda150c0c5843b091619042b48689223a155467a848527a61f0c336848301520cac271805d01aa1ddc1c741a7a532069c26d4445808e03b2221c0e109b910f680f832b202910e61b38233035a36342db44338432238c12b4427892600721f2c6ff0a62217a1a9c68b07ca0d4c19c842192d2385220ec01f084226ac0284417a0222ca480c441181da30f4095440f8e621cbc255440d8c0a3d82205d00302e2380a204d09f20ea0c4484440038006038c21684078bea467c11842778bea185c912924b038e06e2001c42308121014300806901c2024c2508d3f03ce004419484071eda)))) (q (q (ReplayFast.packedGroup 6 0x62e100820f1f4500460c5801084d709dc0084269a54a004211ac235002106e60dc801084bb0ecc00841a5834a0042068c0d1002104ee09d801082f305e400841f583ea0042125d2ab002106860d0801084930ddc008424785ee0042121c26f0021013e02780108477097400840e781ce0042112c2c3002108868a38010843b2064008421b8552004210bc273002105ce0b98010842b193c00842118aee0042103cb4f0021080e45d801083f70aac00840ef81de00420fcc5eb002107de25e801083e315ec00841ef8cde00420f4d3fb002105f60be801083cf1d2c00841e5a38600420f1c87f00210086010801083c3301400841dd8e2e00420e4c9510021070e45b801083671d1c00841ab924e00420d1c9090021067e421801083374d240084199a82200420c1d34500210606a05801082c74864008415da49600420acd1410021055e2c7801082a34814008414fa3ee00420a5d1510021050e2b580108283151c00841398ada0042092c7330021047e2508010823b127c00841198936004208ac72f0021044e2c6801082231624008410b8b0e0042084c5850021041e2c1801081ff153400840f58a920042065c01101c6023c04980e101824fec94c827701b2032c815901d1c7e403c22a901f0e5e1b442d7825b057a0e1c44486428197024c06c80e3011e03841c980cb01ab254c19382308197004404980d904ee00c490c808f253202240578c15046206b40d986170c5e164c8af84390bee16448368fdf21320ae458040c7963e098c5a481ad22bd030600880c127f6024c7a680c7240a3d4c1ad83111e91031e79880e1018e2fc440a877c818f00447288f4d056a09dc2408f608183491400893fb01260304902858706b60cba060c01101c2038c1fc80a1049608c205fc0110126023c01093fb055214b408540b9830200c40bf40b7a0220e2470140a1805e2f9200bc61d014100160088017027e127c0029508814f060c07540a5802218042a486b10c4206ea04cc6612141023692c920104b5005e00283c50c823d84008813f078a1c4c2fa917127f100160398159000a005c26540058022001409f849f204100160028073a76e0042002c13f000a01cc03ec011093e03b407581eb27f604ac038856b08d24ab403b400582b2132c002801784ce2772002c01106de04fc12e815900fa132c4f2945b13d64fec290849f0b1a15ec20f83d507a602440398549018a03a4238808d12120954a53821f0a0e32fc2f3800503a2005c7588f8306a204243e7820920510236320902c80ff1a740438fbe80fb00441ca813e80e704fc039805306dd01ce062813e80df00442a485f5251e1604329405f802215242fa837080a7004424f80ed08560aaa028c73b00210136008854711d501263e28010806f5004008402b80d64ab200ec435035500660b48420802f08649d99114802705a470a4011802600641b0801707060ca4008818d018244e402f90a68023006400b8329002600dc0ae80110346081c9d2927b009a0884121850f0db2151442c87f90eaa029c0cd401780560044026801709120074024801300a2006489c8361006e057410a81068093004c02880192272068c00b80370e2a09ac3c1401d802e004c0298051109a0a3a00cc017002600dc0ae863f00de56343c4801906fe0074147802b05f2023200cc03702ba01bcac6836d0182067c42f8519031a53bc00b8019110e01241e4406f803a005c0a780170926006431f8013006e05740088141023202da02fc2d5053d005e0098037002e22cc176800f0c7e53bc20e40278bfe008e0529172802f203401b815d001e055424b801300460bbc00b821907160c6477a8ee30cd63bc43c882110195005e007803702ba004c1778155092e12ac18c8ee2802700dc0ae8017004e01bc255805f0026123403e800f092e3b8a009c05f00261d0c03987b480bf009c04c401380be0304009824680fb009c01b815d0032003c0aa406f80de0c240138017095601f400c406f804e005c01b815d00221cf4007840f0612125c0aa8ee880bf009c00b803702ba0044ac6805f0e7a04e403f800f081e0ed202fc027006e057400b84ab04d9009e189801106be438c013801700be06b45f281e500dd029603581e080bf0304052846d21c6017a052c31321c6005ca0b806f806e00ac0658c390829009e0378017004e12ac01b815d06ce0894007807d014a04e403f83b4814b005c01384ab00de01f40078013258a0ea4052874300e60baa052c85d002e009c255803702ba0d9c1128011009a165c246849702aa00747718c250882189c596407d801e005c01b815d0642113a037c017029e009e009801700de009c062803702ba315490a80c901ca1274172406fa27201bc1a1833d043a0c4c1d58ccb0e62214c02f406fa27203149738367045a00a4264807d00bf005c32a84b7062602e401b802300fe032c7758f09041e3bda009c01706ce00dc0ae80230016004c00d819104360fac014805f00de132489c81e302a2029432a84b7062602e403f80cb1dd63b840fc8f088173181401b40a580de004c00d836700160fac0c8821b00fb0e143a4911a80df017c10d8367016608cc31381910036004c00b803702ba004402682250956053c7bb802b091a05441bd800f2952125c0d189c31dc5017e10d83670166176411981910036) (ReplayFast.packedGroup 6 0x3dc08084b3025e043c26685cd0039043e097804b003a1b4402883ef003a1b740c2813f02d210640d44101805a0a8c06a810900ca189c00080a309fe3e4c368801c80cb189c000807317ca0fe41fa9173002e028c004807509de09e40c2817f062a019206bc13f0c6a0a9a06ac2a317ca1d4406a40d18c5a007c06885c70c59035606b80d504f5035e222927681ab0a8c31240d38da20122068c19520dd02e61f680b91c3e0c4471040cd8ff619dc07540bfa11641dc1968e2a81730fb419c836920d502ce33583c68147050c0a0810e813f303c811405982860162049c6dd0225023e0f7809b01d500560a48015017101160398045006245cc0508093011d0116018814300b20112049c145006201d40108093008b19ec8b9859b0142074402280e5035a10cc33a4093a2e60284404408f811e00c401080b900f245cc3018065008608c2047c149017201e4a76408980f2008401880b9030a0c541fb801580120054039813680f3008401880b9030a01e41eb8121024e0344069802f030209ca03cc74501a22ca2032c1d9026e050c07b84fc80af205c0ad83e101ee05e2018c031004204ec00e403180e6008400e917f0062061c3a2804b265e43cc2cd81cd004206140c380f304620fec0ea81472236034c2628acb1b3e0b72018c073004200748bf81eb050a00c4083818100ae0f6c0e6898f07ba011c9368be5233218ec0728a130c3e0cc412c867480af0a140a0886b22fe189c1188825008e02cc2ed837d00ae02e426684d101460cdc3d440578c4e08c40598177116a3ef40698272806300c4010801d050a06641ed800d0012263c187815a8063008400e8285030604e428e917f03d6189c11883fb01be209402380b30bb644940bc810122be05dc03c82d30dbd0086044809300b214740a183f7018e00c4010805704f6079c09081f480af022401880930042031c02c814307ee14740479299287a0a1a018c0930062019402b8539018e022402c814307ee0a0c0c4908480cb031c0898065012605741b790a080cb031c044809300b2050c1fb80bf0062015c29c805903460224032928706f2031c049814307ee031410c87a904f5019602c8139224a068c063803100ae14e42908093011e0b240d881d106de06d202bc065018e03a402b80d70112024c02c814307ee04e4289851d0346027c05f814f0a52034c2c840bfa16e428419a908a813f019406380e900ae035c0898089012601640a183f70272144c28e80310c16058c36886d7054614a40e4821d01a620540ba859115960774313809f14f6098c2f38ac6813f290c1b784b880cb031c074805701ae027c06781130112024c02c814307ee04e4047821b06b6068c0a782a300ca036420480bf0b2229ec565902d0c560a2205fc143058a034a032c3b900ca19c41aa40658b2229ec1b780cd2155015e02c8089018e03a406d85e30226024c0a18031011e03540fd821b042a1c1c03281c1048e02fc36b805714f6268c12982e7019a06d41828201205104060e0817881ab022404980590a3a097406380e901b6178c0a183f7006203541c3889d04d209ea06ac0890126016428e825d018e03a406d814307ee035401792d70c4a09ea06ac09300b2031c044814307ee023c13d826b01b20af419388de818f0164083803101aa031c2e781c70dc5031e0498059020e047404780d5253209ac06c903100620eb407180e10a3a185c2d385a50bf617dc37180c70eba073ca0486a0818f00bc09c825b018e14b428140c780ba164456580c715860654315908080bb099c1328b0715fe28d402e8b0481ab00c402c8107075a038c04780e1023a02240a181390a46148428f851d01aa02848b8810102a21ef40c593cf044e088c2ba8bff071a540a0c5c9a3005e01cc509836701a629ea0a8c11d014204b4221410180624aca06ac03100b2041c0478093023a02240a183f701aa0ee41f185db0dd1035602c810701c6024c08e808902860fdc16080ab880a199c85e4059812602240f48059015645e421183f90183028417a40ab80b207a404980ab01d24c8c06a80770126030206ad24500b102ae0498059011e022405980aa818302843a840ab87ee22d411240598062058c04981e902a2038c07080ab2032398c060826b00b103060c583b88157054406081e90062024c06a8101072602aa080c10120ae2fc433390588157024c0f4815101c602ac0c5cbf1058102ae06a80ab011e07a40a8803114f6062c13681bf04dd035604980ab02a2038c0f4808f01b20352055c2a1012600c40f48055020206040554101a006413c823832b20ae09ac06c80cba0b6197482c40ab812607a402a80ab0772032c839866720ea1984050810120ee04548b840cb8182024c0f4805501560ee41c9815101c60c1c0658ac3032a115458f84052936062a065c09301560a540f480550772054407080cb06350a5685b832b2115032e3308481210d02ae04981e900aa054407180e10182032c13583b1015603641c980c7032a2c74144825b24f208c20a8c1e901260544143428fa09e41441889046850f0d6c13d811302ba0dbc06c8401213d09f680c90210622404213dc27b20de41ac19a907284f709ec842832b213909ee1888359210d09de7d083111f3909ce2f88aca84df013470c84ad0ae909b60a08093024e544413e85250ae9)) (q (ReplayFast.packedGroup 6 0xc005800901c20034195843d0cc2420a006c0792199002e84a909b0cc2407a001c00b0062002408e80030142081c8b8400b80120384006800b023e09aa006c627006212d400a80431c9639f483f809708aa00d42e283d10159002e313805c8013005408e811f01ca0074004800b0782075c008802c801700c400a811d023e00640ff87650b4a252400b4009803a00242e885d705e9002600e8031023a047c02583e300160024a2482172a761b5c17a4009802a047c08e83e3001202bc0258031002e061c097800d061e015a006c11d023e012c018801507c60024057800d002e054c097401d802a0394018811d023e009c4a6826b018e001400e802300960f8c00480af002e0b340b04023823a25340188141023e0f748928c99120a04e40c78022803b009c08f826b003900c608f803104d6047401e811f01b200c201ec031008e0174018811f023a00fc1ef801500ea00b401080050dba00b4065803d1ebe19747b0403d82da022432e840d007a3b2a044c16706663c0c01ec03d01e6039c8e040758062047c08e803f07be0f0436e802120060014033c0211e62059c0b68ee91d62019c01e91fb034a470202ed03107fe4302023c015248a4bac07240318062011c01382f48063011c08f811d007e0f7c202803107720ad400280ab05ea0136026802f0179013609282150ca9011e08e80a10032047c08e803f07be011c008804d01124332026c11f023a00fc1ef8043002202840238019087a198402e4047823a00bc9364043823e0bd4021800307ad010e333811f004e0e6a01fc03f224a010c023804d0b36047c03a90cd2196184400c8089838a42540708079890239f203ac03f224a010c023804d0b36047c03a8661207a184400c843c80eb00fc8928043008e01342cd811f219e184400c805da1060cac84d404d809a19643339040809b433432e9038808f005460a4043807e449400a811d023e004460a82f4807f00fc08a801502721c9419e83310bb100fe013803f1932047408f8115001e090c0d593a5038e007401082b5000a007c058862d032a41aa01fc139002a047408f91a100aa1d141f0800b001246ac057926f007e08d40dc80c7056604ba01fc11f023a0f84006859f001e12ca01bc2072249009e00a811f004d008e25680d48033005408f8022802f050c0a084a901a9005608f80e3008e00540a18107002e559c0eb4017802a041c00b4015802a04240a080ff008e038c08e811f0032075c8bb92f90b6a09e200cc109002f011c071811f1c6242f41c4907c802b006408e930b01c6005c023811f002a0f04016c3cf0cba02fa00ac21704c2169408e930b01c6005c04e8047023e130c1fa8075289e1b441eb803f005a00dc09f8079002900de0718088805b047c0718047005a00fc0c280050cba1d6200cc0e3023e010c08886dd006e4be40c28019000900de071804d00ba010c06b8111006e011c08f83c1079e197408f80e3008e047436e818700a20a8c07b80bf224e02f409f81d5023a02f409f84b30b46048405d827281af010c06b804701c6047c0cd83ef0dba4be40c285bd0009035e021804701c6047cab383ee817b0474022c0730c5a18ac1404043808a001402e804d008e038c08f83d7007e0074021928924fa022632e82a68087011c071801d023a03dc25484f1025e010c0398130808b0174026804701c6047408f801d011212a42788185002b0c5400a80448113011c071801d023a047c944808880bb047408f80110221013608f80d50002189c08f80d506920cfc02380e301be044401b805d003a327433d82570caa037c19f8349023e19ec12b8051066e0634071811d0b6202f4117807501ae06146f28bcb009a076202ec111023e0354028803705460d341a4818f031a0cfc02380e301be047436e86d7030e1354021819d026216d423f83c124f2095c106805d14f5035611a8110808f4c0c08f811d262203ec412859d04c2166c02380e301aa0f6c33380e3023e047498180fb262220942ce8261018e001406f8e271b0a39dc8438f5d1b0e05ac76384d1090204e489290b681f720942ce8261053645fc9888b29028606642548235066e0d2411740d5a0520f0c70181410696342c68684172032050c2778104818f047408f8030816f04f451640b1853a06a2051c0730351006e00d80b101cd01962ea823f14e900fe05b9028805b374c7ae83891e9100461518627005a03540848065002200fc05180c70dba00c416683da818f0a8c97080d50c4e0004083803f002e08d400880fb014612cc016810900ca061c26680c6814703543138001007e00b4151810900ca028c7c980c78c4a007201fc6270002035400880fb005a0a8c084806500e62f9402880e3018e03845f880672502028c910810104be0b5c01f81cb01b2510c15a86e5099646642f4410181aa00440638627000203ec940802d0546042403282491ad503ee083801b01f6512411a4011805a0a8c06a810900ca0454a51807317ca014408080c717e204fc00881270c4a043a093c1150fc24ee4221839c8023035408080c7027e2fc4071802d0546042403281152946189c000807317ca0144093810f014600449104127807a042436e86d7233e0c740d38132821f0ad41dc81a9053a421c330908a820300b415180d5021201940838627000201cc9708017046a) (q (ReplayFast.packedGroup 6 0x1da014c1f9070e0c2401485e9059601cc099403d8226005c00284290146189c37282a30d0253444d6801f05020b9c253816d0455001e00e8017000a016c02b8003007a096c06e811300864d3c0c981550da610343578663000d010e36989a2807b007400b80050006022c2d8805b0082015c18082db24d206d420686631f0640a4104803c803b000c04585b1043e0a2c02d83d50082015c07a82bf00ba010c00e838704ea00a402f85fd037645c435f843f08e203741bc8e5524d208140db405f80b6087c1458387005203d402083d5002e000c04585b100ba0f4c02b85e90c0243dc05282371caa030c102820100be0b4482b401d81ea010402d821f07aa0a2c001808b0b620afc02e92872466085402b801d00520314228401d802e05540028041238e0074051405d828612c4a3384e90091010e10f828b00b60f5400b800500ae000c021815512320e1c014805d03a61ac4168807f2052199434d405d80b6087c1458017008605541c3802900ae17a2014c029197e4d3a021c05d002e000c04585b1043e0a2c02d8005042a010402b85e700e606a402180dd04a609540f091c7269e09c44874043802e001410a805b008201742f3807303520f5415f83d300ae08e400183cd00c60e1c1288061269e031401792d70096189c2f0806b00ce010c1c7847b0fca1e8c034406780ce406a035cee7013e0042034c8c303b6396a033cfb71dca07f4008406380b6005c04585b1043e0a2c1e9805f23a101867c185d5184611ec0de81f31f6d017e0019287049a09d417081f900620b2a02ec05b07aa0afc00180f50bfa06ec8b8843f018a11c202dc04100ae000c217800880af000c02b80598856002202bc05900ae016c12d82bd0bf60e1c122405b81ba013202cc5cd25a1015e15f805e80ab0864894825b0662111a026c1f10441010600480c500820024062811903e2052a025c0f5037618c40784041937e01ac01fc41f0082005c04a402d886202e2010c57d0c75005e0c08003004200240f7803f01d6044c0478017025607ac33c8071004a012c0168315061e1b4c0268533028a0842026c0030042005c095803f062a4d3c00480eb03d601c4187810303de012c61e804d089a3a1c334820a809b0604001811305462b2c01f830f062a0084075800903de005c0f5812b0cf2012c01682e90219012e0048003002e008404780eb03d601c40fc8113007e0704023c6d90439010e03180611db900fe0b98008807b4144827847920b500ee001814e802b0054024403984ce2cea00bc0170006024c0b940378402019a01ac00303f100b600180ff0186067c0164031852604ca016c97324b100460088ac70af200b449b80831771004609e8241144626dc49b801e801b003475c81711d2500360b5816f1e790026001800d00220d6c0a0810b027200244cc804107c6005c0544011801200449458017001a000c018829b006a42140599018806b005c001800900224a2c01880dd06ea003414d803508f6427201ac003066a4084333909e8063005c001800d0012010410d81a102260044945802100a2001403980b1210a40643359086805b273c05b8a52803b000c15d836b0cd6179a00bc26b0012004400b89190012008400280110ff6000c08980510da21b74206801d00e606a47a984791e99007600480110ff6000c1b586630bcd005e00680090426205400b851d24a2000c36b8112802f003400481e910290056254952e802300240068143002207a402a401180060562004c00301d60034001844501da004400481eb253211240fc81130dba1b5c1b19251000a16ac1a94011828203d4988400d8006003408981f9002202e407580ed019a00240a180f50da21b7427e85ab030d00460018113001a005406e81fb0022005c13e84090cd2101c2004017800606bc00640158006003400b924500290036001827b002e00348108e73213a4c8c04c400d800604ac00b800d005a037408981fb003900b673b83591cd9005e00180170225007600880b2802f005c001827b2a12002407f814101ea00740108005000601440684017803a491400b40278006044a00bc027002e11ec8354017800609f4016919f004e005c02d831104ee07b401c81130dae1b4436e817b211e0214147402d804e033c2fc85f5068d009e0018027005a17e42fa908509024282016c027000640848378017233e3e840168afb210900b601392450039009e001801d04f60fe40019021213a17fc04c402382da3d4a00ec0cf003900660018092802f000c00b8981002e00641ac80230cf63f9a011c0cf002e491400ec00301d5006600b867b1fad005e001827b0172008400c80171fad006600c80030172008413d8311002e3f6a00cc0030172008413d8fe1002f17ec97186170076305200ace6d1ce20c44739400da0520d64808400b81ea45745fb80f300490026001810b0286065a001c0310282005408f8009000607fc99f8059028612a490e8bf705c9000e004811d000620545f882f50006047c08e800900820f8c01b80308007002408e811f0006004401080050016101417a804d0569002e001811f001a09ac005400d801200840708031023e01a436b8095122e136a005c0310012000c00586dd00420014070825b040e1b5c26d89190c51002e08384a917ea0eda001c00300ba047408f80d9023e) (ReplayFast.packedGroup 6 0xb800500e6000c0f280010076002c0048017224e001c265400b8012000400b8003051a006c005823d213d00260078001002e000c004800502261b74205800d086e004433183ca8023005c002800f001a004a004c03b0006003c07680010012005c0028011028608ec0cf8159040604ac33c828d0036119c4f640118006003c07581eb24b2166c2d2807700fa008400e400f8012070c00b8009001e1094005800303e210ac000807302fa0a32007c02f0022003c004808b07fa16942cd800303e200fc0128076802300240e18015000600240cf851b0a32005c11d813f001e050c10183f102b2022c000862d051a007c2658077262e00442ea82e904521efc0748373019e23d40f28a33126e2b3200ac017001208ec00181430406067c000803b051a132c03b93cf036a00542ea400f8032003c0058479001619ac8164019801e002c32f908a801f002c007901b0cc6424a007c00b08f242da000c003005600b417d80090046009c048808b005a3cc4014800f0032189c0008017000610ac212800b000a1b4401980dd00a620cc039805101421b7436b81c900621ec40aa80368067096c09682bc80630af41279317026a0c8c3318e9a804700b4015800f0046000c0758dd11bae37545938b42805b000c0f2802b0032474c7ae402b9e6200ac335800a8057003c0118003005600c46e88081005900ae001802b014d00c63358f30805b00a4007920104b6023400c80dd03f60282014c019001200a40188033084a00b401a8f36805b00640048029004e00cc3688017000a000c0fc808b232610ac016800f00722464403815502a6092c074827504520b7c19883811a364ff41918e948073005c00c8009005200cc0028425001600c401680378cc6103201ac00b08f23cb2019c0030032048c018c0092456068c0f180a08053008c00c800301d6374401480711b9e11e46eb928f03d500b6001811303ca1b7432a81228053000c075932d01d900760018410801f000c00481430406056411d8019002e003c01480eb003a0ac409740298012000c0fc81130052109406940298012003c00c823b014248ac0018122801f00640018009033e152c11d8029001e528a014c009003200a400e823b0142022c00180910826053469f80f9002e050c10181592382086408981f904b2015419893b11202012421281228053000c0898019033e2434a5386d10245008e0148022804b05f431d4023805a008c001807b01da03ac04d80190012005c0f5812b0cf201c42348c3d0bae03bc01280db027e085408d915b00620c640b44031870e211a016c07b003200a400180ed001207ac09586792402175c07740298046005c001800502261b740b4402380f6006400ec00301d603b42d580090226007411d8159030e30f41ec401d800607e408980eb01da01b42d5800928ae11a461e8047030d006679880190cd23d7a00cc0031ea5005604392691219003600180eb006603b2005c003001a3bfc001803d00163d4c0b39050801b002c01e8003001a005400c9050802b0024048808b002e000c8ff8143040609fc00a400d801a010a00cc00300463b12008c0031806000c04f820f1851002e00180111f4200dc00c81eb05d2005c039801d04620fec06e81f9009200b410a915f17fa086412b863d010e0dac005831f1e5e00a4590402d800600640f58011003a08c406e8045001210bc32a802c803b00bc0088009000600640f5842f0bae00c406e80c524da0074016c02d00c900c601386d9003200dc0088035000600c410c81288063140433f80491026000c004842f14be175c0ab802f00e607ac013803d001a010400b822d06620e8c1b38031256a266c936836b0016048a018c01700062dfc018800709960ef47494011808a00dc0048003003207ac013808b14be10bc174800d00824d3c4ba83af0bbe0a440d28157005e0134025890f07420c240fc86270006055c01e80170092136401c81550996004476a404d800603140fc84d916fd012e9a782910bbe0a640018571035a17041198655022e16dc30483bb0059011608a80268087000c71140418012000c0c8818f05162f6a006c003001a01ec00c81ea8073087463f800707cd003600b80050072000c0208171001a3b52020c00300723bc4006c07b000603ac07685ab001900e601c803d802e001201cc00302ca3d4a01bc6d3004d00b6004800301d610ac07480430012000c07587bd0856030200ec00303f20024075808b04b648bc043802d085e007403b402da402013c27e401d84b6009c2eb82a301424b8400e8d3e805320bc18c877f036600e200dc02f0089001e00380410012046401681eb0ba2184c062804a8017028c4f24007802e00a400480410006002c21783d507a6297c00380f5000a006c08581f70346048c03b846901d2201c158834f02be1cdc765401b8186006c064400b80120164001804d002e0164001802901ea037408581f90226304c1148e550116001405a803d1232002c36b86dd006e1e1c00f403d802e001c02c800300de03d40858139000a00643144029828607a200ec25b070e077a003c0090476016c0018007003a0f4c10a83c300ae00a401e80768053016c0f48521002e000c0fc801d043e0a2c1e9821500ae00a40aa831904e203f44ba85e9197e093c074804388d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34696 : (runProg 6 (evenMask 217) (s34696,get4 s34696 0) p34696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h72 h79 h80 h84 h86 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7635 u88 88),(R u1 Z3 1)⟩,⟨Z1000,Z4985,Z1000,Z1000⟩,⟨Z1819,(R Z6054 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6819 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4080,Z7759,(R Z164 u8 8)⟩,⟨Z1322,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1322,Z1322⟩,⟨(R u39 Z1996 39),Z6284,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R Z7169 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z465,(R (R Z4231 u15 15) u79 79),Z465,Z465⟩,⟨(R Z1438 u60 60),(R Z5333 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2240 u108 108),(R Z6456 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,(R (R Z7377 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4551,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z5658,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6622,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3434,(R Z7501 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R (R Z7660 u44 44) u88 88) u108 108),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5060 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6106,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,(R (R Z7799 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1348,(R (R Z5236 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u72 Z2074 72),(R Z6326 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2997,(R Z7203 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z498,(R Z4270 u84 84),Z498,Z498⟩,⟨(R u29 Z1471 29),(R Z5367 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R (R (R Z7416 u44 44) u80 80) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z719 u80 80),Z4619,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1639,Z5741,Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R (R Z7539 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R (R Z7684 u64 64) u88 88),(R u65 Z65 65)⟩,⟨Z1155,(R Z5083 u84 84),Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6994 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z4170,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1381,(R (R Z5258 u15 15) u79 79),Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6368,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3038,Z7253,Z3038,Z3038⟩⟩,⟨⟨(R Z533 u15 15),Z4420,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6540,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7440 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6772 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z7574 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u1 Z103 1)⟩,⟨Z1206,Z5148,Z1206,Z1206⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u56 Z2847 56),(R Z7110 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4206 u15 15) u79 79),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1409,(R (R Z5283 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨(R u124 Z3100 124),Z7328,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z567,Z4496,Z567,Z567⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5599,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6584,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3355,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z982,(R (R Z4928 u15 15) u79 79),Z982,Z982⟩,⟨Z1760,(R (R Z6002 u44 44) u108 108),Z1760,Z1760⟩,⟨Z2575,Z6795,Z2575,Z2575⟩,⟨Z3645,(R (R Z7605 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7639 u88 88),(R u65 Z19 65)⟩,⟨Z1004,Z5000,Z1004,Z1004⟩,⟨Z1825,Z6066,Z1825,Z1825⟩,⟨Z2626,(R Z6826 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z172 72),Z4098,(R (R Z7777 u44 44) u108 108),(R u72 Z172 72)⟩,⟨Z1328,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1328,Z1328⟩,⟨(R u39 Z2032 39),(R Z6298 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2973 124),(R (R Z7181 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z475,(R (R Z4236 u15 15) u79 79),Z475,Z475⟩,⟨(R u124 Z1443 124),(R Z5340 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),(R Z6464 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z7384,Z3205,Z3205⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u93 Z1592 93),Z5673,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6634 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3456,(R Z7508 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R (R (R Z7667 u44 44) u88 88) u108 108),(R u1 Z36 1)⟩,⟨(R u86 Z1140 86),(R (R Z5064 u15 15) u79 79),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1857,Z6120,Z1857,Z1857⟩,⟨(R u56 Z2736 56),(R (R Z6864 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z256,Z4146,Z7803,Z256⟩,⟨Z1354,(R (R Z5241 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R Z6336 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),(R (R Z7220 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z502,(R Z4292 u84 84),Z502,Z502⟩,⟨(R u29 Z1475 29),(R Z5376 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3291 124),(R (R Z7422 u64 64) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z789,Z4655,Z789,Z789⟩,⟨(R Z1655 u80 80),Z5752,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3547,Z7552,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7693,(R u65 Z69 65)⟩,⟨Z1171,Z5116,Z1171,Z1171⟩,⟨Z1928,Z6164,Z1928,Z1928⟩,⟨(R u39 Z2807 39),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z291,Z4184,Z7833,Z291⟩,⟨Z1385,(R (R Z5263 u15 15) u79 79),Z1385,Z1385⟩,⟨(R Z2162 u44 44),Z6380,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3051,(R (R Z7273 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z547,Z4435,Z547,Z547⟩,⟨(R u93 Z1496 93),Z5535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6546,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R (R (R Z7446 u44 44) u80 80) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z908 u22 22),Z4907,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1730,Z5980,Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R Z6780 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,Z7578,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7729 u64 64),(R u65 Z117 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5160,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1969,Z6238,Z1969,Z1969⟩,⟨(R u56 Z2856 56),(R Z7116 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z4210 u15 15) u79 79),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1413,(R (R Z5296 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2210 u44 44),Z6428,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z573,Z4514,Z573,Z573⟩,⟨(R u93 Z1532 93),Z5608,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6596,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3370,(R Z7475 u80 80),Z3370,Z3370⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4935 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6803,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3656,(R (R Z7613 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R (R Z7645 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z1008,Z5022,Z1008,Z1008⟩,⟨Z1834,(R (R Z6076 u44 44) u108 108),Z1834,Z1834⟩,⟨(R Z2652 u60 60),Z6830,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z180 72),Z4116,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u72 Z180 72)⟩,⟨Z1335,(R (R Z5225 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6306 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2983 124),(R Z7191 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z486,(R (R Z4250 u15 15) u79 79),Z486,Z486⟩,⟨Z1451,(R Z5345 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R Z6472 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z7399 u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4596,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1620,Z5718,Z1620,Z1620⟩,⟨(R u49 Z2490 49),(R (R Z6642 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3472,(R (R Z7515 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R (R u86 Z1144 86) u88 88),(R (R Z5071 u15 15) u79 79),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨(R Z1866 u108 108),Z6130,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u86 Z2770 86),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u72 Z275 72),Z4152,(R Z7811 u64 64),(R u72 Z275 72)⟩,⟨Z1358,(R (R Z5247 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3029 124),(R (R (R Z7231 u44 44) u88 88) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z507,(R Z4310 u84 84),Z507,Z507⟩,⟨(R u93 Z1484 93),(R Z5385 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z4668,(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z6710 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R Z7563 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R (R Z7705 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1192,Z5129,Z1192,Z1192⟩,⟨Z1937,(R Z6186 u88 88),Z1937,Z1937⟩,⟨(R Z2835 u120 120),(R (R (R Z7075 u44 44) u80 80) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1394,(R (R Z5270 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2180,(R Z6402 u88 88),Z2180,Z2180⟩,⟨(R u124 Z3083 124),(R (R Z7295 u80 80) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4450,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1500,Z5554,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,(R (R Z7460 u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z933 u84 84),Z4916,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z6785 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R Z7747 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5185,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z6258,Z1974,Z1974⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7138 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4215 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R (R Z5302 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7345,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z582,Z4526,Z582,Z582⟩,⟨(R u93 Z1536 93),Z5619,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6602 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3376,(R Z7489 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z992,(R Z4946 u84 84),Z992,Z992⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z6808,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R (R Z7653 u44 44) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z5049,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R Z1844 u44 44),Z6088,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2687 49),Z6834,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z218,(R (R Z4124 u15 15) u79 79),Z7792,Z218⟩,⟨Z1344,(R (R Z5230 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u56 Z2047 56),(R Z6318 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2987 124),(R Z7197 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z492,(R Z4260 u84 84),Z492,Z492⟩,⟨(R Z1460 u84 84),(R Z5354 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),(R Z6486 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7408 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z695,Z4603,Z695,Z695⟩,⟨(R Z1629 u64 64),Z5732,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R (R Z7524 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R (R Z7677 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1148,(R Z5077 u84 84),Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z6138,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u86 Z2780 86),(R Z6936 u80 80),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u86 Z283 86),Z4163,(R (R Z7820 u44 44) u108 108),(R u86 Z283 86)⟩,⟨Z1369,(R (R Z5252 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨(R u124 Z3033 124),Z7240,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,Z4382,Z511,Z511⟩,⟨(R u93 Z1488 93),(R Z5403 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),(R Z6532 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,(R (R Z7431 u80 80) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5841,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z6757 u44 44) u108 108),Z2522,Z2522⟩,⟨Z3581,(R Z7570 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R (R Z7713 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z5141,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z6202,Z1946,Z1946⟩,⟨(R u56 Z2841 56),Z7091,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4201 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1403,(R (R Z5276 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z6410,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z7306 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4480,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1506 29),Z5580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3341,(R Z7464 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z960,(R (R Z4924 u15 15) u79 79),Z960,Z960⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6790 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7593,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z4058 u84 84),(R (R Z7751 u44 44) u108 108),Z139⟩,⟨Z1304,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1304,Z1304⟩,⟨(R u39 Z1983 39),(R (R Z6268 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4226 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z5327 u84 84),Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R Z6446 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3158,(R Z7352 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z599,Z4534,Z599,Z599⟩,⟨(R u29 Z1557 29),Z5646,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u44 44),Z6614,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩,⟨⟨Z996,Z4973,Z996,Z996⟩,⟨(R Z1814 u103 103),(R Z6042 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6813,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,(R Z7626 u64 64),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R (R (R Z7636 u44 44) u88 88) u108 108),(R u1 Z11 1)⟩,⟨Z1001,Z4986,Z1001,Z1001⟩,⟨Z1821,(R Z6056 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z165,Z4087,(R Z7765 u64 64),Z165⟩,⟨Z1323,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1323,Z1323⟩,⟨(R u39 Z1998 39),Z6288,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2952,Z7175,Z2952,Z2952⟩⟩,⟨⟨Z466,(R (R Z4232 u15 15) u79 79),Z466,Z466⟩,⟨(R Z1439 u60 60),(R Z5335 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2241,(R Z6458 u88 88),Z2241,Z2241⟩,⟨Z3195,(R (R Z7378 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z615 u108 108),Z4556,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1581 93),Z5667,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R (R Z6629 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3451,(R (R (R Z7505 u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7661 u88 88),(R u65 Z32 65)⟩,⟨(R u86 Z1128 86),(R (R Z5061 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1851,(R Z6112 u80 80),Z1851,Z1851⟩,⟨(R u113 Z2726 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R (R Z7800 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1349,(R (R Z5237 u15 15) u79 79),Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6328 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2999,(R (R Z7208 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z499,(R Z4277 u84 84),Z499,Z499⟩,⟨(R u29 Z1472 29),(R Z5368 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z6502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R Z7417 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z720 u80 80),Z4620,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1645,Z5742,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R (R Z7546 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,Z7688,(R u65 Z66 65)⟩,⟨Z1158,Z5104,Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z6148,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),Z6997,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z288 72),Z4172,(R (R Z7828 u44 44) u108 108),(R u72 Z288 72)⟩,⟨Z1382,(R (R Z5259 u15 15) u79 79),Z1382,Z1382⟩,⟨(R Z2159 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3042,(R (R Z7258 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨(R u93 Z1493 93),Z5526,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R (R Z6541 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R Z7441 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6775,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3595,(R Z7575 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7718,(R u1 Z104 1)⟩,⟨(R u56 Z1208 56),Z5155,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1963,Z6218,Z1963,Z1963⟩,⟨(R u56 Z2850 56),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4207 u15 15) u79 79),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1410,(R (R Z5284 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2203,(R (R Z6422 u44 44) u108 108),Z2203,Z2203⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7332 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z568,Z4507,Z568,Z568⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z6586,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R (R Z7471 u44 44) u80 80) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4930 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R (R Z6003 u44 44) u108 108),Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,Z7606,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R Z7641 u88 88),(R u65 Z20 65)⟩,⟨Z1005,Z5005,Z1005,Z1005⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨Z2628,(R Z6827 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z174 72),Z4102,(R (R Z7778 u44 44) u108 108),(R u72 Z174 72)⟩,⟨Z1330,(R (R Z5222 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6300 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2975 124),(R Z7187 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z476,(R (R Z4246 u15 15) u79 79),Z476,Z476⟩,⟨Z1445,(R Z5341 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R (R (R Z6466 u44 44) u88 88) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3206,(R Z7391 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4587,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5675,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),(R (R Z6636 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3458,(R Z7509 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R (R (R Z7668 u44 44) u88 88) u108 108),(R u1 Z37 1)⟩,⟨(R u86 Z1141 86),(R (R Z5066 u15 15) u79 79),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1860,(R Z6122 u88 88),Z1860,Z1860⟩,⟨(R u56 Z2748 56),(R (R Z6865 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4147,Z7804,(R (R Z268 u8 8) u22 22)⟩,⟨Z1355,(R (R Z5242 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3021 u60 60),Z7225,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z503,(R Z4294 u84 84),Z503,Z503⟩,⟨(R u29 Z1476 29),(R Z5380 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z6512,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R (R Z7423 u80 80) u88 88),Z3293,Z3293⟩⟩,⟨⟨Z790,Z4656,Z790,Z790⟩,⟨(R (R Z1656 u80 80) u88 88),Z5754,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z7553,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7696 u64 64),(R u65 Z70 65)⟩,⟨Z1173,Z5121,Z1173,Z1173⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨Z2828,(R Z7026 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u86 Z292 86),Z4187,(R Z7836 u64 64),(R u86 Z292 86)⟩,⟨Z1388,(R (R Z5266 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2170,Z6386,Z2170,Z2170⟩,⟨(R u124 Z3079 124),(R (R Z7274 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z548,Z4436,Z548,Z548⟩,⟨(R u93 Z1497 93),Z5537,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6548,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R Z7448 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u86 Z926 86),Z4910,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1734,(R Z5982 u88 88),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R (R Z6781 u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,Z7579,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R (R Z7734 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1254,Z5163,Z1254,Z1254⟩,⟨Z1971,Z6242,Z1971,Z1971⟩,⟨(R u56 Z2859 56),(R (R Z7117 u64 64) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4211 u15 15) u79 79),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1414,(R (R Z5297 u15 15) u79 79),Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6432,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3105,(R Z7339 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z576,Z4518,Z576,Z576⟩,⟨(R u93 Z1533 93),Z5611,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z6598 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,(R (R Z7478 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z988,(R (R Z4936 u15 15) u79 79),Z988,Z988⟩,⟨(R u39 Z1770 39),Z6012,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),(R Z6805 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3671,(R (R Z7614 u44 44) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7648 u88 88),(R u65 Z24 65)⟩,⟨Z1009,Z5027,Z1009,Z1009⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨(R u124 Z2662 124),Z6831,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z185 72),Z4120,Z7783,(R u72 Z185 72)⟩,⟨Z1336,(R (R Z5226 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2041,(R Z6310 u80 80),Z2041,Z2041⟩,⟨(R u124 Z2984 124),(R Z7194 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z488,(R (R Z4251 u15 15) u79 79),Z488,Z488⟩,⟨(R u124 Z1452 124),(R Z5347 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R Z6476 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7400 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z671,Z4599,Z671,Z671⟩,⟨Z1623,Z5719,Z1623,Z1623⟩,⟨(R u49 Z2493 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,Z7516,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7673 u88 88),(R u1 Z41 1)⟩,⟨(R (R u86 Z1145 86) u88 88),(R (R Z5072 u15 15) u79 79),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1867,Z6132,Z1867,Z1867⟩,⟨Z2777,Z6869,Z2777,Z2777⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z4155,(R Z7814 u64 64),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1359,(R (R Z5248 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2133,Z6352,Z2133,Z2133⟩,⟨(R u124 Z3030 124),(R Z7232 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z508,(R Z4312 u84 84),Z508,Z508⟩,⟨(R u93 Z1485 93),(R Z5388 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R (R Z7428 u80 80) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z4670,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7567 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,Z7706,(R u1 Z90 1)⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨Z1940,Z6190,Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7083 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4198 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1395,(R (R Z5271 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2182,(R Z6404 u88 88),Z2182,Z2182⟩,⟨(R u124 Z3085 124),(R Z7296 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4452,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1501 29),Z5558,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6570,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z936,Z4919,Z936,Z936⟩,⟨Z1749,Z5990,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7583,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4054 u15 15) u79 79),(R (R Z7748 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5186,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z6260,Z1975,Z1975⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7145 u44 44) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4216 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R (R Z5305 u15 15) u79 79),Z1419,Z1419⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7346 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z588 u44 44),Z4527,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨Z2435,(R (R Z6604 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨Z993,(R Z4947 u84 84),Z993,Z993⟩,⟨Z1800,Z6032,Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6810,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3677,Z7618,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7654 u88 88),(R u65 Z28 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z5050,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1845,Z6094,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z6835,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u84 84),(R Z7793 u64 64),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z5233 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2067,(R (R (R Z6321 u44 44) u80 80) u108 108),Z2067,Z2067⟩,⟨(R u124 Z2988 124),(R Z7198 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z495,(R Z4262 u84 84),Z495,Z495⟩,⟨(R u29 Z1468 29),(R Z5358 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z7410 u64 64) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z696,Z4604,Z696,Z696⟩,⟨(R Z1630 u64 64),Z5733,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7527,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7678 u88 88),(R u65 Z62 65)⟩,⟨Z1149,(R Z5078 u84 84),Z1149,Z1149⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6140,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2781 u120 120),(R Z6938 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4164,(R (R Z7821 u44 44) u108 108),(R u72 Z284 72)⟩,⟨Z1370,(R (R Z5253 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2146,Z6360,Z2146,Z2146⟩,⟨(R u124 Z3034 124),(R (R Z7241 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u93 Z1489 93),(R Z5407 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3309 124),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4687,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5923,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6761,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,(R (R (R Z7571 u44 44) u88 88) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7714 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z5142,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,(R (R Z6206 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u56 Z2843 56),(R Z7095 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4202 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1406,(R (R Z5278 u15 15) u79 79),Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z6412,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7308 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4488,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1507 29),Z5588,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2381,(R (R Z6576 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3351,(R (R Z7467 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z962,(R (R Z4925 u15 15) u79 79),Z962,Z962⟩,⟨Z1756,Z5998,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,(R (R Z7598 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4070,(R (R Z7752 u44 44) u108 108),Z141⟩,⟨Z1307,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z6270,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2928 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4227 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,(R Z5328 u84 84),Z1427,Z1427⟩,⟨(R Z2237 u108 108),(R Z6450 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3179 u64 64),(R (R Z7355 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u29 Z1564 29),Z5653,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6616,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3417,Z7497,Z3417,Z3417⟩⟩,⟨⟨Z997,Z4974,Z997,Z997⟩,⟨Z1815,Z6046,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6815,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3688,Z7628,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7637 u88 88),(R u1 Z12 1)⟩,⟨Z1002,Z4989,Z1002,Z1002⟩,⟨Z1822,Z6060,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z6823 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4088,(R (R Z7769 u44 44) u108 108),(R Z166 u8 8)⟩,⟨Z1325,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1325,Z1325⟩,⟨(R u39 Z2001 39),(R Z6290 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2965,(R Z7176 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z471,(R (R Z4234 u15 15) u79 79),Z471,Z471⟩,⟨Z1440,(R Z5338 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z6460 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3198,(R (R Z7379 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4572,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1583 93),Z5670,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,(R (R Z6630 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3452,(R Z7506 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7662 u88 88),(R u65 Z34 65)⟩,⟨(R u86 Z1138 86),(R (R Z5062 u15 15) u79 79),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1854,Z6114,Z1854,Z1854⟩,⟨Z2731,Z6857,Z2731,Z2731⟩⟩,⟨⟨Z244,Z4143,(R (R Z7801 u44 44) u108 108),Z244⟩,⟨Z1352,(R (R Z5238 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2083,(R Z6332 u80 80),Z2083,Z2083⟩,⟨Z3012,Z7213,Z3012,Z3012⟩⟩,⟨⟨Z500,(R Z4280 u84 84),Z500,Z500⟩,⟨(R u29 Z1473 29),(R Z5373 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R Z7419 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z721 u80 80),Z4651,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5745,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6666,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,(R (R Z7548 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7689,(R u65 Z67 65)⟩,⟨Z1167,Z5106,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z6154,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7002 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z4182,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1383,(R (R Z5261 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2160 u44 44),(R (R Z6376 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3043,(R (R Z7265 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z542,Z4426,Z542,Z542⟩,⟨(R u93 Z1494 93),Z5527,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R (R Z6542 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,(R (R Z7443 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z906 u22 22),Z4732,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1723,Z5976,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6778 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7576 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,Z7719,(R u65 Z115 65)⟩,⟨(R u56 Z1210 56),Z5158,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1966,Z6220,Z1966,Z1966⟩,⟨(R u56 Z2852 56),(R Z7112 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4208 u15 15) u79 79),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1411,(R (R Z5292 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2204,(R (R Z6424 u44 44) u108 108),Z2204,Z2204⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7334 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z570,Z4510,Z570,Z570⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6588,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3359,(R (R (R Z7472 u44 44) u80 80) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4931 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,(R (R Z6004 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3651,Z7608,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7642 u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z1006,Z5007,Z1006,Z1006⟩,⟨Z1830,Z6070,Z1830,Z1830⟩,⟨(R u56 Z2634 56),(R (R Z6828 u64 64) u88 88),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z176,Z4104,(R (R Z7779 u44 44) u108 108),Z176⟩,⟨Z1332,(R (R Z5223 u15 15) u79 79),Z1332,Z1332⟩,⟨(R u39 Z2035 39),(R (R Z6302 u80 80) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),(R Z7188 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,(R (R Z4247 u15 15) u79 79),Z478,Z478⟩,⟨(R u124 Z1446 124),(R Z5342 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),(R (R (R Z6468 u44 44) u88 88) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,(R Z7394 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u79 79),Z5701,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6638 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3470,(R Z7510 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R (R (R Z7669 u44 44) u88 88) u108 108),(R u1 Z38 1)⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R Z5067 u15 15) u79 79),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1863,(R Z6124 u88 88),Z1863,Z1863⟩,⟨Z2768,(R (R Z6866 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4148,(R Z7807 u64 64),(R (R Z270 u8 8) u22 22)⟩,⟨Z1356,(R (R Z5245 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z6347 u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3026 124),(R Z7229 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z504,(R Z4296 u84 84),Z504,Z504⟩,⟨(R u29 Z1481 29),(R Z5381 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2326 109),Z6516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,(R (R Z7425 u80 80) u88 88),Z3294,Z3294⟩⟩,⟨⟨Z793,Z4666,Z793,Z793⟩,⟨(R (R Z1657 u80 80) u88 88),Z5760,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,(R Z7556 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7697,(R u65 Z71 65)⟩,⟨Z1187,Z5122,Z1187,Z1187⟩,⟨Z1934,Z6180,Z1934,Z1934⟩,⟨Z2831,(R Z7056 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u86 Z293 86),Z4188,(R Z7839 u64 64),(R u86 Z293 86)⟩,⟨Z1389,(R (R Z5267 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2171,Z6392,Z2171,Z2171⟩,⟨(R u124 Z3080 124),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z554,Z4442,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5541,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,(R (R (R Z7454 u44 44) u80 80) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z927 86),Z4912,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1735,(R Z5984 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z6782 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,Z7580,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3970,Z7737,(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z6246 u88 88),Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7130 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4212 u15 15) u79 79),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1415,(R (R Z5298 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2212 u44 44),Z6434,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7341 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z577,Z4519,Z577,Z577⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5615,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2411 109),(R Z6600 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R (R Z7482 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z990,(R Z4939 u84 84),Z990,Z990⟩,⟨(R u39 Z1771 39),Z6016,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2588 49),(R Z6806 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R (R Z7615 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R (R Z7651 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1042,Z5036,Z1042,Z1042⟩,⟨(R Z1839 u44 44),Z6080,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u124 Z2668 124),(R (R Z6832 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4122 u15 15) u79 79),(R Z7786 u64 64),(R Z191 u84 84)⟩,⟨Z1341,(R (R Z5228 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u56 Z2042 56),(R Z6314 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2985 124),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z489,(R (R Z4252 u15 15) u79 79),Z489,Z489⟩,⟨(R u124 Z1455 124),(R Z5352 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),(R Z6478 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7404 u44 44) u80 80) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z682,Z4600,Z682,Z682⟩,⟨Z1627,Z5720,Z1627,Z1627⟩,⟨(R u49 Z2497 49),(R (R Z6646 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,Z7517,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7674 u88 88),(R u1 Z42 1)⟩,⟨(R u86 Z1146 86),(R Z5074 u84 84),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z1868 u108 108),Z6134,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2778 86),(R Z6877 u64 64),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u72 Z277 72),Z4156,(R (R Z7818 u44 44) u108 108),(R u72 Z277 72)⟩,⟨Z1360,(R (R Z5249 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2136,(R Z6354 u88 88),Z2136,Z2136⟩,⟨(R u124 Z3031 124),(R Z7234 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z509,Z4374,Z509,Z509⟩,⟨(R u93 Z1486 93),(R Z5389 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6528,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3302 124),(R (R Z7429 u80 80) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),Z4671,(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5782,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6749 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R Z7568 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,Z7708,(R u1 Z91 1)⟩,⟨Z1194,Z5133,Z1194,Z1194⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7088 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4199 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1396,(R (R Z5272 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z6406,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7299 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4462,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1503 29),Z5575,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6572,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z7462 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z941,(R (R (R Z4921 u15 15) u79 79) u84 84),Z941,Z941⟩,⟨Z1750,Z5992,Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R Z6787 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R Z7587 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4055 u15 15) u79 79),(R (R Z7749 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5194 u15 15) u79 79) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z6265 u44 44) u108 108),Z1976,Z1976⟩,⟨(R (R u56 Z2866 56) u64 64),Z7148,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4219 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R (R Z5306 u15 15) u79 79),Z1421,Z1421⟩,⟨Z2232,Z6442,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7347,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨(R u29 Z1554 29),Z5633,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2450,Z6606,Z2450,Z2450⟩,⟨Z3382,(R (R Z7494 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z994,(R Z4950 u84 84),Z994,Z994⟩,⟨(R Z1812 u103 103),Z6038,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3680,Z7619,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7656 u88 88),(R u65 Z29 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1847,(R Z6098 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6838 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4128 u84 84),(R (R Z7797 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1346,(R (R Z5234 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u72 Z2069 72),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2990,(R Z7199 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z496,(R Z4264 u84 84),Z496,Z496⟩,⟨(R u29 Z1469 29),(R Z5364 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z7411 u80 80) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z715,Z4615,Z715,Z715⟩,⟨(R Z1631 u64 64),Z5737,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R (R Z7532 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R (R Z7681 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z1153,(R Z5079 u84 84),Z1153,Z1153⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6142 u44 44) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2787,(R Z6941 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4167,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1374,(R (R Z5256 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,⟨(R u124 Z3035 124),(R Z7247 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,Z4414,Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z5410 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3314 u120 120),(R Z7436 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4688,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5926 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6763 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3585,(R Z7572 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R (R Z7715 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z5143,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1954,(R (R Z6208 u44 44) u108 108),Z1954,Z1954⟩,⟨(R u56 Z2844 56),Z7099,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4203 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1407,(R (R Z5279 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R u124 Z3096 124),(R Z7320 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨(R u29 Z1510 29),Z5589,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6578,Z2382,Z2382⟩,⟨Z3352,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z979,(R (R Z4926 u15 15) u79 79),Z979,Z979⟩,⟨Z1758,Z6000,Z1758,Z1758⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,Z7599,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z161,Z4074,(R (R (R Z7753 u44 44) u64 64) u108 108),Z161⟩,⟨Z1311,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1311,Z1311⟩,⟨(R u39 Z1987 39),Z6272,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2933 113),(R Z7162 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R (R Z4228 u15 15) u79 79),Z455,Z455⟩,⟨Z1430,(R Z5330 u84 84),Z1430,Z1430⟩,⟨(R Z2238 u108 108),(R Z6452 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3181 u64 64),(R (R Z7363 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4546,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),Z5654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2459 u64 64),Z6618,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3422,Z7498,Z3422,Z3422⟩⟩,⟨⟨Z998,Z4980,Z998,Z998⟩,⟨(R Z1817 u103 103),Z6050,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6817 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,(R Z7629 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7638 u88 88),(R u1 Z18 1)⟩,⟨Z1003,Z4997,Z1003,Z1003⟩,⟨Z1824,Z6062,Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R Z6824 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4094,(R (R Z7776 u44 44) u108 108),(R Z167 u8 8)⟩,⟨Z1327,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1327,Z1327⟩,⟨Z2030,(R Z6294 u80 80),Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z7177,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4235 u15 15) u79 79),Z472,Z472⟩,⟨Z1442,(R Z5339 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R Z6462 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3201,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4583,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3454,(R Z7507 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7663 u88 88),Z35⟩,⟨(R u86 Z1139 86),(R (R Z5063 u15 15) u79 79),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨Z2734,(R (R Z6863 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4144,(R (R (R Z7802 u44 44) u64 64) u108 108),Z247⟩,⟨Z1353,(R (R Z5240 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z6334 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,(R Z7215 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z501,(R Z4288 u84 84),Z501,Z501⟩,⟨(R u29 Z1474 29),(R Z5375 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z7420 u80 80),Z3263,Z3263⟩⟩,⟨⟨Z722,Z4652,Z722,Z722⟩,⟨(R Z1654 u88 88),Z5746,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R (R Z7690 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1170,Z5110,Z1170,Z1170⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨(R u39 Z2804 39),(R (R Z7016 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u86 Z290 86),Z4183,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u86 Z290 86)⟩,⟨Z1384,(R (R Z5262 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2161,Z6378,Z2161,Z2161⟩,⟨Z3044,(R (R Z7272 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z546,Z4432,Z546,Z546⟩,⟨(R u93 Z1495 93),Z5533,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z7445 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z907,(R (R Z4904 u15 15) u79 79),Z907,Z907⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R u49 Z2530 49),(R Z6779 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R (R Z7577 u64 64) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7726 u64 64),(R u65 Z116 65)⟩,⟨(R u56 Z1219 56),Z5159,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1967,Z6224,Z1967,Z1967⟩,⟨(R u56 Z2853 56),(R Z7114 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4209 u15 15) u79 79),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1412,(R (R Z5293 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2209,Z6426,Z2209,Z2209⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7335 u88 88),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z571,Z4512,Z571,Z571⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5603,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u45 Z2394 45),Z6594,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3368,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3368,Z3368⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4932 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6801,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3653,(R (R Z7612 u44 44) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7643 u88 88),(R u65 Z22 65)⟩,⟨Z1007,Z5010,Z1007,Z1007⟩,⟨Z1831,(R (R Z6074 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u56 Z2647 56),Z6829,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z178 72),Z4114,(R (R Z7780 u44 44) u108 108),(R u72 Z178 72)⟩,⟨Z1333,(R (R Z5224 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6304 u80 80) u88 88),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2979,(R Z7189 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z483,(R (R Z4248 u15 15) u79 79),Z483,Z483⟩,⟨(R u124 Z1449 124),(R Z5343 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),(R Z6470 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R Z7398 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4595,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6640 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3471,(R (R Z7511 u64 64) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R (R Z7671 u44 44) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R (R u86 Z1143 86) u88 88),(R (R Z5068 u15 15) u79 79),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R Z1865 u108 108),Z6126,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u86 Z2769 86),(R (R Z6867 u44 44) u108 108),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z4151,Z7808,(R (R Z273 u8 8) u22 22)⟩,⟨Z1357,(R (R Z5246 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3028 124),(R Z7230 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R Z4306 u84 84),Z506,Z506⟩,⟨(R u29 Z1483 29),(R Z5383 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R (R Z7426 u80 80) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z796,Z4667,Z796,Z796⟩,⟨(R (R Z1658 u80 80) u88 88),Z5772,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R Z7560 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7698 u44 44) u108 108),Z88⟩,⟨Z1191,Z5125,Z1191,Z1191⟩,⟨Z1936,Z6182,Z1936,Z1936⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7073 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z7845 u64 64),Z300⟩,⟨Z1391,(R (R Z5268 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2179,(R Z6398 u64 64),Z2179,Z2179⟩,⟨(R u124 Z3082 124),Z7281,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z558,Z4448,Z558,Z558⟩,⟨(R u93 Z1499 93),Z5550,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7457 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u86 Z928 86),Z4915,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6784 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R (R Z7581 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R (R Z7741 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5181,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z6250,Z1973,Z1973⟩,⟨(R u56 Z2863 56),Z7133,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z406,(R (R Z4214 u15 15) u79 79),Z406,Z406⟩,⟨Z1416,(R (R Z5301 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2229,Z6436,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7342 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5616,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u109 Z2420 109),(R (R Z6601 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R (R Z7485 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z991,(R Z4943 u84 84),Z991,Z991⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3674,(R (R Z7616 u44 44) u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7652 u88 88),(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),Z5037,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1840 u44 44),Z6086,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6833,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4123 u15 15) u79 79),Z7787,(R u1 Z195 1)⟩,⟨Z1342,(R (R Z5229 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u56 Z2044 56),(R Z6316 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2986 124),(R Z7196 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z491,(R Z4258 u84 84),Z491,Z491⟩,⟨(R u124 Z1458 124),(R Z5353 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R Z6480 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7405 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z694,Z4602,Z694,Z694⟩,⟨(R Z1628 u64 64),Z5723,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3491,(R Z7521 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7675 u88 88),(R u1 Z44 1)⟩,⟨(R (R u86 Z1147 86) u88 88),(R Z5075 u84 84),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R Z1869 u108 108),Z6136,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u86 Z2779 86),(R Z6880 u64 64),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u86 Z281 86),Z4162,(R (R Z7819 u44 44) u108 108),(R u86 Z281 86)⟩,⟨Z1368,(R (R Z5251 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2144,(R Z6356 u88 88),Z2144,Z2144⟩,⟨(R u124 Z3032 124),(R (R Z7237 u64 64) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,Z4378,Z510,Z510⟩,⟨(R u93 Z1487 93),(R Z5401 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z6530 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3303 124),(R (R Z7430 u80 80) u88 88),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4672,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5810,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6753,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R Z7569 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R (R Z7712 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z5139,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z6200,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u120 120),Z7089,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4200 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1400,(R (R Z5275 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2184 u108 108),Z6408,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3089 124),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z562,Z4470,Z562,Z562⟩,⟨(R u29 Z1504 29),Z5579,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R Z6573 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,(R Z7463 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z959,(R (R Z4923 u15 15) u79 79),Z959,Z959⟩,⟨Z1753,Z5994,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z6789 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7590 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4056 u15 15) u79 79),(R (R Z7750 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5195 u15 15) u79 79) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1982 39),(R (R Z6266 u44 44) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2895 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4220 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R (R Z5312 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7349,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4532,Z594,Z594⟩,⟨(R u29 Z1555 29),Z5638,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6608,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨Z995,Z4970,Z995,Z995⟩,⟨(R Z1813 u103 103),Z6040,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6812,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3682,(R Z7622 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7659 u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6102,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R (R Z7798 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1347,(R (R Z5235 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u72 Z2071 72),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2991,(R (R Z7201 u64 64) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z497,(R Z4266 u84 84),Z497,Z497⟩,⟨(R u29 Z1470 29),(R Z5366 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R Z7412 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z718 u80 80),Z4616,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1632 u64 64),Z5738,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7683 u88 88),(R u65 Z64 65)⟩,⟨Z1154,(R Z5081 u84 84),Z1154,Z1154⟩,⟨(R u109 Z1905 109),(R (R Z6144 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6973 u88 88),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4168,(R (R Z7823 u44 44) u108 108),(R u72 Z286 72)⟩,⟨Z1380,(R (R Z5257 u15 15) u79 79),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z6366,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3037,(R (R Z7250 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z528,Z4418,Z528,Z528⟩,⟨(R u93 Z1491 93),(R Z5411 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6538,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,(R (R (R Z7437 u44 44) u80 80) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5939,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6768,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7573 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R (R Z7716 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z5146,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,Z6210,Z1960,Z1960⟩,⟨(R u56 Z2846 56),(R Z7106 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4204 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1408,(R (R Z5280 u15 15) u79 79),Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z6416,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7325 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z566,Z4494,Z566,Z566⟩,⟨(R u93 Z1527 93),Z5593,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z980,(R (R Z4927 u15 15) u79 79),Z980,Z980⟩,⟨Z1759,(R (R Z6001 u44 44) u108 108),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z6794 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,Z7601,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4078,(R Z7758 u64 64),(R Z163 u8 8)⟩,⟨Z1321,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1321,Z1321⟩,⟨(R u39 Z1994 39),Z6278,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2942,Z7163,Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4230 u15 15) u79 79),Z459,Z459⟩,⟨(R Z1437 u60 60),(R Z5331 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2239 u108 108),(R Z6454 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3182 u64 64),(R (R Z7370 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4550,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z5656,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6620,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3428,(R Z7500 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z999,Z4981,Z999,Z999⟩,⟨Z1818,Z6052,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z6818 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,(R Z7633 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34696 ok34696)
