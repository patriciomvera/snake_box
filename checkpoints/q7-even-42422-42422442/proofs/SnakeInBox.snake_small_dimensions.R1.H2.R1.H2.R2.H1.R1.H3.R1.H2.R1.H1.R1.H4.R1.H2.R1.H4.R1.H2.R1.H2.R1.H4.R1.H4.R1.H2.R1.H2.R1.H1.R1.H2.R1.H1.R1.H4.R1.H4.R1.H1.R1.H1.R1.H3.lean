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
private def s26693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918821190502998046) (lf 57349) (lf 57349)) (node (lf 303139) (lf 14362001454) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 1130538758749208632) (lf 13758980235) (lf 13758980235)) (node (lf 7852433461) (lf 1108019656671526944) (lf 7852433461) (lf 7852433461))) (node (node (lf 9740205143286557491204) (lf 112163272949836) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3557187603) (lf 137997836353544) (lf 3557187603) (lf 3557187603)) (node (lf 1540295949585891398) (lf 1130537662727225452) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 711654505716105244) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 1130517865209397262) (lf 3825639465) (lf 3825639465)) (node (lf 16980353181) (lf 1152999579327774732) (lf 16980353181) (lf 16980353181)) (lf 3391803)) (node (node (lf 31337759301653) (lf 138549069316126) (lf 31337759301653) (lf 31337759301653)) (node (lf 1614019) (lf 138004547862560) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 6789140491931134230550) (lf 7047274567) (lf 7047274567)) (lf 3408249))) (node (node (node (lf 1597587) (lf 123156241842216) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 123157382692916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 1130537660042870852) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986896983) (lf 1153022670682914852) (lf 7986896983) (lf 7986896983))) (node (node (lf 9597722763) (lf 1008923977362178134) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 138003205914632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1152999579059339272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 1153049061109858372) (lf 3277079) (lf 3277079))) (node (node (lf 86321931657363) (lf 10469359644) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 891797948303196180) (lf 1548467) (lf 1548467)) (node (lf 141302345441489) (lf 9076870017950147264524) (lf 141302345441489) (lf 141302345441489)) (lf 3293511)) (node (node (lf 119307280490633) (lf 900819985864507432) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026932878448541828) (lf 1130512369127571492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 747687700647411744) (lf 16577781927) (lf 16577781927)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 100059182383139) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 9298077857433082495048) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449698375) (lf 1130538759688732742) (lf 7449698375) (lf 7449698375)) (node (lf 2072827) (lf 9002947946860493013028) (lf 2072827) (lf 2072827))) (node (node (lf 112710479093899) (lf 702645110390882328) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 85221546655756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 8560027915313891016712) (lf 680011) (lf 680011)) (node (lf 3277089) (lf 1062968273274765392) (lf 3277089) (lf 3277089))) (node (node (lf 47832447000599) (lf 10469670940) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 738675561106538518) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 9076536752677232869390) (lf 1990887) (lf 1990887)) (lf 3539285)) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 882796796832153638) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1071957873766367264) (lf 15772246187) (lf 15772246187)) (lf 963853888912908312))) (node (node (node (lf 4764917767) (lf 963877534855512118) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 1135024762163740756) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123159329734856) (lf 134154915373172) (lf 123159329734856) (lf 123159329734856)) (node (lf 25636552766) (lf 8560118003799113007142) (lf 25636552766) (lf 25636552766))) (node (node (lf 1171597) (lf 6715425574329711493144) (lf 1171597) (lf 1171597)) (node (lf 101717107859607) (lf 1071941932861472780) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1153029265873731592) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 8781713156148537688168) (lf 3457325) (lf 3457325))) (node (node (lf 100615985488019) (lf 10603577374) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 137999849668640) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 118757188173844) (lf 7852564549) (lf 7852564549)) (lf 3490145)) (node (node (lf 34636831121431) (lf 15033172012) (lf 34636831121431) (lf 34636831121431)) (node (lf 114912455598217) (lf 140754334040102) (lf 114912455598217) (lf 114912455598217)) (node (lf 909359) (lf 1044949469739221024) (lf 909359) (lf 909359)) (lf 107212853379100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008893184392585246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 819754093865517108) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 1130512371275055172) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104664461493) (lf 7305658340891777351716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9740205152083657170948) (lf 13690830915) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12282388627) (lf 828747552714588168) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 1130537662861443182) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 1153055657374416952) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 86871887822876) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 1062934733740933134) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 18143619751945) (lf 360488) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 135247849324571) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8560027923010472411158) (lf 7449927719) (lf 7449927719)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 4496670764) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8265042165009354391606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 936857584546742342) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805928259766) (lf 8560172045895129923620) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 1130533257969762312) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509721) (lf 747672307484590088) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925))) (node (node (lf 99516339658901) (lf 7896017197248293535772) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 118757658886164) (lf 1564851) (lf 1564851)) (node (lf 1153045214564909264) (lf 738668406630514702) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440973)) (node (node (lf 972878684850667668) (lf 1135007169977434152) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 118210990497927) (lf 138003206144036) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 1044925280483049504) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 702645109250031640))) (node (node (node (lf 11074183301) (lf 123156241842222) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 8265105225299742343240) (lf 31338833158153) (lf 31338833158153)) (node (lf 1504262754050588686) (lf 1130531063778312272) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1711436585663037500) (lf 1071975469576732708) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 112710479093893) (lf 7526983234382605828120) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 1130504670935449612) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 972868788104249352) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 8781713142954398154832) (lf 3309861) (lf 3309861))) (node (node (lf 84022336846697872777953286) (lf 138548935098396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8389107741) (lf 891797948437413910) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 8707800029585975410702) (lf 1925315) (lf 1925315)) (lf 3473751)) (node (node (lf 51129237020685) (lf 376876) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874249) (lf 936839992360697894) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 936856480001851424) (lf 68726792233005) (lf 68726792233005)) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 918844280247222307) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 138552827412566) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 17181925592) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249042656) (lf 140751985229862) (lf 17249042656) (lf 17249042656))) (node (node (lf 1712271) (lf 7896107267041817853976) (lf 1712271) (lf 1712271)) (node (lf 7010591510958326464662) (lf 698140415144149006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 8560226073697495678984) (lf 6510321693) (lf 6510321693)) (node (lf 3522863) (lf 1153052362060709992) (lf 3522863) (lf 3522863))) (node (node (lf 118208171532423) (lf 100066161770526) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 107762541953056) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 8560027921910960783380) (lf 16443580645) (lf 16443580645)) (lf 3309923)) (node (node (lf 855771350710796430) (lf 100061195714606) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668971721) (lf 1130512370469748792) (lf 128107668971721) (lf 128107668971721)) (node (lf 1958122) (lf 127557845188640) (lf 1958122) (lf 1958122)) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8265042163909842763828) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 118760409694235) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10268778629) (lf 117660831105108) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579221) (lf 1130511267736879112) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 1130538762775740532) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 963856087935942684) (lf 29139004497941) (lf 29139004497941)) (node (lf 516157) (lf 140754333843470) (lf 516157) (lf 516157)) (node (lf 1585320401323032608) (lf 9076689873965052117004) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3195205)) (node (node (lf 10330428900450345598996) (lf 117653515911208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681115941660810297348) (lf 17181925408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9076689879462610255894) (lf 16040927463) (lf 16040927463)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 112155286855724) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 9298077847537477845046) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898132620) (lf 138003206422598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1112522164304265398) (lf 8707755005684329529380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 42333143932939) (lf 1135030259721961539) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025317) (lf 1130537656016338952) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 936823494652723208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3359007) (lf 8781695123058330501190) (lf 3359007) (lf 3359007))) (node (node (lf 702645114753925252) (lf 100066027552796) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466539) (lf 1062934734143586324) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 6789140487533087719438) (lf 843811) (lf 843811)) (lf 3457359)) (node (node (lf 237595) (lf 1008916274136809512) (lf 237595) (lf 237595)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 828753594659684384) (lf 128108541542600) (lf 128108541542600)) (lf 83567380365336))) (node (node (node (lf 1006706695) (lf 918833285130903604) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 138551887888456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6510223437) (lf 1130537660848177232) (lf 6510223437) (lf 6510223437)) (node (lf 141304224719085) (lf 1153049058962374692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154239499) (lf 900803493189976088) (lf 3154239499) (lf 3154239499)) (node (lf 93694038668630720082395158) (lf 936833944040112140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 972878683709046792) (lf 1827019) (lf 1827019)) (node (lf 3260711) (lf 1153055658985029712) (lf 3260711) (lf 3260711))) (node (node (lf 100615582834835) (lf 918821190502776862) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 1130531059885998102) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1153049057485979662) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 1008916274136809516) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 110514274869385) (lf 1044926383417786406) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598604) (lf 1107993268392067104) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 878288799225069596))) (node (node (node (lf 13355835527) (lf 1008916274136809507) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 1130480481410842632) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200348022960848916) (lf 1130534363923857512) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3219847) (lf 9076870032243798425638) (lf 3219847) (lf 3219847))) (node (node (lf 1712265) (lf 112160387203096) (lf 1712265) (lf 1712265)) (node (lf 1515577) (lf 747682759824424974) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 8781713103371979554824) (lf 8389369933) (lf 8389369933)) (node (lf 3473717) (lf 1153052362329145452) (lf 3473717) (lf 3473717))) (node (node (lf 7895918115861830975622) (lf 9298059819944828796958) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17248526521) (lf 138001997414432) (lf 17248526521) (lf 17248526521)) (node (lf 15906676933) (lf 1044953870738718740) (lf 15906676933) (lf 15906676933)) (lf 3228009)) (node (node (lf 8191210140077751713934) (lf 1008916274136809518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 138003206307896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577880275) (lf 135254426697760) (lf 16577880275) (lf 16577880275)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335431) (lf 109962102112296) (lf 1335431) (lf 1335431)) (node (lf 98967120789636) (lf 112162266251316) (lf 98967120789636) (lf 98967120789636)) (node (lf 100344827939109294114947084) (lf 1130531062973005892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986896951) (lf 8560118002699601379364) (lf 7986896951) (lf 7986896951))) (node (node (lf 900803497552822404) (lf 688195) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864357) (lf 936833943771676680) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 8559919828922833928200) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 8707800059272789360708) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 963856087935975452) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 1130494775867523092) (lf 516123) (lf 516123)) (node (lf 141302345490641) (lf 1153035863212032012) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 101715094462601) (lf 900818886352863272) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026932878649893058) (lf 1130504672546062372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 9076861016248450646038) (lf 16577847527) (lf 16577847527)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1335340) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432399) (lf 1130533262130511942) (lf 5436432399) (lf 5436432399)) (node (lf 7852597305) (lf 972891879727824932) (lf 7852597305) (lf 7852597305))) (node (node (lf 9887797112474035109892) (lf 5829873772398985314328) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6936804533563976614036) (lf 140754333794312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866572952) (lf 6125057697579801018376) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490079) (lf 1153051260267364422) (lf 3490079) (lf 3490079))) (node (node (lf 810733705035423876) (lf 109961632350236) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056347) (lf 140747891441684) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 972867688995258382) (lf 1990885) (lf 1990885)) (lf 3375445)) (node (node (lf 1302683) (lf 13690830888) (lf 1302683) (lf 1302683)) (node (lf 57729259987013) (lf 140748495478820) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1107976775717404704) (lf 16040960235) (lf 16040960235)) (lf 918817891968114712))) (node (node (node (lf 1543626759) (lf 1008905279020490804) (lf 1543626759) (lf 1543626759)) (node (lf 128654337392778) (lf 117661435084876) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 138004280311912) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445872513899808129212) (lf 1153052357497307172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671480971) (lf 10200907800) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407757334) (lf 1044920335097200652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 7305793433487435923464) (lf 1728667) (lf 1728667)) (node (lf 3457321) (lf 1108015265201700972) (lf 3457321) (lf 3457321))) (node (node (lf 118208171548823) (lf 10603560990) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 140754333909014) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 9076870019049658892302) (lf 7047258149) (lf 7047258149)) (lf 3539291)) (node (node (lf 990895282651873420) (lf 13690830892) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107668906183) (lf 1130534359494672422) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135037413930598604) (lf 1044943972181000224) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 900805692213452828))) (node (node (node (lf 7305658333200028598407) (lf 1135017065582231619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 1130484879457419272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 140754334580840) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 8707800052675719594040) (lf 3416479) (lf 3416479))) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 1130511268139532302) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980386013) (lf 6051171644292049518604) (lf 16980386013) (lf 16980386013)) (node (lf 3424567) (lf 1153056760912593012) (lf 3424567) (lf 3424567))) (node (node (lf 7896026205551422750854) (lf 10603888670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 565315) (lf 14496784416) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1153055654958497812) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 53328528777241) (lf 963882476215304238) (lf 53328528777241) (lf 53328528777241)) (node (lf 8560262142083443753096) (lf 1130533261190987832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727329415221) (lf 1108015258624950304) (lf 68727329415221) (lf 68727329415221)) (lf 89620801241118))))) (node (node (node (node (node (lf 155653) (lf 86867056287774) (lf 155653) (lf 155653)) (node (lf 319523) (lf 1135024762163740718) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 140754334187576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727329169461) (lf 140753863868448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9740205152082650513412) (lf 963882476215304259) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7717953587) (lf 738675560167014408) (lf 7717953587) (lf 7717953587)) (node (lf 1540278906820018198) (lf 1108015261108060268) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3383707) (lf 1153051259327840312) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 711654506118758428) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 118757658837006) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 1044912086343483404) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 18143619768329) (lf 98959536521256) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630403) (lf 138004682096672) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7231862349700968775702) (lf 7047274535) (lf 7047274535)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1335336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1130538759554515012) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1044920334828765192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 972858892499451912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424537) (lf 9076861041537218084932) (lf 3424537) (lf 3424537))) (node (node (lf 99516071190675) (lf 1134992876326207516) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 1130512368053829652) (lf 1548459) (lf 1548459)) (node (lf 1013431976714764496) (lf 1153052355886694412) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342663)) (node (node (lf 119309428007061) (lf 918834384642424872) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 936838887815544859) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 828752495148040224) (lf 15503777959) (lf 15503777959)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 112155286855726) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1008916274136907848) (lf 31338833174537) (lf 31338833174537)) (node (lf 5033746447) (lf 140754334302278) (lf 5033746447) (lf 5033746447)) (node (lf 2056435) (lf 9076734923155465437220) (lf 2056435) (lf 2056435))) (node (node (lf 10537246853) (lf 85772107743256) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 137998104789004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558296054108602394) (lf 1153011673687425032) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178789) (lf 1071975472529522768) (lf 3178789) (lf 3178789))) (node (node (lf 30238650327059) (lf 1134992876326518812) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 747682760361295894) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1153011674090078222) (lf 1892547) (lf 1892547)) (lf 3359063)) (node (node (lf 33537319477261) (lf 16912449576) (lf 33537319477261) (lf 33537319477261)) (node (lf 57729796874309) (lf 1130511269750145062) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1107986671322202144) (lf 1941613) (lf 1941613)) (lf 963877532842246168))) (node (node (node (lf 4765048839) (lf 1008906378532118582) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 15033172052) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 138005085618292) (lf 1728595) (lf 1728595)) (node (lf 25636487230) (lf 8781478932684030279718) (lf 25636487230) (lf 25636487230))) (node (node (lf 14026924173) (lf 7379508360984463310872) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669479) (lf 1130534357749841932) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (node (lf 3408175) (lf 9076861061328427384936) (lf 3408175) (lf 3408175))) (node (node (lf 118208171532435) (lf 1134993975837835294) (lf 118208171532435) (lf 118208171532435)) (node (lf 516127) (lf 101165472088096) (lf 516127) (lf 516127)) (node (lf 7852564517) (lf 1107966880112705556) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 10551816850933027127318) (lf 16912449580) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 128107668906181) (lf 882806692436803640) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040935654) (lf 1071971067906097184) (lf 16040935654) (lf 16040935654)) (lf 963856087936163868)))) (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 100067638165556) (lf 1368227) (lf 1368227)) (node (lf 51132727140421) (lf 936856480001851419) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554908754148) (lf 7674593222366639472676) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10268778631) (lf 13691805772) (lf 10268778631) (lf 10268778631)) (node (lf 16308953267) (lf 1130504670667014152) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 1108016358136594459) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 1153056756886061112) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 85764994301980) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639129) (lf 1130533258372415502) (lf 12416639129) (lf 12416639129)) (node (lf 193520556802128) (lf 8560027917512914272268) (lf 193520556802128) (lf 193520556802128)) (lf 3350935)) (node (node (lf 31338296188949) (lf 100059182383144) (lf 31338296188949) (lf 31338296188949)) (node (lf 46734412161093) (lf 135250333057056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 8781388851895389683734) (lf 7986798663) (lf 7986798663)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 98960543219756) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 109963377180726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 1130517868967493702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805928128694) (lf 7674737337554715590692) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 1071941932593037320) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441666201) (lf 828737101985218568) (lf 119311441666201) (lf 119311441666201)) (node (lf 3473693) (lf 8707800060372300988486) (lf 3473693) (lf 3473693))) (node (node (lf 99516071190661) (lf 98966515908636) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564843) (lf 138003206012948) (lf 1564843) (lf 1564843)) (node (lf 1153045214430691536) (lf 118756785520654) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3457357)) (node (node (lf 972878684850667656) (lf 918844280247222312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1035945575462789314) (lf 1044925283906158628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 1071946878649925664) (lf 128108541542600) (lf 128108541542600)) (lf 878287699444989976))) (node (node (node (lf 13221666949) (lf 1335342) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 117661166649416) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262753647902734) (lf 1062963871671484496) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1711436585662906428) (lf 1098997067341004836) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 918820095354028164) (lf 8264852997332330070040) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 882790748511567884) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 3326245) (lf 9003074071839315427408) (lf 3326245) (lf 3326245))) (node (node (lf 84023517438318590189256710) (lf 86864371712030) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548469) (lf 118757658902550) (lf 1548469) (lf 1548469)) (node (lf 1925283) (lf 1071975468100337678) (lf 1925283) (lf 1925283)) (lf 3490135)) (node (node (lf 85837127537679366701088780) (lf 12080021548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 114912455614661) (lf 1130517866820010022) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590604) (lf 118760409694240) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 918844288233209928) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 138553498501216) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 1062977065811017832) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 1155209) (lf 8265042148516679974936) (lf 1155209) (lf 1155209)) (node (lf 9076653869361651925158) (lf 137998239006734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1044953869933412360) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 1153055660595642472) (lf 3375413) (lf 3375413))) (node (node (lf 118209782210711) (lf 9297978755151535980574) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564857) (lf 138001863180320) (lf 1564857) (lf 1564857)) (node (lf 15638241477) (lf 8781388850795878055956) (lf 15638241477) (lf 15638241477)) (lf 3342691)) (node (node (lf 999886538786652302) (lf 963870381587218478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 119311039013001) (lf 936849887965347896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958118) (lf 129756868476960) (lf 1958118) (lf 1958118)) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 1134993975838007326) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 118760410406980) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554908639412) (lf 7305739405685070168100) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13490004101) (lf 123151745450051) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 891787497707888648) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 140753864188020) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 9076689904751377694788) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 10469310492) (lf 46731190542357) (lf 46731190542357)) (node (lf 499763) (lf 85222083526676) (lf 499763) (lf 499763)) (node (lf 193520556703776) (lf 972891878117212172) (lf 193520556703776) (lf 193520556703776)) (lf 3227973)) (node (node (lf 84122774184073) (lf 376872) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 747687708499165220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9076734915458884042774) (lf 16577798375) (lf 16577798375)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 112163272884268) (lf 4630618117) (lf 4630618117)) (node (lf 100066766635142) (lf 12214501430) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854107422429315212) (lf 1044943975603830854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913385) (lf 8781541981979301953572) (lf 7986913385) (lf 7986913385))) (node (node (lf 42334217674763) (lf 16912769148) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702591025301) (lf 1107970729612066824) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687640) (lf 118756382867464) (lf 123159866687640) (lf 123159866687640)) (node (lf 3408159) (lf 9076843028238220197958) (lf 3408159) (lf 3408159))) (node (node (lf 810733705035423890) (lf 9297978754052024352796) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466523) (lf 1130533258775068692) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 7231862345302922264590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539279)) (node (node (lf 253979) (lf 13422362664) (lf 253979) (lf 253979)) (node (lf 1035945575395639430) (lf 1130534359360454692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249672) (lf 936839987327189024) (lf 15638249672) (lf 15638249672)) (lf 107212584615960))) (node (node (node (lf 1543577607) (lf 98961684193332) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 963882476215369804) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6510223433) (lf 1130538760359821392) (lf 6510223433) (lf 6510223433)) (node (lf 141304224719069) (lf 9076861023945032040484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154239495) (lf 10200875032) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 1130517865075179532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415)) (node (lf 3309863) (lf 1062977069904658536) (lf 3309863) (lf 3309863))) (node (node (lf 118207768879251) (lf 10603528222) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 1062934734277804054) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 8781713106670514438158) (lf 7315726437) (lf 7315726437)) (lf 3440987)) (node (node (lf 846763051944411276) (lf 13422362668) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119311039013063) (lf 1130531060959739942) (lf 119311039013063) (lf 119311039013063)) (node (lf 138554371817700) (lf 140750642249760) (lf 138554371817700) (lf 138554371817700)) (lf 89620666974236))) (node (node (node (lf 11208417415) (lf 13422362659) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 698136016694919176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879316) (lf 1099005862830047336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3260675) (lf 1153052357631524902) (lf 3260675) (lf 3260675))) (node (node (lf 114358739894408) (lf 9298077831044803428376) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772813353) (lf 1130494775464869902) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 9076861008551869251592) (lf 6241755165) (lf 6241755165)) (node (lf 3522869) (lf 9076897092324469669996) (lf 3522869) (lf 3522869))) (node (node (lf 7896026205551489900690) (lf 918821191039942686) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2105533) (lf 114359611818016) (lf 2105533) (lf 2105533)) (node (lf 15906676901) (lf 9076861015148939018260) (lf 15906676901) (lf 15906676901)) (lf 3309929)) (node (node (lf 18144022470681) (lf 13422362670) (lf 18144022470681) (lf 18144022470681)) (node (lf 7969930299079227113608) (lf 1044936279022436408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007157) (lf 17181638688) (lf 2007157) (lf 2007157)) (lf 89620801191966)))) (node (node (node (node (lf 1597575) (lf 109964249595944) (lf 1597575) (lf 1597575)) (node (lf 125356406513826) (lf 963869282075836468) (lf 125356406513826) (lf 125356406513826)) (node (lf 100344827939107644646129676) (lf 1062957274601717828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974935) (lf 8781478931584518651940) (lf 974935) (lf 974935))) (node (node (lf 1006739467) (lf 1597524) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 1130517864806744072) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 6051171642093026263048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277077) (lf 1153035866970128452) (lf 3277077) (lf 3277077))) (node (node (lf 83417800140907063963435012) (lf 10469343260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417835) (lf 1130504671472320532) (lf 417835) (lf 417835)) (node (lf 123709890961617) (lf 8707908114877520871436) (lf 123709890961617) (lf 123709890961617)) (lf 3162439)) (node (node (lf 119307280507017) (lf 918833285130780712) (lf 119307280507017) (lf 119307280507017)) (node (lf 918844288368394372) (lf 882795697320525860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1153051257046138902) (lf 16040911047) (lf 16040911047)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 548908) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 138550679928886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747527) (lf 1071965573368102982) (lf 7449747527) (lf 7449747527)) (node (lf 206716105818216) (lf 8560226089090658467876) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 9887797121271134789636) (lf 702645107840745496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 698136016963354636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 6789140484234552836104) (lf 761939) (lf 761939)) (node (lf 3522847) (lf 9076870049835984470086) (lf 3522847) (lf 3522847))) (node (node (lf 1237015) (lf 918820091528314908) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 140754333892628) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 1269907) (lf 1135019264605519912) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 140754334023716) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 936849882931986464) (lf 15906726091) (lf 15906726091)) (lf 918841536568459288))) (node (node (node (lf 2617368583) (lf 12080021539) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 123158993305676) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432137) (lf 129756868862060) (lf 14027432137) (lf 14027432137)) (node (lf 9335178535360133824700) (lf 1153055656032239652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671480967) (lf 83568521232408) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957927) (lf 1130531059214909452) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395)) (node (lf 3375405) (lf 140753327816812) (lf 3375405) (lf 3375405))) (node (node (lf 100615582834823) (lf 819741997224280094) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309023) (lf 90170355646496) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 1153056754067488782) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 117653516222508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125705) (lf 1130537658029604902) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371768524) (lf 1107994367903711264) (lf 138554371768524) (lf 138554371768524)) (lf 900827138327379996))) (node (node (node (lf 1122313) (lf 1135017070347386952) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 698140414741495816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 1071986464089030764) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 1071975470918910008) (lf 3449251) (lf 3449251))) (node (node (lf 5570207763) (lf 9298122867041077215256) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 891797947900542990) (lf 3825655849) (lf 3825655849)) (node (lf 15101304989) (lf 7674485122781442850828) (lf 15101304989) (lf 15101304989)) (lf 3473719)) (node (node (lf 1253401) (lf 1134993975838146590) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 127553751547936) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 936831191234117654) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1297054836638056472) (lf 13690830894) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1663051) (lf 1071957876786708536) (lf 1663051) (lf 1663051)) (node (lf 64329148440629) (lf 140753326932000) (lf 64329148440629) (lf 64329148440629)) (lf 810734798842003486))))) (node (node (node (node (node (lf 155659) (lf 107212987596830) (lf 155659) (lf 155659)) (node (lf 352291) (lf 15033172014) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 891820483057057819) (lf 1679437) (lf 1679437)) (node (lf 64328208916533) (lf 140753998102560) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 79791760605869319544422404) (lf 1008918473160097859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282405043) (lf 747682759421771784) (lf 12282405043) (lf 12282405043)) (node (lf 1540295949585891350) (lf 1130538762238869612) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3178761) (lf 9076870042139403075640) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 711654508668895260) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 1044920335231418382) (lf 3825541145) (lf 3825541145)) (node (lf 15101321375) (lf 1107962482066194444) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 31338296188951) (lf 109955994976296) (lf 31338296188951) (lf 31338296188951)) (node (lf 1663171) (lf 134150821412896) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 7305649325995941199894) (lf 7986864231) (lf 7986864231)) (lf 3449251))) (node (node (node (lf 1089541) (lf 1597480) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 7527172402059630149686) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 140750642962500) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 7674728330355460833316) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 1135024762163740739) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 1130531058946473992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375389) (lf 9076870048736472842308) (lf 3375389) (lf 3375389))) (node (node (lf 99516339626131) (lf 7379508363183486566428) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 936833944576983060) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 6051198666989325418510) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375437)) (node (node (lf 119309428007049) (lf 963870381587218472) (lf 119309428007049) (lf 119309428007049)) (node (lf 5839069255) (lf 936838892849070116) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 891802890870751264) (lf 1908841) (lf 1908841)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 5637693486) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 13422461000) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449665551) (lf 138003206504528) (lf 7449665551) (lf 7449665551)) (node (lf 2056427) (lf 1153035864822644772) (lf 2056427) (lf 2056427))) (node (node (lf 13758472325) (lf 711652307095502872) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 738675560435449868) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 6789149491433807593480) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 8707908152260916215888) (lf 3195173) (lf 3195173))) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094009373) (lf 1130494776001740822) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 8560117990604973473806) (lf 1892515) (lf 1892515)) (lf 3408215)) (node (node (lf 51129505521677) (lf 100059182383148) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535120437257) (lf 891803996086911014) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 140749836845088) (lf 68726792478765) (lf 68726792478765)) (lf 1008889885857701912))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 16912449620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 138005219836022) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 1153022670817132582) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1171593) (lf 98966247473176) (lf 1171593) (lf 1171593)) (node (lf 135802102669463) (lf 1130537656284774412) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 972886380290555912) (lf 6510321741) (lf 6510321741)) (node (lf 3457327) (lf 1153051262549065832) (lf 3457327) (lf 3457327))) (node (node (lf 118209782145171) (lf 98966650126366) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564855) (lf 138001057775648) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 7305649324896429572116) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 10551816850933027127310) (lf 12080021550) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 119310502109321) (lf 1130511270958104632) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040935654) (lf 1107999865461932064) (lf 16040935654) (lf 16040935654)) (lf 963877533110681628)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7527172400960118521908) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 936856485035114564) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513980596) (lf 972868789983297572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13490004103) (lf 1135019264605519939) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 882780298318929928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1108016360619688046) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 918820090991149084) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622745) (lf 1071941932995690510) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323032608) (lf 7674593209172499939340) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3547567)) (node (node (lf 31337759285257) (lf 109955994992680) (lf 31337759285257) (lf 31337759285257)) (node (lf 55531042086981) (lf 138005219033120) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 8781478923887937257494) (lf 7986798631) (lf 7986798631)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 100060054863916) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 9298059833138968330294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 118760543928347) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1112522164304265398) (lf 972886382169604132) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 1130534357481406472) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622395033) (lf 882780298318970888) (lf 123709622395033) (lf 123709622395033)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077))) (node (node (lf 99516339626117) (lf 819740899725983772) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 1044920335634071572) (lf 1564827) (lf 1564827)) (node (lf 827427) (lf 1107963581577822222) (lf 827427) (lf 827427)) (lf 3490125)) (node (node (lf 972878684850651272) (lf 109956800512040) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 963880284776317062) (lf 1130531060825522212) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638249700) (lf 1107975676205760544) (lf 15638249700) (lf 15638249700)) (lf 711652308504789016))) (node (node (node (lf 13221798021) (lf 1597486) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1130533262801600592) (lf 1712209) (lf 1712209)) (node (lf 1711436585126035516) (lf 1108004266595762212) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 1130511268005314572) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 1153012773199069192) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 9076861048134287851600) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546404981246148614) (lf 86864505929758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548445) (lf 138003206029334) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 8707908115977032499214) (lf 1990851) (lf 1990851)) (lf 3539287)) (node (node (lf 85837127663781805736280084) (lf 12214255660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502125765) (lf 118758397141030) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429720636300764741676) (lf 1044942872669356064) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1134990677303123992))) (node (node (node (lf 10134610055) (lf 109964249694280) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 138005084799003) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 1130533264412213352) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 8781713119864653971494) (lf 3187075) (lf 3187075))) (node (node (lf 14026907785) (lf 109961363914776) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651925142) (lf 738668406630473742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 140751984984072) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 1153056760107286632) (lf 3391797) (lf 3391797))) (node (node (lf 118209782145159) (lf 8265042151815214858270) (lf 118209782145159) (lf 118209782145159)) (node (lf 2105535) (lf 108856349032475) (lf 2105535) (lf 2105535)) (node (lf 15638241445) (lf 972878684514353172) (lf 15638241445) (lf 15638241445)) (lf 3178857)) (node (node (lf 999903581552459926) (lf 12214255662) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035209) (lf 1130517868027969592) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986913395) (lf 130856380121120) (lf 7986913395) (lf 7986913395)) (lf 13087506460)))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 9298059832039456702516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 138003206406212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 7674674287159932289060) (lf 2023543) (lf 2023543))) (node (node (lf 110511187370117) (lf 123158389325908) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 891797947497889800) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 140754334679156) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 972891881875308612) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 85764994334748) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 137998641659924) (lf 516147) (lf 516147)) (node (lf 123710025179345) (lf 8560226075896518934540) (lf 123710025179345) (lf 123710025179345)) (lf 3260741)) (node (node (lf 101715094462613) (lf 138546786975784) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840344261) (lf 1130494776941264932) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1108004265656238102) (lf 15638257863) (lf 15638257863)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 5637693484) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375714) (lf 1135007169977679926) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898083468) (lf 1130531063107223622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913337) (lf 9002902910864219226148) (lf 7986913337) (lf 7986913337))) (node (node (lf 24740957888517) (lf 16912449603) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702859460773) (lf 1130538755527983112) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311374549144) (lf 1044909887320227848) (lf 119311374549144) (lf 119311374549144)) (node (lf 3440927) (lf 8781713137456840015942) (lf 3440927) (lf 3440927))) (node (node (lf 810731505810817156) (lf 7527172387765978988572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056371) (lf 1130534358286712852) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 7305649321597894688782) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 221203) (lf 1135017065582231592) (lf 221203) (lf 221203)) (node (lf 1646665) (lf 1130537657895387172) (lf 1646665) (lf 1646665)) (node (lf 15638233288) (lf 118758396182560) (lf 15638233288) (lf 15638233288)) (lf 819738699561877528))) (node (node (node (lf 2617319431) (lf 107214463991860) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 13690896460) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 140754334384208) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445872513900345131196) (lf 1153051257985663012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154370575) (lf 83568521216024) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 118757658820620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 8781478916191355863048) (lf 1826971) (lf 1826971)) (node (lf 3326247) (lf 1099005866923688040) (lf 3326247) (lf 3326247))) (node (node (lf 87421443301511) (lf 1134993975837786142) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980091037) (lf 1071941933532561430) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 9076861011850404134926) (lf 7852597349) (lf 7852597349)) (lf 3473755)) (node (node (lf 990878240020267148) (lf 1135017065582231596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035271) (lf 1062940781927301158) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233612) (lf 936857579513495584) (lf 130307833233612) (lf 130307833233612)) (lf 89620667023388))) (node (node (node (lf 13355901063) (lf 13423108168) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 1130481580922486792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544308434414017740820) (lf 1130537662458789992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 972885284000137272) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 10201235480) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 828747553117241358) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 1153051256106614792) (lf 8389369885) (lf 8389369885)) (node (lf 3359031) (lf 1153055660864077932) (lf 3359031) (lf 3359031))) (node (node (lf 7896026202252887867526) (lf 7896125284738862252062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2105529) (lf 138002668584992) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 1153051256911921172) (lf 16443547845) (lf 16443547845)) (lf 3342697)) (node (node (lf 53328528793629) (lf 1135017065582231598) (lf 53328528793629) (lf 53328528793629)) (node (lf 8560226109437932765320) (lf 1130531062167699512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389566579) (lf 1071984262045827104) (lf 8389566579) (lf 8389566579)) (lf 86865915215902)))) (node (node (node (node (lf 1204363) (lf 112163272884264) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 12080283700) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 1130533261996294212) (lf 114912724082885) (lf 114912724082885)) (node (lf 974903) (lf 9002839860469435924516) (lf 974903) (lf 974903))) (node (node (lf 2885787659) (lf 138546787287107) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 118756382826504) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 6789041405042750504968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 1044953873959944260) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 85767544487964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834534455200006170) (lf 882790749048438804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 9076861010750892507148) (lf 141302345474265) (lf 141302345474265)) (lf 3211591)) (node (node (lf 119309428007063) (lf 98961684070440) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412634141899923931268) (lf 891802890870751259) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1153052356557783062) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 1597484) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 8265060189303468556360) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436399631) (lf 1130534361642156102) (lf 5436399631) (lf 5436399631)) (node (lf 206716105818168) (lf 8707800041680603316260) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10537246859) (lf 6641530511643681980440) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759956) (lf 1130481581190922252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 7674584199774221926408) (lf 761931) (lf 761931)) (node (lf 3211553) (lf 1153056757825585222) (lf 3211553) (lf 3211553))) (node (node (lf 30238650343447) (lf 112160655638556) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 85222217744406) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 8781388847497343172622) (lf 1876131) (lf 1876131)) (lf 3424597)) (node (node (lf 1269899) (lf 688168) (lf 1269899) (lf 1269899)) (node (lf 57729796874311) (lf 828753601303609382) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 118759604289568) (lf 15906726059) (lf 15906726059)) (lf 83568521404440))) (node (node (node (lf 4764852231) (lf 918834384642531382) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 138552156323916) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 138004548747372) (lf 15101206733) (lf 15101206733)) (node (lf 25636552814) (lf 7674674288259443916838) (lf 25636552814) (lf 25636552814))) (node (node (lf 86871016292486) (lf 963853888912736280) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107957911) (lf 1062934733606715404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663131) (lf 972885280778911752) (lf 1663131) (lf 1663131)) (node (lf 3391789) (lf 140753864687732) (lf 3391789) (lf 3391789))) (node (node (lf 118207768879239) (lf 900806791724908574) (lf 118207768879239) (lf 118207768879239)) (node (lf 516151) (lf 137999715434528) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 9002686729286012026900) (lf 7315693637) (lf 7315693637)) (lf 3375457)) (node (node (lf 1302559) (lf 688172) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 1130538757541249062) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 140750776483872) (lf 909419) (lf 909419)) (lf 918820090991370268))) (node (node (node (lf 40134926082057) (lf 112155823800355) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 1130485978969063432) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 1130534364192292972) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 9003056044246666379320) (lf 3482023) (lf 3482023))) (node (node (lf 3422740499) (lf 123155503644696) (lf 3422740499) (lf 3422740499)) (node (lf 3825655833) (lf 1130512367651176462) (lf 3825655833) (lf 3825655833)) (node (lf 16980353229) (lf 972855594232954892) (lf 16980353229) (lf 16980353229)) (lf 3506487)) (node (node (lf 18143619768341) (lf 117658348077086) (lf 18143619768341) (lf 18143619768341)) (node (lf 614467) (lf 138004279394336) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 118757322391574) (lf 7449944167) (lf 7449944167)) (lf 3252619)) (node (node (lf 10625756950164884652056) (lf 1135019264605519918) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 630859) (lf 1130534360702631992) (lf 630859) (lf 630859)) (node (lf 8389566549) (lf 1108016358136594464) (lf 8389566549) (lf 8389566549)) (lf 819741998096760862))))) (node (node (node (node (node (lf 286739) (lf 963857187447791646) (lf 286739) (lf 286739)) (node (lf 417827) (lf 16912449582) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 891820488761327684) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664576181) (lf 6789149506826970382372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9740205152083657170950) (lf 13691543628) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12148170899) (lf 1130494775062216712) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949585793046) (lf 140754334613612) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3211529) (lf 1153052358839484472) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 7895918118056491204636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 1130531059349127182) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 31337759301641) (lf 5637505064) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 138005084799008) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 7674584207470803320854) (lf 7449927751) (lf 7449927751)) (lf 3539321))) (node (node (node (lf 872488965) (lf 138551552344104) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 7896107283534492270646) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323533) (lf 140754334285892) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805928259798) (lf 972885282657959972) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 13624270987) (lf 1135024766928781398) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1062934733338279944) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 738665108095631368) (lf 123709622509769) (lf 123709622509769)) (node (lf 3391773) (lf 972891882009526342) (lf 3391773) (lf 3391773))) (node (node (lf 86321931657349) (lf 810733700471226396) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056381) (lf 1130517865612050452) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 6051207674188580175886) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391821)) (node (node (lf 828746454143238280) (lf 12214255656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217821732469624815622) (lf 118758262923300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 936838887815544864) (lf 7047028777) (lf 7047028777)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 117653516083246) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1135017065582329928) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504246260973486094) (lf 1044949473161969744) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2072701) (lf 1044953871812460580) (lf 2072701) (lf 2072701))) (node (node (lf 13758603405) (lf 6641539518842936737816) (lf 13758603405) (lf 13758603405)) (node (lf 31339772698647) (lf 1130494775330652172) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 7674593206973476683784) (lf 1810643) (lf 1810643)) (node (lf 3227941) (lf 1153049061915164752) (lf 3227941) (lf 3227941))) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 882790749182656534) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1153022669206519822) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 33537050976269) (lf 117653515911212) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 1130512369261789222) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 891820483057057824) (lf 68726792429613) (lf 68726792429613)) (lf 1008913529116033048))) (node (node (node (lf 10134560903) (lf 1135007169977540662) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 123159664394326) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134419) (lf 17181638811) (lf 14430134419) (lf 14430134419)) (node (lf 17249050849) (lf 8707800042780114944038) (lf 17249050849) (lf 17249050849))) (node (node (lf 14026924169) (lf 100065759117336) (lf 14026924169) (lf 14026924169)) (node (lf 135801968320663) (lf 140754333827084) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 8560181037701221892104) (lf 8389402717) (lf 8389402717)) (node (lf 3506479) (lf 9076870068527682142312) (lf 3506479) (lf 3506479))) (node (node (lf 100615985488007) (lf 7527091324072197799966) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564831) (lf 107756703186971) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 7674584206371291693076) (lf 15906709733) (lf 15906709733)) (lf 3195235)) (node (node (lf 10551816850382935736334) (lf 918834384642424878) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595131529) (lf 891813891691561016) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040935654) (lf 140751447654432) (lf 16040935654) (lf 16040935654)) (lf 1008892084880957468)))) (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 900818887158333492) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1130517868833275972) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554908754100) (lf 8560036937906308562980) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 110511187370119) (lf 117653516222531) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 882790748243132424) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 140754334629998) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178765) (lf 972886384317087812) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 85767544438812) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717040857240) (lf 1130534357884059662) (lf 101717040857240) (lf 101717040857240)) (node (lf 193520556802080) (lf 7674674273965792755724) (lf 193520556802080) (lf 193520556802080)) (lf 3178821)) (node (node (lf 31338296188937) (lf 112155286683688) (lf 31338296188937) (lf 31338296188937)) (node (lf 97926681079912863791333380) (lf 17181138976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9076626829067826954262) (lf 6912794663) (lf 6912794663)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 109964249595948) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 118760544624710) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805122822326) (lf 8560181053094384680996) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 24740957888523) (lf 15033983072) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973625493) (lf 1098963530357309448) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 891787497707929608) (lf 123159866687688) (lf 123159866687688)) (node (lf 3522845) (lf 1044953874094161990) (lf 3522845) (lf 3522845))) (node (node (lf 6641530511650192507012) (lf 7896026204447548293148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 1130531059751780372) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 140747018076174) (lf 843843) (lf 843843)) (lf 3408207)) (node (node (lf 1269787) (lf 963880277192015912) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 1062939682415673380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 140748494503968) (lf 128108541542600) (lf 128108541542600)) (lf 89620398538776))) (node (node (node (lf 1105927) (lf 138546787147822) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 9298167929425630068808) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448841) (lf 1130534362313244752) (lf 5436448841) (lf 5436448841)) (node (lf 14020088509751603462204) (lf 140751985213476) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2080497675) (lf 9297870665461944008728) (lf 2080497675) (lf 2080497675)) (node (lf 65424633159703) (lf 1130512367516958732) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 7674674271766769500168) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 1153051260938453072) (lf 3211559) (lf 3211559))) (node (node (lf 87421443301523) (lf 900806791724859422) (lf 87421443301523) (lf 87421443301523)) (node (lf 2072765) (lf 1044920335768289302) (lf 2072765) (lf 2072765)) (node (lf 8929278100447367282850) (lf 8781695092272004923406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 918844280247222316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147973) (lf 138003206160422) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 1098986069003108384) (lf 139104127590605) (lf 139104127590605)) (lf 711654507528044572))) (node (node (node (lf 11208351879) (lf 963880277192015939) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 698134917183275016) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262509879364) (lf 1071984265065775208) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3195139) (lf 9076861025044543668262) (lf 3195139) (lf 3195139))) (node (node (lf 1712269) (lf 7896125281440327368728) (lf 1712269) (lf 1712269)) (node (lf 9076653868811560468630) (lf 738675560569667598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1153049057083326472) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 9076870070726705397868) (lf 3424565) (lf 3424565))) (node (node (lf 6715326495144419672198) (lf 109961766567966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548473) (lf 108862053597216) (lf 1548473) (lf 1548473)) (node (lf 16443613413) (lf 9002839851673342902292) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 999903581552459918) (lf 1135007169977434158) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107668906121) (lf 118759605100600) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896691) (lf 134154915053600) (lf 16577896691) (lf 16577896691)) (lf 1134992876326379548)))) (node (node (node (node (lf 1204359) (lf 13086588968) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 918833285667848244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344237589254090412032012) (lf 1044942876092203076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896983) (lf 972878685588095012) (lf 7986896983) (lf 7986896983))) (node (node (lf 13490135177) (lf 688163) (lf 13490135177) (lf 13490135177)) (node (lf 31339638464533) (lf 1130512367248523272) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 140754334695542) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 8560226106682844512324) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 85767544471580) (lf 29139004465157) (lf 29139004465157)) (node (lf 516139) (lf 1130493676355878932) (lf 516139) (lf 516139)) (node (lf 141302345490649) (lf 8781587004781436207116) (lf 141302345490649) (lf 141302345490649)) (lf 3293509)) (node (node (lf 119307280507029) (lf 819754091852234792) (lf 119307280507029) (lf 119307280507029)) (node (lf 112713432342661) (lf 828752501791981604) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 9076843001849941131286) (lf 15638257831) (lf 15638257831)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 123151745310764) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 117659958689846) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436432455) (lf 1062958374113345606) (lf 5436432455) (lf 5436432455)) (node (lf 7986815033) (lf 9076689887159191650340) (lf 7986815033) (lf 7986815033))) (node (node (lf 42334217805837) (lf 16913031292) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 140747891343368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 1107960283042938888) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695))) (node (node (lf 810733704834072708) (lf 8265042150715703230492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 1130537656821645332) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 7674584203072756809742) (lf 1925349) (lf 1925349)) (lf 3260753)) (node (node (lf 1286299) (lf 112155823800360) (lf 1286299) (lf 1286299)) (node (lf 44535120453701) (lf 1130538757407031332) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1044926379994693664) (lf 7449976939) (lf 7449976939)) (lf 900827138058944536))) (node (node (node (lf 4764803079) (lf 963877534721294388) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 1135019264605585484) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 127557845606504) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9445872513900345000124) (lf 9076870031144286797860) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9961448981879698046982) (lf 963853888912719896) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 138003205947404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1153022668803866632) (lf 2056403) (lf 2056403)) (node (lf 3424553) (lf 140753059381352) (lf 3424553) (lf 3424553))) (node (node (lf 100615985504407) (lf 900806791724892190) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 140747891458070) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1153051256509267982) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 990895282651873428) (lf 112155823800364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912455614601) (lf 1130533259983028262) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371817676) (lf 118760543928352) (lf 138554371817676) (lf 138554371817676)) (lf 85766403637276))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 698139315229851656) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308438262509764628) (lf 1130538761970434152) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 1134990677303263256) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 882790748645785614) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1153055654153191432) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 1153056760509939822) (lf 3408183) (lf 3408183))) (node (node (lf 7896026205551489900678) (lf 112160789856286) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 140750240579768) (lf 14495776795) (lf 140750240579768) (lf 140750240579768)) (node (lf 16443547813) (lf 9003083046053221351444) (lf 16443547813) (lf 16443547813)) (lf 3244397)) (node (node (lf 53328528793625) (lf 112155823800366) (lf 53328528793625) (lf 53328528793625)) (node (lf 8560262138234951729288) (lf 1062950677531951160) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679253) (lf 1108013059601661984) (lf 7852679253) (lf 7852679253)) (lf 86865915248670)))) (node (node (node (node (lf 1597579) (lf 5637472291) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 117659824472116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323595) (lf 1130534361507938372) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986667575) (lf 9076626836764408348708) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885804043) (lf 138551552344148) (lf 2885804043) (lf 2885804043)) (node (lf 93089501971846011145191444) (lf 118757658787848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 8559928836122088685576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 1098997069488488516) (lf 3211543) (lf 3211543))) (node (node (lf 83418980840614172431630340) (lf 963856087935991836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 1130511268542185492) (lf 1564861) (lf 1564861)) (node (lf 141302345474257) (lf 1153051256375050252) (lf 141302345474257) (lf 141302345474257)) (lf 3260743)) (node (node (lf 101715094446217) (lf 12080021544) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026930679425286276) (lf 891802896575283236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1153056754604359702) (lf 16577781959) (lf 16577781959)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 98960543219758) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 112163608428616) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747471) (lf 1130537660177088582) (lf 7449747471) (lf 7449747471)) (node (lf 206715971502136) (lf 8781587017975575740452) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 13758472331) (lf 7379400274593406222360) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 1130484879725854732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 972867688592605192) (lf 761883) (lf 761883)) (node (lf 3244321) (lf 1044953874765250640) (lf 3244321) (lf 3244321))) (node (node (lf 47830836387863) (lf 963856087936303132) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 137998775877654) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 9002749776382260445198) (lf 1925351) (lf 1925351)) (lf 3473749)) (node (node (lf 1286173) (lf 14362001448) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1044936275599491104) (lf 16040943787) (lf 16040943787)) (lf 107212584943640))) (node (node (node (lf 2617434119) (lf 100061195821110) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 14362001492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206729) (lf 138004682965102) (lf 15101206729) (lf 15101206729)) (node (lf 210014640652350) (lf 972878685722312742) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9597722761) (lf 10200924184) (lf 9597722761) (lf 9597722761)) (node (lf 105015777091751) (lf 1130533258238197772) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 8560172030501967134728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440941) (lf 140753998905462) (lf 3440941) (lf 3440941))) (node (node (lf 118209782161559) (lf 918821190502826014) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 91269867290656) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 828743699054985236) (lf 7315693605) (lf 7315693605)) (lf 3408225)) (node (node (lf 18144022421519) (lf 14362001452) (lf 18144022421519) (lf 18144022421519)) (node (lf 119311039013061) (lf 140748629696550) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960495) (lf 118761215098912) (lf 7449960495) (lf 7449960495)) (lf 85767544659996))) (node (node (node (lf 9740061028098481635332) (lf 112155823800387) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3691421747) (lf 85221278220296) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1099008061853302892) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 1153049060304551992) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 138548666662936) (lf 5570224147) (lf 5570224147)) (node (lf 31339638497305) (lf 936833944174329870) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 8559928838321111941132) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 13745439023113) (lf 123155906297886) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 129752774836256) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1107967979624333334) (lf 7986815079) (lf 7986815079)) (lf 3375481)) (node (node (lf 1297089471455674392) (lf 688174) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 876619) (lf 1130537659237564472) (lf 876619) (lf 876619)) (node (lf 8389566517) (lf 140753461166112) (lf 8389566517) (lf 8389566517)) (lf 900806791725080606))))))
set_option maxRecDepth 524288 in
private def p26693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x414e6b390518312369a827c2431ef2382a826c20300aa3f6e2c68fda811316e42ea4087810e0004044423985c608e27b9c379005a0e420cac1951ee540ce1c09032a0971b343c48685010640ec71c50498ace3eba822c5ef0ca2182a2c5ce3b0b16411471c50478d4e1aca7e1cfc30e2141162ca838307b20eba2c5ce2b0b1638e2821cf2d0b59162e02b8e3b2076020c345875b0da6162c1628f291c163de471d5041841608da81fce41207317bc3135033809640e27d7c5970b593ca6101858f0459162e02b903b01061a34385872306f6162c6c3900f1c863ca4705858f2065162e34287890b153cc62cb8f7e8b1740f4721858b1f5e382c105859704713ca62cb8f29207e161c7988e3ea07f0dec819d033074d40f624b852aa07700940168e25070215ac81cc3e3073d3f2e1018187058e3f2c0435037831e369a794c37b0c5a3ca423c8e3f0b0e0e9a81ac37b0406163c11683a7058a11e4316503388f214aa818c00b00361d92817c68d0e161dd42d4502d9e961c72815c00b002e40a61598134a04f0dd472250258eb61b4a811c3b90b51408679786308923124424584de9f63174c2a3860a89470e0c1e88fb08943128426784a2a03f01dc7a8501d86f201841dc847f2023403c808814ca03715d47d9501987021d9280bc053029a000c04250158306369a809c2cf1ff140467fa871ea01f162c23f83a6a01b0214805c75b0d1540260cd900780ce0262802c59f00d60ec2801c05903be052a800c059013600227cbc2011f2d3fe61018ff89fff12541d84ffd801e002c0b74ffb8406090c1158fc901093fe62c1805f04593fde1c183aa8303080c07b8181058e08b40a686d11feb1de435042c380e20eba15fc2c306420afa7f9c5030a453d2603b8f489fe3124c1d54dbf8ad616aa6b0cdbd02ef06346b0417382ee005c0b946138c263fc46d482491b7d3fc6126824f1b45184e65a8cab0496329a307c209008a08622edc6130a72183a060c01d01823c522ebc5db0a6e175a370c77b0dc13fbe12b8278844315e41104fed8aea183211dc369047518be0808170842b0804018825d042918ae08081348a5718ac2a0862e8a5314ac26285288f4f1e9c384c31d0e1a1c227f5c2d51fd31e8437cc7850df13f9e1c0857507413f96314862705ce12727f1c2e509393f860db81d89fbf14142914fdd8b22178a7edc2c904593f6600c854e9faf16742f34fd587020e7400684029fa7166c2f14fd186f6018c1d34fcf850a0cea7e6c04b02613f2e1168fc98bd61a127e3c59d00d208da7e2c0830d8b1b147e1c78b0d0d3f062f5876c9f7f020c38d87890d091e6e3cd879d0e713ef61e483bd152d3eee5ff8297166d3ee62fe8b369f6f11bc7dac7930e7b1e1439e4fb387020f947d8c041073d17c62a786430be2137a7d7c37b04061b3438d822d0c3e0e9a7d6c3e30b551e3e2c885ac8cf31e3c33c8fab8ebe143a7d4c8d30b4e23b23c1c7930c7a19ee33d87829f4f0de41c74fa58d863e8e3c4871a9f43133426e842c9f3f0b244d04f9d840208527cdc56f0ca2174a7ccc3790aae0f0c1c74f97852e156401a82169f2b0ff427284169e1f0da47874f9383660d6c09e81e29f2306cc1af80d503c93e3e1a385c90c9907b60dc81ec9f1b138c2854f8b890a07be7a186b48273133426281ee826704cc0078138800b0014001840f01713e26025839a9f0f0024338c6710cdd3e163318f838d5a1d72351c7850d453e062b583989eff082c17082389efb156410a4f6187063d827bdc49307613de61058597046d0a2e145833a9eef0a141754f75809604d27b9c10102e93d9e1c18f669ee30e04104804d00453dbe3c58698961b2c3c58684de9edb15e4026839c8e2f1d6c38b4f6b8f161b127b4c5ef0c593d9e24a83d307593d961ea8f638b2a3d627b0c49507a60ec2081c10306751b2e249862c8cef19dc3654f5f804602ae0de80aa9ebb0e0c1d64f5987060eba7a8c3831eb11ac67a886b09e1719f435b47319e161cc27adc5b90bc53d662d183ae9eaf168411c4f55841608ea7a9c4590a453d463ce875c9e9f151c30643b387060eca7a6c3830b460eca7a0c1b71e811a4e3be86929e7f06dc79f469b8ef21a6a3bbc77d0eed1bce27b842c8d031a0437946598c8219627a5c78b0e213d262d182388e871e743a14f478d4e1d7a33ec67d0e611b763c886dc9e8b1d0c3ce878c8e971d8c3a54f438cf61d1a79ec1b71e793d0627f8f3f869a0762354c6ef0f0a1aa279ec5011e713cee388878b0edd3ce61aa81d89e6f17fc1a1864a9e6b164c2d54f338a6a18a22dacde90c7236f22d9c5b30a6a16d2798c5411e5f151c2f14f2d8a6a14dc2f14f2b8cfe1e5a794c5990c513c9e3308f258d5a1e32791c79f1dfe3c861a08f208deb0834107833a8d071a0c37a82d49e4313d42ff864a8d4f1e4435346ed8f221bb278fc385070e137a78ec46508e53c6e23284849e3306c427a81cc9e2f0d4409481d69e2b07640ea835102693c4e13f82d49e2313d43254f0f8372055c0f64f0d8ad216aa3b2c575073d17ae3c486cc8bd317a429f85ea8dd31a04374466d8cda1d942994f0b8ef61e8a784c6631e0f09e4782c7a30dcb1dec3724f038202008a780c1b903dd3bfe3c8878e9dfb1e743584efb8f4a1ae63b186b88d5b1e743cd467f8cfe1ab20ebc1b703ad) (q (ReplayFast.packedGroup 6 0x8dc1198535058a0e840a680f5004604c427f80c0819f38ac2bf80cf0d32390a067c019197a0e7c1238e0b00de34dc0bf83c108fe033a34cc019197a0e7c1238e0b0416093c8298e148aff32f40bf80f7003238ac1e0837b073e091c705820b049e385411c8e43201e11fc38f87790d420eae0a682c5046508e61058238873f32f400c857f076a0f1c1e08e251c5638e41c0839f009e01540298e0b1b0e168c7ff439f997a00642bf83c71c4a0e0471c83c11c560ed434c804b073e14d42ba8e410756124c8254699997a00642bf83c71c4a38e41e08e2b076a1a6424a838120d91a6665e8d67005200642bf8e39078238ac1da8d8701ee05fc34c84790926390c71d814d0d421de43688ff9203e382a34cc019197a15fc71c83c11c560f1c71283b51e72390c7a480771c161a648094f49803232f42bf83c11c560ed41e38e2507020eb279cc3810b3e3fc2797c75f0e771e4439d457f8afe38e271ecf2f0c4d38ee16282cf20ea382a2bfc019197a15fc23c8e3d0926390c24a8d870eca382c80982cf0d9a1b443c487790d0a1a8480a90168ecb082c03b85a3046d15fe71e8cbd207e41442bf468b840609c4115457f8afe3d246c3903f197a00645d2868b1c8618cc7228e411c76067408082b3096604d409985db0a3a010c79c468b8afe38f47a48d8700ea40fc65e82e5206e41f22bfce3d1e92361c03a903f033a32f400c86870d1a1a2c2bf878b0e161d6c70587110eea1b4c1018583045a0b140ca81751ace003c0148f691c860e0c00c86331c82420471283cd0ec9420600c907f8aae16a27b4c075032a359c00c859f09323da41e68e411c4a1554236904386f20e427a4ccbd1e92405483e4f4980321a2c3ad86d30afe382c80990431ff115fe346870b0eea40fc71e83830032082c03b85a307623d241e682e31c4a390c2ab857f0b5140fe81f8e14a0f3080c116503fa07e38f2834c2030b0641a281fc0190c6e390c2cf903e814b16f4052505385c6168411a4e3d9c56409c71e5037832a414a71ed0791c16385465e8057206e1a2c71e875b1c861b4c7ed50379c2a32f481b907d810e32f271ec0190b021a3438587751c7941e670a8019207600642c0837b197a015c83c8479074e1c6c3c486851c2a125c83e8d86a0f3385400c903b20f2385283ec187010d18b6173862ca0f701cc7abc20b05ce3d5a316c0190c7218b42f78e40a0f3168481fc0190c7240fa827c20b209d41b603a83aca0cb18e4720505180aa41441058e0aa0c7120426187478e8e1e143a9505180aa014c7058d87209f0b847a4504b8c66390a822c2e52079410e72182c50a5508e62d08238a07718dc7214e3d803216a431c85510aa6390471e8e44a06b17bc819c5a10c4d38ee6b3802920a2021237fc19f0dfd006671d8fcb0031408603a906289330e0c03a84990761060602f8180875f0e0c03583ae9ff7039469b46978f121a5a7e5c3b50b653c560d086ff807a026234ec56b20651a6636687890d0a01fa344c79d0dfe0c7200cce3b0032419471c40199c7641b400c458b9f66389200cce3b0032162a337c53f0b59006600c806d1a6e38ac2228e3f029716448214019997a361c80a8e391b4e32f481d801900f2361c0a58e2b1c16163c1bd804f0016005c5d280810d0e1a343c5870b0d321c8c80783a71c8611e43378d67026212cc27d80e11e29052e0a58689033a38e2344ce2b003232f40a5804f00f238e40bd903b0102068c6b38da71b0e05ec1bd86870d1a1e2c38586990e46403c721866f8b2603dc81d80e11a12070408e85ad0ad615a48278e24803332f471c80731b0e40540a5903b00e6361c2cb8e2b009e00641bd80810d1a1c2c391900f1c860b8c11a40cf805203dc0678080829741b47158cbd1f9638e470a804f029601cc0368e0b1a6e40ec81b858f04860dec7fd808504e21a343458e3f0e161d6c2c887230da60e9c7ed8f2908f2390c1629020829740ec70a804f1b0e19bc0a58e0a8cdf061c83c414b9c2a361c0c3903b009e002c00b806f1a6e369c0ef80810d12052c3be86bf026206fc0fd45318ace02220a5cd6701ee01bc69b859706f6013c343868d0f161c2c3888723201e390c81a83e31c4a033c23c907a819f1a143c4869d0d1a1c2c39186870f1619bc1bd83a7029614c40678008a06b165c78690729f9738ac0278fcb00e601b47058e15197a34dc71c858f0486080c0bd903b1ff60214138868d0d1638fc385875b2096164439186d31c863cbc81a501188fe0b2c8084fcb9c56013c70a8cbd1b0e3f2c705806f1a6e165c2229044a0f7359c83d8e410ac211b41c8507b8ad217bc308860b0c5a0a141a982b8a0f3090c0428fc920ed3f2e121858f1f9541de1638f28a0eb082c7a450739ace385472082bf0536238a838cd6702fa369a2c5ce3b0b1641b465e506f87020e7a836d06d0b6541168218e3e9c7b411471e506d87de38e2835c1df129d41a6163822ca0bf0e04023905e854f0ab4153833a9fb7080c7ed50678b6e1732832c3d90b65418e2ca838307b23ffa830c5430a8a008a812d0250e41417e214839ca09f11b47204f7b8706164c1ec8f7a814b029412c504b80aa0b24825822c8b1738ec827858a8ecf1e2c3b38532a0bb159c2d6505b8b2616b26dfc595079e36fa82ccfc30101413e8279057a04e385282ac3e30b65) (ReplayFast.packedGroup 6 0x38c62078f989c530ef41db8e289c57101420784111c4638c42b8839c9c4b36a41de8da49c2b019c8048e148efb0bc415f8d651a0e1df471a4e159eba000c6c3cd871c59382e05e80229b4f14147804d87887a34e26b3c4fb03a91e7621e843b1a791e4600184b50f111e2e21f8e328f1338b41de8e468f0b1674820477d83820a6c492477b8b460ec23bcc59507611dae2d08fe48ed3166471e47638b723e6a2dac5b51bdd00661c080188ec3068c814475b8b2216ba3acc06320ed1d5e1008f7c82ef063c0bb470d88a23e520e6c1b1039907960d981e4842f080410b41cf8362073a0e8c1b103a1072e0d881ca87270de41c941e78366079a0f1c1b303c508be101822e8453080c11443a786f60e9a115c20304551aee38686ba8d5f1c3435747058ec61c12396c7630ec11c2e3b1872c8d1b1c2c34646758eb619d2390c75b0e411cae3bd872a8db31dec36c46ef8f0a1bba36bc7850dad1c0e3c887028ce71e4433947278f221c9a3a7c79d0e9d1b063bc86c08e6b1df439a46bf8efa1afa348c78b0d2119ae3c4866a8a671dac29947558ed214ca261c75909851d4e3a984c28ea31d54261474f8e9e130a382c75709851c0e3a884c2863b1c0c18e47018e0a0c72339c7010639002633980088cd719ac00446758cea002269bc6510ade3ec2684c1a32055157e0318f2885870e0c161423b841608ea110c209044108562af8214997b092c7cb4ba587023e225d1c367027123a603a8f668f870e047c0477580ea3d82083c1bb020d09661068258846b082c11a4403870a100a0e9c1b703a507560db81d483b706dc0ed421f8412087a10dc20904350876104821c8467082c119439b87020e6a1d0c3810741195e32086568cab190432a43b187060ec2146c20f05190866104821883d706e40f541f1837207c20f4c1b903d1196e320865a8c5b0d24788439d87020e721ccc381073112662cf8498875b01cc79840a5841a02921c8c06f1ef1033e1c08f6c803310941ce4003875a38ac06780631c16082c001801900ce18b41c88e148c5b00641d68e2b019e018c3168e0a846f008c2a182368e8f053c01143ad8006006403383831c720f6c24a83ac8e0f01a482040198e0e000c71c801900d2361c03086711c551c1e0018e39003201a406786718b460f6c7ac40199b0e382c00c86711c711b5603583b28da3130c18e87070ead19c6001805f019e01ac1ed867100061bfc838467180063fec001805f019e076472182cf0406000c0d280cf07b601ac37f809901d6359c01280411b4e342407b8e2503be0de40a490010ce21a7a00cce391b0e382c70a801900be033c00181d92075162e035838f8b363d62116c3db00d63d420ecc3db0706124c80240cf8006006471581d9019e0ee471c8e252036390431c86330da23852067d05703b204ec06780191c5616040018ba30c7218dc18282fd1c7239042c5901b1c4a18b4705822d1e520e3c6b3462d803218b471c41d9819e361c83880cf02f638ac0018019174a00f471c86d5076a0ee47128381203639041cd84b90c7213dc70a8e450dfe0dc4075801703b204c236ace2b0daa000c715820b01ca34dc2228fc71c7d1c8e2b8905e8e37141425b47078ec61c1a067ce391c56000c00c80cf0772389480d8e410c72415a1cfc0690471033e0678e2b073e1b56705822d20ad1a8638586d4845b162c00c8581048a08b46c386a120d108b62c58003034200642c08067020208b43c4876d0b510e7e00180cf034200f4715801900d20e7c6c3871b1c2a08e478a8e4307ca18cc7128e4105660c3c09a82c501ea407238dc00300d2006431b83ab1c850e7e00c839f1c2a18b631b8e430b42125c31646cd848a41a2116c20306f61b3438d822d074e0b1423c81748e3f100421842db85b60cea2c5c003003215442ab858a819f409c06747118b32189a368d0451c851a867e085a88d3301041f29008873f000c034820b07230b8411940cf9c72385400c8e2b0006033c1dc8e2520364192067ce151ace0064715858100062e8c0678d8703360e7c71285570d32382c10182450c6e390c1c7822d058a40f21c7c03706f61b3c36a878b0e161c44391838f07220e9c235846907fa130c3a384848d33000c0678d870032019c70a8f5720750e7e001901b07ca41ca067ce151ace38ac00180f7073e390c0678e0b00d20eaa067c019048a033a1d5c5a120810e7e1bd9010819f00642c0800320d218e436a8e410e16406c3ba8e250aae408a001c019197a0e7c1278e150006015c8288e2a8007006465e839f048e382c3b280028183168c8204003803232f41cf82471c16082c1278e150006033c6c34003997a405400c8e2b0b020dec65e83c1018211e41d3871f0ef21a8438d87890d0a0e7c1238e0b075601bc69b808100061a621d5c0191c5616041bd8cbd0782030423c83a70e3e1de4350839f048e382c10586d100060eaa368ccbd003238ac2c0837b0782030423c83a70e361e2434280808d33400c6d340c1803232f41cf82471c16082c1278e150182033e17080730465030671c80191b0e033c6b38cbd073e093c70a80c1034640ac72082471c16412c2bfc20b20a503066c38e39197a405465e8019073e093c70a80cf1ace068c715837b0782091c70582391c86403c38f87790d4211fc10585a5174a1f0c47483f50096))) (q (q (ReplayFast.packedGroup 6 0x342e6938f628183002c0608d0b1d6d1afe35f8eee8f171e2c82046bf896e33cc6858eb71a4a355435f8ee3048e1d9473746bf896e33cc3888e53047e39bc03b843f0d7d349625b8cf31a4a3b8c1c88e6f047e394c2b685950b62349e1ec8ed89a4b01c4060c4b719e6091c0608e6e9a1710ec7668d07888a03a46aa4cf9830637e25cec2ab04312bb60348098924b00dc14b821691a3017c1639078917f125468547a78e7a1d4a3cec577043d1e4629a8f588f1714d410e476182a6041a388c56d04391c263b785a8899f133c29146bf9eca3b3232fc7a70cbd1a3e21f8d54898715e410e44b781e203946aa8ecd096e130c76c45bd80820e6a261c0e51aaa130c1ed83eb0b7a3ada261c4c30d1e35cc07880eb1d9a37e468e86bf1d0206942d98ee30e1205f46cc90090d3200fc75182911ca6103c12089aa8e1335cc6fc8d1d0382234445f824103a6394c1a886d1807e086235fcdf90d1e35cc0c580eb098603946aa85b31dc6091440d88d11032022c048819b141a41ac6cc44c389863b641da86bf0b663b8a35fc3b5077a0f0c75b8ea300d6010480d80991de6069431c8e808d1f00f476c81a10d1e3adc03583db01311a3e072868f1aa91a567b582f7042d1a3e07885bd887a3b32261c0f11d9912de7378e29087e3bba21cc12906a213fc0eb4435876a0f3483f8ea2885f160c123822a852310bc2648434813b390c23d4005800a02720fec5bd014503fe28787030ebd028e0518258800b001403480030f0a03fc3c541e1880e1d3a07fc00500d23d3207cc59120b90016002809d813a000c69c83ef07b634ec69a879d01f234c41ba8d4281f318dc31c868f1a810016001843d013a00141ee83ef1c590016001843d000903d62068f98800b03d404e800303c203e407f83db1c5e2e746d28d85087200140758d06800b077c02d800481ff38b403586be81eb027400180eb087a03d407cce0907b6383207ac1e106f20e2407f806709860f6c7178d070522026c01981fd096e1c2407a824501f205d4709803d05ca1d8471d44c38d7e38b20f0c1e107b61a520f0ce2d07a2389a07fc3b5033606647238e0d1ad2385c31c858300b618dc7258e4d03c2392422282711c5a08ac1e885eb0986389a002c09b08f607f4387871301fe03f434b869301ae001413782690386071436841fd86f2016c10181fc8e13016c10181dd01aa05c40b980f5058a19d4369822e86470c8c7f042dd85ba05d2366c05f0d991afe21f83b30b36392234ac3e51c451a3e0f08d3e8a5b13dc21544c38eda41fa25bc203087a12dc1bc8e22896f026c02d8291087a388c019847b0e1e17ac335907901ea0b140ba41fd813600cc0fe447b806638c20f0c5ef0e2102762d9809c81f71584821409d88f634ec07d8d2703c202747d48d39098612dc712896e898704fc525447b813a342c001843d096a38b20f0c5b303c111ae26885268523160c2c78e2e83c3342c3c8809d81d602720e3c34d03ad05261b381e882370a1c08340bb8b2640e204ec17b01f6000c0a48d87034206940e38d0b0a5a2bb467c8d331a4e34946948d311a6a02742d98d3a813b01840e080f7081e00cc71b8e3108f61c4c38a86930d7e1a6c05c80bb023a046c21b809d067e11ac14884c30e1207840fd452d8006342c296843d1a0d14b600180fb0292361c0d0817b038e342c34a8379124a016404d8033081e10f46b28e1501ee02e434786930cd61c4c2968fa68d2b10f471141fd9e5238c20e3c1fd1c721de40e341fd9a16360c21e8e231a0e369470a8033081e026c0ef80b90d2a1b0422981fc9b0736141db8d829b0f361c69c4e37806616047188e35a05a0e9a715c4d10a4538a60348784924b10f46c2477d8e6a1c4a0a4c04102921df467c8e290342069480d8d251a5234c469f82bf03820a6c49281d509fe0e6a714c77d1a712e8635d84c28efb052402080031a16361c0d081a5203610f43be4a0d83d6133c5d0477d857e341c6d28e131aca38d4715877d0536075427f8a0c9c4b14140f54e159a0e36940e08d649b13026c7c34d878006342c21e8e2c9ad3385c72382451c19342e0358f5c8ef301ac3bc4ba183d207ac194832b09a2041c7af478b887a1e2a0a4c149008224d62b5906e829303ec001893500d601a471e81491c4924d649a8d3b1a72069480d8d310c7234fa49ac0fb00063d7471281490f0a24d41de878a926b10f47174789880202aa38dcb9f1742137a0a4c789034a38fc0d0817b0e360dec1de805d1b12342c7078d69058e03dc0ef809b005e080c0a48ff500111c6e3c48e2f1c7e406c31c8e348393103c7d340fb9e22385400780fb0006019c0ba817106d21de4780871b1b0d071e69a83b71a6503ee70a8041001e019c0018e291c8a3c440b8817506d203ec83d82e1038e34d43c2879c838f10f47178e370c6e384a07dc1dd007a00ec0208025000603e467c8d331a4a103c7808d29098a13440e081d5085a24d207cc43d087238bc5ce8d071c463594704809b06f238c4101805b0e1e1c4c33586970d2603ec07c800501ae07240e3826904de1b42794c66b0e1d3c460488e149c53019c7144e4580ce3d72721cf3b20fd38a67ae8e291c5e0f0c7114e41a0fe155c01b876f1e96410a71fce19077a384a71ecd3b077a34d271dce350c6638da71ccd3b078634ca719d0250abd) (ReplayFast.packedGroup 6 0x19ca355cedb19320ff47378a3b144609fc19f86ab129213ec1a681d702123ca437582f70546180453246ab88be11340df86ab14c93bce31286609cdf0ff476d8c99089a13c42e48ef3141639bc49580b708321c94794c6ad1e2139be76d85c909e20ff422684fb069a39bc7f04ef3868e172427883fd1932113477985ff0c9e1e343ca86ad0e56106405b89311e230d74781c61d0cc13bce1a385c909e2113427d834d1fc202b420c872b0f2a17fc32746ab89d60cfc35585c90c06193c3ca87970e5619fc20a8eef071624e2355c4eb14a225241c580b71dde1aac20b4eef867e13ac05b8ee38232074276dcc9908ba27644e689e3139613c476cc35d0c3a3c9c79b4ed78b2e08d2766c67b0f251aae39586aa9d6f254c2d3896e9d471d2c3d24e6f815a39bc7c74e3d8aee086a6f5c7930cf618fa6a3cd471c7e3ea42e48deb1c7a07cc4894e81930229444a489c311fe169c0f98de89cf73b5c76d85c91a8d39be3ca872b0831394e2fe8a509c9329142d389bc9c8b26cc1808a129a37012410c4d038bc239ea67fc13b0c2a0bb267ec5c909e23e3c3ca872b0832105405b838b128132661b2845d08be03a407880ef1b4e33f44b789530b662564725890912ee02dc67f85a712ee256464c807d119a38bc1a785d71a36260267fc97712b2199c2eb89810b4e346a67ec0ef1c9603a422e845f1a06148433385b319fe39146a38e3f19fa3a8a71fca3f0b4e26e26a3c9890b4e274a67ec0b719f933fe2eb85e91a8e33fc7378e5301aa39244fd4cff99fe353c6a680b70bc227ea6a6c5e11391351e2eb891b124224f44a480d51a99340e07780f101d2117422f8e811c96351c7218e3f1a05351e6978d51194234046a38ea39272169c4894d4783e63a8c05b89891a8e2362751c9b911e2351e127830b1a8d3a0622f85b29cdf03544e44e5381aa281a726c56d0435392e27d8f3e9a9b17246a64d039c9638bc71c80d513f6272449088df016e07cc6814e4b869a0d3c2eb80d513f627244908a071c9302dc68dc5c91a35391e10d82190a6a002c8204e459c7e390e06a89929c7f03542d389f29c7b3ea42d38e3b83e624e271cc4fb1fc138c603a8f5c9c5f0d9418583769c5b15b4713c03f04391de61ee8778810f063449286c5010d38960368f028dc7163c115442f8ab200ac34386851ed617ac3ab8217085e0cfc12b86e29c47141c0f646e38b060154217907904fe0d6433986e304f13856038838e81f711b407d4e1380de1e12704c5470c2137e62ac802b0b06014434386851ed617ac3ab8217085e41e413f833f04d209bc34486db04c53696022821c9a8301246a04d998a0e3c026c3c0731efd35560248577056e087a68ec45111f933ce3a284808d1f011c1cd45bf879a41ba25bc579009a0e82246c581078200ac2ac8488886b16fc12c4421805a0212060c5e901810f3e2a385370c2103061e78ee31dde030421084351ca615642be85a9091a3664210868f1a3a3bbc1e78ee30afa030425b8cf30ee6402c35f8d5500da369425b8cf301821a3c68e84211b0d33e601380828d7f009c2a8c051010510d676c8cf920161dcc2108eef079e3b8c2be80c120fe16a435f8ea30aa23b34026843b086a3ada67cc48d1b3210843478d1d1dde0f3c771857d018212dc6798cf9009e369602a80571cde3adc6d28ecd013a3a8c76c8495079a1dea6d2c5a30eea3b6267cc421096e33cc3478d1d004e0304041448d884212dc679868f1a3a009c060805319f2369472984b719e6014c210868f1a3a3bbc1e78ee30afa0304343900b1e961dcc2468ecd087635cc23d8eb70aa23a8c0268ed9086b10d4837448d891a3b62641c2b1043d1afe2108eef079e3b8c2be80c10b5241fc2a88ea307be320a246c6850bd612dc679805308421a3c68e80c11dde03a46aa84450d7e3adc737848d07a63d426d2c4b719e6014c210868f1a3a3bbc1e78ee3018215646b94cf999f202126c3c0271b0b1dcc80580829ae7009c2be8489a05e020a210c3cf1dc612246cc8d731ca615642104d73896e33cc1da83cf1dc60f1c7518c858af2320e026906e89130f3c77184b719e60f2476683c11d6e23a476c44218d1e347425b8cf3004e03040298c8319f201fa20ec41d08421222641c4b719e60f3c77183c71d463b641e08eb707923b341da868f1a3a009c0608c8519061a1c3428f6b0bd6085c2468d851ae6122420e8f590a6a14fc7ea4d7388420e645d285751ae60a74779448d879e3b8c77784b719e601dc038848c9b0b12dc67983cf1dc60f0475b83b51eb912367378d831aa91226246848909bd360e138842e9ad3012c80c4d65808e00623a8d0431f4e13ac23284190e561d426a0c56d1a6b0abc10f43d585320f52683c5651f4d1afe2c480270d7d0f562b18216879f16cc6838e5307aa0ed425b8cf30d1e34740138d3501823bbc04186871e9607241e78ea2839315940e44d079dde35042ca8eb70876341c76643d59d9a0f5475b8d079a0e3bba6a0c56d0b590f3e1e7843b1d6d34fe2ca85ae9a730a141764d35896e33cc02a80511cde0e446aa468f81de1a3a699c58904551a3e3478ecc9a5315ac7d6468f9dde03843474d0b8b12015435fc27101063f2411540c19dde1afc0608ee30016342c75b8d2908763b32694cd0b1a0e3ada693c3e90b6534962ca83d90b61)) (q (ReplayFast.packedGroup 6 0x4a409382190212392c05689d3136639145228a13067e180410982a51c3a1bc42ed86e104ce38ea36fc9d3206e0d344d98a451ff228fc4f98257207629442808f3d03ae02b4084812914260cfc1098601054a1b7c12f503b948a0d1c2e48cfd0f2a1b841308263042602b480a8a12a06f29340fa8938a05b168411a42678b86099a815c34f0cce38ba794c66720520ddc79481a3084e14a2814c34f0cb13f1e1b186251f8d409e1a5830d06ed40960378232a04702dc131501984ae089413a4fa99f521e4a80bc3630cc50a9619f821306020a9280ac12903a540462b9821c9e4f04247934f298cce3ca271dc6670cb121d64b788751c7623b2807c7830c59392631e8e490cc13f1e0a386651df6079a43ac8ed12de403c27d88750cce096c7e348759c9602f47fc89d3147e29442e484f114a20d1c43a88771c960d3427d81d7008604241b1864d0f1a1e4c35686ef1e221984515861506ca40441838285024a0bb41758073004540465288a450bfa0d1c5098303054a084c4d94d9f8c3a367a807ca4d03ee23b2802c6e704f11c060398232863b15cc10d42d186b606cc18e87010df21b9416846e78d721b9a801cff11e560742800c34d0212074a7ffc21b1ff715dc2b9865a9ff3031c7a04ff784ae098a7f8c5c909e2193a7f4c3550cb13f962788f8e8dbf1bbc36f4fd5821211c27e4c5030a4d3f1e29385290a0612d27e0c6ad1ebd3ec634087869f531cf423947998f322e8a7cdc61d0c793e5e07280aa9f2b119430d84730f3619827c4c6ad1f030d8c7af4f7f89a210c27b1c6151ec53df62168f798ae241ba7b6c7050f2d3b36276863d1d9a192a16ac62505aa3fa43304f6987fa10527b3c27f05470d0c1514f658b3a08d26aec147023235727b1c15f093d3d863a0868105493d7e30d866085a30b440ef82729eaf03540f342a385461bbc7a4c7930c953c9e2f982bc85a708941694f0b84fe187476ac22505a61be43d08f109da7096c2944a278c3618745134e9f9c5610c272dca1314a2291430189b30b66176c7228eeb1d12396c126819f19ed3a062fe85ff141d39ee3cb8e758e5a142a737c61d1d763c42729c2fd0c3a3c442fe8eba9c7f13b479b44499e1611226b8c5051e1d353613f82250e021b9413a465f8c4a09fc32f495d86c20d8c4ae473386c6198477d81e48e5f167c7fb447d81aa1784224872f0e6619f438186bb0f46079c23e86649a970ff42314d478bc2198a64cc61b1e4d1c2e08881cc8b8317844c944638cc61cc422440a98152170420144198c3a17f41ae86611e4a18b212dcc9908ba117c226825b08c61484333851f0e1610645178d4d13b133f627685fd0c9510661a58cfd1fc2075c0568ba5025210644e689d313ba23641c585fd05fa3a7c1598e74883313c42e48f8f0f2a1cac1fe841899fb351c3ca872b0f1a1ab427883fd1a96172467e8419016e24e26a5cf111399351e2788f8f13ba246c5d1c5fd0c591c2e52e870b14a116e62f0892088c7113422f845d1932096c1a584630a3613ec27c8d4b1746351c07480f101de13241bb832b0156175c6a385b30b7206b40d5812b024639ec45b88b31e9205740114d47861a16cc2eb8d471da637a46b88e3f11ea07cc4bc4d478b66175c75b8d471d012e8e0748ba29ae3175c7698e3f1ca635c408988ff0b922362729cba505663a7476a838b1ca538fe48d85c91291352e1a5845d08be297452a893d1a960c342d98e3f11e217f476a8113056635c26a5c45d13f60ddc074836712ee17a406a85e11a95118e64c845d08be3d5c2318a2f147e27ec52a8a5906b2178473786251d461992231c25b0696118c0778fe088c7113422f8c9908ba096c2318f571e9213c42eb8f6101de3d7a7b0c9cd13a6277c4ee891b07fa187c1d284650362418a7afc4f10b92347c05b83fd127224c44a289410716187c1d28465082a12043a187249e93294451d89e314ca29a41fe838b09d6187c1d2846509023d243a24f57889a117c22e8c9904b6118c2818525095216e62dc8a2f13b229746a6c9fb14aa0d7430e83470bc213b42fe8665191b3c9432545b98b7232346a6870b9476278c532870b07fa0d7430e84eb071619943cf8f498e4e105c05680b71c9625226a6c5c9139a23644ee835d0c3a353417e85fd0cca3aee31e8e498cf61e82646c5d70bd23bc438584f10bc235344f68f8f19173c94788470b8bc2281a2ddc70b0f4916e62f485d7147e274c52886ab0b923bc2231c34b0c82195c32c86070c1217cc2e185d5073214fc2dd85b90c5216ac75d85031c9228ac51f8a450d560d7430e83fd09d6322c646866509be1e7c23187029c9339247a48a2f13f618742f08e3f1dcd3d261fe8f489c9327fc51985e10c3a39247734f4989d60e2c20a87290e7a11bc2318c2509bd3aee7fb8f4906ba3aec51f8a4b148a1aac30e83fd09d611943328c8b1ea31c143d24ebb9d76297c52c8a01071618742f08ea49d7718941d28ebb1d2627ec1c589fe9e9328ac4f68a370c363aea79cc4f90cce0d3c7944f318e7a11ba12dc25b0cce0d3c22e84f91e53195c32c856f1c1338242ea4ebb8bc20e9475d4edb8bc21992355c5e113e5096e64c845d1db61aac5178a1904b62972737c3a50c4a119424046eb89f6071a12dc35d067e09fc17b85ff1e221e7c3768eff0542192c32484bf04b6) (ReplayFast.packedGroup 6 0x27c625840b154e0f1c058c0b118d5102e04f80f1189505163628cbc8287051456e814318d6027c62581bb037a06e407880e9154e2dfc584909b04ce026c02883c1078e30dc60d8c5b1ee22ebc2ac824d219a012c5988189038201fc34386911ed602e410b8405053a31fc114c5752141051604f80ef1895050e04f8c4b0163349c62d409f84522c2434b809f01622b74023814307a201ac866414381622b7404f8047070208a45848143175e06bc553802b00a205143e1826317aa102c0418df91b7e31aa205c09f01622b740238145154e0f246358c5b0ad616fa0a2c2290289098e0dd81bd041601dc011409f84522c2434b8143175e306c2b2803906f2113426684dd085608a4584820101622b740d781b7037a03ac55383c500a21f0c04187af0d0e3d2c7b580cb1a0e410c10b80430816101c19f8b3108d2043c7c3809f04c61d3c36d47c382862ebc11f824d04922f5463590d117ed1ebe2b280391f8a3e72114c0b101c22b720a1c0b115ba11340a141458d2e2c220a1c04509ba06dc26681bd0196130c21540b184522c240a180b121862f520a1c7c30f5e2a9c22684dd099a02b421883b5078a033c60d40b18f5e2a9c02a82230f8608a458480b10486432c5fb856d028a01c461b843b028505163e18d41166215b43d78aa7004e06ec0de8f7118362dfc0c480810d0e3d2c07d906b18fd02c63e182090f5e2a9c1148b09089a137426680ad086206ec0db81bd01623dc460d840f103a2434011804921a62dfa058c02700aa020c3428fa30bd61a1c10184dd099a02b421881b7037201c40368c3716a60dec2c7855f074e051c0a28951120202c47c347c38f5e2a9c0138229035e2ebc3e18c6b079209342ac90d717aa01546b9842f0105435e11490cfa1862c223e1cbaf219e306c86b844d09ba13340568431076a1f0a86bc1b920fa0f8c62d50cf8f5e2a9c013822916120f140e4871907221a345ea8055213f08fc04147af84520394584452f837606f484f4229837606f41148aa70a5e2f5421f843d18f630dc1c1859b00d63d641ee8c6b0126008c1048baf219e09043d78b7ea1ab0a742368a168a5f08a45538e290a5d434e0e08b30a1a30eb42cb84d509b201dc11c8f5907660f6424f4697887a30da297c43f18f508a603d80cd015a113407941438f1e31ea06bc2030d2e17ac115822901ae14bc0a1866aa19f024404b90cda0c23d62865cbd5048e31aa864c00b01b9431e0dc8a7f1546425c133477d8efa3e9a862c553048e16a2861c1bd0372430603780dca17f090400150bd89ea0d2432650bb878e304a85ccbd104e231ba57dcb05077a2bea586cc3b16192bde58283c315ed42de1e48559049a35ca61dc43f087a30ea85acbb1049a31ba586c4dd09aa133426c8aff161a10ec57d4f939e223bec7c950b3952a0ef484c8a9921162a7a4c5c2c7131542c684c8aa2a15f077c53f50ad8ace16ba617cc1318ae0ee461750898a7614f401143e18ae201041f0908895972b2c5f18b6903820abc58e50ab877a0f0c603464f822a193a3d7c1b703721fcc3d781f30fa542a60dd81bd0702010401150a7876e305a84fc209007e008a84dc1bb037a426c7b8909ea14b063414b88e2a1473cd424f412f837606dc02482af034604ba850c3df0731427e013802d1595427607d8b28a13700ac0138ac4871f0ed41dd838f1865426654a83b9151d425e84b83c70792303284bca9907862a3a7dfc0571f7e424a84ac3df08460e62246c0570919424e02b83a6a12315c4844508f85c618a245cc1df117142360dd81b9092a05c2845c57107be4226211839ca0c306ec0de90609c1310141478e08a10f0b244cb508583760cb419981b902e205e40ce82eaa1071b1403f5081837241f61338b7ea0ef0f4c1c750738a421182838d071009a01045415071951e00fc5cd4ffd85c23ff2836c49305d941ae158821aa0d302dc0e7506589d21c2a831cf3d008635ba0b4c16302d2008a82fc1b109d21c0a304c381070a10aa303c6070c12153a82bcf111f06143a0b5c3690a0e05ac0f650538a8214d430843f387f20fcc2ca83b28e930da40ab81e88cfb141c0ac81ea888f111c33e8748a0a3141c0ac81eca0970d842f08f08a08b0da40b381e89d2f0794358c6b10a1d33a674b8ce907763aa2750c3c5078633ba670ce9b19c20f24750464f89da180c3278fb51e3940fe1aa86569fd314047f44d6f8a0235ba7a7c56f1e9e174a722c5011c8940f6260840708e140561a890149f1f139473d8f8ea07711943a7503782ba06aa7f5c61b1e353ca63a28f079dfe2e8a781c4fb1e2d396e3d086609c8b04a46b74e1d818e3cf26b7c35503ad09e606a85e104f1357606381d4948f13d476c48759e2218747f546df8a0612a429143718bfe1804523426792de21d4133834b069e0d3436f89d3136624e45098a510602084c2ff825b06e229142ed81191c3a346c6b743718696284c1a68939069e0c2c1b88a2b0a5212a40d1819d148a176c6ae8a4a84cf26cc4f9887512de1b7c1338e45145640ac4e98a51068a396c3c686ad0d56405a72dccfd14893916722825713a539161128e4501aa25ba722c96f06be09cc37287a31e05099e13389389c7713e471d46f18bc23c1c332426792de21d436f84fb1c96075c09381290432099c1b583751e52396a133c4fb03ae)))) (q (q (ReplayFast.packedGroup 6 0x7145418241150a001454a8445155615fe2ce8f5a838b00142b98089038914c60028d27154629fc297c1b907cf169c13340b181620f9a24ec49d0492090c5c9449d977a08fc5cb446996b609345bd40b38166093406b444397e609345cb403b849e00ea205c40b17a208fc5d5440b848e09345c943e797e6091c5de43e194e607162228aaa83872a141208a8283330cb419982f1049e090c5e885a320ea01dc3ba906d0761050e61983bb182d02c6127824317a10236125824f150500ee5518249175500160dc803b021e02c40468267000a082c03490a9013e06642d180f10285066638380048287038c12590ab0005038e3428c46813f165c8564005811a02c4087800500f216cc04f408d8162043c002814300f2027c1f683e709ba1334075808d01c5035e5828c33088a31ba059c4dd09aa133426c871b15de11145d840b1807600140dc80b31c522fec06b80b104ce06645f380f108762faa0ccc3830126098a058c069041642a41968333016241d47a68bef092a41b20b7c44515e9050e034840a81af38a42b38597072216bc57a83ed07ba30ec5f540b3800a02cc0728af481670014087807917e603c40598beb087e2fea059c0eb01e2159c3ad853107ce3e82058cbf317ce0ee45f1403b807602c48248b5e816300145b1823d0161027e5d5823d17a101e603c824b048a2e4a03ccb9704822ef201dc00516c62dec12580b0800b135426c81b9007606940cc809f000a082c11c90a9093e412404b877b0285001601d8199034a135426c800500f2159c1ee90a30ef101e604f8005070614bc01d81a500f10016072809f007600142b385b3012a41842d64005807606940028095202201e2002c03b0166066426a84d9034a127404f81bb037a06e41338c2f07c23dc406b8004816702cc058c10f16b5027e045803b807606ec0dc810f01622d04033817102de0b9417080eb17262b1404f8bab01e2000c0e1908d174d070e23c84dd09aa133426c871b09360ef403186991c6e2e6a058c0b100760194034806b00ce2ba45a18b4904822d3c07c844516a902c60e1803b09ba135426684d901d6027c22184690afe0b94170867109361a6405883eb01c710b404981af038a1752058c1b904ce03c405880e30d0b429c61946718076070c04f844308d215fc170908d01ad15fe26a84d9169e09045a18239094a19c424f44698376135426c81b902de2d3c1208b43047241d42524443837606e40b88b4f04822d0c7a6820b21522d1c0dc8b490772099c205c7070126418204fc1bb0372159c82d809f02e20dd45ab41c3821e00ec0dd81b9167a019c0b8816f05ca0b845ad809f0165043e01f9010813f16cc26a84d907ba0fbc24d403b821e070c29f8537088603c4005803b007a01040dc840b0126099c2d780e5013e3d646174443821e00ec01e803f008203c426e84cd085a175c192833315822d6c5b48b1316e6103c5c78651058243545c241c3821e137402084cd007603c421683750385102e26a84cd06ea149a134c5670ba9027e26e84cd085a06e4133826902fa027c2d9840a813f05f40db81b915a2027c57f440b83722bdc0ef88cb08aa2322137c5671a7d09a658e8b25076e0f0c5908b2d0ace34920a1cc2f04ce2de203cc0791799043e078901101ca043c04c80eb20c206bc0a141c5837606f484441438276135426c8375208241740e18fa107ca0f4424e80051eb602c461d814283870c9426685d70baa15bc32b41af837606f42a4854b0045050e582824115e1043e035806901ca404407884dd09aa133426c81b9011a16cc08780030e362d6c5d583bd04cd043e0dc80b10166099c57d80e3087a30ca071c241077a2f1206bcc5704822f32059cb5f04822dea058cbc90482311a04fc1c1117101e65d3824118ad006600c809f1896050c03c8c1b01ae2ebc2b2803904020de400c83b5013e312c0d780e3186e015c05886870d0a3d2c7b58fa320863e9c2758c5b07d231ac2c0824d074e1ebc10b83fd08ca18043a787510e7202cc239810f1f0d02c60718c3700ae01e460d80d7175e00e400c83b5013e312c041824d0161038e00c809f01c6312a06bc01901ae31ac04f8c4b07d2316a06bc09f1896006406b8143954e0fac62d40d78032027c62580d7186e038e1e98c5a81af01e403d85a500320e8c1fb80d72196093c5fb812f1662038c63d8445219d03f62bb8c8281c701e460d87850b3a01cc11a857f16a60b1406080f702fe407206bc58100f2306c2ab8019076a035c071902f0d7d038e04f8c4b01d22c2206bc09f18962b7406b80e31611035e03c8c1b00320ed404f81af00ae00b404186870d0a110c7a58fa30ea2424a03cc09f189600641ef8c5a8033050c00584691836420400c8b0900e2019461b8aa7078224d46354019a102050c04f8c4b00322d4c0338075154e30dc1e080b0803311a460d81430016027c625807908162a9c0158027175e2b742bc801880f3027c625807901e22a9a03cc6910276050c066807b00f211a460d80d71b7e432a06bc69117aa080c2348c1b0286013c04f8c4b035e0c940db84cd037203bc5bf8add0306077c04d807f0fea24043438685038607040e28f8701ae2cc407e826f04d235a4344865b0f1a19344aa4691a10211a460d814300ee01a461b8aa7078231ac62d856b0b2e3eb2234c1b920fa) (q (ReplayFast.packedGroup 6 0x167c55985a3150a14fc29a83d91546001400c81b7066629ec17782cf20261b3c7a58f6b0baa101406b8a7301d22a647cc8931151e41c40258559042e29dc08c8a3281af2a141678aab037209c4234408d87b22a8c1c78aab01ae0ed40468a8f212e42c41bc82c3153e29cc3ba8a7b01fa2a0c100803902f206041c983b10926126c559439380b20f64551857d000a00640db81bd001601dc6848a8514ee09c407b822b0d9e3e1c04d8a6f084e032a0c0c0d707b202348588aa3212e2a7c3ba8a7b076a0b0c539838f1556001419683331512060403b8a8505d209c44c541819512023406b83d921622a8c54f83b50762124c31b8ab282f30f645518aaf02f218e45444179955e023407e80d7076a0f6455190b1153e00140bc81a3037606dc098800b081505e65578a83151e0c941998a77058204be236829d133903f606b83b507b22a8c046909721620b0c5398a8f153e1dd453d80590aae0de40028019036e03f45578179025e404401d8a77004a29bc23680f70136261c487881f0cd602dc387839282f303f400c8573064a0ccc0bc82bd043503f600c857301ae0f6404690b11546425c54f877514f60ed41c78aab0afa001419683331aaa29dc07e83b108f2124c8358a8905da060483a8a8489370f643378aa281fb035c1ec808d21622a8c84b8a9f0eea29ec1da82c314e60e3c555832d0666002c03b80fd150a2a241748271058e27b2046c0d7076a0f64551808d155e126c54c83bd152a40c47ac466f8c6e2adc1ba8a88893700642b881af8846428454f408d81ae0ed400c872314de0e2419283330be606bc838804b009a29dc160829d036e0234495440b876218cc20541af81ae0ed47bc801881af0f64551838f155615f40028019037606dc0de81b909362a643428aaf0aaa16a43b787711ed61cd406b8a8f070215c43488a8304c619bc01181af101a1fa42ea867103ea29fa131c57d0b521db42f5800b009e10ec54a826300e22a143458a728d2302cc00c40d787b22a8c002857d013a29bc07080d68d0b0f645518aab0afa2a640028685151e027483f8a6f0ede3d2c7b586970d222a0a34bc1b7037a35540228a77019600dc2028f988d230f645518557003215bc00280391f32382410b4685953e00144d98a9915560f3421d8a948ce3101422b449b871e126c555466f804a012c10b829d14ed136621184d889372a7c0dc8a7f04ce0f4c074849a8a631254842452f8c661d8c55744d9951e10142138199006629ba1ecc01901f20f6224ec06d01b90f6624e8aab07b22a5421d80e91531127655583d909372a542228a7288d342bc4ad43d98032159c69f83d9153d110e42487f903ea1f52205c49315650f8e8558c2907723032058c0b10ba50e3e7ad801884d3006c7ec4239838a063480686c8810f159404341c58aca24920ccc5571f4d02261e590908077011480840058032022401d8005209206645e6823f174d06662b390110166011482e853f0baa3e8422d85b282f3012480840b3809a4042058c651156d001600281788113006401d800501122a7c62b82471799022600c80b10ae60224835803b202201340248025000a02cc8618a9f16962c0c0288c5718262ca463090bb02fe416484e40b1800a02c40bcc03b153d02c601d80b118ad02ce0dd84d509b206e4039907b05c2413c24d8178816300ec1268ba68113001401d8089153d02360e08a7e8113315c1278bee8077001426e84cd011202cc01d857320220114026842d04d202c4861808c816302c45518a85048a2a22046c0890076404400580b3000a1e140468239038a06645f5824f188d07165fd824f18dd066621f8b05049e2bd2046c5731f5d00ee0598005033200ec544808d20922a8a01dc0050166066401d9049088500ee00280b30332412401d4199893a2a0c542823d1511035e21f8a728167035c0059011011200140cc81c300ee01bc2bf80b3161a2a620ccc0d70016404400285670b5a165c1ba8ab7177208fc5ef416f8ace09a206bc08903760c9426681bd038a035c8088f7120d606640b785d684d319bc13440d7838a022406b85b30b5a0f8c29f90610332175206bc089000a070c820876520c200140e190c301e6035c02383f481af001439180d684732a64539843f1555071600285350ace15cc82081c38816070c551419989ba1334062842c81af431c342846881130714338819907d2022420580d70a6a410206bc67103320fa40e280890816116c2ea853f208102260cc845b07a60fa40e280e9064a13342b980890bae035c835816f86ea195a06bc16f049e035a0b7cbe702de2fea0ccc671038a03a4077852f0ae640440248d2703322dec123824f16be2d8c11c906b171618cc5c24199843606f40dd8f71036e06e4133807d0332091c12783c707822f045f18acb180e41d418488c2833306e413381bd03763dc40db8c1715b22cb4582838f07760704619819917e641ac80f8c73217211b448e452f8ce207140748d27081611a43c290b50a5e2c1480f84450a611a160dc82670d0a09341e38b9a8d0b06e4133840b182e407c1dd85308ce307140059011211619c469381b9081611a403b82670a620eec1e08c168ce30714005901101d20fa41e9840b0a6215fc85a8445160a09345774531986609345cf41c581d200145398d27154614c41e9845b152a) (ReplayFast.packedGroup 6 0x10a43644c178a6a0ec2609c3530cb53036280865a980f1d440eb4bf797ee3a741dd8eae97f72fdc66e83b919c92fde1e083c71d1d2fce27284e313ed0a1e2338286857f033c1cc8ba50aea0afa5f7c5690ada0aea1cdcbe307352fae30f8d94927713a427284e312752f9e30e892e8c0f0d4c303865a97c70d44096804703a51d861a887f5057a0aec1048750837b168483d81bc818b03140114287850e1d825efc4e709d2138c4a1471b80861c6a364c5710d911ac635881e2952b2f7c5f38be30482093454a4be797be093c1228a9497c732ec1238e0697bf2f7c5f1823d04922a525f1ce61047e334a5efce191c1e090c6604bd58aea182a383c351036e1bd4383833a8a83150429a860a84c7031c13142d386b20b4a3b8c4e709ca138c52b45ef857a17bc56b8770979b005c00581369793051c0f34bc58a9a14ec3084485890a3cda5e0c25704e92ef6026831d0c1e0a425a5c4cd169600125dccf250c992ec613f8b62975f183c68d81d2968f15dc3064239805a08e2537ca6f049e2d1a5d5cd311a8a09345374ba7868213bc77146bf844a0bec35f82d2973f03343a440c989fe049c06442779e0a09da5cdc2f306c23c2a391c5070e452bde1ae8af6972f270410989e08cab38f418e8654972702b479e40c9819207522f8c59f0be12dfe30d8ede96c7095c19f8672958b0d8c5628f5e8c9335bc8318134852b3bfc32486dd0ce60a541304b0994d62c244f04b5f8ae617425adc61f0c792d5e13f82a08547180c276811505452d565a18f2b1c7d2d4e2f08a04969f0a24176469189ea1a425a5c5c32051262e2ca854e862b119423842d586ba0b5213dc74902ae262c18a427784f60c5c13b4b4999323c825a3c2491a751a463488f2096870d04277811903992d0630a849e967b093473f46918f2e19fc3484b31808a1e72596c35305660dda594c559042d2c961a98ad10cb52c8615e804905752c761b181e296270d8c0f24b0d95fe00fc15c4b098b92296a242c4bb09092c0e2b785d295ff0ae456b821c95f715cc2e94af78c4a199257ac53f0ba5059e0b3816100450b361ae8447059a078a578ccb51952090465342b3856614c2577c5f50cd92ba62f78f330c151a8e751848083231ad4351819095bb2b5c6d282b88ff30d8c3fc4ad98f1a33f23fccefd0d5a1fe256bc2b90aee0af256ac07502e92b4615d85730e152b2e1a38cfc958b1e9435c839295831ab455bc3611a8d2ace12b825e955f13bc5574685881a1a12557c11308ed2aae1b38f008d5f044c3574aa78b3e18a2465c62d11961e32551c61f08ca051c2424a9f8b4218a254cc67f0f49262e4c582ec952b331465c824b19950ace1598d6e951f187c53d4a8989de044c0e64a858a8615242f14a8386ce0dda53fc3491e3129ee23283d894ef0ee467147e9869213d43f44a7383da01b478048b991723332537cc9b193a092c64f499d980631e41258bba9317168403790408f33164c31446af86923c643578798930f261c12482431b41261e654823d194d256e1b08f5e92a319a41bb49358c7237d2492c6b90f4a3b6a486ce65199a0924708406780ce05d2465c6ad1a8d232627884110c9912868169075046601cc25048b99986090467748ab850e040415c4849833a07b240fc15d075212823fcc44719fe078a3fac20f0e0d1fa63268f2b05ad1f562628f7e8f87138478b474782aa1d1a3bcc4f506921de40e647af895606aa3bdc5fd1d99084610882b88ef33cac316431b863609ca3bac07320811dc630582bc8ea3049409680228e6b11b4720472382d207b238dc12300451c2e15d82bd00920872384c8ab115e153a383c28700451b8e7c8835f20091b6e02287108dab42fc73346c9808e0e82362c3f90daa0fc235fc31b04e9158e1a881d6897b160c86243e3897a40f204ec3c30139035e2b180d681c70f8c071464f8686193a34bc1f920c903f607e90988d230d04385448d849a12320e4c0551b0500c601881c885bb041416e449b868a126a345c35d1de50b5e1a482d68d0b00e4683467180c61b8a337c57720d503ee01b80fa8cd70d1c7f845bf809616fa261c3671b4d06062ba8180809b0134261459d869e38ea298c501207d14be03b877a8443013411044d986ce414224dc4f320d111a6274834103f2143c7a39064888f0d8c3304427869213d43538eff039a3c9c316440b89d2143a1f0cad715aa137a1eccf8b03c50e4e09f81e2871f143c7c18660862b055c1b482e885b33c0413342d789ea073a131c4ff1fc108ee16c831505ad06f611d81ec835f119422384828303012c1d041798a4219a207ec3c1078e301a06bc29d042d02c62b89094811b0a3c2ed405d87b22a8c00c808d0a7e14d402e855501622aba02ec0d707b22a8c00c805d001642cc0468543000a03f40bc8a9904c62aac2cc8ab30a5e2ada07ec57b0e11017606b808d0a6a0f64551801901fa01740d7909880bb023407e80d7152a01742bd800502f21b3c38e83a7030203a41f041818b3a16645428ab30c3e157a0bcc08d0a7e14d41ec8aa300323d2c26c85d481fb2a6406b80fd15290176031805d150a430c53940fd837a06e421e80dd14e5035e04680d70b362aac196859f1566168c542833300e201d45398a7b05de09c416789ec81af02342cf85a301ae14c454f40d7811a4184012859b065a))) (q (q (ReplayFast.packedGroup 6 0x11e41718c9f17a53eb61578d1a9f5333941f483a3019e190c26984d718b230546328581168e318c7d48b2b1a6a14d43138fe30c513ea61d1864309ae134c3b58bcf00c603ec38785eb1f46327c23c87690a56317c7d0c2c50bc208ba7cbc9b5135a180c4cc4d0798ba36946834f8b98c63e1e2bb8e089e1736c460c4ce59a263c2c6728da78c6629f46d34ce599ca344a7bfcbd30c2a0cbc19a8bf505d6090c16489a69e170fa463c86150ab62d1c6a34df9992a309c7858b3a9a6b012469a4da7968e318a689c3e902f305e462c4ce58c2a344c6a3475b94fa321a2adcc790c6632521f4c75b07d233942b68afb0f1e16b47d7859318be382462e855b1b4e31922adc55d0ab630826d3c5b70af60dec5e78c63040617b4634876706ea1b3c5f88da184864132683c41307c11d6e074856d0eb6033c269832f05b22bae5c1844515d5339667283ed0b6533962d983e91541033e7e580ce94fb148432086688b1b136c265842d007610aa067ca7d019e16346d04a7d819e16341da8c851317369c54b83b91521039e7de8a9b078230aa067c0cf00ca16341da80f113160134073856d0eb629f41db8b01088a313a53ecaf9088a307a073cd3f01cd262e078858d1c4e15b42bc8d3f1869033e01f858d076a026406783810a76150c10f80f1076a0c9c19a8a7d1a7e262c7868337986a039e60c83b71891033e1da803f01320cdc26d8327066a033c0738d0719ca3dfc1104d0789b60cdc1da803f019e039c04c858d064e0cd453e8f15034a341c56e82189a0f136c19b8f97019d039e07680e70155033e01f83b5066a135c10480231f0e033a672c58d009a29f2067c58d076a136c265810f01e203ac21880cf14fb305461883b7188916361da833709b6132c19a84d704120e0c2c68d0714fa00fc0358df9021e03c407580e5086202ac067802319ca3e1e8048f15020d3dfe80d898a9bf317746fc4d078b1a17746838df9809a30620bcc64102f231e2683c58d079219047798d071efe18dc3198df9168e3144631817919293dfe26983830412132c32284db067215e42f8864118ca314c0bc8c969de7190c60a8db11de6308a6d8c6370c662f945a38c2094fb16346d88a908f2318dc545458d8b1a0f1c10487910d920f0c7138a870c8a0e0c26984cb09b60ce42f88ab515362a84197833511d229f417782cf0b4e269a4c5cf15034a0af23c8c58d078e0ed429946a18c722fb2299c5770ae614d42ab837905861e44027807500ee01ac53e8a8715422aa45588a750b0636fc55685b704e214cc78c8ab48a67080c2f682cf0a661a84117458d8bba0ed42c68aa500d61e442ee858d1c4e2a922eec2090ada262a2c6c3c506f20ed46248c591efe2d1c78c8c7518ee15842f688e916a2014c7c3907517a60b3c2c68dbf01d22c1c5e9820318e209c411786cf0bba1d9a7c3cf19065e0cd47c2d01f05dd3dfe1da88e917ea190c1978641066a3dcc17486cb18ee18d469d8c748d97190c2cf86ca9ee741d4836852e9ee32e1c31c8b649eb732ec5be4e0f9c1e2fc27a6cbf517ca2ffc39a8b1a9e670fe47ac4f2b805a03d2364c6450c860e0c3644f27892e190c8194bdd979e2d1c5ed8f190c662f7278cc6431de52a9e3218aa69e170ee407d4f05968e2ac2779c59f0926189a771c557078e3dca76fc63301812d1e3218641168d3b363218641188218cc61f8b4785622d1a760c6430c4e18a423c82c51c6536861da8da09ccb125c62c4e618c36325a720c61b1c6738cc64f498b8c8a190c1c1898a9c77191426d833909a6132c6118c09070617c271bc2d916d5383e31c8c62991310ec6444e098c8619043054df98c8218cc2a08bfe9a2719040bc8d129beb104c7d34afb8c8a190457d4dbf8c8a3f4a6d8c3b5190910861e384209b4f0f041e38c089b43321466e4d958c3627aa6c1cc2707762ae2430c61b10c11e66321879899cb30541e18c449803339460086391921339631b8ce49af3314c6b9c63717d9353631b8be49a8f300c31b8c969a8b12547184d3f9a7e0ef41e18c089a7f30ac1dc8c0e99c7338c5f84d3b8aee182a698c2d916c1344e31b8bf0917f0f6c45f4d098a6a189a683c6450c8608241c085790a9d33fe31c8c8099cb18cc5ff4ce38c6e319266ecc3518320eec552477d881a15743be845698d70d3c6354ccd8262409c09b4ccb869a074a2e6c5b704ba1732663c2af0c1d3316578824d048e3682492c361124a3e42660c4e30a1d32ee0f68266997314141b381ec995700b42ae904296630ac4598490d921a090c11e8cc299530a5c14c8d78994f00ac84f4c9f8b1e3f4264ec0f101d6000c76082151a25326e6d18db1047e32aa64cc79f1dfe42f25cbcb971441320e11e8cc698ff27742e48a5498f723c446c80b71185072e0e58f470a191c8e1b3872298e704f41ad86b098d7199c32b4c6189f6076a62dca7f208e078a62bce3f0c063ea2625c3410399079e1b181e69757186c2434a6f94de2eaa623c361071d2f261ad8bc898770d3454140d7806a035a34bc3410d2d10be123842e986f0d646a6465f86ba197a23ec36308f930ce7c2850e98271254609464b868e192a617c345039d30a600a800b019508de1058236850f048c14347f18fc217f43f84c1b9e563f92317c0730c5d304e03a83b08d93168c2a742b78a0235bc15b8c128853) (ReplayFast.packedGroup 6 0x127c07880f90aa6033c1f4876f0eda3d2c2f58b4705c607245488ab1074e03ec5388cc714f107265a38f4b01f2154c067853303922f0c5ed83a701f62b1c6638b188a6703e47a5857d0b6e154c06785f70406091c02a9079058a14ca2fbcbc315e60e9c0708ac68a673d2c07c8553019e185c5a38aa7184632441bc8cab0bee1d9a1f4c38301f2033c32284db0672134c26582090c2e0fa42f88f19045e2f3c25e85331de5185e5a385a51b4e156a1f4c3e918c9127e07880f90aa600040678c09152e127c30b8f4b0ede12f45e3822f1d99185e06783a7159e2cc43078c3f055e03ec591449f8afa154c0678be9049e41fc3b787731e96402c1d38acf01c22bf40288b71031e1082171c4d309ae168c83a8077209e0b8c7ac83b307a6127a299caa107a614ca07ccafb01f231722c3cc810c663c6406040f995f61d6a040cc1d0ae636c471d4061800230ac2ee8c4900c2000461585dd18920e0c32284db0672134c26582090aee17c45a38d7880c331443198c531e323112000c061010200045698045043a038458084451e5a313a000c0610b1a000407c80810b0e312430b8c51059231342c0837b019e1b6c68d82af0d411b6e2ab83a70e2e104c6288641164e11b44eb887d14ae17142fa87548c2f15dc10e866f007e2fb41278a9a8b0f01842c6856d1a7615b404080f900c2033c32286430412313439a8c4f0b0e16dc4c2854f0b26165c6298bcb0c2e1b6c5694617840615741bd83a70e1e3e8c3368617193d261600987108e6b19147ee43a3887a2c1a040c5e901010e7e2c682c8810310ec03080f9000216341cf8c710ada0b2463e855d019e36945718033074e1c643468e2d155a015c040843d161e0e445ec824317fa350459a818917050e7e07c843b00c216341648c7d081a0e8c06785a5147e10f41fa80e5161d03e6030858d0c8a19041cf8c190ada1cd40308c0f01f20e7c60c856d00c2303c2c686450c8608242c8854f130a2b34208888a930b0e7c36d8c18873f01846078001087610f460f8af91c262f0c12380e515210006000839f159a00ec4cd8c1c873f00041cf8b1f00920184607858d2022307420889b88e6b174460e439f80c200042c686450c820e7c5af8c1c873f01842c680cf0c822614000873518321604067806107460fd453685350aee2b94611839f1d822f0a1cfcc21183204241cf86391e992b9600087351e1529b639a8001183229b46d88c2294db00040308c0f0c8a190c1048a6d0a9e166407c4a6d80c20004607858d103a10446d28acc8e6b00043228643041215b439a8c230b2620942a74735819e00042b68faf0c3a186c7198bc281f310ec60f400180c2163407c8ae50e6a15b400080611c12314423689bc8e6b03e4000803700c216340678a6d0aee2d142c08b370e6a314259bc0f51e762cda5a2cc4918ea103423689b694db03e4030858d14da3124572c40d137129b607c8001006e01840678da50aba16042d4876f1e9603d41d38ad281f301842c686450c8203e45af8c4c81f30004030858d1f0e2b9407c82c914da31b207cc40f136e11b46408c8901f231d2572c0610b1a3e1c0008ae5081e26dc2368afb19012b960008f870b02033c39a8ae4966f160483f4ae5990200ec572499b81d62ffa000c99b1aaa01842c683a3019e19040008c51168a344c5698b3707ea33fa59bcd5518a219046fa8b37189937d62b68d3b8c8a19042e84d1380c200ec5ff8c4c99ff26b42fe89b497ff01842c683a3019e19046d2856d07ea26164da89ab0b9226125a2c00100c22d140758ad2968b0004030858d13360b246268d5518a2190459bc413137617f44db4ad7864e132c157819f026603ac7f043a7806637d2164c6450c822d7a000c99b0002103420783a7059129b62b68da515bd0e9e024856d1b4a404456f42c9881e10346aa8fad0592355401d8bf919fe31b2164cac915ca18e456d4001933601842c689b71f5a01842c68641137617f44cd80610b1a19044dd84ed019e35543228a6d059231d40008b5f190100062ab85810b521dbc3b68f4b1f4603d40008437074e2afe23287a71e390b265ff881d0c8a190c1978335041215b42a785970b260bac5ed8c910592268a4cdc0610b1a2c9c55f899b136e19044dd8b471f712afe206840f166600ec55f499b80c21634593899b0c8619043058061164e0e8c06786450c860c9c320833504122cdc15e8f97043e004c01f854f07ea10ec2c88b3493370c9c32083350ae615dc56b8b33166e10344db89bb0c06266a076c0ed1fc101860308b451a2634ec6fcc63917e134ee6898b4500c2063653e818c888311043a7418d8c72300a014c057005206340424d0789b6134c26584d715f6341a5a2cf8b0c86190469d8b4499cb32ec5c840619f522d1c0308b4594fa3252030cfa919ca01841f4ca7d192d08be32185a1211d01867d483e9019e19143218fad1f4216046fc86270c5211e424b82c505c601842f2822e80c32f0c58c8b4501f6018471a4df99f5229f42d08be10b323ea45a380cf07d229f47d68fa1045e0b1429584791bf2327a117cfa9168e29f47de822e9bf337e438e4fbd9bf21b3a117c0631f52160453e8fbd045d37e67a58df89f7b17846474fa198322cbc07d870f0bd63e8c7de857b0b4216645e98c7100c6327c23c8fa10a553ef632186270c52)) (q (ReplayFast.packedGroup 6 0xeee19c858d0aee127c1dc83bb196a03c46f0449f867216342bb83831baa37641e380f1195d123e247849e8b1b0ce42c6859187060e042c88dc7077a37322c8c3b7078637622c6c5770671161e1c183811ba60edc6ee4577876a15762a1853b0b550e661e38a76840f306c24d4205840a081c339433986720e642a485430a7615343844399873215741cfc39f16e62dd42bd8de68abb0e6443b845f1bbd0e9e2a1853b070216b43624339873213d428883390ebe0e9c44d4339873215743238669067115762ae83390702146428f8b6b16d23c7a2aec3811b91127e2a1854d0c4d0e6643b8399093e15741c08577112a2dac6e98b690af7147428b8f1e8aef191c29d854d0c160e042fe8dce893f114427a8fab089a0e0435382d7015a3bfc85e85c305222e8c4404399893e11342bb8399112a13d4287875f1dfe42f41c086a705ae02b42e1829111010e662268399110115de24f8877074e1d7c3c0857b0aba13d435785770956143c3e345778bfa113427a83830702143c2bb88a107ea169430d863a8af7157422684ad07321abc3dd45778d5e025c3e3455d889a0e041c183f10a67150c29d85ac873313dc1cc44bd88a2222a24fc40f081a1fa21d3c6a71dfe29fc236862c873f14845c785210a2a146c5c88f1e87330e141c08609085a170c05687e886730e046e942e383ee0b7e0fa88c285b70b7c16d42c98a6a14fc2ea42b180d21bfa10cc0510792020a0c6c053031907262ac85a8831b00ac0c38249010905e62ae83a6819f37a46ef83bd1bad02e6211856f0731026e01c9042810313e4635407b8a1219a2030c04d000300043b2809b00021774040807b00c2033c10480b918322f4c016855d081a080c02a8fa70e1e1c64346808304862fd45a38c75039231c40c6858902f107261c186450c86166c796854e831b2c1c21f8c7082f330642ae8379089a01c46df8c710b6e19b42f68c770b3e3c6479940b981723bcc00040b980c2026c0008081019e3cac7a5876f097a02e41278bdd177d02e604d8061081a11342c689b8813700042ee83830102018406786450c86082404d82e3183a31b4016840f15be011405c8c7d0b36153c2bb8c8102f22f5c12380550432020c3438f4b01f618e459982af17f105e61718001017231f407cc0770f0902e617180010bba31b410480b917ae1b242bb8c8118ba01dc2d183b309263b7a05cc2e300c2026c60e840f15be00042ee8c6d010200b406782471a160384585409b80c211342c6809b0592307204dc0010bba0184226858d031a0204016807b00021774030844d01360fe47cc870f0bd60b8c05c8001010203e45eb858300aa41e4162861d0d96030207cc00104121b242bb8586817300040408061089a163412782c917f22d1c2c3409b800217740408061089a163406789ab059231b4123901f17ad0006030844d0b1a000404d82c91871026e0008c09013630d42ab8061089a020403d83f506f2163406786450c8210347958a4110d226ac387824f048e2fa45e38b471fae30fc61e85b70afa2bba04dc001181201841718c39081a020401680cf0aba3e9c38785eb0ada0de432286430412393438880130a9e164c2cb817918822f1c61f8da105622fa2040c081000217747168a9681030184226858d0002033c0408c09152e30d41718c3901d62b3c23d87130d262b3c019840d09a60cbc5b8877d01ca2bf416c809b012e02e40fc88f081030184226858d01f2072404082c915510b8e030844d073d0206000820901020b8c7c383830c8a136c19c84d30996082462e8c630ae618cc2f88c6485c700fc030844d0b1a033c269832f066a0f6c0ec82e3093e402465d9075081e2cfc5128b61059e2e3224fc03f019e134c19783db201232ec5c0803b1585072607c8061089a16340c6c2c918d903e606780f9031a07246388c5909a60cbc1ed8e1507d30b645be41c9819e134c19781c9183e30541ed8e151c6d0726035803f065e0cd40e4907505c61e1462f42e380d60f6c0ec80992012069417641c980c2103401f844d0b1a033c0e48bd918be01ac1ed89ab013209140d28bfc8393018420680cf09a60cbc0e48bcf07b6385469841c980c211342c681c9048a26e20e4c2090c8619141c1859b0a9e15dc035803f019e134c19781c907b6385404c82d9034a2d920e4c061089a16340e48c6308da29520e4cbf115ae2caa0c6c0f9070619143218209154a2ab42cd854f0aee2ac43198ab51e322a8207cc0610b6e03e45528a910aa615f4206818d14e2027423d870f0e261ddc2e581c90eca2a1a0e4ca9106f2080c122866d151617d4782418d80c2038421f8a7481f3389c29a83af07b63054713857707b60184206844d0b1a190452e8a550bfa318a030c06101f206320bcc57b0b22164c2cb8c3d18822f1c2db85ed040619b207cc0f90bba05e403040f980c203e40c6c001188629f461840f981f201846df8c8f14fa317a07cc0610392127c078857d01f2033c17183e91e9606342fb83d30a66093c4d945f781f2154c00080cf04122fc412785a90eda17ac2fb8c210aee1b2471d8da1178517de067802d0332318c2bb8d06831b01840e48df900c207240c6453381f2154c06784d3065e2f941d38ac901c20b645b243e98afa154c067876f0b5212f41278bbf203e0f4c5f842e3951618e47c38ab08393) (ReplayFast.packedGroup 6 0x642e1849f10ee004c29d821d0006032c1b68001115e006c00982cf0db6164404c900901ca17b40f4871082e3157400cc53b0026065c00c821d000500662a4853b0baa065c19280cb07060e0429983f5032e00640b8883d04ba03ac68a4171803220f412e8381070614cc1fa819706ea03ac687824b104900661c085490a7617540cb85331d8a0e0c00c832507e203f40b88ecb0ca63c7c1ba8e790c6e123c0604325832e0004334836e82e318e41ba8e788197004c1c0801f1fd23b3c065832502e234621b7c5490a7617543f44197800212f445740fd800222bc0cb84cb0c82152429d85d30c1203f2196caeb16e107063348e2e832f03a432080010cd22a141c18b1118861114647417184ba20ca07ec5490c8214ec2ec84cb0e6a127c6264001950a152429d83830aee0004333851d0a2e14842e98519093e006478f8c3918fa10ec6264001800213e429d8a85070615dc27b85490bb2127c28d8eb908763bc202ec36b06de1cca000c05d0a0603f43e88001074e150c2a686270fe103f60008081069e0d9407e837682870ef41e48cd881fb0c1c5e2409b888a34b202ec527000216742e183a70c8215dc22685151e3e0e7c2bb845f1a4e099c07883830702017407e8142800315dc00085150d1a026a000ca850b560cb440a85490a8614ec010801b0026153400f85270a061414313800102e21efc2e880cb093e347c6ba8d9b0382065a3dfc5490a76174c28c45ab950a15dc2a1853b0a9a12a425686270c1616ac04d85150a0a00043df8266865b20542bb85490a8614ec01080130a9a174c40b84a90c4e3334196832f06ca3c7c3e885150182146424f4817902a00840098130902b392c2a4853b1ff217542ce849f01de038454283830af6178442647f18036007c06e8a8507063bdc75e84451ab51f1e7928fe48bc713b4232811518ad026e04d85e28f7f0e043e387bf034a1fc2408c45108a621aa402cbb9202d1fc63f888051dda18d473f48058c6618e474547f19d123be431b8eea8eb7152429d875b0ba9146e2a4853b0ba613dc28d87e99d9e127e24f88b68fcb205c40e8f8f104d1f862548e2f0a551f4630e88608f8f0e0c1c08e9b1d5a0ee476347bf9d4233823bec98b19b91d6e27e85d28b2316441c183811b9237541dc8de08e6b0e141c0844d085612f2399c549003e096419d4711902207d43f6470989d2138c3f046db87060e0436d8ce907721b8e1e08cda8db70e0c1c08e8d07323aa2362c4b31be517de1da85f68d4311442884693860e0dda2f6c34d0a0239145e285ed0cb51a3629d854d0c150fbe13183ee8ce713bc30bc6011e3917de25c82ce8be3095c06a86e28bdb152429d8ff90ba91586560878c87df17547f441db86aa076a15ec34b05790eb627f8d5c870f186c791844686670d2c186902706522bfa0d6c09703590c9674d84131a310af6142830705790656142830706ca0ba2076c4511f1d026e04d8f1f18ce03b40ca8b8e832f1eac3f2813f0fa106561c08c25036e06e4010801302622ce423688050fc207cc3df40ed81363c7c192832d01da06540d18376832b0c94199830d057903b604d8f1f064a195c1c08c2501da2ce4236889f0bfe2152076c1b70042004c09b409b866a0c9c0308c69013603b40cb806117760e0461381951675065e0308bbb0706310c19783810342065c0d18d8318062e4414c8cbb095617c2076c2c103460aea04dc6410a86153404d80ed0c4e325c2fe861b114d03b604d8c6901da0c9c03083350042004c1c08c2708da2cec09a82bb0a8615342fe8387060e18a21c3c641064e018419a82bb17760e0c1c384a5192e156c1d683ef17c22ae411f882681db00840098381184e11b459d81310c8203b42fe887a81370e04613856100c20c9c19a8021002617b442a82c1057604c42fb80ed08f20e04613806117760e0c6218543070e026c3878fa3193e2f841178d87094917de2a1854d1122189c73045f18a8615343138e6110ad03b61c18c430702309c19383b71b0603b462a45ed80c22eec0108013051e0a7409a8b3a8bc70e141c38c93192a137a2eec9871935072e0fc8113039516367c1850a8003000440a88a70c3637946fe843f0e6515de2998576874f13e43208385070e0e9a2bdcec91d6a10f46a943a783720e9a2bbc383070215dc22f83f08aef0b3c43b449f9116172441e43bb86ce36621d3c50509bd0b3e1678383070215dc1d38e8f1d5e03c41e18ea6874f03c41d38e9507723afa1d3c3bd076e3a7219ccf2f08e10b3e1c08383059e15dc5fb42cf87020e0c1da85430a762fec2d58cea832b11b414e8854819f191c33440018672000427d87ec80030ce432383bb093e163406785430a76008400d80130a9a0e041d3857b095a129c19a83270002182c3138b87171a1fc40eb813505760c1c7aa819510c22d841678b3e874f127c06785230a060e9a2c6cde7070637742a485430bc610ec6ff45879bca147e21d8dda8a3313dc304449f88be033e0678876877706dc29d854d0fe2182c5c240cf87060eec24f80cf16f22dbc1db839e893f0e0c5b883b90aee2df2067c49f070a0e1c28c80cf0a2e147426f40cf870615dc0674519870a0e1c28c851f09bd127e2c3839f1be50eee1c08b6b1ba62da42bd8dca86730eec1c083831b8e0ce42c685771b9a0f0465680f11b91))))) (q (q (q (ReplayFast.packedGroup 6 0x39403481a501e2026462a8b911e023ff41de8cba802301845dd801100ea31e4120806c80eb00441f88b3b00ea325c0308bbb064e0cbc19a85951e1a3254160829d00ee309c2368c69204218747c28a0880ef34a4634401180021914321807f00ee31e42ca856b0a9e0044837407780fe31a403a8c970b4a02ec03b8c5507922ae480d855a80ef31a403f80611776156403b8b3b01ae1b1c3bb8075192e36fc647818d084a04bc573418d8b4a08a42ad412f80c22eec2ac840508461734643407780c22eec2ac807f18d216fc2b88ba5190e101403b8ae704ba0854363877720ce36fc647407780fe31a45d285bf0a6a02ec2128c55079201da05dc4d3065e02ec67240d780c22eec01a86430c82085c06b828f1fda325205dcc690176125425a40bb809e134c197819d19c901fe634807f017604bc4748b58825f134c197813b19c902ee62a807f184e01d464b86450c8204bc4d5840d190e176413780ba825f01d464b864509b6132c320842b04de31e43198b03192902ee2b7855a80ff309c03f8c79078e0f0c55c809f81e2315203fcc2718d201fc55c83c51a4e315203fc595184e31a40308bbb064e0cd40358f151e1a2cec160812f192901de1d78ab880eb3c64634406da03e2f82027c04f180601b43cc8c970c6a110464a406d9806190463c86391a8e2ba464a404f80da01d4621852f009e31e46a3849318d1013e03680751886168c027832f066a31a47bd8c1305d901d6000806d04161914321807518f2165c03f854e80eb300c0308bbb013e2ae4124802b0782156403a8b59031a1a1c7b583a7042d01d603682e71a8d01b61628c0300c22eec04f8ab9049200ac197833517c20bac17484991886157c3678f6b07aa325463483a7092e085c05d855918f1013e60180611776027c55c824900560cbc19a804f058a01b403b8be105d205b403a8c430abe1b3c7b583d5192a02ec1d38b2918f101de0278c0300c22eec04f8ab90492191432184d3065e01bc03b8073046207c4621826900fe31e41e082d9131a0e0c4a7407f980601845dd809f1572092419383350ad215ac5f78c951b060a644cc406d865e0cd4175807305d9013e60180611776027c55c824909a6135c027807700e6310c5ac806d192e1294165847f134901b63218a9e809f013c64b806d154e310a036cbe10b1e013c64b8c0300c22eec04f8ab9049200ac3218c6900fe32541ea86c30bd619c44688b5900da125c588863104e21664647407f8c822ba2027cbe1009e300c0308bbb013e2ae4124802b1fb61b3c7b583d5192a01fc03a8c43093e123a03fcc0300c22eec04f8ab9049200ac5f0804f1fb61b4c8058b59030e01fa24fd0311b05110632186410ad2182a1d3c0611776190414782990bb6325204fc0f100c2110404f899d18f2351c0008c550c8a190c24f8be1041603ac71485a10a9e2b9c1d38c8f0ae215f404e8c26893f31a40ec8c430876323c2cc8ec0813f00042208c0300c22eec3228643064e190419a809f17c208f440c848f192e164c2a7856917de3e5c64a448f865e0cd430a82eb1f3d027e075809f074d110662a8c0300c22eec26d832f09960cd42208be1047a123c24f8c27076e31a4621902103b209bc5ac82ed192e321c21582cb081a268a24fcc550882123c601806117762f8411e8c690ad6300c0308bbb064e0cbc19a869d20361a6479a82b919522d641768c970596265a247cc79077a310c63481d91a8d110662a832f066a38a42208c79077a0f0c6218c69184e1a647b94441991e31541c8843f16210fc60308bbb07e2300c124823d15722f840348f1518d10fc60308bbb07e22ae412684118b6631e21f8c6ff00d603c40328c430773315421e8b10874f321c62a80611776136c265843115ce104412e89ce86e30dc47408a14873f0d2405b9002818b000405f80c4870b00040618e0a87072adc77d8f9087033f546b7436f850a1fe21b5c73d0e510c9630d82dd88ca138c285875d0d5a1d0c330865d09020c6422042cf8bfa13b47ca42a786c208de2f08c328397376c6fe80fd8876379202ec8491505006e1b2801a803f0c1c7bb40199b7237f41388d2c80271634788400180261fb402e8001115e00640fc87ca8033000402e8019003e116c0e580fd0bee21b20e5c00100ba17dc3db40fd800222bc00987090032113400f805d08b614343af86a70bee1f6c4178021868a2a2200fc001115e004c384805d00321134286875f0d4e007c3d987ab09361eea00fc7090fda20f444d888b016e072a00dc3071a71004e00c801301de3cf2009c001115e06dc02e8019089a03f42a485430a76008400d8013003e3fe407880ef043a16b412c8237199604d43f28a9506d60a9a148c8b9051b08fc1268e6a832f0b7419d4171849e092c66140df9bba1114697405d80360084009801f046e0064078853b043a03f42a185ad104a00842a68a9503860c2c186828d00b9006600c80df0522150c29d8383070203ac2d683f481bf21dc06f855d02e21b6a06fc0190522037c7fc82cf0a8614ec00985af2012065a148c385070210b43ad8290832f164400088af02921c420b8c00108a622ba065c4e70cf2193200cc001115e006440880190a8614ec2d885490a76175406580191d8a0e0c75583811d320ee429d80210036004c00f8237043a1b5440d40cb82e2) (q (ReplayFast.packedGroup 6 0xe2c20a41918322078a117c45f0a5108a609f8a7a812b1cf435a408f812a023c01142018142010c00041f19e02076618f8fe0838b01c47ae41bd88ca120a0adc4f708ba149a0a8c15102b603120b4c04708520e842ba865a80030004712416780021c8a097c001180d039e00087608177000430340b980021fd204fc0010e0d0236000871a810f00043a840858002059a03fc0010e8d01de000816880bf000450640238002008a020c3c50d0900f62c18055049200ac01e907900820bf404240418ab21a54343403d80aa1564124802b0d9e1b4c7b5900b042e0c0c042403180aa10bc06b4011802201fc018803d00be021c53e80411a8a0104197833505d21b2c03b80bb011a314c1e18c22811b02341e18d72811b02ec6a6407780820cbc19a82e90d963002020c33501ce169403b901b00820cbc80482e91802190c31485351f65021e03f8031011a017e05c901f00be38a4072809e80bf01fc09780b9002200c401e808700be06f47938c00837b018419a83270572134c19781a719762cfc4718a8102fe2c52043c061066a0c9c15c901f0b4a190c269832f0c8229f430680bb0a6a15bc04386130eea32ea043c06109a60cbc0e2826714e606f40438b990c6e2eda043c1d917d2302454b8087164507662468791156904be05c801100fe00c401e901f0b4a0184321832709a60cbc3208335032604bc15d8d6914fa1504305856f208201bc16c8613038b01845b88b5d15022dac5ba8b8100562cda0c9c0691e2904be03f8031017219042ed84d3065e3dc41338a73037a300205cc01100fe00c401e901f0b4a02e453e80e681730cbc19a806900c61a640788076813f134c19782d9065901d6232806d89da315a031c3ab05da08ca01ec03d006201fc031864309a6135c3b58ce280c7407c01ec03100fe01d401e812f013e2f3c5f880631542018426d832709a6132c19a84d7078e2ea46318c150aea35a405c8d6505722cac62e83e1052e09744c140639542018419a83270be60aec03a83c1175230c4015806d07aa018c36184990bd61b345a6418d9e4a111a097c03100fe02364d9807580c2023403a8b98811b01841258245172900f6018807f00c20c9c3208335011a04bc01e82b90bb504be097807500c219143208bf1179e2d3436686cf1e963dac65e8b2b1ad2305401c8b0318ba03d464e412f80c22ea201ec03d0326401a046c07f1c1e00c203ac24b04822efa036cbf10532318a031c335065e0bac5f88bcf00c63192033ca231396172450c4063847a421a018c5b30061017e030805f17322ed414d8b1680bf3eec14c829d163500c603f801100be2a94018806300ea019c7bf8c7680cf190c19783350932167c174862880c701fc5fa805f00c22eb45528249136500c6269832f00623d6c552803100ea018c60c83c500ce3122031c20b0d922fd45a8818700a601845d6802b049215d463a908307a900c6018852f092a3162018c073041601845d68aa500562fd41248641186a015c03a803102f602143438f6b07aa31d40318c190aca01b2031c0610c860c9c32083351ad215d415c860c80632fd403a8aa500c600c203ac07500cf29f462c406380c20c9c19a806700c635a415d8f7480c701845d68bf5064e0cd415c806280cf01845d68bf5064e22ac0808063a14a2cba018c001154a30d402b8061175a0924269832f18321df411c8b2f020200c456d804300462df405082d8806301845d6824900c600c40748c48806300c47e18cf880c7134c19783e880bf01fc269832f025e017c03180e515da03c480f804100ee0fa2031c061175a2fd45e9823d200e003c01e8041165e30640e286c30bd602340338e6518ee3f6c0318c35117e3162046cbf500c22eb45e9823d065e0cd416282eb0abe126461a405f825e01845d6807f17ea0c9c197833516a2023414782bb057235a401e8c1915da159401c82e917a608f402f82170d8617ac7ed875918ee2a9c61a408d96a204bc0308bad00fe2fd426d84d3065e132c19a808d05320a5c63a8b2f1ad200f460c8aed05d22f4c16380f101ca03ac6248b0703e22df456d842d03be103c4b3408d825e01fc0c68e2901e2407c046418d96a22fd4197833505d22f4c16388e1030a2df2097c12f03363162097cc5900fe03c46248061175a2fd4193833503420ae45978297025e30d407283a2825f2d445fa832f066a076463b82ed0596282a06bc055194d02ee321864117a9027e55083c9188902366248c71087630d203fc375002101de69f833680eb039c6248aa5077e30d2036c08d042d013e2f08a00802310446348011188601dc55c804f077a027a027c0771572013c03a822f17c201b40088c431d821664647844501ca2c4203bc04f00ea01b40088c430b02134c19783c100ee424c23c852b05ca339203bc06117761c843b981c880eb01b40088c4309a6135c64b807515720f0403b8b59094a11fc4d740778022310c03a8ab90782325c036807717c201fc1628e4080ff004462183c100c22eec01585810ab201fc720861f0176424c7d28f9c817716942ad83c100c22eec01585810ab20dec10086410c3e1864849871d1ed61d9c10b85c5051e3d3c643407f8c82187451640778022310c02782e1078218744d040758022310c07280f1077101b60088c43009e01845dd84d3065e09041268be11572) (ReplayFast.packedGroup 6 0xed40e44031805637c41e683df096e376c6f280311b59022601583b50112035c6d64089807a0224014403d80560ed40148dc3007a36b431c8d551c01019603287851bf9019601a8ddb1be200ac1ef80fc806b00ac1e68df0805700a46b48e010c7208546e18065196e00ac6dc80350782104201ac02b1b72082c01a80291ad2380402580f91be22e948378f79135a14d429b84b909ee17f430089b501762662015c029005603e60d18df0805737c407c8065196e00a40258b8b171a2e94837853500560f041e48ddb1bca10741d8402b80ca32dc02a8583005600d40148d691c02155424440f98052012c00b8f75174a04c4156826280cb00a437f806507e100d601480351b8602246d6824d048232dc1588db8811315e469a402987de37dc0448dc301f200a401ac24b042900a60448dc307de37dc08f80f9006a376c0448dc31be20fbc6fb8d63203632dc64283c1005205146d640f9806a376c07c80891b8637c41f78df71ac60ed41f28cb7049e00a480587730c72380470285a90aa634dc06040359be20f3401a8215990a36b201acdf10112370c1f78df7006a08b465b403581f202246e183ef1bee08546dc8035007908566f883cd203d03e61f780b19bee160407c8dda81130dd47024031806210aa01ac3b507de37dc12082231be201541e083c91bb6379401a800b008e41dc68280890d8617ac11580e9003102266f882150162030201ac089018200d412e839d81de341201ac08901820fbc6fb82411ac600d411187570d861b1c2f58777045610bc6fe801907720f2c2028535073910be2cd85e70a6e41ba1f8c0f11a5a01ac1f840f98b0615f46dc80f91bf910ae21e8d2c884b407c6dc442381e237921e5c3cb0585104680f8dda87e3376c21e8de487df41546f842b581d23792154c43b0f1e37f2018c03101c23412018c0cd1712039465b8055079242dc018422da036047e31c8e00800f0fbc6b180071c0219bc71e82b50552370c5868037849e32da003c0370afa155c1bc85fd0bea17fc31c87551be2370c10180071b72047c8278d7f02fe08b465b43ef9aaa346c70082af0c72370a1f4cdc3049636b401f86391c0235543ce82b505522c321f0c4ef023211ca1ebc4e70bfe1e0c79b41d986aa30320bac1eb03d213140ec400f801e002c0ba43d583f2102a19bc35b066d0e7e279839e877b046433943b98aa6419a1ccc3c307310a76007829c803f0d9400f43af819624c21d5c3d70b1501860308bb2864f0d6435f42e1836611f2097c351025d083e1b086f0841b12a4769418b88be12b47ef4079864e0db42a283270a7a208c2d6866703160d3c320854b04160834107820905c20cec0e1837501ca179403c8b7b18de2c145e8827108850c9e0c5834f0c82152c29e820d041e0eac1d7833b099a13545c78b4b205217543f987d302b60c9a1d7c54b0a8a17941b2884b10ca0ebc1128822875f082c2f08e728757152c29e83ee831706e4320818a874f03c429443a3894e14a2151c27f05450cde0a38a8e866b04ec24141db8a02076a197c5e101aa3f1a196c1f516850bb61768838864f07d441042f18a8a14f42d642ed91661724443418b86ce0d3c37a417782ee33440c58ca282ef05dc0c48d6c85d713dc74f42d5998a2bc46db823f1b510a6609d82d4852f36bc6e2829705321de2173c4590a510b860db864106aa1bd216cc5091a3a23c20cbc3670a0a29cc65c84c3037219041a7859d0cce0ddc05281968597051c17b861f06b63c4a0cfc0150016067a163c4ed0e050ae620b84c108e10a36282815a8473163455b419f8a0a01fc06d81ea81970d3415c89690196067c5198ff9145e13ac1b18239147213ec33381d704b628ec08486df0bfa3e5451b42398a12067c5198ff9145e032c3348d6f1c8a042450589cd0c0211447c6875f0dda0a944d3419f833e13ec28086690195067e47382b912d2067c51c81f71ff228bc27289ed04630d7c06a8e96833f0ae44b480cb06c6199c51d834d03ae04247fc8a2f139a13c47f2878d0f261e54356873d0e563d7c51b8503146608c42fe84a7047211da065c2b912d20b1c06588e703ee28e412d84fb0a4e27b42f48503146e05cc2f0813f1b39032e065828d0596067c0d18cec85970a340658a33061a282c3008d6f0bb633dc0d28edc851b032c519830d141618044d382f1069a0a346b781d7147613fc71f87930cf618fc1268baf05950a360658a33061a282c30089a703463b742ed8fe920a615bc69a85ad1c9e08d414642c7857225a41c189ec81970ae44b489cd1ff228bc16c82c7202a392c79e88e7147228ec0fb83470b92032a163c2d9069a3fe451789cd134e0ddc19480c301d62b7409488e7058e28ec2eb85c919ea37ec0c78e82858f3fa429882c9202215bc16342d9869a3fe44e689a714162ebc1098e2105963fa479e82c901d608d448642cb945e273451d85d70b923952163c2350b5a2a5215ccff9145e21941378a3905721d7c77f82cb058e28ea165cfe513990b1e432826f14723fe451784511466418c79e80bd02ce0c9451b426f869a13ec71c826f03ad0ae651982b91ff228ba15cc4e308a2142a14ec01d002e039a14dc43708761c0c3cf865c84df32e410084c284d3138c33c8e3e812b3c7404a839284730e2c515423189da148c226845d08be28bc51583fd0b92))) (q (q (ReplayFast.packedGroup 6 0x13b40a841798bfa13b42374167910638743f1415186f20dfc1be85fd02973cc43a9414586fe0dec09f848281f71d1407d413186963f3a097c475097611da08fc5f30c95043e1be837f0e0503f625d80fb8c36120207cc7970e5a330207ac5e108c5035e04283230155031609080848177139c76c40b18162334411f8e16816308f41218cbe813b38341248e5e81371aac6ff40999c3a0b247f44005800a0802047c005033d0236002808e811300140a84087800a09ba042c0050709020e00280c480030014000407f800a059a03cc005025d01de00280ba80df00140464069800a021a032c00501090186002807e80bf001403b405b800a017a011c0050045015e0fb8c7280ab074c0ea831f00a713140f640518bc217c201fc3611e1100e627d86de806f0334825402986a2098a002c823000a00dc01f8028806f001401c8822800b14f42a580790ba620e442585450bce082407880e501d60144029800500aa10fc778825d1cb1001607580f10a7a152c41180790ba60dcc1b68029006e1374002843105d901566ab825d1a8500a6411884b0a9615142f3820b06ea0dcc1b686f50bc200a2029c0eb01ca014c6808abd15760dcc1b686f480a7152c2a285e7109620e429e80790ba603c407280eb00a2035421f880d1a462b8c570836706e61bd2028c20b0412000c028825d19f6345c1388d0c80a33b2473382711a91010670d8cd5047e398a01fc20b04120bc40e140398a8a14f4104820b0b5a00e201ece691c9e08fc6764039852222e470882471ca100de26584cd0de900d630e80068063139c73d8e3e805b32347c0402b85ee39ba014c06117fa08f45ec401989fa196a00ac4a71fe5001e0158df70052374400383c7196e0f0c2114007805237440158df7002a32dc01680351bca00e46e180070d0e3d2c0cc8f2b080a030470285d70ca2047a003c02b0052005400c803507f20fd46f28dd1196e00b40038df7043234b4038803700aa36e42d18030807300ac00c8029002a00d41fa8dd1196e00b400380411b0a00ac014803f1ba2001c83f8df6806f00a400a8dd1196e00b40038082806b00a46e88015196e00b400380371bb6015c041802b1bee00dc6ed8581005237440038034806f00641e98df0806b402c3b9907e8063014c1d984951afd005600380291ba200ac6fb80f11bca005404e805a802b00ac6fb85830afa00c46dc4007800e030401a8015196d00d601b8db9005637dc5c58b8d049e09346e180351b59005600380c1003200546fe8df107b60fac2c34037805600dc6fb4015805637dc00a8db9006f091c1208cb7021e36b200ac02b1bee2e2c5c68037006a38a46d6824d196d001e00c802b1bee001c6dc8247196e37c41ed83eb00c9001e00c802b1bee001c6d6824d196e37c471483db07d6072a003c0291ba200ac6fb8557002a1e146fe85b70f160114682817908261c4c38a87170eee1a6c2e5800700de376a01bc02b1bee370c1f48036802b00ac6fb8b8b171a00540058069196e093c6e18b9d043a14d429b823504b20b6a01ac5732022086c006800b0556410429f825905b608ca00cc0991c0a006465b80291ba200ac6fb802d00723d2c0cc8de5081e341407a80c100a2155c01a8dfd0afa16a43b9900b043200f2028c02b011237da01ac0291ba2006465b802d00723d2c0158df71bca03d406080351bb63b8c2ab8e150ec634b470080510c7203ec3008dc31ac6284c01f82af09121d9416a40999be2006465b8039005637dc0148dd1005a3d2c0cc8405013500d60158df70052374400c8cb70b0200d46dc82471be2026483f409ba0e6381204cc58100ae1db43b98fa32016424c210847902f612d201ac0351bfa03f401a8dfd01d2026a01ac0391e96384c01a8d2c8113093401d8dac806b00a46e8843d0afe00d46f24039803232dc0158df717162e3401c824f048e09346e18db91b5a407c6ed806f1bfa1e1400a800b1eca2e7421a82da80df111421d82b51a59010602a80531b72413c6bf403f805602c201cc76f0d0e00a46e8802b1bee155c2d485810afa376c6fe80291ba2006465b802d1c2a15446964019803201046ed4019884a00ac6fb80191b5a00fc01c82451b8601046ed806b013206946f84039803236b401c810f018100e60148dd1005637dc2c185570b521dbc7a5817900b500660158df70b0600a46e8824100321dbc83f40198082376c0148dd1007200ac6fb82411e960664202806f0eda17ac04480c1059200646f2847b00b703ac682401984460eac1618d2d00b60062044c02b1bee00a46e880391e9603d4211406f805637dc2c1802920fe3742020c041084500ae0158cb70b660fb41ee80659bca376c020c43d01ca34b201ec0e11a5900ae6f8803d1b5a349c6f2814b1bfa00ac692851e805700ac6dc8589047e00a46e88565005a080c1bc85670ad203047008041081a16dc38787130e3219b43bb86770b9617e410b403d9be215b46928ddb0ada349c1548de4806b03040bc839c803336e46fe80191a6500c67148dfc805700ac6938df0805737941c887650856376a014c02907de37da014c02b005232dc1f28df0805300a40188df70d3a37c2018c0311b7200d46ed803d1bca10f4696806f00c900f601583df1be100c60158031072a00f401480891a6a36b2044c08920161dcc12385830056) (ReplayFast.packedGroup 6 0x13b407e837906fe0df441b85c90c9e21641a885631fc20424056847106d6106a0bfc0fd02fa22c413183510bc621620bec37906fe0dec280835502d2075c79e8109085200642f9821682d30d54280816903b6012c0c083a10ae2076207dc0fd00d61f9c23c80fb031206640bf837906fe0b1c120873908e205f46e5419988f208720c4c0fd06f20dec6088c05151a0f6c25840fb81fa01ac3f380fb02ff13ac276819881f711e407d8189041503ee1bc837f058e090439c817e80d711e407e837906f603ec0358c11180a12c41ed822b151901ae07d847901fa0dec12284b1185a01ac54e822b8456082a122c0fb09c60dec11d822b0a1e0de41bf837b0eba1d7c3a1873b090605fe0bf84708457138c0c4c37906fe0dec0c18189045606f211dc23b185a0f94549423b879a0f4454e40fb89c603ea035c06b182e128a10ec0fd0965082e07e837906f62ddc5b6820b16cd014e1b38053038d0856271837906fe332c08484711e5e142a105c3cd0961070e112823a833b04541484145841604fc0d980fd028a09040fb84eb0fce06664588e1d110903f607e819f055503f6155819d038603f410a8199051a1f3a10acff901fb070c155819d01fa226410a821d048a1f7427d80870562200410587b8848b070c155889906f20dfc12581b3048a1c9439487430e7a09bc27d8fd5038d09be1bf837b0f9e0cd465c424581fa0de41be82448497070c07e837906fa0b1c3928245882e02b472587ea843b0de41be888d0fde392c04380ad1026105c0d982c70e49085615580fd010217cc2ce85c311320de41bf837b06fa11bc39c873f0e860b1c39584830366105409d8cb91001070e44c84eb0585067644c81c30cce0674137819d0cce22640cf82150fdd067e44c84ef04010676043821d033a070c0cf8806843b22640ce821589da08020cec6670386091445240fd9132067427684ef09d603f43f7888d018e392a07ec19d113213bc3f580810be60674270889909d6070c1bc837b038e042409787390e86387407e8882833b0674333889903860804452821d033e0852100c0fb063208020cec44d03860674125886f05aa149c28281990ffd0b560ce889909f213ec43c821d0fb1092e226824b0a4e141429481c3033a0aac25a82b105aa06c407d42d583321f3a158c89906f20dfc1bd81c7069a042471784710e721d0c1638481036618943fe42ab8386228a125c899038613e427d824b04df1f8c10e88a4849713dc27d80fb0362113c3ee410f86fe0dec087424590260d8c10042158fc6021c40342038496211a0e1c19d06f20dec1558203056210140e18cb902d6125424b821510be20d430e80b71d261a3c688421584060ac4279826e8387080c15584a903860b5410a811304890b5610182b109e606c415584a906fe0df43de880303e61d3c352849b1069070e10182b109e606c415584a906fe0df416a87bd100607cc1b1874f03861a9409e8c4b14fe073442f8853113a0cf41b283070cce0dda16ac203056213cc1bc837f08e20b5439c4245843a1f3210ac2450562140c27c8215089a149a16ac203056213cc0d882c786fe0b1a158c20303620aac254850306f20dfc1be82b102b621fc3dc84ef02260862163c37d0e9d0ac644c82458406199c122826f83620dfc1be821d0f4e0ac2101c7eb040609bc226850309f6021c7fc8527100221fc33381b302a22232101c26f089a140c16384fb038e149c084866711320de41bf84eb08e21cf43c9820311690b1e137819d089e1f62137c2c30fd60674202834d055609bc1bc82c70a42199c605889902a222d2163ce4b09f6140c077852685871fac7fc8888856b3fe4446421589d60de41bf837d0b3a02042e185f304290ac627782ab09520de41bf847108de044c2f980810f9905e61bc837f02f10abe80b843f16250aae15582ad89f6140c12d852285573b4c3338899116a08743f542a989f2199c292424186fe0dec12042918c0204ba137cba50d1e3182125c37f06fa092a12ec37906fe38fc127c6031f6d043e0878cf284331e9c2384215882a0dac237420186fe0dec30d86a31ebd068e3818214833b068c0ce88b504320d240d8820084973d4455b424589ea13bc44e4241821e1d1424141a38432068c1208813043a200a120c1a308be08641bc837f06f613e43338081002a14a42f988070c3612b424088030f5a1d1439d8aae8433068c10c824110261f3c6b781090cce068c22f837906fe0dec1d18531100e17cc40182178c36085c0974241810e06743f7421983460de41be82190f9e13ec79f8ff90fee02b440084f1047b3f942e487950e56106a10cc37906fe021c3eb821909da17f4237822d95821ce2115c7450e7611c210ec4f506f20dfc5d185fd1f6d086604387de842f12043a18738833b199c1a784f906ce32e428283770a4a067425381968347068c10b888908be13e40d980151c3a228c3f58f810f3e043c2778898828b0d8c0a28392842f068c27c81b308be00544518f810f3e043c2758898841706cc1bf837d058e082a0e1c1b306fe0df40e141458d6a3d0c0a242158f3e3d7a105c7450289082627d852284073f9441d420191320dfc1be84ed0e9e2b620e5c4f71ea507263d28f8083872e840f141a3916a22640d98150833f06cc0a8888e833306cc07dc37f06f60df438180fa82a3)) (q (ReplayFast.packedGroup 6 0x45c33f814d05ae362434f407f8d661e7c2238b1d0c2a04ec00d406b86ca0c1c1b7400581ae0014274806b06fe0df40d880fe80d701ac1b3806b000a035c27481b100fe027c8288202813f01fc06b837f06fa001482f879f1e2201ac0fc87b502d61f0203fc19f000901ae00280d703ea203a02ac5930b5a15a42b381d880a70eb406384ff0192048404f404784ae00fa002c05300d6035c00280f500fe011c02a87b1008e0eb402a80ed0f71015602a80fb09ce0df41bf81b30e9e1d7428583ad08a2054443f40fb875a139c07d81d3015a082a07dc3510ff60604401405582b2414433e805506520c7c0eb40478212139c1bf837d1ff2011c0d9874f03aa1e343de812902a901fe07a84e70236011e273837906fa3fe40238ccb015a030c03f40479ff2139c1bc837d008e02b4021807f817a01fc0bc404782123fe479f84c5008e200443f8367077603ec53980d900d1011e79f80471006114410a4047898a04241be816b06ce0eec53980cd01b201a407d885f008e211207dc181037a08b441f40f59ff2220c44784e706f20df4228850b0ebe1c9c39d8417031206f2002c05300d6035c07e816701ae01ac002814501ea03ec3d6880309c60de41bf8cc120ae08ec3af87fd0212045439d87fb08de17cc15e40fb9ff2051407a80fb02c503d640781f70f9100160b380d700d60df43e6800503ee204c1dd816b1ff20334433888d109e011e1ae845101e9001603580d7000a204c15a81670f9a035c272811a800b0de41bd850706ce011c1dd81ed02122274002817f1e822d9c5bb814b16d9059e06b806b00a60de41bf8219042e22946b78f3d021202b444784e308e21cfc395870d02cd085e115824102120de41bf837d036605fc44e8ff91e7a085c43f80ad047909061bc837f06fa35bc26c81c71996204c27084ff015a06cc446823d8e9e1c94386421980a601ac06b823d0432138c11d8163021235bc26c8812843301ac02980d7047a227410c81451005086603580d70432058a11dc37906fe08ea11ec37906fe22946b78109111e08ee2718339198103f64528167111e114407e422b86f208744098d6f1c3a04244018169100205fc60880fd08aa12ac133421d82b2414433e8329063e087402a81d783ae030c2638107033108760938121033108667fc80fa83ab0dfc1be84ed0f4e06f61bc837f09da11c2023c50706f20dec1dd8367199602840f6807f008e372c24a8dc6831302b4800416386fe0df40d980fe82970f345d241458a0e0eec1b38f3d1ade00140f6411b86fe0df40d981f701fd043e2338163024a046a07ec4e506f20df407e8b93082d03f61bc837f0e521cf41c0406b81fa1f9c03584e30fbd01ae02987e306fe0df403587cf03660d8c38287a50cc617843eb406b86f60df428383671e0203343eb85e1156e1cc422540538fd601ac7fc810f00a635bc831812101f6052c0a28d6f1e7a0424056837906fe0dec23887390e7e1d0c395848103121c3440041899ade048479e80ad20c60de410086250e1a21720a5cd6f0242042483180fd06f20dfc1bd8893101211c410087390312218a07dc0fd042e224c275888480a703f402984e1097e1dc478b814b1161014e1bc837f06f6014c0848127024203ec409889d040211c4433873903131d0c312848081f7014c090812702120de41bf837d028a11c439c873f0e861cac0c480ad035e200407d87f6835f02f40cc8061029106260948121024e04241bd81bd027606240bac19902e90516401820110be18940a2405381fa0dfc1bd805311262274401887f0432015409d883509063d147f2405381fa06bc45888851012075406180bd00a5075607e837906fe405442c8603106e11bc7da866a835f0de41158813111a06bc056821d109d06be1bd837d03aa074c02a84c5063e04ec78080cd08a206ba115c37f06f6086480a822b0e8a120c09d805503021fea115c37906fe1cec77f846f0c0621447f2882a843302b410582191062210c0a282570bc2189401f8b9f10b908661bc82191052087638685bb156d08661bc837d0479082e1bc837d02f31fdc11e880080a70184029410f80d63fe41bc837f06f606cc08781791132082c4468219199602b410e84830e8a1c9c386421d999604ec0a38867061603ac0d3420b82f2085c1bc837f1ade0424238820b0e710866084817e842f138c272887e841706cc1634179821e06cc07e837906fe0df44588893110a35bc27581090431043e0d9837f06fa05e478b84e10e9e043c120878d0c2a04ec0a3801b10ba3f9441641798c8e06cc1bf837d02961dc43a787390f1a05e40aac853068631fc326414b81fa224c0a58858813f3f8418f819903d207c40aa809f00c1066606d819884031d240be819981b2008a0c4c37f100601b43fd418189da09720a5c37906fe0df42768603029505fe1bc837f06fa138c10c406b80d61ea407e87c50402139c3e684e51c3a1ee20bec0db208901ae03587ea828b0dfc1bd8481021e3d0c18c8e5a80d7035c0358ff910fe139410040fb8b92106a06bc0fd1159027e26880d680d703f40a2806b0fce202407d80fd02fe22140be88b109da060426284cb013e097442c409f896e0de41bf835117c60e6c7f381890e7211c408482c103a60ca419880bd14e6027a0c4c47906fe0dec3a182c70906082c0c1823a8303) (ReplayFast.packedGroup 6 0x886110831d08650bc604b845b01e50436086800485df1b9c7f742ed9a36368a03bc5cf00ed01161aa85011ff601120f7caa303de2f2216dc0970f5d0b5e30d8ebb12b50b5682082ee85a7178432f41238246069a0edc1db0e910b263288ad08047022c0114123824604ac011423b8c363c6c7a28cfc837b0ff42f081bc846b0d8c16742338bfe0d0c01641fd8c363ca478d41bd89d6186c2328f510cc9026647e80990a06096c47a80a111fe07f404388c3037a237a0fec25b0a06028447888f5119a23fc27588d9068e172440285e111bd028627c86670a4d026647e809900ba23c447c88d911fe237c1b082cc813323f44788099014223e446682d511fd02862ce8081059215bc2ea85470c4e17a447c88cd18f6237c30d85e101aa34846ac8c290142037204cc6eb021202640fe88f905a623320fec8fb119e23dc1fe81b306c608ea04cc6eb01023554725859d03fa15bc33380991e7208cc15982350b5a03ac54a88d285ab0d8c16688d885a713c41b18f81059a1e7c46a873b04890b363e38f5e858723242048f6c85831cec1de42a39ebe1e6c18a42458bfa3c7211dc4eb023d07662f0824483870bec11281c3045a077c18d41a38cca05063d186e50f421be411d412586a2158c09280851fc1047e23281a280f304440898a16809301240c88025023d01260a080490322076403c82d283b30b040a080250a1207640be82a283b3064449e82c307a901e62808f3d02fa02f411981fd014601e40ec4141858206440a042c786c2257a0a0c97703ee2b12024c191004a012408fca59145e1a2c0a086250f423d0c78d8a54809300940c882c7059a0b4c52c8a5d09ce05f452a89d913f6178c55b8a190f3e0c1c14280491dfe047a169c1f912790b3616381f7032225da163c7710322009452c850f05871d74356895b13f50b06012819114b10a761ad861f07b1039e3d08f431e3501261a88b21053a039c04281991fc2131402442bd8282189478d42b581c23cf2158c5090d89059e0b38929022a24fa09ac62b169e04d2145c95b129906460128191051627fc155c45106490a8e2598df30cd23cf46b78233017a09640fe806903b106460c88a00852307e4484405f88a2017a0acc61b02b10a2e272827384c2256a121c257048509863d284511ce9097630d8c46813f3c843c68efd013d090e1098260842f0e2c7b4414586b24062012c21711e200940fc8243042e09740a2893c84bb00940fc824302d6085c284893d015619a41878c3a848b035401f42438486085c4784243842e00940fb8976842f064401288df03f207dc4908961028a05ac0558a0713da27fc10b89e4846735bc320834d036e0d9409881030c9107c613280ad199506ee2b08fe4832313940c3c4510471060609e82fd032104b617c81c281270d845d8402199823d1c01040578e2e0602012c02513f604b4153402588a2024c01285090cd2015a0b2c3490515024e049802500f5037e69582451bd9024e28484611bcd0096012850908c21144284825c80bf1394288875f0d4e256424d8908804b114401280578bd2379c6ff8df307a603a406f402589ca0094049805f01de0dd41b68f3d0a261d7435681bb00ad024e119802480bf017c3ae81f0804b0094289875d00be024c1ba83651b7606ec79e80eb1962061c6bd816d02ca02120ddc5130eba1ab455b875f0d4e1d744b0892113fe0cb43fc828513c9024e27285130eba017c3568057956e258402b89ec80bf1ab455b88de804b17a41da83670a0e378c1dd81ed02d6036402f8025012632c40dd8ddf08f2125c24a80071baa16147df41bba04a0dd40dd423381d20eea10fc35d10e907c627286a082ef05dc121413186ca04c20edc0cd007d05d613a843f04e504b627284e314a9043e1198a948157141c08780ab018602f40cc805f03d502ae283810f015605d402f8199009102ae1a8812d03a50126780832b015607c2022c21f009201140ed426f86ca1a4a11fc17119dd00261b280088163000c0588ccf047e3972058c2491905027613780b101390a2e1a1892a8487358465941bb9b7632c41218db2820706ec081427789ce1394479426f81623322131cf111469097625c8dde80ef13f403b424b96861a9c3af8cc0848b09c46da41d9879e07620aecce907321b8c74640ab899202aa0a9c15d02a5090627184e512e508f6255881e84771874193422d85f60b4a115c15f0035033e28480ce82a7054c01142198c0200aa07cc35f01aa03e2046c4ab0046023481b403188a200c210bc2f5054508562f08277156d082e3fc875c829b180431f4005829a3fd400242038c3a28da0ebca990cc1075625681ca837b15845d1417982f206020cfc91f125e089448841978c3a36520c4c34701d90026321828a800b00140044181800a1d520bfc0050ecd05e6002867482cf04440898a1a82c71a3c5d28d6682b30c0c1eb40c9860e03220aac5fd1bd62e8a0a8c28504f501ce812823300e605220a5c0d5041d046e1ba8d8e822f006c317801e81ff035407ec5e1008d03ee01b874881f317842288d4a81ef322c67e40f588a20ff47c880d50bc2112202ec50506ce0d3c333819700ba0aa2076c0f919f9035e1b181b31dfa1ab4166868881930d2c142842700fd027e58e809f1625031e3338b2c813f00142ff80590d223c843bc879701ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba2046c5e10872083c27e808d04a2099a046c30d050e076c22d84ab012e04ac0d5808d02be128405f840105e210c421680cd0166011c04e894a80470244011422592ee10e41124227817200a4113425188a608e2113c0251ff2089c114c2911199089e0128ff9044b08a448442118f1a1e5434486e104fa0844132421b809223ba107c4e909c62412105c451127903e607c893c83e3139c271897a83c70e0c05c40ed89d2138c4a040b980422792017c6a7005d00fe08480b880430084014803f03c603b20f2c4550025078e4b081f503c624820c4c10903b503b6010803f03c606241a480ed13fd078e323807a83b712ac0d6403f804200a401f81db12c607d4491807b8252332c061807b0665076e01f896103ea391449041979f02186c23287a10f4a3d0c39684810536142a01fc961007e0c341a585090cd238bc6e289ef05f6265201fc1971c8a0c341108365050a00fa0cbce45021a2484287875f0d4e1d7477e847902f60d8c82b838f16262c7430a80590276006c0cb41a3850a057c0d140b9861a0d2c0f181e5027603340d381a30116024419887890171065e4f48841005e2712086c4e909c62472017c345185e02bc0e6802f021901ce0a3829c807f00fc274806f8416143a01fc91d04163302014c03f005227940f8806f09b20c34091813b0a56248427481970bd2186c10d899313da1e8417d80131e8601cc74241978bd214ac4c8804f13d6065c17d8e84805300fc010c9e50042012446f402191be00a449089c9004227fa0c4c915031224720a2c9cb14323f94511403f807e083c55b87a30dca17844e5825703b6267c0a28a0a841f00fc1078ff9044d083e4958ab70f4a1cb41ea88e480e710ec243403f807e048c09d85e903e201cc26c83610a56083c30d86610f423d0c78d8a330bc239c411289bc841f14ac2f4804f040639c451b8225137d048e186814901b2036c0728122833f067c48c417584ae0d6411282fb16b605d4374878682c313a40d8846505ba020e14d8480807f00fc12888c3009209441b3834b0a12083c27e85e1156e1e8c372891b04a603341dd81491e02134412f8285060e05f40b08b2506ee1944259808284bf178455b87a30dca246c4898145075d094e1b08fee841f0d9c1a585090cd20ddc1838ab70f461b9410785e106c20eec0668fef1235067e0cf8bc084a33fe402480ab0a12094479e84b30bd20b642f080ef1d8509467fc827705b208e2123c2fd1f3508b62958b7e807f13a41168ab70f4a1cb43d186e50f423d0c2f083610a16234c46c81451782095c01f88e7044610f40b5819511f204ec5d5422d83f208a627482a6804307e4010422780922392110c52b032e001a10dc68b13d9083e29585e9041e17a42958be7009e3bda107c61b0bc23bda0f8c369050a0c2413d406f9e2e405406180bd00dd07ae2878fc10eb9039e31280e70d15077e19f8109052607c20e1c5ff0c7a1dfc3c087431dfe12120d4c35f1ead05e61a68bae81a3034451040d38c1e0882068c20f16a606a47fc8027115227845358b97140a27044a3833f04ae06c41b08ab7186e00fc3cf87a10f46077c06880d30dba07ac5b186d70dca0bfc55985c50b8e0a0c14081c3016a05e2107c9e1140a03fc4bf41eb86860a520efc9e1140a23f451c80fb84ae03ea0e1c22704ea15f412941a99382278401385d7161206a451080271612175c10986691ca906a610d8f2d16a639343688e471dc233c41238e6c801b00348644199857a3a8c57b414d8352069c04b84ae820f3ec40a6406f80c2131c26281ed03d60ca406d819900de041a0dac7a30dca1e8437c835b0385068e58681a6830b0d8c30d822882a30cfc12b82d2827318741ae80930f3e3b6a08ec0cd01f9009e09c89e1004e0474502836104ae0c341b2815112fe06143d1818f8dca0d8413c4185888e3d7c30a822b14cd047608e8139940a270451c835d0c3a17840d1411d91fa27040138307060a281408e897f02d617a42598d02823b04741a78027060e23f4142836513820ddc1648a05062607cc4a38f3d056a0adc07580d514dd0476013830713c223f44e08a05060a36f4259816b00a225fa013ca2113c204e40bd89c1172e06140c78a39140a09fc30e8301067e095c112822d05a21bdc37d81ff0dba1bb404986d90d7a097c150829f036206d41288f6f004e180408e418f830a28844e08301172e04e44f0830b140a095c07d897f031e346c36881a702be298c533860105ad063e502904b140a077c6c0815f14ce186c70f876920f6386c1388e06830b28844e08301172e04e40c28da3061628e45cd8a048273288447e8303138204e451c861d06ba09fc76a8a04830b270451089e1008a251c17c8a62827323f45108303030a2784502825706ca2e5c1a7813906ee19542f485e1031e25fc0b58a670c36083c72b80cd05ca05220c7c1f301aa251c15a8d3c82732784502825706ca2e5c1a783750bd2178401f8e1b019a03547ff813912fd06165028b97069e061432a85e90bc236aa0c2cb97138228844f0837505da368c02289468307060c0c781851949060e66a81831b190c4e183828517de16b47d78593003d0c3e1098d6a82ef04643008f610779020e0418431086603c47e6817685f3180408c8b430d520a92176c37505d90bd6189868285db044410982ed1abd) (ReplayFast.packedGroup 6 0x6cc1d7835b128209fc19f8e3f0c061e343c986890dde095c041890a817f180418085a7020e0a92041c33f0426020a05bc24f1fc901566b78f3d018a022c0b484ab047a0ea402a83f680d7139422a838b00d61c9c39d82b8816726044bc826912c9027635c81c881070bcc5ab407b8c0638fc7da847680ef28fc1038a5080db1a943538efd0d5a1d7c157851080bf04ec02bc2f704fe087a01fc03f1c7e1e34356868b12b6279a01fc9fd013a28c2019c033043a014c014806d007e017c03b805713b501de3b8827314ae26dc30d8076807f27dc5f9803e80db00cc036807b09c600a40298187156e1e7c77f8e3f14b901ee0148053043a01ec4fc8031140501ee155802900a627f430d898f00ef0c041eb406d8066017e6b790631e7a04840d7405794c22adc3e38a52806700cc02f893b14aa00fe228823913fd00ce02f893b007e00cc01484d914b21144285875f0d4e3bbc11c89c6806700a40598451023211941a081b108a627ec1b08ab70f3e1e84353873b20be08147a18ba707c211c41ff80830bf61814019805680d71d7c285403f80be24ec105850b0eba1ab401f405f8042017c27484e3122e13a4271892709d2138c5ef84bf0a12136403b893f021a054449640579f4e188c02b405f80d602dc03d81b100be01b407d89dc80db1364067802880bf01ec01484d900be3c3c262836100da119402786630f3e3bfc71f8a6880db02fc55b405f8362017c51b813913bd017e08c846500da017c51d40b789b201ec0d880290a1201dc05b80cf93ba28cc0a88a5e816f06c41b080b7009e198c3cf8a370126277a05fc1190f3e1e94353873b20be1cb45d3847107f6142c0568389089a10b205bcab705821e7a059c50b05821d7a03dc9ff00f600a408c84d9140200a4232806d140d01ee26c850900ee27fc500805f13d901ae490806b00f5027630082f705ad01ee4a08029156e1e7c77f8e3f129101ae26c8509123601dc035894080ef13f426c83671e1e1d24185815709a203a407280e104f606ac2168289095e0e5c100406b80522adc3d187a50dca1cb428583610bc2067c48983af0c0205d201fcab712410086012802109c23c5c0764025851e01aa010c28f00d60d2c1868021004a033c5414025807e0c3414780250042191c1a5850912a611e43348e2f0c3614ac4b482fb1d15008618685090042391403b8669187501de0108e45007e2602010c28f0052008202fc61d00be1a2a010c03f12f20a3c0128021007e242430d895b00bf1e847a18160807f017c01f828f00f601aa01fc28f00d6017c1478509007e0094010834b03ea19a4717807703ea24b407a890e80ef0ebc039c14701cd01be1b1809c80bf0a3c035803f1c8a07d44a0828f0042017c23c830d007e39141a981f500de01dc4ad87a11e863fac551813b075e0a140ca801b206a1c2a037c1f5051e00841af84790366142449e811f1f021e7c3d087a50e763d0c3968feb0a1604ec1f18109017d017e1478024807f0a3c0148025007e017c0f880b280bf0a3c02f803f01ae1f0c5ef403f851e0094014806f016e008402f8e45007e2412037c0b700be3914076828f004a00841af807306ca0a1402f830d00dd01ce03981ea81af08c401040738976138c039892c817f0c340a640b789d20a3c01280b384ba008203fc07f047e335a03fc07f167a388203fc24902e2394202fc28f00bd01de29a853700ed01ae012802900be11e428484b300d619a4046822c80d701ac05982df08f2142425980b300d601fc0b9852b11ce051c5f540b380d6233204ecf810546047c3d284071ce901ae0fb804903f23fe4484405f80be0094014809d060e0d941a5850912a211e403f88cd00d61d74660840b118101fe3208307050a06dc28081311e7a35bc59280a300fe045a04ec05f004a02e401484790a5605cc284809d09660ac46be800708fe375c83a86690a02049403885e901bd027646688c309d20d7c358814711cd02361a5826e80bf009405c8029158a017a03fc53f2071017e02f820f04b9017e7fc8048807f138c12e4025804a02e4014803f12fa07d40fb835f03660d2c47c830d00be277c5348945087204a480a8a59015a02da02fc97d03ee07d447c8e4501fe246201fc0b9005200944be835f03660d2c01f805f061a01fc4ef8a6904ae081c4a28129202a02b404e407f9c8a277c4a28257068a126c35286a701ae01fc51b405f880a064201fc029017200944be805f14b2277c7fc835f128a13a401f8cc114bd017e01480b9004a25f410d805f09d208c202fcff91289009605c8029011a017c05981f5080a009418680bf01f103d6788861d036902de12b809c816725642028025061a02fc484836109ca0d2c05b8345016625a40af81a30036042430a81d703a102ce202802509ca3c44009879f08aa1a9c133818903a102767f283470b92084202fc0b900be03d4046405f811a00a402f808d080a054c012408d81720234059809d03ea04ac49e8153861a02fa095c43903ea03fc48d403f8ebe1a9c3ae8efd068a30bc0e680ad007d02fe1438129202a02f4061808502a6022c0d340b3811a02740128ff905c502760f1808d817200a4113822512ee10e4186834b0a12023433490271c5e0ca41ab85090cd217a42f089091d0e0274465896b05f6255204ece870be60aec385856d0c72)) (q (ReplayFast.packedGroup 6 0x2812047c00514b5020e0028a3880f700145274075800a2932039c00510e101b60028a3c80d70014508405f800a27c2021c00513a100ae0ee89e50bc201ca010c005144213ec4e5805f11ca008450f8503095214943338a23143a010c1a3802a8043017c472802100be23941a68e2f00c727941978a0a80bf00144e58a2109f6096c1b1805f0a4e140c4f28a1f01aa178409f82ef0351017e0028a2106c63fe450c89cb0cce288c0a2878d059a1ab450f84470087001430a8a211c961bac021861d14160d9402f84a906ea04d202fc005055a2882029c0051442199c511850300a607cc472825b09521b7c50e84c717461e343568f11088e3d8c5054053800a288c5108a1d0bb61abc2fe88e5095237ba010c005144213ec02989650cce096c3758a230dbe042450f83630041014e0028a2109f628740c5808f043a014c50981631eba287c50c838b074a113c74685211d1d016625681aa80af1ad47a18baa8093129c28181ca8067001449b8b55148500a60d884f307fa00cc1708028806727cc03589fe805325bc0358978804b00140684021859e287200cc4ad05cd001600c8005004207e40148033004207e4473802103f201640df802503623c4402b879f027601d446e809311ad00ce02c816b11f100a601081bf00650066031806d009200a400c83af128a017c03a406d809205ac00c8944809300840028032804301ec031802100da00a423489208043008403d806d0052020c34b86a50d4e1ab43af8cc10091020e55b87a50e5a33044a0402180f63fe4010407b80da00a4031800500f501b6002806d010602e4462806308d2240a041c36100da018c107823680db0e0c05c806d08d20e0c031892080db0e0c0028063117613a405c800511b601b4196407b9186092c47a40639ff2018a03ac3671c4501ce4b285f1139501c67ae8e3100e207a2035c3fd20761c9410b401980b200a40ac8059005211a4031894912420d3c55b879f0dba244c18182d70be6006448d85c3067e090a02cc02900d6016403183ad021201d400288f480b30164035800500ce237a035c063000a01ac70e88fe80d701641a0800511fe0d3c031800511a60c0446f895b05ae1e7c2f986dd003223642e1824280b300144614025804a01640fa88bc80cf0d845a44063800a00844788005032101660128029118d01562f0896080932adc4ff404580c2127201fc5e9013500f61c189f480670b8c1144031868205da017c4ed048900860bd80488027291c04f4005800a277400980051ff2008401789e300622762017c02100263fe401784e3000a35bc79e8109015a27641b1860100d63e544e9805513bd008600280208027001401780210026246a010c021139500be002803312b100ae0c68cfc800b001401f8033004214240158ff9069a1dc43348e2f02f200bc01e80590426393c25585b30089016605d89a6807b14243348059012e12ac250803d1385016628486690b6601144dd89a903ca26d2022c2131b5e0f9c728402f8042288c1a38a1d01ee282a015c005007e0084284866900560c2c0af83651c5e0c84174806301162f340d3402b804200fc00285090cd2019c01585db17be00bc0fa850f0496380c3ae85ff0d5a098a017c08312860864499402b88f205ec017401383ea092a002c03f006600840028ff9008a35bc79e8109018a02b4045805500b216cc03984e5005629144de85a708aa084c18080131c320c2c065402b8c0201ac0158a2b04ce26cc185861280e73fe4037ca55137202fc51f40599ff2287450c806b14250016037803f08f205ec039833f01da01ec0fa850f04961d743af88971dfa1a9c82b8b1d1626073c0e68059015e02d4085800480f700fc01089410c0200ac1d7830b02be0b6c48989390b66084c18085a71c3238f473e407380de00fc23c817b004200be076892b10b628740fa83630a1e415c74b86b10ebe0164017406f807e00cc0338ff91ade3cf408480ad00aa25dc4bc806b12dd019e019803f00422594033830b02be0b6c4bc890912a625bc08c80be80cf0084019896512f208644b4403f8166019c067803f09ca01bc7c780730466297a039cfe50f2a1b843c685c903660cfc06b846514020d8c12b868903be01ec2078ff680df142403780cf01660d345348a6500e6070406540b380ce033c037803f006600840df84e502f626047f2878d12fa202c4bc80b312c21ab423281fb06c2198433180b70d7a188431185df071a05fa033c021006600fc0378965017228740d98021080a019c2728a23028a287c1a38f8f0f2a119416186e11fed035e7f2878d03c202da037c03f0066008406780451ade3cf408480d700de037c4df80ef0426114400140df89ca09847c0406f8366139450f806f1439035e6b7810909ca25944be89790c02185c3a08681054a254a01fc0cf1ff2037c52c8ff90042035c52a8509069a3fe43348e2f007d037e0678d6f02123fe401980df01ce29647fc8a5509c6185c7c4873881cf3fe4120897312ea18041638f9481bf008406bcff91431033e06780d701be13a40fa850f04961d743568f8114bd037e06b8941128a138c0d9819681af033c01980d712f225f43008119077a1ce43a086ad0d020a9414540d7920e2414300890112060c0416b40cf806600844b2892b004213a40fa850f0eba1ab47c08a1e8107) (ReplayFast.packedGroup 6 0x2340414007800e199c013401383fa2912003ca51000e28ac02889391e221e7c7838a44800f001c01986671ae2099c01e89d504ce255c0288939019221cc009802a807b014403b89388067001c03680511272010c013807b040e099c26c80b71fca1e34356895b00bd001e003803302d6099c059808700e6014449c80c9002601aa019c007016e014449c803304ce055c013807b0246017c033806a8067001c043803d0166055c091864700a200ca01ec051127203241c3806a800f0c2c27b866708ba35c436f8a4b12ba099c30d8f5f000e1e7c04a8f350ed2028c01e897081473bfc02889390c5a1aac49a8dc080a30144000826680a300044b789d300a227ca04fc2fd012718747244087804e01ea041c52b144e001a002c0870106027c0028f110282024a012c30d0049021e0138086813b17f480740958a723422047c02112a6084c4ac406180420444030408b8c3a02e2043c0250cd20232042ce4312a501e66a8824d1a8501be26384ce80cb01940ae8399028501960ae8065078a0edc673406599be0efc748404b81e2012c7ef402d899211aa00fc4f702b61f542688f7c803713247154011810a004452c808f1972000402e813b127a29741a4823b14a90046043809900de297400d8a2f002225dc000893d06920bf430e877b14a9004600d8a2f010e02640088f92803705ac4bb801b002300440478503010e02640f9893d04b6082200dc36500ca0c1c0378a5d02d625dc14287f90f1a295456589d88023023c0168079011e129c51f8a5500ca0d2c043809914ba17f4008808b12ee394c5178285011a007c29081950036185424985ef088e04240c9879f0f421cec33d812f073218ea00fc4970916125414284a7057e140c1a5808d0a42147400f85411e1a038c09880a909bd022e0478a55010e026465c816b0276018c5174079811e2954032808701320c1c517806f14ba018c09d813d197225da037c08f005b13e4333802c80cb023c0328f3914b90196043809900ca023c09d8cb912ee04fc52c806f004101960108079011e199c52e808701320c0c0328a5900df022c49e86eb021213ec12d801500de2762045c5ff010e0264181811109ea1a447b381f3145e05ac4bb407980f2297479c808e80f3022c4bb8079011e096c293850314b227ec04e81a880f30d8c0438099011e13ec49e807903e6316a045c021010e02640478001127a04440348a5d0bd227ec2f08a550266180c2ed8d76810f023c04a80211e0624f4043808a812b023c04a80a3127a13ec12d86de8147023c04a805b14ba13644bb84a90a06096c36f84c71e42291c1b1878d145e1ab40af8b410cc1025604780a3145e40ac52e8d7112ee296404a893d0dd6042411a8a54812b023c0518a2f205629746b8809512ed028e52c827f014e25dc17b80a2814f0b2c37e874b15462952051c08f053232e2009c387002502561c38a588117023c5178a550832297427c866700523b4a043c08f1ae202164bb89fb01fe2762030c021022a250202dc50309520aa200fc01b003e2c8415d816d0f15012e04580910336068407580e500b5008e22f84c301b2036c65c814f00c2008c25683f3045e012c1ba81ac80d3130c28280e90141018e17e806280cb186c0e140638c3a0d742fe82470ef60bd43bf40558a8e028c00440538a6a2bd2007c9c90b9227ea000c001010e02ac012400180a6000400781488003000405e80c31ff2021c030800f155613140e3810115aa03bc01385e9000a02fc2eb857a801f0384000c367069a074c7f084c5155607b406c8001024e003a029c087069a05f402981d31fc2131455580d900d20092029c17d06ce030c04280bd00ca014c14482590a8e14fc31382d480a70d9c1a681b700a62aac0f6810500020cec26581c680a70d9c1a684c509a6040c0e3403380f600cc035402986a6195c2f986590b8600b41a9805d00a602641868f03205612b43f08377057e0d5c014897914be28cc19789fe8053018c02a897712de00a448440638bd229641018a4b009e0e2c75240558366015451781bd13d9015619b81ef04ce035449089fb0053113c014405382f612d4029805d00aa06c4277811300c607cc08984ef06c602540c0808d146d018e4be897707fa2afa02ac05d00c625f448480c706ca01540cc896880c70174031817b00ba25140638e4b05660d942f48a01009e05cc10180eb03062492031c36302f604fc30d8feb0e9a3d0c04686bb0f420ebc0b9852b1792199421f84451b260f4c6c8405380ba25e452f861b00a62504063836513fe0cbc1d7405383e624944ff402d8a06096c2934021815e00844b281b90a0a00b4511864109f2017465c84c30102167405082a90922029c1e7841f080500b6057802112ca00b4043892a805b0d240168a1f004225940578cb9027608ec50e402d80562394010896502d6282c7298a1c805700844b280af09b232e40438a1f027624ac0fe8a1c804300840168a228043014c50f8021125600ac0f988e5015e40ac031402d943a014c0168a1e80a70084495802b03e623940578053041900b6010892b0bfa0594277802c800b00145a94027800a009a04cc005013102fe0028b088177001422b40b9800a28a205bc005149102d600281fe816700144b640af800a2882056c00511d5027e00289c0813700144d84093800a))) (q (q (ReplayFast.packedGroup 5 0x23a007c5e9006216e46b540038012095c001800f119a25f44bc85e10331003e30e814a8013277c4ac832f1399000e51b88e712d204fc02f4001800a00043338375132627245038009000e27fc2fe8acb00061e4c500867b0c7618fc30a861d060a0c044f688df04560082004c009009228044ff8003868e2b2c792800280130d1c12d80111fca1e3435689ff0bfa000c5008503094e0824490839f0212044c0ed809880073e0411d8961027632e2000c0090006019c002800108ba0a3427b8ff9005a00ec00785c30a5a10c482a80eb132628044b08921070e01fc010808d061a00ba007c00500023fe41468009000628044b0892119323e02000c003001e191c2eb800913922804008861b059a3f94060831706c61e543b489610dc23bc4000805d0b710026001864700ce001428184a702b616cc2eb800f00ca264a001c00500061674503400380ce001400185b302de417422f83a3095a0a340ad805309aa0d3c0408009005f237c01789608007019c002825b1326281c050834f00d2140c2f489611402186c00188df205612b429589ed000e00f475981471a8a365a001ca010c3627244c9813f005e0d940468377063a0084109800300aa395c1728d8a80ab10fc21d805703cd00be11089ed03e600bc4904009800a00b42b7808d0c22015400486f3014a3ecc07940679da60012032c0071dc9017e02f81a880c7186c0a5405f831e1ada01dc04d0a5a00ec379405d868a408a005c00b0122043a02dc349068e246a028c5dd1dae184a012c1a5004a0dd41d34043876a02ea003c5a7000d008e26c8022805f0b14295800102f605cc09e8d9f058a14ac000817b02e604f430e82fd02350076167802f0bfa13b4188873d1e91005e00e801701b900fe0f98184807b0e940034035809a009a019c50510923f7a015c07d000d009e1fa8065000d004e1c5800780ea001c013826700a224e465c80690276292c0098a50800f00ac0138007015a099c02f816b06ce141c65d813b1456022c78887a10df204b404d402b804e099c034802704ce0d9c2838cbb027605ac515800711da29140318a50804f009c0028667007d009e0138051127229443578a44804f23b4003c075000e009c02d84a909b214a4133802b145600cc186803d15d200d201ec5b30b6900ce01384d904ce01d402d8007006500ae185815f01e206aa013c075000e014449c802700560c2c6b8902b04ce371418089b5051e17fc14b8e3d1c0500ce2ed83711c0500ae0138a2b04fe0bdc03a808304ce32e414c8a4a804f001c0158267004e284a015c075000e014449c836700ba32e48138a4b0276283c0fe8a14804f) (ReplayFast.packedGroup 4 0x36005800509ee096c00186df000200540068017003e025c02c82f10112003a00fc5b30bd2001c2f08d4e802f13dc0128375061a00b400c8ca101a616cc03c400d8016000c002825b01c2003400b83750032007a00bc00b002e003407080e50002001400a84f704b6000c36f8ff9001e008c25681ad03aa0bac09b84d309aa02940984023801a13dc2d981c5004e013454a8f790e3e4302007c0fd0011002e00284f704b6000c36f80010a0a130c65c802306ce00cc06c8f0f0096033402285b300e2005401a800a8007001400080030986033400780fd11b1003e00080050986033414680150bd20dd407281b904b600bc12a8257001e2adc10a83050282088c5fe8041139a04c45de402f8002001401b84c2802b26242e0804680073fe400284f704b600040018667007e00c412b81d912fa254c4848981005e00544bc800702a900fe00080051ff2000c01882570cce018c4848981005e186c04e8978806323644ac891b03e60e0a017c8cd060a254a007c26b04da0852001cff9000a13dc12d8001005a3f2401d8003011a003c12b89df11b2256448d803f13b9003e00789df00c62562007c021026617a400789bf11f2013c0b3830e801f186c007814b12f1003e01081330c3600bc0248301001e00c403088c28093052c4a9402f8296)) (q (ReplayFast.packedGroup 3 0x344ef85030bfa000c12d806f001e082404c891b0d5e07cc04f895902d62732007c5030072136402d895919fa1e343568f11088e3d8c4e6400d9ebe00743cf81091dfe1bac02d8cfc80172624001800504b600041b089dd0c8e175c00884f10bfa002c4e6808d0042176c79b83011dea3a2476887930616103439e819d0131002e17d8092801313e40148f388007002c00284f704b6000c36f80010bd2003400485b301aa17844be8eb70c3600f4773872f1d610026005800d010a033400284f704b6000c36f817b080a000400c84ad012e0bc41ba801b0356022401d80090e020144058825700861cdc36081d90169) (ReplayFast.packedGroup 2 0x380010006278a000c00700060004004898080030014000811d0985002607f80008007000c002866700123b4a003c007000600440dd8000800f000c0088001000a2624005837506c2277400689df001e129c25485b30026001c04c8305005639dc2de8cd2801f0014000836113ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26693 : (runProg 6 (evenMask 217) (s26693,get4 s26693 0) p26693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h39 h44 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4219,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),Z6528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2962 60),(R Z7486 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4596 u106 106),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1260 29),(R Z5972 u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6680,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z434 65),(R Z5057 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1428 60),Z6140,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2365 109),(R Z6900 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3591⟩,⟨⟨Z568,(R (R Z5308 u56 56) u120 120),Z568,Z568⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6332 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7309,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u86 86),(R (R Z5643 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1961,Z6560,Z1961,Z1961⟩,⟨(R u63 Z3011 63),(R Z7521 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4676,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z6004 u44 44),Z1329,Z1329⟩,⟨Z2239,(R Z6747 u64 64),Z2239,Z2239⟩,⟨Z3427,(R Z7758 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z486,(R (R (R Z5111 u56 56) u87 87) u120 120),Z486,Z486⟩,⟨(R u93 Z1485 93),Z6198,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2478,Z7032,Z2478,Z2478⟩,Z3649⟩,⟨⟨Z606,(R Z5353 u84 84),Z606,Z606⟩,⟨(R Z1763 u106 106),Z6368,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),(R Z7398 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4373 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5759,Z993,Z993⟩,⟨(R u39 Z1989 39),Z6596,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7543,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z282,(R Z4914 u106 106),Z282,Z282⟩,⟨Z1358,(R Z6042 u80 80),Z1358,Z1358⟩,⟨(R u45 Z2306 45),Z6800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3472,(R Z7798 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z522,(R (R (R Z5174 u56 56) u106 106) u120 120),Z522,Z522⟩,⟨(R u29 Z1506 29),Z6238,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z7093,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩,⟨⟨Z682,(R (R (R Z5408 u56 56) u84 84) u120 120),Z682,Z682⟩,⟨Z1828,Z6410,Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z7440 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4492,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R Z5841 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6642 u44 44),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7582,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4979,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1394,Z6086,Z1394,Z1394⟩,⟨Z2329,(R Z6847 u64 64),Z2329,Z2329⟩,⟨Z3531,Z7833,Z3531,Z3531⟩⟩,⟨⟨Z550,(R (R (R Z5231 u56 56) u87 87) u120 120),Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6300 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z7195 u44 44) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩,⟨⟨Z730,(R (R (R Z5499 u56 56) u86 86) u120 120),Z730,Z730⟩,⟨Z1857,(R Z6448 u64 64),Z1857,Z1857⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7462 u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1928,Z6536,Z1928,Z1928⟩,⟨Z2990,Z7492,Z2990,Z2990⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4607 u56 56) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1292 93),Z5986,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,⟨Z3353,(R Z7731 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z5069 u56 56) u120 120),Z459,Z459⟩,⟨Z1442,Z6150,Z1442,Z1442⟩,⟨Z2435,Z6951,Z2435,Z2435⟩,Z3596⟩,⟨⟨Z576,(R (R (R (R Z5323 u56 56) u84 84) u86 86) u120 120),Z576,Z576⟩,⟨Z1712,(R Z6341 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7314,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4315 u86 86) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z957,Z5667,Z957,Z957⟩,⟨Z1969,Z6570,Z1969,Z1969⟩,⟨(R (R Z3047 u124 124) u127 127),Z7525,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4693 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,Z6012,Z1342,Z1342⟩,⟨Z2275,(R Z6780 u80 80),Z2275,Z2275⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩,⟨⟨Z497,Z5121,Z497,Z497⟩,⟨(R u93 Z1489 93),(R Z6206 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2486 u80 80),(R Z7068 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3674⟩,⟨⟨(R Z614 u80 80),(R Z5361 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1800,(R Z6376 u44 44),Z1800,Z1800⟩,⟨(R Z2651 u56 56),(R Z7405 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4051⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5774,Z1003,Z1003⟩,⟨(R (R u39 Z2001 39) u47 47),Z6608,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7548 u44 44),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z291,Z4928,Z291,Z291⟩,⟨Z1369,Z6060,Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R Z6811 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,Z7808,Z3495,Z3495⟩⟩,⟨⟨Z533,(R (R Z5188 u56 56) u120 120),Z533,Z533⟩,⟨(R u29 Z1510 29),Z6258,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),Z7147,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3721⟩,⟨⟨Z689,(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),Z689,Z689⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨Z2754,(R Z7445 u80 80),Z2754,Z2754⟩,(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R (R Z5858 u56 56) u120 120),Z1160,Z1160⟩,⟨Z2145,(R (R Z6652 u44 44) u64 64),Z2145,Z2145⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7617 u44 44) u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5015,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1407,Z6106,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6857,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3543,(R Z7839 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z556,(R (R Z5254 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1591 93),(R Z6310 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z7209,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩,⟨⟨(R Z771 u80 80),(R (R Z5525 u87 87) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1861,Z6500,Z1861,Z1861⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R Z7468 u44 44) u80 80),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4240 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5612,Z883,Z883⟩,⟨Z1940,(R Z6541 u44 44),Z1940,Z1940⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7500 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4652 u106 106),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1310,Z5992,Z1310,Z1310⟩,⟨Z2222,Z6704,Z2222,Z2222⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩,⟨⟨Z471,(R Z5082 u84 84),Z471,Z471⟩,⟨(R u29 Z1468 29),(R Z6168 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u47 47) u64 64),Z7007,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3633⟩,⟨⟨(R Z588 u44 44),(R (R Z5334 u84 84) u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1736,(R (R Z6348 u64 64) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z7368,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4335 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5678,Z982,Z982⟩,⟨Z1974,(R Z6576 u44 44),Z1974,Z1974⟩,⟨(R Z3051 u127 127),Z7534,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z256,Z4703,Z256,Z256⟩,⟨Z1348,Z6020,Z1348,Z1348⟩,⟨(R Z2290 u106 106),(R Z6785 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3460,Z7783,Z3460,Z3460⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5134 u56 56) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1493 93),Z6214,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z7084,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3684⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5377 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7412 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4063 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4435,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1010 u24 24),(R (R Z5784 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z2032 39),Z6620,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3195,(R Z7556 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u39 Z316 39),(R Z4942 u84 84),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1381,Z6070,Z1381,Z1381⟩,⟨(R u109 Z2319 109),(R Z6832 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3503,(R Z7816 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z541,(R Z5199 u84 84),Z541,Z541⟩,⟨(R u93 Z1532 93),Z6272,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z7162 u64 64),Z2522,Z2522⟩,Z3735⟩,⟨⟨Z696,(R Z5468 u86 86),Z696,Z696⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨(R Z2781 u120 120),(R Z7451 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4569,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5956,Z1167,Z1167⟩,⟨(R Z2158 u44 44),Z6660,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3320,Z7628,Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5025 u56 56) u120 120),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1413,Z6118,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6874,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3568,(R Z7845 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z560,Z5275,Z560,Z560⟩,⟨(R u96 Z1645 96),(R Z6316 u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2554 113),(R Z7272 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩,⟨⟨Z776,(R Z5546 u87 87),Z776,Z776⟩,⟨Z1865,(R Z6508 u44 44),Z1865,Z1865⟩,⟨(R u113 Z2933 113),(R (R Z7472 u44 44) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4274 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z5621 u56 56) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1948,Z6548,Z1948,Z1948⟩,⟨(R u60 Z3003 60),Z7516,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4659 u56 56) u106 106) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1322,Z5998,Z1322,Z1322⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,⟨Z3413,Z7743,Z3413,Z3413⟩⟩,⟨⟨Z478,(R Z5096 u86 86),Z478,Z478⟩,⟨(R u29 Z1475 29),Z6184,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2469,(R Z7015 u64 64),Z2469,Z2469⟩,Z3641⟩,⟨⟨Z599,(R Z5342 u84 84),Z599,Z599⟩,⟨(R Z1759 u106 106),Z6360,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),Z7390,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4354 u56 56) u86 86) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R (R Z5698 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1981 39),Z6584,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u60 Z3067 60),(R Z7539 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z269 u8 8),Z4904,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1354,(R Z6028 u64 64),Z1354,Z1354⟩,⟨(R (R Z2294 u106 106) u124 124),Z6793,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3465,(R Z7790 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z5153 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1498 93),(R Z6230 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R Z7088 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1821,(R Z6398 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z7421 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4087⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4451,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5803 u56 56) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2067,(R Z6632 u44 44),Z2067,Z2067⟩,⟨Z3208,(R Z7563 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1385,Z6078,Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z6839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3512,(R Z7825 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z545,(R (R (R Z5218 u56 56) u86 86) u120 120),Z545,Z545⟩,⟨(R u29 Z1564 29),(R Z6292 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7168,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5477 u56 56) u86 86) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1852,Z6436,Z1852,Z1852⟩,⟨(R Z2785 u86 86),(R Z7455 u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z4151⟩⟩,⟨⟨⟨Z139,Z4583,Z139,Z139⟩,⟨(R Z1172 u24 24),Z5964,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2189,(R Z6672 u64 64),Z2189,Z2189⟩,⟨Z3331,Z7707,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5043 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,Z6132,Z1421,Z1421⟩,⟨(R u109 Z2358 109),Z6887,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3575,(R Z7852 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z564,(R (R (R Z5294 u56 56) u106 106) u120 120),Z564,Z564⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6322 u44 44) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7291 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩,⟨⟨Z790,(R Z5553 u87 87),Z790,Z790⟩,⟨Z1870,Z6516,Z1870,Z1870⟩,⟨Z2953,(R Z7481 u80 80),Z2953,Z2953⟩,(R Z4198 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4227 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5575 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),(R Z6532 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2965,(R (R Z7487 u64 64) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z164 u8 8),Z4599,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1261 29),Z5974,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6682,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3341,(R Z7726 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z440 65),(R Z5059 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1429 60),(R Z6142 u44 44),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2409 109),(R Z6940 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨Z570,(R (R Z5314 u84 84) u86 86),Z570,Z570⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6336 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7310,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z5648 u56 56) u120 120),Z936,Z936⟩,⟨Z1962,Z6564,Z1962,Z1962⟩,⟨(R u63 Z3016 63),Z7522,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4679 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z6006,Z1330,Z1330⟩,⟨Z2240,(R Z6757 u44 44),Z2240,Z2240⟩,⟨Z3434,Z7761,Z3434,Z3434⟩⟩,⟨⟨Z488,(R Z5113 u87 87),Z488,Z488⟩,⟨(R u93 Z1486 93),Z6200,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2483 u80 80),(R Z7033 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3651⟩,⟨⟨Z607,(R Z5354 u84 84),Z607,Z607⟩,⟨Z1765,Z6369,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7400 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z5769 u106 106),Z997,Z997⟩,⟨(R u39 Z1990 39),(R Z6600 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7544,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4917 u56 56) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1359,(R Z6044 u80 80),Z1359,Z1359⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6805 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3488,(R Z7799 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z524,(R Z5176 u106 106),Z524,Z524⟩,⟨(R u29 Z1507 29),Z6242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R Z7094 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩,⟨⟨Z685,(R (R (R Z5413 u56 56) u84 84) u120 120),Z685,Z685⟩,⟨Z1830,Z6412,Z1830,Z1830⟩,⟨Z2734,(R Z7442 u80 80),Z2734,Z2734⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z5843 u56 56) u106 106) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2083,(R Z6644 u44 44),Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7584,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4981,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1395,Z6088,Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3538,Z7835,Z3538,Z3538⟩⟩,⟨⟨Z551,(R Z5233 u87 87),Z551,Z551⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6306 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2531 49),(R Z7200 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩,⟨⟨(R Z747 u47 47),(R (R (R Z5504 u56 56) u86 86) u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1858,Z6494,Z1858,Z1858⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7464 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4237 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5594 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1935,Z6537,Z1935,Z1935⟩,⟨(R (R Z2993 u106 106) u124 124),Z7493,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4608 u56 56) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1293 93),Z5988,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z6693,Z2219,Z2219⟩,⟨Z3357,(R Z7732 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z465,(R (R Z5074 u84 84) u87 87),Z465,Z465⟩,⟨(R u96 Z1445 96),Z6152,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6953,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3613⟩,⟨⟨Z577,(R (R Z5328 u84 84) u87 87),Z577,Z577⟩,⟨Z1723,(R Z6342 u80 80),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z7316,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4319 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R (R Z5668 u56 56) u120 120),Z959,Z959⟩,⟨Z1971,Z6572,Z1971,Z1971⟩,⟨(R (R Z3048 u124 124) u127 127),Z7531,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z244,(R (R Z4694 u56 56) u120 120),Z244,Z244⟩,⟨Z1344,Z6014,Z1344,Z1344⟩,⟨Z2277,(R Z6782 u80 80),Z2277,Z2277⟩,⟨Z3455,Z7771,Z3455,Z3455⟩⟩,⟨⟨Z499,(R (R Z5123 u56 56) u120 120),Z499,Z499⟩,⟨(R u93 Z1490 93),(R Z6208 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2487 u80 80),(R (R Z7075 u44 44) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3675⟩,⟨⟨(R Z616 u80 80),(R Z5373 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1812 u103 103),Z6378,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7407 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5775 u56 56) u120 120),Z1004,Z1004⟩,⟨(R (R u39 Z2003 39) u47 47),Z6610,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7549 u44 44),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z298 u86 86),Z4932,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1370,Z6062,Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3496,Z7809,Z3496,Z3496⟩⟩,⟨⟨Z534,(R (R Z5193 u84 84) u86 86),Z534,Z534⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6266 u44 44),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2517 113),(R Z7154 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3722⟩,⟨⟨Z693,(R (R (R Z5439 u56 56) u86 86) u120 120),Z693,Z693⟩,⟨Z1845,Z6420,Z1845,Z1845⟩,⟨(R Z2755 u56 56),(R (R Z7446 u44 44) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4556,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z5864 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2154,Z6654,Z2154,Z2154⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5016,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1408,(R Z6112 u80 80),Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R Z6863 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3563,(R Z7841 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z557,Z5256,Z557,Z557⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6312 u80 80),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2551 113),Z7211,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3774⟩,⟨⟨(R Z772 u80 80),(R Z5526 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,Z6502,Z1862,Z1862⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R Z7469 u44 44) u80 80),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R (R Z5613 u56 56) u120 120),Z894,Z894⟩,⟨Z1943,(R Z6542 u44 44),Z1943,Z1943⟩,⟨(R (R Z2998 u106 106) u124 124),Z7513,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4655 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1315,Z5993,Z1315,Z1315⟩,⟨Z2223,(R Z6706 u64 64),Z2223,Z2223⟩,⟨Z3375,Z7739,Z3375,Z3375⟩⟩,⟨⟨Z472,(R (R (R Z5084 u56 56) u84 84) u120 120),Z472,Z472⟩,⟨(R u29 Z1469 29),(R Z6174 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z7009 u44 44),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3635⟩,⟨⟨Z593,(R (R (R (R Z5336 u56 56) u84 84) u87 87) u120 120),Z593,Z593⟩,⟨Z1737,Z6350,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z7375,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5689 u56 56) u106 106) u120 120),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1975,Z6578,Z1975,Z1975⟩,⟨(R u60 Z3054 60),Z7535,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z257,(R (R Z4714 u56 56) u120 120),Z257,Z257⟩,⟨Z1349,Z6022,Z1349,Z1349⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6786 u44 44) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3462,Z7785,Z3462,Z3462⟩⟩,⟨⟨(R Z508 u106 106),Z5136,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1494 93),Z6216,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z7085,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3688⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1817 u103 103),Z6388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7415 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4443 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1011 u24 24),(R Z5796 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z2035 39),Z6624,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3196,Z7559,Z3196,Z3196⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1382,Z6072,Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6833,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3505,(R Z7818 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z542,(R (R (R Z5204 u56 56) u84 84) u120 120),Z542,Z542⟩,⟨(R u93 Z1533 93),Z6274,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z7163,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3737⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5469 u56 56) u86 86) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1849,Z6428,Z1849,Z1849⟩,⟨(R (R Z2782 u86 86) u120 120),(R (R Z7452 u64 64) u80 80),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4573 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1169 u24 24),Z5958,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2159 u44 44),Z6662,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3323,(R Z7629 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5027,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1415,Z6120,Z1415,Z1415⟩,⟨(R u45 Z2338 45),Z6876,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3570,Z7846,Z3570,Z3570⟩⟩,⟨⟨Z561,(R Z5278 u106 106),Z561,Z561⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6318 u80 80),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2555 113),Z7285,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩,⟨⟨Z778,(R (R (R Z5547 u56 56) u87 87) u120 120),Z778,Z778⟩,⟨Z1866,Z6510,Z1866,Z1866⟩,⟨Z2946,(R (R (R Z7473 u44 44) u64 64) u80 80),Z2946,Z2946⟩,(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4276 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z5632 u106 106),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1949,Z6550,Z1949,Z1949⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7518,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4660 u56 56) u106 106) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,Z6000,Z1323,Z1323⟩,⟨Z2236,Z6734,Z2236,Z2236⟩,⟨Z3417,(R Z7747 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z480,(R (R (R Z5098 u56 56) u86 86) u120 120),Z480,Z480⟩,⟨(R u29 Z1477 29),Z6192,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2472,Z7022,Z2472,Z2472⟩,Z3642⟩,⟨⟨Z600,(R Z5343 u84 84),Z600,Z600⟩,⟨(R Z1760 u106 106),Z6362,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R Z7391 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4355 u56 56) u86 86) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R (R Z5703 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z1983 39),Z6586,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7540,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4907 u87 87),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1355,Z6030,Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z6795,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩,⟨⟨Z512,(R Z5158 u106 106),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z6232 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5388 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,(R Z6400 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z7436 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4453 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R (R Z5807 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u72 Z2069 72),(R Z6634 u44 44),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3209,(R Z7565 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4972 u87 87) u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1388,Z6080,Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6840,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3527,(R (R Z7826 u44 44) u64 64),Z3527,Z3527⟩⟩,⟨⟨Z546,(R Z5223 u87 87),Z546,Z546⟩,⟨(R u29 Z1565 29),(R Z6294 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),(R Z7172 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩,⟨⟨Z722,(R (R Z5488 u86 86) u106 106),Z722,Z722⟩,⟨Z1853,Z6440,Z1853,Z1853⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7459 u80 80),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z4152⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨(R Z1173 u24 24),Z5966,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2204,Z6674,Z2204,Z2204⟩,⟨Z3333,(R Z7714 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z415 1),Z5045,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1422 60),Z6134,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2359 109),Z6893,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3577⟩,⟨⟨Z565,(R Z5296 u106 106),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6326 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7299 u80 80),Z2575,Z2575⟩,Z3830⟩,⟨⟨(R (R Z798 u8 8) u32 32),(R (R (R Z5555 u56 56) u87 87) u120 120),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨Z2956,(R (R Z7482 u64 64) u80 80),Z2956,Z2956⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4228 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1924,Z6533,Z1924,Z1924⟩,⟨Z2966,(R (R Z7488 u64 64) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z165,Z4603,Z165,Z165⟩,⟨(R u93 Z1281 93),Z5978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6684,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3351,Z7728,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z446 65),(R Z5066 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1433 60),Z6146,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2412 109),(R Z6944 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩,⟨⟨Z571,(R (R Z5317 u84 84) u86 86),Z571,Z571⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6338 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z7311,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R (R (R Z4300 u56 56) u84 84) u120 120),Z35,Z35⟩,⟨Z941,Z5663,Z941,Z941⟩,⟨Z1963,(R Z6566 u64 64),Z1963,Z1963⟩,⟨(R u63 Z3018 63),Z7523,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4687,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z6008,Z1333,Z1333⟩,⟨Z2241,Z6775,Z2241,Z2241⟩,⟨Z3451,Z7764,Z3451,Z3451⟩⟩,⟨⟨Z491,Z5117,Z491,Z491⟩,⟨(R u93 Z1487 93),Z6202,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2484 u80 80),Z7039,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3671⟩,⟨⟨Z611,(R Z5357 u84 84),Z611,Z611⟩,⟨(R u39 Z1770 39),Z6370,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2628,(R Z7402 u80 80),Z2628,Z2628⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4395 u87 87) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R (R Z5770 u56 56) u106 106) u120 120),Z998,Z998⟩,⟨(R u39 Z1996 39),(R Z6604 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4923 u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1360,Z6046,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z6807,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩,⟨⟨Z528,(R (R Z5179 u56 56) u120 120),Z528,Z528⟩,⟨(R u29 Z1508 29),Z6244,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z7122,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩,⟨⟨Z686,(R (R Z5419 u86 86) u87 87),Z686,Z686⟩,⟨Z1831,Z6414,Z1831,Z1831⟩,⟨Z2743,(R (R Z7443 u64 64) u80 80),Z2743,Z2743⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4498 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,(R (R (R Z5848 u56 56) u106 106) u120 120),Z1120,Z1120⟩,⟨(R u45 Z2084 45),(R Z6648 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7587 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4987 u56 56) u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1396,Z6092,Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R Z6849 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3540,(R Z7836 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z554,(R (R Z5243 u56 56) u120 120),Z554,Z554⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6308 u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2532 49),Z7206,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩,⟨⟨(R Z748 u47 47),(R (R (R Z5517 u56 56) u87 87) u120 120),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1859,Z6496,Z1859,Z1859⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7466 u80 80),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4238 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,Z6538,Z1936,Z1936⟩,⟨(R Z2994 u124 124),(R Z7494 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u72 Z174 72),Z4615,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1304,Z5989,Z1304,Z1304⟩,⟨Z2220,Z6694,Z2220,Z2220⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩,⟨⟨Z466,(R Z5079 u84 84),Z466,Z466⟩,⟨(R u96 Z1451 96),Z6154,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2457 u44 44) u47 47),Z6963,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3620⟩,⟨⟨Z579,(R (R Z5330 u84 84) u87 87),Z579,Z579⟩,⟨Z1729,(R Z6344 u80 80),Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z7349,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4323 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,Z5670,Z960,Z960⟩,⟨Z1972,(R Z6573 u44 44),Z1972,Z1972⟩,⟨(R Z3049 u124 124),(R Z7532 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z247,(R (R Z4695 u56 56) u120 120),Z247,Z247⟩,⟨Z1345,Z6016,Z1345,Z1345⟩,⟨Z2286,(R Z6783 u80 80),Z2286,Z2286⟩,⟨Z3456,(R Z7775 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z502,(R Z5131 u106 106),Z502,Z502⟩,⟨(R u93 Z1491 93),Z6210,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2494 49),(R Z7080 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3677⟩,⟨⟨(R Z617 u80 80),(R (R Z5375 u84 84) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1813 u103 103),Z6380,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7409 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R Z5779 u56 56) u120 120),Z1005,Z1005⟩,⟨Z2030,Z6612,Z2030,Z2030⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7550 u44 44),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4933 u56 56) u120 120),Z300,Z300⟩,⟨Z1376,Z6064,Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R Z6817 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩,⟨⟨Z536,(R (R Z5194 u84 84) u87 87),Z536,Z536⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6268 u44 44),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2518 113),Z7158,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3724⟩,⟨⟨Z694,(R (R (R Z5450 u56 56) u86 86) u120 120),Z694,Z694⟩,⟨Z1846,(R Z6422 u44 44),Z1846,Z1846⟩,⟨(R Z2757 u56 56),(R Z7447 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4564 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5942,Z1164,Z1164⟩,⟨Z2156,Z6656,Z2156,Z2156⟩,⟨Z3318,Z7623,Z3318,Z3318⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5017 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1409,Z6113,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R (R Z6868 u44 44) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3564,(R Z7842 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z558,Z5272,Z558,Z558⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z6313 u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2552 113),(R Z7241 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1863,Z6504,Z1863,Z1863⟩,⟨(R u49 Z2895 49),(R (R Z7470 u44 44) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z5615,Z906,Z906⟩,⟨Z1945,(R Z6544 u44 44),Z1945,Z1945⟩,⟨Z2999,Z7514,Z2999,Z2999⟩⟩,⟨⟨Z182,(R Z4656 u106 106),Z182,Z182⟩,⟨Z1316,Z5994,Z1316,Z1316⟩,⟨Z2224,(R Z6708 u64 64),Z2224,Z2224⟩,⟨Z3376,(R Z7741 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z475,(R (R Z5088 u86 86) u87 87),Z475,Z475⟩,⟨(R u29 Z1473 29),(R Z6176 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2466,Z7010,Z2466,Z2466⟩,Z3637⟩,⟨⟨Z594,(R (R Z5338 u84 84) u87 87),Z594,Z594⟩,⟨Z1750,Z6352,Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R Z7381 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4343 u86 86) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5691 u106 106),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1976,Z6580,Z1976,Z1976⟩,⟨(R u60 Z3056 60),Z7536,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z264,(R (R Z4715 u56 56) u120 120),Z264,Z264⟩,⟨Z1351,Z6024,Z1351,Z1351⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6787 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3463,Z7787,Z3463,Z3463⟩⟩,⟨⟨(R Z509 u106 106),Z5148,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1495 93),Z6220,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z7086,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5380 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1818,Z6392,Z1818,Z1818⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7416 u44 44) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4444 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1042,Z1042⟩,⟨Z2041,(R Z6628 u64 64),Z2041,Z2041⟩,⟨Z3206,(R Z7560 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4959 u86 86) u106 106),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,(R Z6074 u44 44),Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6835,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3506,(R Z7820 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z543,(R Z5206 u84 84),Z543,Z543⟩,⟨(R u93 Z1536 93),Z6278,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z7165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3738⟩,⟨⟨(R Z719 u80 80),(R Z5471 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7453 u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R Z4134 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4574 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1170 u24 24),Z5960,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2160 u44 44),Z6664,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3325,(R Z7690 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z406,(R (R (R Z5038 u56 56) u106 106) u120 120),Z406,Z406⟩,⟨Z1416,Z6126,Z1416,Z1416⟩,⟨(R u45 Z2339 45),(R Z6877 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3572,(R Z7847 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z562,Z5279,Z562,Z562⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6320 u80 80),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2556 113),(R Z7286 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩,⟨⟨Z781,(R Z5549 u87 87),Z781,Z781⟩,⟨Z1867,Z6512,Z1867,Z1867⟩,⟨(R u60 Z2947 60),(R Z7475 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4191 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4280 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R Z5634 u56 56) u106 106) u120 120),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1951,Z6552,Z1951,Z1951⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7519,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4667 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,(R Z6001 u44 44),Z1327,Z1327⟩,⟨Z2237,Z6737,Z2237,Z2237⟩,⟨Z3422,(R Z7748 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z481,(R (R Z5108 u87 87) u106 106),Z481,Z481⟩,⟨(R (R u29 Z1483 29) u61 61),Z6194,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,Z7029,Z2473,Z2473⟩,Z3644⟩,⟨⟨Z601,(R (R Z5345 u84 84) u106 106),Z601,Z601⟩,⟨Z1761,Z6365,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z7394 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z5756,Z991,Z991⟩,⟨(R u39 Z1984 39),Z6588,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7541,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4908,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1356,Z6032,Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6798,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3470,(R Z7796 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z518,(R (R Z5161 u56 56) u120 120),Z518,Z518⟩,⟨Z1500,(R Z6234 u80 80),Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z7091,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5399 u56 56) u84 84) u106 106) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1824,Z6406,Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R (R Z7437 u44 44) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4479,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z5812 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u72 Z2071 72),(R Z6636 u44 44),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7580,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4973 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1389,Z6082,Z1389,Z1389⟩,⟨(R u109 Z2326 109),(R Z6841 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3528,(R (R Z7831 u44 44) u64 64),Z3528,Z3528⟩⟩,⟨⟨Z547,(R Z5225 u87 87),Z547,Z547⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),Z7185,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩,⟨⟨Z724,(R (R (R (R Z5490 u56 56) u86 86) u106 106) u120 120),Z724,Z724⟩,⟨Z1854,Z6444,Z1854,Z1854⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7460 u64 64) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,Z4155⟩⟩,⟨⟨⟨Z161,(R Z4593 u106 106),Z161,Z161⟩,⟨Z1254,Z5968,Z1254,Z1254⟩,⟨Z2205,Z6676,Z2205,Z2205⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5047 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1423 60),Z6136,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2363 109),(R Z6894 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3578⟩,⟨⟨Z566,(R (R Z5299 u56 56) u120 120),Z566,Z566⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6328 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7300 u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩,⟨⟨(R Z799 u8 8),(R Z5557 u87 87),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6520,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u60 Z2958 60),(R Z7484 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5582 u56 56) u87 87) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1925,Z6534,Z1925,Z1925⟩,⟨Z2979,Z7490,Z2979,Z2979⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4606 u56 56) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1286 93),Z5980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6688 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3352,(R Z7729 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z455,Z5067,Z455,Z455⟩,⟨(R u96 Z1440 96),Z6148,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2421 109),Z6950,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩,⟨⟨Z573,(R (R (R Z5320 u84 84) u86 86) u106 106),Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6340 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7312,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4308 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5666,Z943,Z943⟩,⟨Z1966,(R Z6568 u64 64),Z1966,Z1966⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7524 u44 44),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,Z6010,Z1336,Z1336⟩,⟨Z2273,(R Z6779 u80 80),Z2273,Z2273⟩,⟨Z3452,(R Z7769 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z496,(R Z5120 u106 106),Z496,Z496⟩,⟨(R u93 Z1488 93),Z6204,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2485 u80 80),Z7054,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3672⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5359 u56 56) u84 84) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1789,(R Z6374 u44 44),Z1789,Z1789⟩,⟨(R u60 Z2648 60),(R Z7403 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5772 u106 106),Z999,Z999⟩,⟨(R (R u39 Z1999 39) u47 47),Z6606,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3158,(R Z7546 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z288 72),Z4924,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1368,Z6052,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z6810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3491,(R Z7807 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z531,(R (R Z5183 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1509 29),Z6254,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R Z7127 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨Z688,(R (R Z5425 u86 86) u87 87),Z688,Z688⟩,⟨Z1834,Z6416,Z1834,Z1834⟩,⟨Z2752,(R Z7444 u80 80),Z2752,Z2752⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4507,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1121 u24 24),(R (R Z5853 u56 56) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z6650 u44 44) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u96 Z3306 96),Z7607,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4998 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1406,(R Z6100 u64 64),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6850,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3542,Z7838,Z3542,Z3542⟩⟩,⟨⟨Z555,Z5249,Z555,Z555⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z6309 u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2549 113),Z7207,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩,⟨⟨(R Z750 u47 47),(R Z5523 u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1860,Z6498,Z1860,Z1860⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7467 u64 64) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4239 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,Z6540,Z1937,Z1937⟩,⟨(R (R Z2995 u106 106) u124 124),Z7495,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z176,(R Z4651 u106 106),Z176,Z176⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨Z2221,(R Z6700 u64 64),Z2221,Z2221⟩,⟨Z3372,(R Z7734 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z469,(R (R Z5081 u84 84) u106 106),Z469,Z469⟩,⟨(R (R Z1463 u84 84) u124 124),Z6156,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6984,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3632⟩,⟨⟨Z582,(R (R Z5331 u84 84) u87 87),Z582,Z582⟩,⟨Z1735,(R (R Z6346 u64 64) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z7351,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R (R Z5676 u56 56) u120 120),Z962,Z962⟩,⟨Z1973,(R Z6574 u44 44),Z1973,Z1973⟩,⟨(R (R Z3050 u124 124) u127 127),Z7533,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z255,(R (R Z4696 u56 56) u120 120),Z255,Z255⟩,⟨Z1347,Z6018,Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6784 u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3458,(R Z7776 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z506,Z5132,Z506,Z506⟩,⟨(R u93 Z1492 93),Z6212,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3682⟩,⟨⟨Z618,(R Z5376 u84 84),Z618,Z618⟩,⟨(R Z1814 u103 103),Z6382,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7410 u64 64) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R Z4058 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4415 u87 87),Z88,Z88⟩,⟨Z1009,Z5781,Z1009,Z1009⟩,⟨(R u39 Z2031 39),Z6616,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z3183 u61 61),(R (R Z7551 u44 44) u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u39 Z315 39),Z4935,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1380,Z6068,Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z6831,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z539,(R Z5198 u84 84),Z539,Z539⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6270,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2521 113),Z7159,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩,⟨⟨Z695,(R Z5464 u86 86),Z695,Z695⟩,⟨Z1847,(R Z6424 u44 44),Z1847,Z1847⟩,⟨Z2777,(R Z7450 u80 80),Z2777,Z2777⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4567,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,Z5954,Z1165,Z1165⟩,⟨(R Z2157 u44 44),Z6658,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5023,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1412,Z6114,Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R Z6873 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3566,Z7844,Z3566,Z3566⟩⟩,⟨⟨Z559,(R (R Z5273 u56 56) u120 120),Z559,Z559⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6314 u80 80),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2553 113),Z7245,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R Z774 u80 80),(R Z5530 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1864,(R Z6506 u44 44),Z1864,Z1864⟩,⟨(R u113 Z2921 113),(R (R Z7471 u44 44) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4256 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5618 u106 106),Z907,Z907⟩,⟨Z1946,Z6546,Z1946,Z1946⟩,⟨(R u60 Z3002 60),(R Z7515 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R Z4657 u56 56) u106 106) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1321,Z5996,Z1321,Z1321⟩,⟨Z2225,(R Z6712 u64 64),Z2225,Z2225⟩,⟨Z3382,Z7742,Z3382,Z3382⟩⟩,⟨⟨Z476,(R (R Z5095 u86 86) u106 106),Z476,Z476⟩,⟨(R u29 Z1474 29),Z6180,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2467,Z7012,Z2467,Z2467⟩,Z3639⟩,⟨⟨Z595,(R Z5340 u84 84),Z595,Z595⟩,⟨Z1751,Z6358,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z7386,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4351 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5694 u56 56) u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u39 Z1978 39),Z6582,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u60 Z3061 60),Z7537,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z267,(R (R Z4716 u56 56) u120 120),Z267,Z267⟩,⟨Z1353,(R Z6026 u64 64),Z1353,Z1353⟩,⟨(R Z2293 u124 124),(R Z6791 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩,⟨⟨(R Z510 u106 106),Z5152,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1497 93),Z6224,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z7087,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3692⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5383 u84 84) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1819,Z6396,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z7417 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R Z5800 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6630 u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3207,Z7562,Z3207,Z3207⟩⟩,⟨⟨(R Z321 u8 8),(R Z4960 u86 86),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1384,(R Z6076 u44 44),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z6838 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3510,(R (R Z7822 u44 44) u64 64),Z3510,Z3510⟩⟩,⟨⟨Z544,(R Z5212 u86 86),Z544,Z544⟩,⟨Z1553,(R Z6290 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z7166 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩,⟨⟨(R Z720 u80 80),(R (R Z5474 u86 86) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1851,Z6432,Z1851,Z1851⟩,⟨(R (R Z2784 u86 86) u120 120),(R (R Z7454 u44 44) u80 80),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(R Z4135 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4576 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1171 u24 24),Z5962,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2162 u44 44),Z6668,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3328,Z7691,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z408 1),(R Z5040 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z6130,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),(R Z6882 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3574,(R Z7851 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z563,(R (R Z5281 u56 56) u120 120),Z563,Z563⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z6321 u44 44) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2557 113),Z7287,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩,⟨⟨Z784,(R (R Z5552 u87 87) u106 106),Z784,Z784⟩,⟨Z1868,Z6514,Z1868,Z1868⟩,⟨(R u60 Z2949 60),(R Z7477 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4195 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4285 u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z5639 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1953,Z6556,Z1953,Z1953⟩,⟨(R u60 Z3009 60),Z7520,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4668 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1328,(R Z6002 u44 44),Z1328,Z1328⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨Z3424,(R Z7751 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z483,(R Z5109 u87 87),Z483,Z483⟩,⟨(R u93 Z1484 93),Z6196,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2475,(R Z7030 u64 64),Z2475,Z2475⟩,Z3647⟩,⟨⟨Z605,(R (R (R Z5348 u56 56) u84 84) u120 120),Z605,Z605⟩,⟨(R Z1762 u106 106),Z6366,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),(R Z7397 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4371 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5757 u56 56) u120 120),Z992,Z992⟩,⟨(R u39 Z1987 39),Z6592,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7542,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4911,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z6036,Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R Z6799 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3471,(R Z7797 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z519,(R Z5172 u106 106),Z519,Z519⟩,⟨(R u29 Z1505 29),(R Z6236 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z7092,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩,⟨⟨Z671,(R (R (R Z5404 u56 56) u84 84) u120 120),Z671,Z671⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z7438 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4487 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5839 u56 56) u106 106) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u72 Z2074 72),(R Z6640 u44 44),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7581 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1391,Z6084,Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6842,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3530,(R (R Z7832 u44 44) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z548,(R Z5226 u87 87),Z548,Z548⟩,⟨(R u29 Z1567 29),(R Z6298 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z7191 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩,⟨⟨Z729,(R (R (R Z5495 u56 56) u86 86) u120 120),Z729,Z729⟩,⟨Z1855,(R Z6446 u64 64),Z1855,Z1855⟩,⟨(R u63 Z2802 63),(R (R Z7461 u44 44) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4595 u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5970 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6678,Z2209,Z2209⟩,⟨Z3337,(R Z7722 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5052 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1427,Z6138,Z1427,Z1427⟩,⟨(R u109 Z2364 109),Z6895,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3589⟩,⟨⟨Z567,(R (R Z5303 u56 56) u120 120),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6330 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7305 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3858⟩,⟨⟨(R (R Z802 u8 8) u32 32),(R (R (R (R Z5568 u56 56) u87 87) u106 106) u120 120),(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6524,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u60 Z2959 60),(R (R Z7485 u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26693 ok26693)
