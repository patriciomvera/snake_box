import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s32221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408215) (lf 9076843028238220197958) (lf 155653)) (node (lf 1384489) (lf 6715317487938654404632) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 8264961095818015064110) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 5460866824533992112136) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869319544422404) (lf 819744752580083736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 7822338305145354944536) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 9298023804341949300790) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 81373255860236) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 900827139401121836) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 9298167937122211463254) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 1153030366190682132) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 954868679756505152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 8265096200508301541416) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 8781587019075087368230) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3228003) (lf 129757942218856) (lf 1597587)) (node (lf 101716168335497) (lf 7895963151853741735960) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023044231) (lf 7896161322331974303790) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 83570400452632) (lf 13624254603) (lf 13624254603)) (node (lf 12886311080) (lf 6641584557038233780252) (lf 12886311080) (lf 12886311080)) (node (lf 130306155323533) (lf 1008906379606097974) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 107761535320076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339658901) (lf 954858784151855150) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 8265096193911231774748) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 140746615382024) (lf 121510330671253) (lf 121510330671253)) (node (lf 206715971502136) (lf 114359276273686) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 14899396750) (lf 954873085252239432) (lf 14899396750) (lf 14899396750)) (node (lf 8389107757) (lf 7084360466799689891884) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 16845930564) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 8707755016679445807160) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 1153056760107286632) (lf 10000375941)) (node (lf 15772000427) (lf 6715398552731947221016) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542568) (lf 9076626821371245559816) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 774704907278172292) (lf 900805692213452828) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 7822194192156302082076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504246260973486094) (lf 954868681635692608) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830433718291) (lf 963869282075697204) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543145) (lf 7379481348182792060968) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 1130511268139532302) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 8781478931584518651940) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 1135019267223158860) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130533262801600592) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 9076843020541638803512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 7379517368183718068248) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 9298077846437966217268) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 129751499767816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 106505) (lf 1134992876326379548) (lf 106505) (lf 106505)) (node (lf 9002857885867424759972) (lf 7379508363183486566428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 9298167929425630068808) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664330421) (lf 9076734911060837531662) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 833265998702641304) (lf 819747498674798632) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 1130537656821645332) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 1153051257985663012) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559293) (lf 9298122878036193493036) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1130534363923857512) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 134153572876356) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 129756331606096) (lf 1106053)) (node (lf 31338833174537) (lf 7822122132363240767512) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 7822284274044454305838) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 6789041405042750504968) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001325701) (lf 878307490654584856) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040452263) (lf 9298077831044803428376) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 900819988549009462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929839) (lf 90169349013516) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 9298023790048298139676) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 1130481580922486792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805928128694) (lf 129752305074196) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101165338624136) (lf 963877535526600768) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 963862686750916648) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1130511270958104632) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 8707908129171172032550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 17181769832) (lf 2483101701)) (node (lf 101716168319113) (lf 6420241640352802766872) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 909820592747806859) (lf 756694358065217564) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148170899) (lf 7527028272577902870556) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 7822320312737077985344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 114358605185036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136316053) (lf 95665028358190) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558569) (lf 963856089681149980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 1130504670935449612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 134150485868566) (lf 2072701) (lf 2072701))) (node (node (lf 237593) (lf 109962102440008) (lf 237593) (lf 237593)) (node (lf 12953559197) (lf 8264952087519248678956) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 1130537660042870852) (lf 6510321745) (lf 6510321745)) (node (lf 3359023) (lf 8560226100085774745656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1153056760509939822) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 7822203197156533583896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 8265006135112823734324) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108407095464) (lf 1153029265873731592) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 918828892453707908) (lf 918841536836894748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 9297933718055750565916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262753647902734) (lf 9298122889031309770816) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852679221) (lf 1153056753933271052) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834835) (lf 98966986162228) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 6715425583125804515368) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636552814) (lf 107763145932836) (lf 25636552814) (lf 25636552814))) (node (node (lf 29140078370853) (lf 1008922871206674499) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 7822320301741961707564) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9076870042139403075640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 9297978751853001097240) (lf 15906218125) (lf 15906218125)) (node (lf 630859) (lf 9298113875234985246772) (lf 630859) (lf 630859)) (node (lf 110016824881924623630630988) (lf 17180983304) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1225023080049508360) (lf 918826688060915747) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9002857885867424645268) (lf 8264952078723155656732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 954875278705459276) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 135249460641806) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 107214598438966) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 864783494948585512) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 16845668388) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 7674674288259443916838) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553314) (lf 123152819290179) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130534364192292972) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 1153055658179723332) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 17181573200) (lf 1597573)) (node (lf 57728185999397) (lf 9297861658262689251352) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 9298023799943902789678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 81372987424776) (lf 7986798631) (lf 7986798631))) (node (node (lf 756688309476966532) (lf 954846689523949592) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8781505959233624260750) (lf 8265105198911463276568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 918834387058524214) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584210991) (lf 8707610877302113878028) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371656237060) (lf 94565516730412) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135801968320663) (lf 900805694897848348) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200348022960848916) (lf 1130504670667014152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913385) (lf 9076843000750429503508) (lf 7986913385) (lf 7986913385))) (node (node (lf 85837127663780156267462668) (lf 105564055928896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 1134999473396514856) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130531062167699512) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 1153052357631524902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 135255903092846) (lf 4630618117)) (node (lf 15637881001) (lf 7379472332187444281368) (lf 15637881001) (lf 15637881001)) (node (lf 57729259987013) (lf 9298167915131978907694) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1153012773199069192) (lf 7584161865) (lf 7584161865))) (node (node (lf 5167751181) (lf 878297595318222876) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 756690506821730332) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 9298059838636526469184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1153035863212032012) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 819754099167117364) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655849) (lf 1134992876326748188) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 16845471756) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 7231871364596804927524) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 532505) (lf 1135017070347386952) (lf 532505) (lf 532505)) (node (lf 16980091061) (lf 7379517379178834346028) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 1130533262130511942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 127555697705016) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 9297942723055982067736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 114358336749576) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 963856087936163868) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 7379481341585722294300) (lf 103916265447573) (lf 103916265447573)) (node (lf 663629) (lf 918844282663174216) (lf 663629) (lf 663629)) (node (lf 7852564533) (lf 7674674275065304383502) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 7822230227550390878248) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 1130494775867523092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014640652350) (lf 1153030367264423972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88255274414894044026257412) (lf 116561319690324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 7822338316140471222316) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 7896071238244798824472) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 9076870015751124008968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 1008898681950502947) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 7379517370382741323804) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027423944) (lf 9298122895628379537484) (lf 14027423944) (lf 14027423944)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 900825489529700416) (lf 1677893641) (lf 1677893641)) (node (lf 516139) (lf 900812291967615016) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 140754334023716) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 8781478932684030279718) (lf 3383707) (lf 3383707))) (node (node (lf 100617059377319) (lf 1135030264486920288) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733)) (node (lf 3490127) (lf 8781587036667273412678) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1153051260938453072) (lf 1597575)) (node (lf 101716168335525) (lf 7084306412609045069848) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 7896125293534955274286) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812294652502148) (lf 1008895936929988632) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953428137) (lf 9298167903037351002136) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871693) (lf 9298113876334496874550) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8707691942095406694412) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 1135014320024813612) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 8265060165114212745244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 16845438984) (lf 134704470319301) (lf 134704470319301)) (node (lf 206716105818216) (lf 1153056754470141972) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 120958896808076) (lf 1135012667535679552) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1130538758749208632) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 1153029269094957112) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 17181884534) (lf 9463472261)) (node (lf 3154485291) (lf 8264916047727113371672) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7822239241346715402292) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 8560117987306438590472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 878301993364799516) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 6715389547731715719196) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 918839884616663104) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 918833285130903604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 7895981175048344272936) (lf 4362543157) (lf 4362543157)) (node (lf 1540278906820018198) (lf 1130537656284774412) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304224719037) (lf 1153012775078117412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1297089473536032792) (lf 1008918473160097859) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 140754334302278) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424567) (lf 135252279214136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 7527082313574408159256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 9002947931467330224136) (lf 1941613) (lf 1941613))) (node (node (lf 5435940877) (lf 89620667564060) (lf 5435940877) (lf 5435940877)) (node (lf 103915996881045) (lf 8264925057125391384604) (lf 103915996881045) (lf 103915996881045)) (node (lf 794705) (lf 9298113886230101524552) (lf 794705) (lf 794705)) (node (lf 139104664576181) (lf 108861181181966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 918841538581725238) (lf 12282159251) (lf 12282159251)) (node (lf 101716973658265) (lf 7379517376979811090472) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 130852890460196) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6641602578041397330052) (lf 1008923970718318659) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 7896161321232462676012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 16509747227) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 8781587035567761784900) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751668233) (lf 878296495538143256) (lf 2751668233) (lf 2751668233)) (node (lf 11142328842320922066958) (lf 7896107267041817853976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551710789) (lf 7822284278442500816950) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 6789041407241773760524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 963886876006727764) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 9002839851673342902292) (lf 974935) (lf 974935))) (node (node (lf 84122774184073) (lf 918839888039215168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 8265060171711282511912) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130517866820010022) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301))) (node (node (lf 6715398561535624495238) (lf 6198808653873847435288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 140753863868443) (lf 16443613413) (lf 16443613413)) (node (lf 3424597) (lf 130855172161606) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 1153052359779008582) (lf 155655)) (node (lf 31338833174565) (lf 7084252369413516525592) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 819750797209681966) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 6789032397843495747592) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 819738699561877528) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452267) (lf 7896125281440327368728) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947140) (lf 7527172402059630149686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 8559955859918876213260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 1135024762163953750) (lf 14295916691) (lf 14295916691)) (node (lf 135805189939383) (lf 114359142055956) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84122707067016) (lf 954870336271843392) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 954855487496159272) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1130537658029604902) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 127554489745446) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 8264898033328603856920) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789314) (lf 8265096203806836424750) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 1153011673687425032) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 107212585173016) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 6715371533333206204444) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 9298167919530025418806) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 1008901984982138926) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813353) (lf 954848890426392604) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 140754333794312) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 14899724438) (lf 963880284506996808) (lf 14899724438) (lf 14899724438)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 1130531062973005892) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 8781541992974418231352) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 1153052362329145452) (lf 11074117765)) (node (lf 11745452171) (lf 7084333434206809341976) (lf 11745452171) (lf 11745452171)) (node (lf 12101532530700077023300) (lf 7527136372163099492404) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1049465172316979368) (lf 1153022668803866632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918820095354028164) (lf 900827138327379996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 7895981168451274506268) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920481182422974478) (lf 9298113881832055013440) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 7895990182247599030312) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 1130512367651176462) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 9002839860469435924516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 864785693971841068) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1071971067906097179) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 1153049060304551992) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 7527091320773662916632) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249747592) (lf 7896161325630509187124) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930605) (lf 130851011411976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435924489) (lf 1135014318951071772) (lf 5435924489) (lf 5435924489)) (node (lf 9002857885867424759956) (lf 7527082315773431414812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 1135017065582559304) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 127552879132686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429905047) (lf 1008913531129298998) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495894168) (lf 7379562412976084877352) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 16845553686) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 1153052357497307172) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 1135024764781297750) (lf 1368103) (lf 1368103)) (node (lf 17248559289) (lf 1008900882047959084) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1130537662458789992) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 135253084520516) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 130855843250256) (lf 1138821)) (node (lf 57728185999399) (lf 7895909108658213191704) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 7896071250339426730030) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 900827138058944536) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452239) (lf 7896161310237346398232) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939107644646129676) (lf 9298059833138968330294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 8781388846397831544844) (lf 7584211047) (lf 7584211047))) (node (node (lf 83417800140907063963435012) (lf 1008900880973979692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 134150351650836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 237595) (lf 1008911880586788928) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 9298122875837170237480) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885)) (node (lf 3211553) (lf 1153049059096592422) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 134156257230956) (lf 4630585349)) (node (lf 128105521160357) (lf 6641602569237720039448) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 963865985285799982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 878294296783290396) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 7822176177757792567324) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 7896107289032050409536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171728) (lf 8707800028486463782924) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 99516339626117) (lf 107214061568046) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 9298122869240100470812) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436585663037532) (lf 135249997512726) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 4362313753) (lf 109958679560259) (lf 4362313753) (lf 4362313753)) (node (lf 16980123837) (lf 810742498443296812) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802128) (lf 1130538759554515012) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457327) (lf 8707800052675719594040) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1153056760912593012) (lf 13221798021)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 864790092018352180) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 954852741669879836) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 6641611578635998052380) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 1008911877164236864) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 7674521152677973508110) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 107214464221236) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 7084360464600666636328) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951430) (lf 1130533258372415502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652350) (lf 1153029267752779812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581247) (lf 8265042159511796252716) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 140751447654427) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1153052358839484472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 876619) (lf 8265105214304626065460) (lf 876619) (lf 876619)) (node (lf 110016382146554406048989228) (lf 8707908112678497615880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 918841537642201128) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 810733702350274588) (lf 1499191) (lf 1499191)) (node (lf 7584096337) (lf 9298113888429124780108) (lf 7584096337) (lf 7584096337)) (node (lf 1103514964915290292) (lf 17181032462) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910037) (lf 1135007172595253302) (lf 1677910037) (lf 1677910037)) (node (lf 499755) (lf 7527172394363048755240) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 101166210285606) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 123158389456992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 1153056757691367492) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 8707908152260916215888) (lf 1138823)) (node (lf 57727112224777) (lf 6346436649659320827928) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 900815590502498350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 963853888912908312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468585) (lf 963853890657894424) (lf 11745468585) (lf 11745468585)) (node (lf 114912724082829) (lf 7896161326730020814902) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 7674674273965792755724) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657363) (lf 107213927350316) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 1130511267736879112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913337) (lf 1153052356423565332) (lf 7986913337) (lf 7986913337))) (node (node (lf 103364630315148) (lf 105560633008192) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130533261190987832) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 1153056755678101542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 17181818990) (lf 2483200005)) (node (lf 15637749897) (lf 7527046284777389129752) (lf 15637749897) (lf 15637749897)) (node (lf 40136939708425) (lf 1135002771931398190) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 7305739390291907379208) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017453136196747268) (lf 810737553593761820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579237) (lf 9297915703657241051164) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 7822338327135587500096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 864790095440904244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655833) (lf 6641602578033813061672) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1130531059214909452) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088509751603462204) (lf 7305658340891777351716) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 794649) (lf 954875276826345507) (lf 794649) (lf 794649)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 1130534361642156102) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 7527055294175667142684) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 9298077857433082495048) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 101164599672846) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 864791194952532022) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107875993) (lf 8264952085320225423400) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553853078) (lf 1130504671472320532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224555201) (lf 114360215797796) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413531813) (lf 1135023665269669972) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 7896125292435443646508) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 15972810779) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 1153030369411907652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 702645109250031640) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1135006070466281524) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1153052355618258952) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 1008913530189774888) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7527091322972686172188) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034097868) (lf 1008918474234003532) (lf 15034097868) (lf 15034097868)) (node (lf 974963) (lf 82473304375316) (lf 974963) (lf 974963))) (node (node (lf 3825410069) (lf 900825483422752832) (lf 3825410069) (lf 3825410069)) (node (lf 516123) (lf 9298059825442386935848) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 9076626837863919976486) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 138549404860528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 810743597954924590) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 140753461166107) (lf 16443580645) (lf 16443580645)) (node (lf 3539279) (lf 1153035867104346182) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 9076870055333542608976) (lf 1204363)) (node (lf 12416524455) (lf 7379454317788934766616) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 1008889885857701912) (lf 1006739467) (lf 1006739467)) (node (lf 11678351528) (lf 1134990677303492632) (lf 11678351528) (lf 11678351528)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 8781478918390379118604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 918820093407363100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693418338862825528) (lf 107762206408726) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 990895282651824268) (lf 1135014321366990912) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074909) (lf 8264925065921484406828) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 140754334187576) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 7674737348549831868472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 9076870068527682142312) (lf 10000343173)) (node (lf 7181033515) (lf 774702706307989528) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 7896026217641687826484) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 8707691939896383438856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 7084324429206577840156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 9298077853035035983936) (lf 7449698375) (lf 7449698375)) (node (lf 16443662515) (lf 135249326424076) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 918841538447507508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 8264916056523206393896) (lf 31339638497305) (lf 31339638497305)) (node (lf 1540295949585891350) (lf 1130538755796418572) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304224653533) (lf 7305739405685070168100) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 112161125695564) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 13959299099) (lf 140752589652176) (lf 140752589652176)) (node (lf 3473719) (lf 8707908139066776682552) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 8264952076524132401176) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249747652) (lf 7896125296833490157620) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930667) (lf 9076734907762302648328) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122889) (lf 85769423708188) (lf 122889) (lf 122889)) (node (lf 134702859460757) (lf 783712104586002460) (lf 134702859460757) (lf 134702859460757)) (node (lf 925777) (lf 8265105225299742343240) (lf 925777) (lf 925777)) (node (lf 134706483601589) (lf 8781541969884674048014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429642899) (lf 954863182198366262) (lf 14429642899) (lf 14429642899)) (node (lf 106115288604825) (lf 7527091329569755938856) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 16845537300) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 135250937036836) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113757855906) (lf 1008923977362178134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559295) (lf 8265096202707324796972) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 16846340214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 127556503011396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899151881) (lf 783715955561054232) (lf 4899151881) (lf 4899151881)) (node (lf 11142328850567594852366) (lf 8265042148516679974936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 7896071254737473241142) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 78074720927756) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 945853788350218387) (lf 1135014319756378152) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 819740901605031964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 1008922872280514644) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 9076626827968315326484) (lf 974903) (lf 974903))) (node (node (lf 101715094462613) (lf 918839882200670272) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 918826690477129768) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 16845684774) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 8560181054193896308774) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707362447522) (lf 6346382606463792283672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 7527091332868290822190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 134153707094086) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155659) (lf 3473751) (lf 1153055658313941062) (lf 155659)) (node (lf 22542605918217) (lf 7379400274593406222360) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 7379562416274619760686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819226791) (lf 8265060162915189489688) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 7896107283534492270646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 8707529812508821061644) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801155093) (lf 954857684640227372) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 8265006121918684200988) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 1135030259722092640) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 9076734914359372414996) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101165338640532) (lf 963875884313002048) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 9298113868637915480104) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1130538757541249062) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 130853024677926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3342691) (lf 134155988795496) (lf 1089541)) (node (lf 11342749833) (lf 756688307798474776) (lf 11342749833) (lf 11342749833)) (node (lf 963880284776317062) (lf 954858786031042606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 1134996726496591896) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 7084306414808068325404) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1135007169977909302) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 8707754992490189996044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 1008901980485607470) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 9298113862040845713436) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 1130484879725854732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 127553416003606) (lf 2056435) (lf 2056435))) (node (node (lf 14899724430) (lf 1008916280780783688) (lf 14899724430) (lf 14899724430)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 1130533261996294212) (lf 1827031) (lf 1827031)) (node (lf 3440941) (lf 1153030368606601272) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 9076897093423981297774) (lf 13221601413)) (node (lf 15772016811) (lf 7379481339386699038744) (lf 15772016811) (lf 15772016811)) (node (lf 12101424440460528091144) (lf 7822284277342989189172) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1049465172316979368) (lf 7674728314962298044424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 918823944650850332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 8264916049926136627228) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262754050588686) (lf 8265105220901695832128) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566579) (lf 9076870017950147264524) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832446984199) (lf 1008905279020490804) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825541145) (lf 8264925063722461151272) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 1130517865209397262) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 9076626836764408348708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 9298023798844391161900) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1130534362313244752) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 9003074058645175894072) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 8264961083723387158552) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249731208) (lf 8265096207105371308084) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129722466349) (lf 134149546344456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 663565) (lf 774711505823563816) (lf 663565) (lf 663565)) (node (lf 9002839869819446395028) (lf 7822230220953321111580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965261) (lf 7896161338824648720460) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513980628) (lf 130851414065166) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 100066497790006) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845361676440) (lf 7527136365566029725736) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 1130494776941264932) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1153056755543883812) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 1135024762163740739) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 9298167914032467279916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1130538761970434152) (lf 7852630117) (lf 7852630117)) (node (lf 3440973) (lf 17181474884) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 134154378182736) (lf 1204357)) (node (lf 57727112241161) (lf 8264843990133075312664) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 8265006131814288850990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 8707502788712033533960) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111941) (lf 918817891968114712) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 7896125297933001785398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856897071) (lf 9076536751577721241612) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 1008913530458210348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 7896107269240841109532) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1130493675550572552) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 135249863294996) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286173) (lf 1008911876090257472) (lf 1286173) (lf 1286173)) (node (lf 1126004373065187498) (lf 1008898683024703528) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305045) (lf 1130517868027969592) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1153051258119880742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 135255768875116) (lf 1409392645)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9298122879135705120814) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 8560036922513145774088) (lf 7584161895) (lf 7584161895))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 3020136461) (lf 3020136461)) (node (lf 12282388627) (lf 7895963154052764991516) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 8265042170506912530496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 8781587004781436207116) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108525670533) (lf 1135002774548742190) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 1008892085954936860) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037500) (lf 1153056754604359702) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 532509) (lf 109964249923656) (lf 532509) (lf 532509)) (node (lf 12685058221) (lf 9297969755648862617644) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 16845946950) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522863) (lf 8781587028970692018232) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 8264925054926368129048) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 9298023803242437673012) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 8560181037701221892104) (lf 16040960235) (lf 16040960235))) (node (node (lf 385039) (lf 954848888547205148) (lf 385039) (lf 385039)) (node (lf 134702322573461) (lf 6715398554930970476572) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 9298167925027583557696) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 90169483231246) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 1135006073083625524) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 7379508369780556333096) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 1130534357884059662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 25636552766) (lf 108862657576996) (lf 25636552766) (lf 25636552766))) (node (node (lf 88255274378863047984037892) (lf 116559172206676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 900814490990870572) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 140754334384208) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 1153055657374416952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7527136356769936703512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614411) (lf 963869283820683316) (lf 614411) (lf 614411)) (node (lf 110016824868412175078228012) (lf 1153049057083326472) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1543675923) (lf 954870334661230632) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 9297969746852769595420) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298262528114529304756) (lf 1153051256509267982) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910025) (lf 1135007169977540662) (lf 1677910025) (lf 1677910025)) (node (lf 499739) (lf 7822320299542938452008) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7822230230848925761582) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 140754334613612) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 114362497499206) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8781695128555888640080) (lf 1204359)) (node (lf 57728185999369) (lf 6641584554839210524696) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 9298059828740921819182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 963877532842246168) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953444525) (lf 9298122867041077215256) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 8265096208204882935862) (lf 130305886871749) (lf 130305886871749)) (node (lf 909359) (lf 101164465455116) (lf 909359) (lf 909359))) (node (node (lf 99516071190675) (lf 1135001675037114412) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 7822338307344378200092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 1130512367248523272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986815033) (lf 9076897043945958047764) (lf 7986815033) (lf 7986815033))) (node (node (lf 120956816359564) (lf 107215269527616) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575901) (lf 7379481350381815316524) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 107764488110136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 135256305746036) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 7822194189957278826520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 7674674271766769500168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049483) (lf 819744752848519196) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579221) (lf 6420241642551826022428) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747527) (lf 7896125303430559924288) (lf 7449747527) (lf 7449747527)) (node (lf 13651122103080490516530) (lf 129751768203276) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7822122132367603810436) (lf 864790088998453300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542185) (lf 7379472340983537303592) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 1130533258238197772) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719085) (lf 91270471270436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6510092313) (lf 954875276826345539) (lf 6510092313) (lf 6510092313)) (node (lf 16980091053) (lf 8264961094718503436332) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 1130537660177088582) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 130854232637496) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 11068532857727317475340) (lf 7084360455804573614104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 900818889037381684) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 8707800026287440527368) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739465) (lf 1008892084880957468) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025317) (lf 7822203199355556839452) (lf 134702591025317) (lf 134702591025317)) (node (lf 663625) (lf 8265096218100487585864) (lf 663625) (lf 663625)) (node (lf 68727329169461) (lf 8781478919489890746382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879239) (lf 864791188510081078) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 9297969753449839362088) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 1130511268542185492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 127554355527716) (lf 17249042656) (lf 17249042656))) (node (node (lf 99517145063557) (lf 1135023662652096579) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 878287699444989976) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 864774698855563288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 7379562420672666271798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 1153055654153191432) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 92369916395560) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 7822239228152575868956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034097864) (lf 9298167931624653324364) (lf 15034097864) (lf 15034097864)) (node (lf 7986896983) (lf 101165002326036) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 7822338313941447966760) (lf 417835) (lf 417835)) (node (lf 1126021967398977738) (lf 1130511269750145062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3211529) (lf 1153022670817132582) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 138546787516483) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 140754334629998) (lf 15638241477) (lf 15638241477)) (node (lf 3375445) (lf 127556637229126) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1153052360450097232) (lf 1335435)) (node (lf 11342766217) (lf 7527028270378879615000) (lf 11342766217) (lf 11342766217)) (node (lf 127008023060679) (lf 918829989012013102) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 7305649318299359805448) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 12886327468) (lf 6346436651858344083484) (lf 12886327468) (lf 12886327468)) (node (lf 114912724033677) (lf 963870383332311094) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935598) (lf 9076626823570268815372) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136283283) (lf 864786790463569966) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 9298077833243826683932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 1130534357481406472) (lf 134704470319253) (lf 134704470319253)) (node (lf 206716105818168) (lf 108861718052886) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14966513807) (lf 918844280247222339) (lf 14966513807) (lf 14966513807)) (node (lf 8389107765) (lf 783720900679024684) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130512371275055172) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 108863999754296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 1153052362060709992) (lf 11074084997)) (node (lf 11745468587) (lf 9297933715856727310360) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 8781478916191355863048) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093893) (lf 864776894858919964) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 7379472334386467536924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449665551) (lf 7896161332227578953792) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 9076842996352382992396) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 954862087988478004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 774711502401011752) (lf 3825639465) (lf 3825639465)) (node (lf 1540295949585793046) (lf 140754333827084) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9445872513900345131228) (lf 101166076067876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 112157702848579) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7822284272944942678060) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 16846028880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 8781695115361749106744) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 11611234445) (lf 810731503327019032) (lf 11611234445) (lf 11611234445)) (node (lf 936859236700815496) (lf 8265060178308352278580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722712109) (lf 1153035862943596552) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5435940873) (lf 107212853608476) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 9297942725255005323292) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 9298122893429356281928) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664461525) (lf 8781587005880947834894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 963870381587324982) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 7896026211044618059816) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011)) (node (lf 17248813248) (lf 9076843009546522525732) (lf 17248813248) (lf 17248813248))) (node (node (lf 8412490009117514285188) (lf 117658683834454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 8265105209906579554348) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 2097403) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 129755526299716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899282953) (lf 878297595049787416) (lf 4899282953) (lf 4899282953)) (node (lf 11142328850567594819598) (lf 900803495874592792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 8707502790911056789516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7718215763) (lf 9298167936022699835476) (lf 7718215763) (lf 7718215763)) (node (lf 7986667575) (lf 107762072190996) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 918841539252813888) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 9298077839840896450600) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 114360350015526) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 6420169582758764707864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 7822239238048180518958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 140753998102555) (lf 15906676901) (lf 15906676901)) (node (lf 3539285) (lf 135253218738246) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 7526974227183351070744) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 7527136368864564609070) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 9076428662987640897544) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111943) (lf 864774695835664408) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419407) (lf 918817894384107544) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 8265042165009354391606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 963864884029186092) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 864776897878818844) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 127553281785876) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101165338640520) (lf 963875879145463872) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466539) (lf 8265105207707556298792) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 135251071254566) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 135255500439656) (lf 1409359877)) (node (lf 15637749925) (lf 9297915701458217795608) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 9298113871936450363438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 7305658325498614562824) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 1134990677303123992) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 7379454319987958022172) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 7527172407557188288576) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 9076689873965052117004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 1008913530592428078) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 1130494775330652172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 130851950936086) (lf 2056427) (lf 2056427))) (node (node (lf 122058542596238) (lf 109958679560227) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953559213) (lf 7896017206044386557996) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 114361557975096) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1153055660998295662) (lf 11074183301)) (node (lf 15771984011) (lf 7527055291976643887128) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 7896071253637961613364) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541313192) (lf 107761266884616) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828892453707914) (lf 918820090991370268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 774704905331245084) (lf 134702591025331) (lf 134702591025331)) (node (lf 1504262754050555918) (lf 963875880890449984) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679253) (lf 1153052355886694412) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 94298575369917379513745432) (lf 783718701655769128) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653068487) (lf 16845488142) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986864191) (lf 1153022670682914852) (lf 7986864191) (lf 7986864191))) (node (node (lf 1351717) (lf 963886874261880899) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1153051259327840312) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 819738702581776408) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 954862084565925940) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 135249057988616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 663561) (lf 878301994170105896) (lf 663561) (lf 663561)) (node (lf 9002857884217955877012) (lf 7896017197248293535772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 1135041812513980596) (lf 134149948997646) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 100063074869302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 8265006128515753967656) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1130504672546062372) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 7305739406784581795878) (lf 3326211) (lf 3326211))) (node (node (lf 88858040197222780681601030) (lf 123156241973344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 9076843027138708570180) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 135253889826896) (lf 1335429)) (node (lf 31338833158153) (lf 702645112269930520) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 864786793483468846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 9076437670186895654920) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 918841536568459288) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 954846691403137048) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 925807) (lf 91268860657676) (lf 925807) (lf 925807))) (node (node (lf 83418980840616371656237074) (lf 94568939651116) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802505322663) (lf 8265042150715703230492) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879364) (lf 1130494775062216712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 9003056024455457079316) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1946329101) (lf 1008913531800387648) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 9076870032243798425638) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 17181802604) (lf 2483134469)) (node (lf 12416524425) (lf 7084324427007554584600) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453701) (lf 1008901981559586862) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161893) (lf 8707610875103090622472) (lf 7584161893) (lf 7584161893))) (node (node (lf 5167620109) (lf 878296495806578716) (lf 5167620109) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 8264898035527627112476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 900825486107148352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 9076734909961325903884) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117110136348821) (lf 1135014320159031342) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772715033) (lf 9298167905236374257692) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 1130517865075179532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711436585662906428) (lf 6789149506826970382372) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 794653) (lf 1135017065582231619) (lf 794653) (lf 794653)) (node (lf 12685058205) (lf 7084369473998944649260) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 1130531063107223622) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 1153035866164822072) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 783709905562746904) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 7527172400960118521908) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1153030365385375752) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 963859940924637212) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 7084333436405832597532) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 1135012667536048192) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282175639) (lf 1135006070465912884) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719529) (lf 7527082322370501181480) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 140754333843470) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25636487230) (lf 8560181053094384680996) (lf 25636487230) (lf 25636487230))) (node (node (lf 88255274414891845003001860) (lf 116555749425219) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 9298059827641410191404) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 16846225512) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 1153056756886061112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 7822284261949826400280) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1008905280094470196) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1153051256106614792) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 963877533915988008) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7084369465202851627036) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 963882477960216652) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041811574325428) (lf 9076870019049658892302) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825410071) (lf 900825483422728227) (lf 3825410071) (lf 3825410071)) (node (lf 516147) (lf 8265042157312772997160) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 1135030259721961539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130537662861443182) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 8707800060372300988486) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 9076843033735778336848) (lf 1335431)) (node (lf 11342766245) (lf 6715371531134182948888) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294652502150) (lf 1008889885857439768) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953444521) (lf 1008889886931681304) (lf 12953444521) (lf 12953444521)) (node (lf 112713566560397) (lf 954863184077553718) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935654) (lf 8560117989505461846028) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108257235091) (lf 1135001672419401772) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509764628) (lf 1130517864806744072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852597305) (lf 1153055654958497812) (lf 7852597305) (lf 7852597305))) (node (node (lf 120958896808084) (lf 1135012670153392192) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389140541) (lf 7527055302971760164908) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130537659237564472) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 9076680890955053170744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 17181868148) (lf 4630814725)) (node (lf 1400875) (lf 7895981166252251250712) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7379517383576880857140) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 101164197019656) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093899) (lf 819740898585133084) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 8265060184905422045248) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 130851279847436) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309074) (lf 900827139937992756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 7527046293573482151976) (lf 35737953542169) (lf 35737953542169)) (node (lf 1540295949585891398) (lf 1130534357749841932) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141304224719069) (lf 8560036937906308562980) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 794689) (lf 963882476215304259) (lf 794689) (lf 794689)) (node (lf 16980091037) (lf 819749697698054188) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 1130538759688732742) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 134152767569976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 7379508360984463310872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 9298059832039456702516) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 8781587002582412951560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 122893) (lf 1008913529384468508) (lf 122893) (lf 122893)) (node (lf 134702591025301) (lf 7895990175650529263644) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 954873079682203720) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 107761669537806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 900827140072210486) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 7084369471799921393704) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1130512368053829652) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 129753378816036) (lf 17249042624) (lf 17249042624))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 9298077842039919706156) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 16846323828) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 8707800059272789360708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899020805) (lf 774708756306296856) (lf 4899020805) (lf 4899020805)) (node (lf 11142328850567594852390) (lf 9298023787849274884120) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1153056753664835592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 107213658914856) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7896026204447548293148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 1135019264605814860) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896951) (lf 8707691946493453205524) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410057) (lf 918839882200645667) (lf 3825410057) (lf 3825410057)) (node (lf 11584834534455200006170) (lf 7896125290236420390952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 138551552344176) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 7084369475098456277038) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130538762775740532) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 129755660517446) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1153056758496673872) (lf 1597579)) (node (lf 15637749927) (lf 7822176175558769311768) (lf 15637749927) (lf 15637749927)) (node (lf 118210990497927) (lf 9298077843139431333934) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 89620399128600) (lf 11476770955) (lf 11476770955)) (node (lf 12886327464) (lf 6420223628153316507676) (lf 12886327464) (lf 12886327464)) (node (lf 130306960662733) (lf 9298122883533751631926) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040902830) (lf 1153022669072302092) (lf 16040902830) (lf 16040902830))) (node (node (lf 86321931657349) (lf 900827139535339566) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 7896161312436369653788) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1130537656016338952) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716105719864) (lf 1153030366324899862) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12751913102) (lf 918844288233209928) (lf 12751913102) (lf 12751913102)) (node (lf 4094009373) (lf 9297942734051098345516) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130517868833275972) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 8560181064089500958776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1153055660595642472) (lf 13221568645)) (node (lf 11611234443) (lf 6641611576436974796824) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 819754095744565300) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 9002839845076273135624) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552966797) (lf 878307490923020316) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 7527046286976412385308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050588742) (lf 8265096213702441074752) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16309182643) (lf 8781713105571002810380) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9297933724652820332584) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 1130494775464869902) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445872513900345131196) (lf 8560118002699601379364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 112163273179212) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 7896071249239915102252) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1130531063778312272) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 9003056044246666379320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 7084369463003828371480) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 918833287546896436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 127552476479496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 663567) (lf 1134996726765027356) (lf 663567) (lf 663567)) (node (lf 6936804533563976614036) (lf 7084360458003596869660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1008916275210747976) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 9002947934765865107470) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 963877534855512118) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495992472) (lf 8264961092519480180776) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1558296054108602394) (lf 1130534358286712852) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304157438144) (lf 1153049058962374692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526037914533249156) (lf 117655261069379) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 963864885774172204) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 130855037943876) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 810731500307120152) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 9298059816646293913624) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 864791191529979958) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 6789068428839538032652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 864785690951942188) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 7527136358968959959068) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 1008923971792142422) (lf 14430150867) (lf 14430150867)) (node (lf 7986896951) (lf 108861583835156) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094446217) (lf 954868685058244672) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 7896161319033439420456) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130533259983028262) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 8560226090190170095654) (lf 3195157) (lf 3195157))) (node (node (lf 8486322021408760414342) (lf 6641530511643681980440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 7896026214343152943150) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 140754334695542) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 17181491270) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p32221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1e2ce90568ee31ecc42787868ec705440c346cb8b3e1d8a358c7d510aa20a2235c4ed0b5a132c4b7885908ee1b2c2c7846b0ea61a74235879708ee1a441e280cd0e9e218c43587710eda20dc42b87ab0fde1ab4355827b098e1314319862d0c5e0dac11d85590d621cbc38b83e31f691e5e60a90bb0d1e1da45ca905715a20f8c14c8b410c8e18cc87f908f1f7911ae3ab869d08ee11aa3b1c3b7033111ae85d846b077e0f14602446b8d1e1d3c4318771106e1aac32c86ad0c5e18b4319886b0eda1fbc3d587290e46131c262846708d61ac4602891f035a426c56881a3076e15d40a881470e8a414435c85088d630fa413e827b037a017c11c866d105a1d8c3cb87db103a07b420d85bd05d61bec29886b10e1240c2365cc13019a0f1434a874f10c621ac3b8876d0f96215c3d587ef098e13142ac846b0d9632bc13d836b07aa0cb48548c888d9726ac4d3875319c609f413d861306d608e439787310d961b1433585bd20b620b24d4c6cf073a1cba42cc4ed0b5a163c42c875320de43745889057075243540cc8493179a2c441d4819719c626a414b83e316e229f462a81d9067a1b3c0e48f431ace15d428e86b90dd129f65b88b11032e048453e8099068a01e471b50dd8b1e16b4276896f10b21d4c837910f074a0a5c1f182950c8e132c885816921b9442e34784cb221a0a9c885863321fe1bc418a82892045442e5b9910b1669443634784cb22222a9c5b98b59166a286c86a81990cc61da4199910ca223132c31990ff1f621bec1a28a60a21f16b4276896f10b21d4c265910f052e0a54888834521b944465a6833f21b9443e2c785ad09da25bc42c875320de132c1f0829707c60a543238fb10c662a9c5b98b3521ba43540cc868f0ed2198c0b4910d8132128406d8e3aa21742ec3b451098c9a19f2883c6fb21fd43c687886aaa20b1ecc427885ca207187487e8706a203185c31f50458df64112324c5bf0e0d191e32385bf0c9143fe31990f4a0df21643a9896f09da16b42c7906ea1fb172c2e88696a1f716fc2e08696a1f3187438350f790c618cc3b888370d5943d634790db21e71ab4878c86310ca20da877c68f21d543b63b888630e9d438609890eca0df43844d489ad19c606a41d18a7d2126068c0d280cf21863224837814707861d3401188630ee2215c84b90c70d861b3462a8cd7025243b6204852ea1d742cc331885f21d31aac41ec76d107942ce1cf90b2a1c3132c0d490e0a1cf0f0c84cc327213143963a690e3a0c6215a870c297052a43760d1868f21ba218c3b888370d5a1aac3198b350cc62dca86fc86720ca431a86ed06f21b71a3c3a450c78736431a837c6f90df641bc5308151190941be849816314f121664b784ed0b5a163c265875720de06b442c50d98d1e436242cccaf10b206a485d868f18ea29ac1e186fb03461d3c09f815110d221ac655876b0eda200c3f784c50aba14ea837c72320de25c44ba8afd076e06640cb90d521b541be83790dd213e0efc347874f0346424c4318869027e2bc43b8876b0df60cb43e587b907aa0da417c50dd8e4642fc1db8199032e435486990db892602dc2ba80f32186008a86ccbf90e9d41be4d489ad20de2c4286bc3870521435605e8198a1a7070c0e2838ca0df0edc0d181a5019e03440cc906f032d43462388574a19f080415050cd8e460ed433c8744a19718cc35650c98ee21edc17c50c78b161b3c397478590b61e12862d05f07a9430e06881a4a18303dc0d147b190b61ec285fc3f307ea15d285ec4fb0a2542ee06581a4a17313ec29d50b7a0ce1aba85ac66304ad42ce2c586630e6142c615390aca15f0e5c1ca8b12a15b08f41d6838ca1570ce436783d50e5a417e83287cc90b306a48498a6a8ed30e8433186ab106e20e43b887690fd6216482f50a98362424c53e50a786860ce452b50a5875e428e0908196a1431dc43ff853aa13f06c40d68a04a13b06640ca83af0271426e0d88a44a1330a9417c50978b161cba84ac1290311424e0a781a2a12317cc31f508f8b160e8c38a87130d5a419c397508d8bfe104a840c78d0d3f214c3cb469d8d3a172434f496f879e163c27683db077225bc6578c89035a0cb41e88b111826415c34a8bcd0e9e0e4c5fcc86f17630f543e7c76f0f9d25be2c784ed07b60ee44b78c75035a0f445788bf920ae03343498bb10e9e08e483d47ad8ede1eb24b7c4ed09960f6c840858f077211dc4b7832d07aa1f2c845c77110c6421a844c6910df61d2a843c68f0df61d224b7c3b9070a0de44b7897307a230143ab80cd0d261bec394874f10c6219c43587710ed21db441b88430f561fbc35586ad04f6131432c85df0c5a08e411d83750aba1d1433686c3105a1ad4842c763103a16f2840c58f09da0ee41b59081210e0e541e890851809421e1dc83d115a24216066869320f9420e41f886aa103415c1e8829ca0ff054c0c3507d8e9e41ee13d907990d641de41f87aaa0eb1a3c3a750738d261d3a838c27b106e1ea643287a8a0df02f4836c0ef004541ae27f852883ab075411a50698d561cc4833c83920cb216c42c506390ca218a830c86310d61dc43b688570fde417e398905d8ab2131282dc8531039416643188650f95415e05f905587660662829c5d10b820edc2cf819720a21d1409086eaa0a3048c0cb504f811e0622826c6930d59) (ReplayFast.packedGroup 6 0x886032822123f91e7e3e4879ea45b08bc1f18364a41b082c906522b8ac6152a86ec06121b948a630e870484cf0bac133522780c6489a8b3d1670c71489e0b3800d01214376048800b01a50c460e0831121b91a162ce8684a3fb07048fe5225902a1fde42d87f6a38f453c2ba80f70a11211e039884681e703cc2ba45218a42471a911c1bd04e607aa1fdc3e707f507b60de81eca41b06f4305920ca40f1944903516987620e3253ec5f922d10c060e0830114f948860508574a43f01b467151fd8c4a47f22a3c64f0ae915062a38540a43b0fc403885490851486e2ca85288c8708cc321442787e2019c21347bf90ca1efc1bb51ff8c3247fa90cc2330c8d485e17791f6a42b00ec04952138d6e1c1a908c1c114f914be01d80908a5714ac2b1852e88270fbc209520f8b320652906c2ef03d9482e140838c85a30b44162838c8c2306f430852098c9619aa897c287225d47ce13780d28fbb47cc3ee44a5803600340604497894a125c2ba51ff8bea47fa2a0c5410ae9481e140825f0146092242ac309061e0e3240fc855103e16f2902c6170c8107fe0e081fea407186422485f50c89480638385c30c8146060de80550c2318448c051ff889218fa8fec30303fd154e2a9867aa2d31adc39a86e48fab45a43ea51fb8d6e1c128fcc21f0c8147de0de861303d947d6117809684cf14c4384425d84ce09741c651f390221e728f8c56b095147be30e90f90ba21a622a9c5d10dc915462a885690aa5442e039910aa3db13fc2a7508d87de42323bbc081063720443bb431986320e0418d51eb8072468a8a6c1bb229947a637282ab0dd1479e0de91e6a2d706f410481eb22d602028f3c60b00ba07b2211c3f108450ba6036842685cb0ba41bd82e4a3cb16348f1c5a10b6529f60398a7ca3c305442d2854ea3bf13b437751dd8072024400980c4a3b706fc02181d8a3b30d141a08a54a13b03bc09946ef8b1a16ca374c6ef0b861ba2342c01b016e4272340c6850b821a028ebc4ed0b1e12ca8eac58701621234333825723a7217c3d3c83f0f4d474636786d31985473e26d84d1150d47363ab85b8a39708e413d51c98c0607828e3c51b0ae9471634791c389b61da28e0c4eb0afa41a2877c4db21dd46fe04e80c0a37b1adc37351bb8d6e17fc37351b986f246de2d181a4a36b16443ab51b381623aaa834c66320d146c63479068a35f0f3418951ab89b646aa7d5cfa91f5a1a8c7d551ad8fc6216c3f651ab819a1a4c76e51a181622c623d1d1a10f4546a675c87171d6507368d49006805f06ec017824f039946a680687171f4d469e0778138a34b027406951a3813a0312386c56d07191c2638485cb0e19468642d8866a18343042ba51938236464a8cfc691233b13948a0519b81a608fc04e826c8b770fbc2c6858f082916e62dd85610b711f4643787c786ee1f443e3519985f2465e43487b9909e1ee28cac3ef0bfe10542cc8523032d464e2cc8196a32316fc34c518f8e0e1c14188854ca31b0c142a6513da27a462e0db81b3035e280a8c4c5a30b65461e04e80c28d8314043605185838608fc01151838c2a1a5a8c0c2f103d945fe14486210d3545f681a87171f7145ee0738eaea2f3187c34b517787d2017c20d517585161a728b9c2a7071945c63898fb0a2df012409a516d838218842ed516b8d3e1dca8b4c8550ee9459e34f882690c7218c43287f4a2cb1b346b051638a1e21743fcc84f0ff145862ed87250d7a15d28afc6150c8145761de83d4909b217438e876b8ed621328adc57d0e550fe61f383f88fb7214c3ed5159837607328abc1ad035229d28aac6150c7d453e392914ea2a70b1c1c6515187ce178421d83f8a29f1ae42ba514d856e178c01981cea2971b843a0514981de04d28a3c1a307a21a728a2c151019316940d340c7818e002c0645093879e424a36ec6dd0dae176a8a1c6f90e9112361d086670e61121e2438559091945062c3866120d144fe2b081a4a27b44f450681ad14e544f60d481b116091d0e2cd87428453135c09ec68f203904de09b800d027902660df803d0c020b5411481de812f02640048096a277141c01080150a9e153431184268ca7194c23a51398142124c062442b80e210aa89bd063102510ae1f885490c4610aa89ac5f5081944ce0e0821b060207fa898c5190a3e15d2897c1c10c36087c0fe512d8be61902895c595095d44a638a8f86a24f0a9c18a51259f4e401c38a900e906b092c14e47bd906a1ef2891c447221d448624d84f2a23f13fc2ba511d8bf6128c20a511b893613c23bfc8550efd4466301804b08211f6640887d88f1f21543c751178c32443a88ac0f10719444e142827f0719444605780b1158d10961f88424a21f0fc4213510b87e2442a841c68f098e1d3c3f7d0830fdd44363268696a217189c21350dd8c4a07fa85dc4ed0b6542a62c99054a1370ecc828508f825a046c011506f822e049c011505b8ba21b9a828c59920a1415e2ca852699c70fc4215484787e2189c2154779908e1de23f5c8650fd51e0641a8780905f211c41747b59a0a19e45f1476f8ede1ed260ac7230e852e5642a87d494fb189c0ff49a7905e211c3eb47ff90ca1ffa3b6c76d0fdd25be42d87a2923f419440a48598ffe219442b48079036201a401c76b100520b62ce881d875206623d5c7d910221e523cbc59b0961)) (q (ReplayFast.packedGroup 6 0x17f40ef5367857e1ecc9b2c85d0e5d4d8e31986aea6c30d6c0418186a6bf1b2c2cf826918294cce2729332a6bb074c170535b89fe15329acc6d30e394d5e0f282f6a6ab03f40cb5353854a1bec0f282f70f724d4643492fea69f11a4262534da49612ba9a5c12905c54d26319871aa68f1a4487852e58b864b929a2c4f10b714d0e19e86d30c663efa9a0c6cd0d9e314299fd0770f754cf6430933b8fe216aa99cc6fb26264bfa8add2ff0d9a219c832915aa66f0ccc37d92ff0d9a4c4a99ac58313514cce33090f1a1e21d3a998c5a321254a4e38082a525254c263479308a65f188c211532d8fde12fa995c46926494ca68a786eaa64f1a543a750e58df243925a3c695168d4c963a787ef09894c8e32a8474a6431bec36683c30e9a438c84b531f8b061b34397531d88d2122298dc6cd212d04be0978196a6331bec82453178d2a2b6a98ac66716614c4e38e93118ed621a2987d0e325fd4c363e1886ca6171a543a853098d2a304a983c59324a94c16380874ca6071bec0a182f8a603418c97fc3c30df61d3297ec5690a494bee2d085b4a5f304240c852f78b1a16d23f9c3c30df643944d447ad8f5a1fca97ac76b10b9201e403886ca5e7188c21347c98f922182978c60103b54bbe42e876b0e414bb623a8574a5d714a429292e98092463a973c5f90dce4b962e8867aa5c7011c0ec52e18bee076a96fc59310394b762c98198a5b701c421252d9878e0d441f252d78bee00f40ee50d588a24352836c06920d94b5630981eaa2d31bac37282a722d14b4e07882aea4b7143492d52d18eda157a147c06b051d4b3e14c81e0a59b010c0ee52cb87b60e32964c2b703954b1e137829ca56b180c95a422b808e08aa962c5a503494b0e1c686bb8d760aba960c0470c020b740ef52bf899a2a5a95ec6030096105295dc02b01014ae62e885c10dd50c06143829a8433086418052b784460b540ef52b58096104a139c27309654ace2fa8453108949060249240908b011442252b18fce157a115c22b0bee4abe16981de8bdb0ae42f6511780e2445a956c5ef07f14aae34f869503d517b62f681cea55311bc32b52a7854e0c5a952c2010c8d4a8e31381fca543096c1c6405d80ba0bbc0f6529f8c02077a94ec5610a9d4a6e094906aa53317dc0ee52978ad216ca94ac60303bd4a4e3e8874aa52300fc22a8094a51f180c0ee528d84c60772945c06302fa0242944c03d03b14a1e3c78327039d4a163c781cea5070f3c1c6528188ee13c293fc121075e49f62ce8196a3e70a2c06944b38c1608340f544ad895a159425951298c26017c34f91f303d50a3e1479128a4f705640115217a42e471a130c38d04c249be328926e86ef1e9c1bb5279854e0b7a93bc62503f9091612285daa4eb1ce437452738a461052938c5c90cf549be04f8248a4db43ec8af526b8c2a499a8a8c47b22a149a6137829aa4cf17c4320526585fe059a906c05d2419498e01c8090a4c31634293525f8b1e12a292ec11d01f5471e01891c6a4b717ac1fd525986f20c7292bc03f0bea104291cc065247149561d48196a4a70f2c0cf5251855203ea927c61723f5493615680faa49715ac2d952498b460682920c523211948ce0338424a1ab019c86a4285833e0a141e781f8a45311c405452178d6247528fcd1d50bc200d44148b9507f547562f086388fbb1f748fb51c788fa45428c7c5fb0821455687d9154a2e343f4914516b8b2606528a5c289225318840fe50e18c4e10a286ac6190851430e85f91c6a16b18948c7508380aa45aa829c3a123a921968948f6a90b7135c84148538e4e414a427c3a1216921161f7924090870184919483f8be247e2412c05f242d208e388917090431c8c8a5481b8b2a438240cc59d21a907460dd81d0839706ec0e541cf8376073a0c8c18b03210ff61f383fc83df06f40f741e7837a079a20dc3e9083507ae0de81ea83d306f40f4481187a2430a3e1c81b0f851fc640d88188fd3206c3f847c990361fa23b3c7c90ecd1d9640887648fcf20fc3f347df907e1f7a3bdc83f0ef51ad642786b48f67213c3d9480f90b6203a3e0c85b0f811d8642d87608fc7216c3f1480990ca20223dbc8650f6d001e42980068d6b211435a480f90861ad22dec8250b79203641185bc901720842de455f901a157a404c8090abd1f0e407855e8f83202c2af43778f860dda3b0c7c106ed001e3b080068ecb1d9400347678ece001a923c5d10cf9491630f8422a487164c8c451f780be47da174c3f105d147260df91c88d831c94360402f8bd200ba329c3f30ca51d0e3918742a29b08448a6511d87de447289ac3ef226944ce03791328493070c12441fd838207f20fdc1c103f511d61f9847483c306fc0f041df837e077a0edc1bf03b507760df81dc83f307040fc440f87de103a20ac3ef0829195e39386568e831c8c3a0473f8e461cfa39ec7230e7910a61f88428855f0714157450987ea14220ecc1bf03b11d163918744a12f0e8c84b441187de1042206c3ef08190c460378310a43b188c90e52078386481a897c06b225d44661f79118a19b166c8665241893a104291fc0230b9a07f291ec4ff0a9548ee0a38022a473087404a5237859a0e3291ac44b221d48ce11780908f8b157c1bb87c5101d48c630f910ea45f193433d51fd853e42b415050b1879a42c23e2c81b0f89) (ReplayFast.packedGroup 6 0x9c417b54e5855242b2a68c0d129a14bd636692f4a84304aca1054e3a9be4f52a70c32d15f1537e0d2809d2955537637282e2934f269c33554db823204ac01154c1815e5302a6cc2e5251e14aaa4ac5870cce5252a6bc50d23f153560b081a2a9a711c4a554245870e0df412254d1819e008a860c1a32182059aa67c2e105c6011c0ee54cd93ce27ac2ed54cb8cc62f52a64c4db26c5531e1548022a98b258c19488f2a987161c33380b12746217ca60c7e7292552fe2ce819aa97b046401154b7832e52dc0cc4245a1a609141c654bb80864a62a5cc06d08c152de02080c4a96b06640cb8041234552ce155838ca9630fc422d54af8b8616fc38554ad871a434c12085daa957068c0d294a980d2034aa53c09108bd4a861d682c3254152960228414a947006c0b35081a102073aa50c6bd0bb5527e03281f8a93b0dd413b549b81460922a4cc3ff0a55525e161838ca8f71664a3d54958162524e268931ca913199ca4452a984824aa2a48c4db0d554a36021928ca91f0ebc097548d8cc2139485b93cd8cc24f32a45c26d047a0a7aa44c0b104ad521e1d78196a90b0f149a3537387864dcaa28c60b28a1485e21d92168d0b002c3425073878a41ca36fc4cd0dbd4eee19e93baa6bf0ed49af535d875a4d72964c033259109ce02a8272a4cb03d4932530587864c12956c03725594b5602f92d4a88b1804a22525b806a496a9d4c3a1275104be2cc812ea9070f2c8db50ab872e42aa8bed17d0e221c547db546f87524142a0dc2cd28dd49ce2ff9272a51f012c94753cf87564f3a96bc59f283508b611692d6a4af115c92b50e180e643828e4c04b239152061e59426a8ff168c2da537b89ae4deaa3ec199287e0312a3dc19703320274847547983e246ba9b3c3b326cd51de6988574a8eb0efc9a35473829e0f3c1895471872e4c7a251c6790e85125601e822528ad0bf624a84a30ae90bee17e836f05f550ae27d942b0a7151be07886ba896701542595273809249caa36c06301de05e40b345538bf2154a8b3d16703d548161189204a2b300dc2f791588eef1ddc3ca546b8bc20fe2135c04304d551a61f18756a8cf011ca2b54658096515aa31c2690942031aa30c1570309517e0bc8090a8bb49ac148426b8bfa09ac0ee483f8c3620faa2dc44b012951662f8867ea8af09949e95455a1024562a29c03901854ade95b81df05a614a2a28c5df041a18e2951c58b07461cc220dc0732545099e34f87db23ee099c20d544f8c36190282dd05b0cf950ee023943aa89b012484e544b80ae106aa24c3ef07e211822a7c54f19c5511e181870696930bc45a448218b2e0ec4410544585aa076aa21c5fb0bf21492a20c599014a02742ba837f033150fe365804127f905860ad8161004550f627f8526a8770b74a0c543987de0fcc25446df8af64c7236cc6d90dbe176aa12c239019a5092a1bc3cf0b4a058c0d154358b9616fc375543388ca117430c8ce2a8630f3c0a7819ea85f16940a881a0a85b1be420c853728571304a14c76d1009509e2d28151034550961e2869520f9508e1e7815f033d508605e819a84b315bc2b5854e84ab09641b58254a83f0f2c3ae541d835e22eaa0dc3b70e814e9e2cf93a6a7fb167c9fe510587264eaa160d1050581506630081e0a803167ca00520f8246483a9eac3af27a912362bd933d0919505e27d8808a82b164c2da541388d613c2a08c1230a4d503e0aa8186a81b0e4419c8bb0a6b31d349889358a8171994a04c4cf27314d6619c9358a80f1be485c54059002419498d54038b264292a00c12127f94ffe37c84fb08d21604986874ca7fb0edc0cb53c381564f0a9fdc69504f54eee36783a10cc61cb442e885f0f661e9c9dd53f987aa41643a653f78b424fd63ab85b4a7e74bfc37d9198a79f16449e7507b8d2a41ec3a853f18156064a9f7c57d1351414e11c9052a7db1b5415f53eb87920a6a9f4c1c9067a18cc1f18f3ea7cf0a8c1c653e58fe2135c2d553e3807602529f0c3ab18294f7e1d2835707c94f7603581f8a7b748748708314a7274e4c42e53d98c6641329ebc68722814f56090819289c3198427090f0a7a717f40ee53d186463b523d6c27b0f5a13129e7c75318294f362c38730a79725bc12b53c9874a0f929e3c71d26221d329e2c06f03f14f0e1cc82a50646072415d87a504b14f062fe81da84eb079413a53bf857a4c043d753bd8b1a4bea9ddc1c904a60dd415e53b9875203f40c953b7854a0c9c15e53b58af216aa9d9c1db276318042fe8744a75f09643d282c0a75b1e9412b53ab8472095a9d4c6670b0e1cca9d3c3b718294e9626d866327314e8e2c3848ca7430edc82847a58f661e929cfc36f057d4e76366871ca73719949ccc3bf26f54e5e378831ca72b0f543e5906326d54e4e3fc8512a72307d48d7538f8df24e361df874ca71713943555389819a3bc29c3c8070a754e1627185aaa7071bec38e486389f61be428988630e994e060e982dea6ff15ac25747fd8bf6104a3e1c7c310c11dbe3b787fc83e707cc189537d872e431439752f58b061c7497a872ea6f71a3c87853798f92120a8cbc70105f2465c3a653778c661c7a9b3c5932152065c02080b50226008a310c39d26cd07ee31081faa6eb164c0cb53738df61d34988871aa6e313c42d9536f8a0603ea9b6d0c526694dae37c874ca6d3))) (q (q (ReplayFast.packedGroup 6 0xe32b32c01b002a034a419c79f1065598e1ff84f4acc31704373565f8da633f2b2ec0410265596e8638a98acb30a9415e519987861d4438081432331595e09f819eacab509c38456538b9e175434b565180360034061564f8daa160c0828620ac9b0414590564b88d21344262477182121dc2b24c6950d1e30bab23c6612ad509c61cd818b14ca0a94863827110ad59160a19196ac870ab418b5641878a1d32138c6fb04e158fe6188ca32ab63412b1ec4db097d58ee9828cfea207332c63e83270df61a3c7e791031f9558e687e8290ac6f0c8465046d18cb21b0c3a246c98d921b442de557582121b4c15f43778c32176a15ac3cf2ae9094615b82b506ee09423c1c3990f0558d60808109151958ce35b94350e0d1eb611c87acac634c4c844562f8cb219943a18b18ac5b219c839562b878a0f0c60056298e9a1be467f5627976a0c845e05625855a51e2b11c5030a020aba3c4c3c10d224a4a3c1c7830f121efc3d38375056609428cbc3c3232d416e2fc905a9c5b50c40a78e2d28e55306a60885eac4317dc0ef427d8d223f2a13cc27d06e209e2b0fd0e5218d58762f986410b961b9ab0dc03b026558662df86e6ac2f051c1574e9f9d3e476c7a3561581ea0abab09c2131f854a560259294ac2317cc373560f80c2034ab06d60d187a0cd463e560d86460ca462447718ee20afab05c00d002a0242b04c58b0c41581e021929eac0b113c2a65603803a003c0614403880613d2b00c04300820b7aaffc3b12ade0f92afec4db17c5552e37d954aabf71be48318748abf331f4adf8cca81ab3a4c71a80d51da157de1df9074abeb0ec4ac78744abe70b8c02382e0abe3136c2688cf2abdf004c00480c4abdb136caf055eb8e123f3aaf4c01f00220302af1cbe3176a578c59d55e787621b84af2c5970e89578e3199372a47300e491c55e18df643d2aefc0cb238957765f18bb51676576e26d9106abb310240989056ab9b0f44ae655d78b2a12c42b7852cabab1a3c4f555d3a8620a1ca3955d18d1e136c33190f0ab9f00fc25655cdaa8a0344ae65599ab323252ae6c063033d572ead9803d05bd57262e58640ab8f082c718558b952e2e34ac58cfaab8b199c67955c3921a05845ee55c18aae14eaadfc3c32b0d56f612180b7245156ee126872cab732a5c03c8b8cab6f0ffc82b539182be4e42adac3a10cc6213c8e9872cab670b7cac981dcab6317f433e47518e021d42ad7c28d235d561e3479586ab5b13fc2ca83ff0a4956ae2e4867ca4f7057c93d54b38e4a52ca88fc595223d56a600480d2a343468456280af17a955beab792d6ab4f002ca555589ab122a62ad2d2630072004c06055a3947201e459d55a194ca01e45af559fa6d62a428d0c0ad2341546e0f2951aa84316741d79420ab3b1adc32486e4ab37201c29b54bda91e0ebc2ce927f10321a14a5e9486ab33160cacbc4db23614e1e380930509f6050c9c352cdab264b3416f559590ae4c7aac9c2df0c020b8aac8c07102cd1eb61e280cd0d2a134423487ac83e70f3c0f95283854e4a0a399c5870cc21ccaac7c2e10bfa533aac6c3a1263d562e1a292f4ab1301e45c7526fa4de0e32ac3c4db21e156162fe9108ab07418c83950ed878a43b2ac0c7a927f555fe8319327878a4c9a138c3c120c61edc13887beaafb018404853fb878a03349fd55778d220f14abb557b878a55e6348827aaaef09ec83b886b20e552261e581a4a7530e849d491d3291155d62d28163034d54d631187069c5b54d418b4e2597ca02b45974e199c4a38641088e2caae715c42b38526aae3038c704556f85ae4ff2ab6c575014a52aaab5c4e5290955a61d693fd05ae558aa89d2630072544aab3c59f27fa0b5c3a2556589a24caaab1c59f0d9609a43a25561a7063002aafc0a90aca1d12aaec26305bd054e0a99390aab70f048445559820642f2aabc5cd0ba61a5aaaac3cb07c9554e198834514c955461208698a403185c900554f8ad602d4054554d89b643dc83a554b8df2326aaa4c2a70625551e0d18069034904ae1d6812b0176064aaa2c09124c600ec0c9554390ae55068319304aa7f46940cf553d8dca0b82a9dc0390125543ea878e30aa7320bc33555379b36379c10a8d22aa6b189403581fcaa67185c383553180c24692a97c4e90c621ab2a96c5090ae954ae1e2936aaa53425c38b86acaa4f1d549ef53338d224cca164c2c907195496154838caa470f14a8d55219eea38c41078f38aa371a54a8d551f83ca5476a869079264d546e3a5886b20ee5432a8cc06302cd545e3dc82faa4ef019493b551580ca07faa89c013018507ce0af81f2a15b0f44856550d8d2a5432a88c7cb20c64c9aa87ce23040e39b2a86c0cd04f9542e0b39509855203bc16f550785520b82a7ad4f5194554161cb872eaa070e541c98ac484e309c43a5550182a20612a7fc12905c953f63328cf4a9f7139467654f98dc25262344c23b0d1209eaa7bc38304d953d65c781e5186153ce2b1854ca9e301840348182822318c4357410f82aa107c2a840018222000408754e58ac615bc25850a3875a0f449ea90a3016a02ec2b0856710225394011537f8ac24dfa120c72704820e3291dc14d247553be0308094a9db198c11c8252a97f02fca5f54eb828e4dbaa74c4d50832130276dc4191db5539e0c482f7830a018c04a427186ea) (ReplayFast.packedGroup 6 0x1cb4a8f87b285eb16940d181a5027e032c17a933f04f141e618f8351286e0d2483c878721da2fc4b238c5ca1db0e7463590ed2d32306a876c691078a4ccc67686cf21d941e613d872d0d220f143679079164e43b637c9680a0f306a4b2d90e32b3d3a7e12883a72aa9389683c827898d72d148cf8b788f1330048cf8c8e867741dc435963e84e3474c12a425184e204bc1e5948127be0cec128835b0e121e245f28c7119462e3c37d81c90c663d9497090408f130c7c3c48ba90d9e578a3c4c663232256fc61e4251867609c41e593df290204bc1f2838f075209445f28c71165e38946518d0103161e246188297171e072474f478984721e22128c3cb07ca0ea419d827127be52040978251187a31ac5d4890915d1094609783cb07ca0ea419d82712902094414d90ed16762ed45ee8323054a1a3c7e591970516595a876c6632b7e43bc57c4251825e0f2c1f283a9071e0cec1389481052e09445628b9b21bf437c839425184a243b456c8c291213550c85942518cc658ac57c8c01015a162c11c825122110cee1388351029e4b641bd94732ba60a6c10e818684e304bc138833b0752555448493ab277e2e3caed8ca2a77f577433195bf0742198c61e948f2b314eaea1b834918d64eac5a953bb89b643d2484c12f04e20cec1d4829b2b9a555418f83cb277624244f889ed1532562465182a50d1e136c8cc8d010b4a068c0d2815b0516534472b881909e524261d4829b2b9a555418f83cb277e242451c95a3176a5a6c152868f105a2064b228e73016e570c145819ea77f198cadf82b116be56840e48e6f2782388a9ddd43726aa46445c78d01275718cc9a8c4db26a14d5659d95fd17ba18cc9a8c6f921e946461ce86630d1e136cac387690d560dc406b90e5a79620e219dd0e5259a198c19d919104f60d246905191a1ca1ecc9dd92cc9a4356fc3c1433b8f664b341d0866307960f941d2827b03925a3c19d8a0d0b16565a3d9ca2303522aba138c3cb025e09c43d98ba918e20e8414b90ed17e11ece1aa93c884f7296c0d48ae884e304bc13883a92aaa0a5c117831f069e58ac3d98be51862328cb1f839904721a44152886b10de1f1c83b8d2101b609ea3d9c3a9073a46446008a4d054a593c367935118461ecc2cc9355057d464699991910d9e58c2876c6910cc643b43d08837275603943555191976a323c11c86cf105a02acada4271879604bc872827123221e0c1ee812f259a439433182970e5a1a44884832521da283442b90b2a323439409792cd0cc60d3c14b872d078a44248c8962ca21309f48848fc6a59b28e40d48ac484e30f9414b831f069e09c439650e5953206a4597472d95b206a45264271873a1e0c1388ac5261e1cb2138c1a904e11e0e57c81a914c904be96683a70f0604ba3d4c15500c2061a3c1c3cb29025a84adc8b2c825f4b3414a8c2f0f060e9c5c68d05152e0f2c0d483e5165a0c7c8728c6f025e0d2467d8ca103ca1bec3d4884927394396682878719e6161c18f83cb185e0f141d38b8d073a439465081e5054a1ea43d793bf0332064c2cc80fd27da33ea9dfc9eb13ce02ec05a93bf29ab1694a6a53bf985e328418f8a9719fe1a548cc50e59a0a50dc67f90e513514b363c18b8d1a0a2f8cac5969f07524b6465093bf18de0d5c09093d527be0e0496653bfa8de33ec1d081c90daa0c8c15293bead430ea496c8ca128de33ec68283cb29024f7c63786fb0e121ba436a904aad3f562c5f18783171a2cb41e59481015a4f7c63781c92b720dec14d83dd2ba6328474fc3231d3d5a7601c8180ab734f7c6378d0525b2328486f963aab1734145f183a10f062a5c0d48b2d07525554adc8c6f025e0d2465086fb2b1556e654b81a9165a34143c195b905360ea4ae6969b105a2f8c5c682b10392476c711569b8d02532caf884f31ca91e0e14c8be31a0a1e0c1d49555063e0d3c1aa8ca118de1b3c99c478387422cb41e5818b035202b42c58a9706b652049ef83e518de0dec14b8c2f078a08e4128969b19420a943e8963a84a3062c3c1825103215a6e1ad83cb029e07cca9f869d2c923a6ab4cc6332919419e5828ccd0d1e136c863906721955a5e8ce8b78ac7358e41574e53840e394ab4ac3c30ea158d6b26963514195936080964c8f530f143d4950cad2716948f655d7971a07245f151c9a5e24f048ed91c925c6575ab48c6cd18c94fae9f583e4ad1f3f1c9e08f468f4b4bc49e0873e857b1d0432c86c304aa1e9415e568d850e50c2396c6630e5953f6a6594fd17c9065605e8194ad1750fca685689829e0612b43c269053958deb1b8c6ead0b0e5c3985213a4261adcb0c5683abde54ea8b0c62322c15a0638e93110e9159fe37c9038a9a715aca69567d84720e643b0472d8d9e1cb2b3dc6952c9559e6a1d8234acef4d7c14e56318df658c2b3ad3fd287e04e2937d3a725ae0edc39183cb2aaa1b2c9fe834f28360a5c14c926ea97f0ecc1ce93cd266a32dc65f8123297d53b683293cca323198c1d0906529da156c3985109a21219348c854ed84720e844b78761056653b2b39c4f30cc24074917d01921f648baae2d4cb19ea2f943328d04a997571433094caab8b57145f144a3876a128ab38c3b5071959be0f8835328e5598e2ca84b12cc612bab36c5fd0cf559ae3188cca8d1b1a3431686acacd31bf438e5667ac46)) (q (ReplayFast.packedGroup 6 0xaf41c6817b0502067a13bc12f0756094496c813d290209dc3a186590d1e136cac386ab078620dcafd8c9a84ef468406395f109e63ac2128c12f04ee4d7c13b82950e5a0f1414c90ed025e04f413b82950e5a0f143488251069209ec19a87478cb2561a19ac34907960a541d593e10e7e15842cb81a3026e58d4a1a82ff2aa23c4a13bc12f027a094413b82bd07560a5c36580ab274e1964ab793fd25ae57341b080fd0d860c7ca1b958706e20d9c1b7833514b62d4c03c8e68866b0afc9d69354857b49bc14d4277825e04f41d592cd04ee0a5c15e8d2107564b3415e87b304a20d2413d87a50c6607247af8f612b0e49ac2f88f63240a1d1c7b242bd8cb258bc332874303522a1213bc12f259a04f4128829b0e5a0d3c1aa8691078a08e43c1827b0df6556c152839910de1f1c6f991ef1bf904f609783ab027a4b6465083c304a20c7c1ad8357171a1bec13b82952a3630ba13bcc6f171a0eac09e92d919422f8c3d295d704ee4e9c9fe86cb0cb203f49e1427797c60e641d5813d25b232841528b2d290202b43848e8d018e166c15e874284a30eacaaa413d87562a5c1e581a907ca2cb418f956f25ae4e9c9af93fd0d9649bc63786c30cb22f8c07e80ab2bae0e649d7412f825e04f418f82511a0a33340d681b1077e2cbc54c82770f0e426c67a8cfd09ca160419a83d1284e13cc83a84691a02372c19dc86709f61f0219acccd077e1e2414f831f06b231c4b1f839117f109de1df8be507264362128c13d063e04bc1288277077e0e5c86c4277866a04bc09e825109b6328c13b87c320f24124065943084ef328c097813d04a2136c347827706761e1cb394ca3825e0cd41e8813d04a244f4a138cc5160a136c34790eb1782328c63e870121ea0a4c3198b6699470d4c1a68b6720ce312219ac12f027a0c7c19a83bf072e0f543e5906319450cee09782770f0e0cea651d07504a10cd6097813d04a230341e2829d066a1e1c9998cb6866b04bc09e913d160a162c19a878986a60a7a19acc7d053e0d643f98c4884a30c7c66581b1077e0e5c54b825107a2509c5fc962884a30e5c1df831f185e54441ea413d825e09443c4813d13e227b466681ad077e2cbc6e684db20ea561c43787cf066a1e1c14990a309e62e3c7d78f912c190cd64f88be529fa0e4c93f83d518e20c8419a8ca3171e07eea1881fb2cdd373609e812f199a06b45978251077e30c4348829d0f0e33d427280cd26552ec62fc86ec84fb1b5407e8620827b39743c48251025e09f41e88fcb072e0a4c5d883b30f0e57c42798dcd1f5e434c09e94c5214658343479696827b50c4145813c976309441df81ad0f122abc26d90751f2221bc8cc8bb09f9709f43c483d1284e09440978cc509b6417c5b38f9118fa1c0487f4f91829e50c4347828705163e4418c8fcb0416467e37890f48f870f44a138cc51316263c3c3909b214632dc2798cbf1892161c2348dcb09f61f0ca5f505f84fa0a4c72e4e778e1239da13ece5d20be09f40d6869d2c92467cb2494e11f95466657c8329155d09f6128812f181a09f4b238cb684fb04bc82f8c0d04a231f472e8787160a1a7413e84db0d22556c433886b20ca20f4a94505f9cba1e24128814f079e50c4065869d2c92417c0d69199233f1e1caf884f3203946661df874f10d641dc4339065072e2b64a8684db264a078c2ac95490e5e1b3c574505f825e1e240a783cf1cba094460683c52c8e41cca8e8cb710ce078c3c390652a922c1484b86cf189106562ce811f03293a7e0a496249cbb04bc3c482511d3e41e40d6905f072e0efc83a958710de39745d850df97f24c1283ccbc10cc657e274fce9f025e1e2412894312126032c0678561209206b482f90792ba60deca5b81fb838a07ea83cd3a51219417e9d28ac4a09347145e04e9f825e0a7272ec6632996589c93f8ba88f1304bc3c48ccd03622a6241dc68f26551e26128812f227a09dc3c3833b0cc213943c484f320320ecc14982692b9a3ac40708e5c8f13591c60681b114990cee65b81b1150909de097833b178209dc331868f09b60dc435587691072035c4b7884e867706c49d28a3884ef57445e04251825e332c4f389eb035a06c41df8b2d152e094465082770f0e0cec85195f109e658dc7d7433ba13633ec1d98d05199630bc17a8c6f02424f5485280b50ac255741c094aa85eb0e5c190933520be457213bcca11a0a332c1cb8be3053a0f44a13963b298621bc67987cf24fe58dc1ea4251825e332c0d88a97035a2cb46829437212633fc2b090a518de09443c3909b19e657c42798cfb0b0e11a46e5933509f61f0a128d4311a0a27ac4f38be3284a530c6178cf32ba607ee1bd82ad10325342097c12f04a23a7c0fd829518620f14348831f07960a645c78789194653d413b82f515320d5c9a98c7084ef30c41ba833b04ed0bd61e2919905ea34023c4c31f286e340483986f90c6631aa0fdc12f1d3e094414a829920f207ec3c3962b063e1e248248bf1168a306ca4784e50cc2308c9b186cd2ac21dac41d5049863e4ccc6478b790df618ccaad8c6ba6221c7a3c4c787073a1e24635951f183659248ce41fbac560c7c876835729021c2486f8c3d16a62fc437d81e50d223e4c0fd9048a1bf437c6008b450c661b3c9b950df8e121a4486f91918df6442634e9048a1bf437c57c50ed8f06) (ReplayFast.packedGroup 6 0x24aa8dc263251d52ee13194ba8c87116432151778c2645daa88c60d2109074601b81d0aa07165425854fdabae31baa7cc2031c5153d61d487a4a9d715bc2b285249f8f16542924f8d9f8e3d841018f8ca9c30e949ab83e4967f199459f54d587965352a21c7530e8141ae2c6906a8a8f510c33d87270a8d53761529644a6970a9c1a6934aa99f2134a8254c78c32108aa62c39106723032a5fc5a70eba128a3e8c2390fa241ca9c9d3350daa4e4a0edc1d903b600242df81fea95b0ed4ab154a5825253e2a08c5992821528e1d49554a943045ca75549f8b1a51faa4ec0291ea54f6e03893daa6b30efc9ac549787862fdaa3ece470876397aa3ac2e124820b7a9f6c3a10e5d48fe0e0923ea797027c1c653c98af62aa29e1c5ff0829383e07380df1c1d3b8672d80db1dc110a60388428a77f004c00480c0a75f189c2ed4f2f8b3e4ff416e9394894f129c79743118622152a9d6c213040a3dfa9d5c2470cad4b369498e47259a397a9cac3b10e894d5e1c0837905c14d5600d800d018922260db8888a6a7167c3a2503381460e32360c50320650aae15586c0a67f10fc7ea533387ea175c2e687070a954c66a6d8196a6230fd42eb85cd0e0e1552949d2931fb610cc7fa52f9a526391c966c4311c954a4e21c843f1fa149762bd8579196548162bd8579182d47be2cf86cb013a51f28f4d4cf0b961b928d0c5f30bee0b828ccc1b3035e27e289fc5f5082544162bf857b0af22c52881c6fb15ed43b61d886d90e8943662cd84a8a11304d4ad942a985520e24155952ca0f316742545067a3d20b9282fc5270a521b8c208504986b204a48275033855249727e5c57d0afe15ec58e46c18db61b027d7c1b7035e2a927c8c3ad29593db62be857f0af22c927b1cfed200e10e47284f378bf61032797c5fb29493c4e033803d01290b3e16794969d6306bc5774e21942e0cb450c4e1b82f2068a70cce211d3e386c10382131c313a7e71082150416386270dce1b041a3cba710ce211d3e080c1078e189d3f3db41028e389c433cfc79b82091c413a367468e9f040e084c7154e9f9c3e083479a4e8d9eaa397c1028f829cef05442a64e5d80d201acaa44df387260e5c48a4dcd8afa15ec65d4dcba1a6531c1c64d218b9616fc3724cf5837e07142ec85c72a79328e1e09356992b15f42bd857919d531f6ac994dc982b004ca5148898366222226ec015001204ea088c4dd022130361df939497f3175c2e286ea96cf57044d4425392de094a582c6cf2c1127ae152967c8f8f476c971819286130c2488947c3a0a21baa3ddc6010dcd1ece3d9965f18e11ece36796908f4b16640cc47a18176047c0c9478991a606b44c5478391ae06b44c747518daa042470a47478072461a3a1c00b2b511cfe0be81a28e7b00f40484353a17e52842ba42bd965e06b4666427b999606b459641d3864e3f3209ec4f31d5504be097813d26be074a13bc0cd2cf5074e097813d04ee4e9c32c92d703a60efcac386cb01564ff4089943f076e1c8c4f389eb17c609ec61786b707a25a2ca0d819f071a090c91d427b84724414ac087a0827b074c1df81ad025e2cb409e83b509462c64272827b07a213cc3479587203a1964145913f182909ee0e981ad165a04bc09e84a3163213941da8277077e2b6413d909315f20cb4aad886b10de41dc3e783d506d64fea13dc561182a1964a3a413d83a606b459688d311ae04f413b83bf025e2b14a81827b2b0e41d432c962f0cca21bc1d88b190f9e2ba42cd83d50e7a0c8415e8af884ef074c1df81b1027a04bc89e8a970e8e4e9a0e9c12f04ee4d7c09e8ccb025e09dc2518cb709ca0ed489e8b05031602bc2c4835318fa0f0c0e983d1284e1a3c2348cc50ea2219c3f187c1091213ec32c8cbf0b2e30520e9c13d025e332c13b83b5094632dc89e8b05015e16241a98c7d0786139460686912ad6422437d865910ce21a44358c150f0a1ee483b883d0b2e09443568cbf16ce18acb35872d195a3124047835903a608d40f182790196036ca178e768e5b0e6c3964353a862424c0658561182a19643479493066b46b4b254277827a332c0978bc1066a0edc13b83532bf11ade9fe81132d1650c21a9c12f066a4b5c09e8ccb286e331437c90390d6e1c1430e868f20650cd609e8b0517820e7c89e827b07a2509c662812f19961a3c19a8c7d07860d4c1d88c4903164a4c38082a10e1257e4881824d04463d92396c58525f10d4e09e913d04f604bc6658335178209dcafc4335866a0decb3782a0866b424c2b0898b131e1d0415ed431029e0f44a1382a1050e0d4c74f831929a2493c0449679030109ee09e829c84ef19643328743196d09460f28331293a4d5a120c1f9293e01bc0c0413d825e0eac12892d904ee0a54b1584a3027a1c8c1e583e527be0c7c1ad82410cb2097c1c682a304f61bec15e86bb0e8215842cb81a3027e0be43dc87b710d22124b208b4518464d243698bf0857b006c00a814701a6067a13dcc012ad6323a120c3ab07960f941ad831f25b2520438493df26be0a5439193e10e7e15842cb86c3286a068c0d2813f02f6051c06586bb071a090411b869904f62fc461e8691263109eeb15827b054a1bec17c87bb0f6e41dc424957926922d1213dcc0115f2325434881091e2509de097825104ee4b5c1d592d927fa506c39183cb2aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x23ac47483f90bb61f4c30286150c2e2dec352865b1be21bcc84246ff8d6217dc5b6822b01fa07bcaed82170dfe55ccadc46ff81fa159c39185710a5a371c2868d5d170a19845c146b196da08ac01a80fd03de576c6d782170ace1c8c2b886ff0c0214b469286090d62371c2868b8516ea19848fc46b1a2a21ac46b04d259b7e378c23d850d16e91bfe5b685e7045600d40f795db07d236bc10b87270e4a1c8c0df8d251b7e11ec5be88eb11d20fe45bd865b0bb61f4c35286050d3e3784842916d0c3a35f46f286ff23ed34965b681ef2bb6085c692847b1a531aa45bd4d258c122db42f3822b006a07bcaed83e91b5e085c39387250e4606fc9468d251a5e1a8c2408b5b1b8a2df447588e90fa6196c2ed90850c3a1bcc6e44d258bce182431c8829172a45445ad8d2e96db07bcaed87270e462db4b368dc096db582411580fd2ae607bc20b8daf042e3494315845b16da14346eb4d25845603f4ab981ef2bb6105c6d782171a4a34e42868b6d08b62d346944d25842e11f45ba850d1bd637bc9358de28457085c2b385711a4a4b04292822a9ac3182435491d49a73085c6f5826b1a71357e13191dc8457085c69292c103de576c20b8daf0e4608ac6e38d612b5234bc6af845f2b25357e10b92c11b8e1c8cb058d5f1b81582e2fb95faab53085c0f7826b2ac63702ac9cb6d0d9a2dcaab1c1ef2bb6105c6d782170e464a3413185f708be2dcc5b58667166935861158d25008e07bcaed82171ac234bc131916583b2477409080c69ac308ac0f795db1a4a2d346e082172582371c3918d5f890235765be86cd16e92d6e01895a8969b1c9c391966c84573494115847b08fa2d6c5a64d298bee085c9468d3496b7011c10b85f7251a085ca2b8d34969b11f423d821725822d345ad8217258209ac6c995631bbd2d6e6948d390e2e34ca5a6c217258207bc20b8daf0e464abc16985fd1bd62d6c5a6422b83de576c10b822b16e92d6eb05845e8457349410b81ef2bb61c8c5be858311d636bc5b584170e4e1c942b68385071215c40df845b0bee08ac2ed861b0c2e0c542a58b5b0d9a2ddc1e188629a4b07bcaed82171ab23494ab98d5f16ea085c3918b7d0f764592692c21708f611f46ae826b1a49357e0f795db1ab2564c39287230dca07bc6ac84171b5e085c393872506fe1c8c1c481bf1ac20b8c5a681df002200f42ed845f096a18546af5593842e0dfc2b38723071215c42fe86012b2635746b0852d08f62dd45be86d5169d1ace10b960a83df07bcb1786b32b031c5c6c75447897620228c6c69525a945c610b85730ada159c2b895a12c1917963928625288d07beac085e5082e36bc10b87250ada15c46e78da11bb618243dd8dd703de356c95785bf0e0a463438341ef882e1c942b8856d216a35ec02f925b0fa61a7c3ed91770a6245c43848dd505d61a540f74b4d96e62db436a8b4cac1700f4169817f2c1604e2b06cdd1251a5832b17cdd72c131804b04562dabba368aac0c6b32b0257e638895f8ac571c8c3aa5581ab021aca6c8cd7d0de20e141c48d91062a08241788b60ac531c9c8bf52af808e4abab12c7112c12375aafec46b0ea91ace6e785e5abfa17dc10b95a122be1904a2786171baa58246e885e50d66376a2f2c5e70bca36a2359c64b0c0a0fa43918d7b1bae06f43598ddd103e58943ab56278d1e3752b12c3e30f32363c8c0c20923015836240947696832dc43488b40abfb346422c95fcac13085c3928723258255cc37255fb8e4e1c8c33d4daf9b5e10b4afe55db842e15cc2b384ab04d612a2acfcdad1a3210dc6de4dafac1257ecaed959f1b5d5826aed95fb1a3210e46d65607abe24462afdd5fb070a01842b68063034d57f610b8646abf700f42168217012957c610b85730ace5194a8d84aeabb7535caed8da12be21c44ac095f98f76375aaf8c56d07e206fc2b387270ae6180caf1d1611bb5577638a87111b121eec6d4466b8c961a8c33555dba9ae10fc2168d19042e3c4aaebc7171b19535e6e78377837e17dc1bb53afab82363a6a9cd911b12365c6a986a929ad099e015915084471c9c39283f1275d085e10b822304cd54d63929534aba3347c3ddc7250e461eea6dbc7250e4636dc3888db50f770b543dd55a38e4a1c14383853105d61f72133c2672b45570e14c87568fbb1f748bb43778e4e1c941f88376ab6711dc16ec04304c6468a133c2671b1e1c9439187171bae180437287bb05ba55caab0c7270ae615b42b38dab1b3a0fc48b042679b1e5584ad982672b831c5c6eb426784ce148cae042679af656d421c80572ade181410087151ab6376c013808104ce1dcaae0c6032b731c9439186e4ab6b05d46ad4def896a37baad9c2251a3156c638a902caac3363c6d6856d0c0606fc1f785670e4e15cc8b09560ab5312041fc55a3844e373aad0c7270e4656828bcc72722f1568613295b0a57710fc95d559f9b9e10e468c55998df22ffa4afc6f912bd565e68c8dad08663682a99c7252a6537fe6cd87151bfd562eab08d8eab1336b42188da0ab031c546c755798b7e1c12ab7c7270e4a06fc1f786030bb5558e38b8deaaac31c546ed555da56a13b495e54438756510a09ac13527be04eaaa8c3a9032554f616991daa2cf182c8b3552d8b460f2c0d155298056179c1fd552185aa581aa8fd5210412080c711551d80c2) (ReplayFast.packedGroup 6 0x1194885407380e608641bb809900a2132caed80dd01c6352416e8d3280e70a3c04c80510996576c6d782170e4e1aa42ef81d91aea0834a288073104e09bc34f81ef08fe34ac94682dd0b7e3504139822a83df08641bb809900ea014426595db1b5e085c2328b6a83b3014414786a9013236bc1338b95105251446bd409983b202641bb8d15045a092c6ce85f700a2132caed8daf042e1c9c0df8b4d251a36c469685e708f62d6c3eb882f03de1a941fc41ef8e4e1c949048db30c2a26fc2ed41d980a202640f78d1503b2039469641d9807a014426595db042e159c0ec41ef83de106cb0483f10e4e15cc2b68567037e37446eb85fd0e22578a20dc1ef00a2132caed8b4d1bbd07be0f78d191b9e368403382170836452c6ea441b8836014426595db01be03946a682dd1a6d106e028847b0d5235ec02884cb2bb6085c20d820b16f5106e0df87250e4e0fc430f85db0c02014426595db0ace15c4292841b1bae1434674441b9b1e1acc6ad41ef80a2085c32586a503de346c68985df0c0e11ec22f8d07242e471c3e987d7105e19a425c8d0908fa343c143841a88fb344c1f381bd0416421468886c52ba1117e02884cb2bb60b7425c8d0883df36840f786010ae2159c292805108f6132caed86a50e4633dc67486cd1bad07be6e7803d042e07741318099037e07bc01e821703ba092c2b683f1037e159c393857322c2177c028847b0cd620c43ec91c72c4a34ea028c05104310c0e391946880a30144a6b422180c6517a028c051043302646d64073841a01548b3405180a245e46ea40519b7a01cc02882190c0e0a3c3518d1904422e54181828f0bbe02646d781bf1b1e085431c88270d3e117c6d48601044655848c08d7488bf36bc015946b1bae18048b843039b7a01ccac042218c0e1a8c2ef8daf105218e410a8d8e80e7014410c828f0d46177c6d78217044220a44138b950d3e1eec03983031a26347c5ad925b1a0e117c68543038f762e5414785df1b5e085c18182731aea360c5ad925b1a4e354422fc2632a790c0e1478687172a117c303864b0bbe36bc23e81bd041a01540f682eb060511f66ba8d3f16b601b48d28d2688bf177c6d7838b070a09bc14884b31aea2d6c0158d272b6651aa181cb95051e177c6d795f90f7654d46d58df707ce54a4363881e84430a3c6d795f91bb617946bd94511a31014610c828f0d46177c04c8daf1b3a34540288221172a20a4a288d770bca36da110cdaf042e2d6c69682632a42476c6da82d324b6355a028c02b0c0e1a8c2ef8daf1b1608548ea882910562e5418d8b5b28d634b423b82dd1a8601440bb92ba843302646d68217044101ce10b856d0ae2189c908807304320c0c2a743f9a30636ca147d5a11ba108862278f1283df5774ab04099842e07bcaed83f9169a11f404c8d2f0086077416e8d45097a43ec6e2409983de576c110828f07f2117c6df80991b8e2d3423e8dc10c120fa46d782170c1a4b8c16995d68c1b17845ad87d90902371c2b387230ae23564296850d17a226cc675865f0d8a203223ec24b051e07bc1fc845f1b7e17846d78dc108fa371432586a304c634bc24089a716b511f61fc81ef08fa098c697447d87f207bc22f8dbf0442105c10b872722fe35e41068d170cb6035c6a240998bc236bc10b87270c022d349468dc11a5e12045ad87d7105e11f4125866b1b8a45fc6bc820d0416026223ec601042e0774a22803d1b1a085468b40999a2e02646c6445f83de576c2fb95fb0bee0fe414781ef1b5e085c3938725037e370422f8dc50c1a192c23e85db0c2e186c6e48d790d4252ec69746a1837a179c1f48b5b0fa61f6c84286f522ed11f61fc81ef1b82117c6e2864b051e179c2fb8daf042e004494c824b251a34bc2408b5b0fae1a3ca9c445f8e4e460a1fcc72708be460c14783f908f611f40f795db169a34d416e84b71a950fe622f83f922ea12dc6a443f983de576c20b8daf07f2117cb1481ef2bb62d3411087230d5235fc6f6820b28d2364a22fc4b51ba90fe622d8cd083b3098c6af81d9214a031a147c1ef2bb61c9c391828f1b4617dc22f828f1b4607bc6cf872707f21a948c18da687f307bc6cf83f9051e368c2fb81ef1b3e576c3938725037e18542ed86a11a5611fc4df46a1842e0a3ca5d8da28cb700f4030845b01290a3e0f78d9f0442085c2b68385096a12dc6d38d41051e35d4105820d1b12344c01e873f108508ae3508da6844308ac10b865b1a5609ac6d282211aaa011c0f795db04c64594ab1465b8456196c6d182170442355402381ef1b3e576ca2b8da508fe34a232dc22b03de576c39387230bee196c22fc67b1b4908860f7822b2bb61c9c39182212cda3692110c1ef0456367caed8daf042e1c8c1108b7316d6199c23f8b3504c634aa110c22b0cb6368c3048daf03de367c20b845f0d6216fc30086f31b560884ad18d74844336a46d180fd04421c5c6a946f38456196cb1646b18cb608ac6d186b12bba36aa358c22b03de367c3938725037e1ac42ed861d07f11ac60f7822b1b3e576c10b88eb08fe4a34695465b845607bcaed82170e4e1c9439181bf0bee196c6d586170bb623ec475866111ed196e10b8daf045617dca2786fb0df21f746ba43f9896a369a115c1ef2bb60fa46d782170e4e1c9439181bf045600d45b685e70d6217dc37f847b16fa)) (q (ReplayFast.packedGroup 6 0x175c1f789db0e161bf481a8f0d0a1a3f8a406c7230b3e42fa39fc6cd0e7d1f761538349078e0c4a3ebc1a911391eee4e5810311391cfe367893e8e631be44ed46ffa0c6436a379c74d0d0f44dc2d5427d8d0e09f2362c59128fd153e2e685c50c8113be06b80db1c0912ce70680e11cf909f625989f70bca26b41f883ef04fa117427784ed0d2a26fc49594c312261b1437988a30362153a379c59307e20fd4852909b1296274499a885720c6168c73b933113c24c144b446c591ba06b42a7c295132909f625985e5135a09f42e685c508b2153c35888a28a9f06a492188dc89df12cc4fb85e5135a174c2e6869704fa17141f8801907de007c22e84ed137e530c48986412b8639cc06d854f1de112ce2e985cd0d2e09f431585e50966132c36286f31362271422c868f0e621bfc68e84ee8e6339cc37fc0db0d5a592c3f488408de7179413e85d30b9a1a5c25986c50b8a19ec3798011003e164c2d7868f208619844cf84591ce6030c0708ec68de7168c2e985cd0d2e0fcc1fa96270ae91b1625985cd04fa1714276863e8d63023c32044b387e20fbc259845d04fa197e2e285cd04661902259c4b304f918763478de8893f16842a5427d8cbe16448c4865f0e46179413e849f12ea13bc30e465f84fa127c32f427d893e174c2e283f107de118422d84ed0d0e19ec13e86b112fa266c33085d30b9a1a5c34790431bd213ba358c4ed09960efc35889c508d21a3c99280cb019a46dc1e8892e8d6306c40d68397077e1a3cafb919d10de232444787cf0b46424ca01808f07aa256449d832311d50ca61cb93cd10ae418cafb427d932a26fc4fb858707de0fd4a618913036206b445188dd26625044a01808f0b260ecc4b489d1129623dc0cb8329054a09f2343c5910e460fcc1fa86868cbf17942e283f107e6175c1fa8975136206c40d685a31116230c84993332806164c4ab8709134624dc37385750dfa1b3c6fb461d8bca06b42d194151185127e30e80110cbe16e435894830b460f2ca5191870b6a0f942c8849f074e1b144fb89c511c6246405786651d691b1632d902e8d673b0c06b8eec8d63197c354c58f28fd197e2f2865f0d43163c23591888cbf1d4c2f285d30b8a0fc42eb83ef0cf6197c22d89ad1362267c33091890b1a1b944d086cd2055197e27787530ba6171433d8019003e520c8f980d3052a37446ea865b0d1e27da32dc65b137e199c489465b8cc2198c481461d8c3a0f8c2dc461d87e200441f783e30c3a1184117928b2a5918762f28011135a520c2d185b50b22164c2c7849f1362461c461899f0cc202bc761460d8b42153228fc3cb2589127e2e985c5093e147a304c47707f9181e2d194148bcb17941f786090c3a183411986068c1b18242f282330cb61874216860d0862197a306c65b085a183481446878b4615d2335c3d1284d19a62b081968cbf0fbc27a84ef1fc9196e1f883ef2b12373a313c60f00b918761f883ef1fa210b42e685c50c3a3fb421d863f1fe918761f88dad085a3ffc306c4ef09e918260088019085a02542f246078c0e3f5421890068c0f10d42178fda8bcb0fbc1f885e5252610b425945e793ae1b4c4a845e587de0fc421685cd0b8a4be431f8e5e8a9f0a4c0694269894209a4062451f8b2219ea28cc6f9205913be1f983f50b5a16bc2ba44b38b9a171431f44af8b164de4951447f87a2068a23ed2a70b9a175c382447b899a135c4df445f8a1a0ff220dc18f02e600021fcc4590c8d0dde2df85c90cfd0cae082810115550b765a88aa102062852147c6e1269509ce1d086630afa1cc2133c3a928f508ae9989654844717e439a91bc8433126c2fc840d0a3e146439a85470b5a13ba10bc217171a18c45b742178c6618dc66f4073806e0fea025c5912885009e02580271b79014623585b4804f36bc10c802708d63772013c21700e64b046ad8051252a0b546c7956f0c0a36bc88c845508a6111c68c8dcf1b5a2d34ada8027042a015c6e880810bbe0c6c415958b0c7218743518dd4843358ac6ee4073842e014430185670e4615c403992af0a5255743aa8ddc80e7014403992b508a602669d78dce80e7363c028807308a657046e7407380a236bc88c80731b9e570439195fd1b3501ce10b8051252a0dfc1c482e302524a3c04b956f1b5e363c1c483850c2e186c18a8d1903de01cc5ac8a1b16820cac14a8b6280e7186c1048d7a8097012c10c807300a2180c1f782170e4e15cc2b68567037e51946d88d9306ee458404c421980e60144ab7821728ca012c10c84b51bd108666c986150c3a0266ad88dde8097014426595f100964af2039c09909960144ab7960700e6115c1bb861503b3345425a8d1c80e7132c2b685670b66014426595f1257a012c0ec956f0e461d54039861d1bfe379a0ecc0510996581c04c844b1a31026603a84cb00a255bcb0381d90d4a07bc231861f013107be30a8dd483b3014426595f1257a012c10b960703b255bc30183ef0ada159c0df81ef06ee18542d9807283df01d439385730ada159c231822322c236446f241d9899615b42b385b300a2085ca8d80510ace15cc03a84cb0c561aa432c82170e4612bc95e804b0eaa54dc0ec404b80a2180c02582170ace15c495b41d996f611fc69e40998d521a946f040738e461d546fa84b51b71014602884cb013201d410c837700e6) (ReplayFast.packedGroup 6 0x238c2e685d70e1e555c1f88fb920623d6c7c38ffd1bb2080c47788e711da4bfc25d8579067512f6a4088e30b9a175c38783cb002217141f981dd0d06008400c801f06ae0abc25e80d30bca2fe481a85e70756482a2f2c3570a160fc400c83ef003e17947ad8f871ffa3f8c41885ef02fe01cc73387d3040a44a2418c5c50bae0fbc41844bdaaae0fc48188ee9097a3ff240bc351029e0c623e8c5cd00325a340ff465b866222e21f9c3f30cb60ea41ad827d0eaa555232dd46f0752139c008801f0d96167ca0080c509422fe43a243f38cb657a414b84e7099609f40d583f307de22c40d788af11ba521432c879711911ac61e287d08cb709f40d588172bd20d6c2e685c5004200442eb875507965204aaa93df0e0a0dec37385e50e7e1ac410f904f062a04d447188eb0cb640b244ed33d13511ac60d788c28c8b05f42a844e789ce1ac4322465f89b24ed2273c64509ce09f40d583f307de227483c8659036609f40d584d91146521443e829711ad1916aab85e5135a09f40d584d70d1e402a2e9c6f92035139e13e81ab0cbe139c32f85cd0b8a249c322892704660fbc48985d31fae0fc47f7865f1caa10cc48045d38ba65164493c5d30b8a19fc489865f07e20fbc7f78fd7202610c4480c99f1202004400f80c52365244e32f85e51202267c33289ac8cbf0fbca5883ef07e2197c22e490d9d56038472a468384fa06ac48685670e46174c2e2867d28721a0a486c56d121a1c8c13e85d30b8a19f4489837f0ada0e142b3801907e60fbc00f8927096257a406984f52892068c0cb8179052e5512493c27d09e524661e28695019a4c92489c9130e4609f43aa955707e2353c6dc84bd1be9244e2e685c50032007c06982970c8124361c281a4902f174c2e2867c8d07174c39185c50d06159c40b865b1b81240e87193a291f7160c27d8105272523de1e781a291e709f40d548b1835e22c243ac1af10e9139e27184e7133d1cfe39f88f320821c4c7e148f38e221c5c7e7473f9f9a412c38a903e8bcf1cfc2f348c991ba1994464465b8cb627dc48c8665138923ae1f983ef2a05235e2e685c507e2006400883ef11ad238e37d895e91af1904a5346b187e20fbc358489d8ba617141f983ef2bd212ac256859b0cf91ac622e85cd0b8a0fc41f786b108b5205e1f983ef099612a423d47838fce205a385c3390d9e1bc4a67447d86920f920d5c1ab04931d5409741ab8356263c12488d70b9a175c40685a52baa555c4ed870505671be481841ab856606ac4a383d30e1617142eb87830362523c44e940102421d643728f1685670acc4f881ab128e11f4a0083d30f0518861f885a502a250dc988447d83622272159c1ab128e0f4c3c1948f056506ae0d589f10d9e11f446b81ab13e2162c3858339160a0dbc9be447d83560ac42e285d707de0fd40d8889d08fa048c2cc86e70a5911f64e581ab13e21b542c1870b067251c4310885d054a1fe44b190bd286e276a0d5c1ab101a0edc0d885a5113a276c82886f926b2272a0d5c8d7035622741c8833908fa169460689da8faf1614398c6d3217911f639182b10e1600840089093217e238c2cb89cb17f204ec36987311e290e7e267931c85671b344e5424984920f8c0974249873e249c12489470ba617342e285d7299a1a6434882b3053223cc320833d0c663ef2159c39f124e175c2e285cd0ba6533434883c50d3209244a3839b031a062c008890d03c257a40568e9b1d160acc3e8439f873e0a5c479439f873e08042e985cd0b8a175ca6686410c66575434b903c873f092414b894711e60cf42e2801103be174c2e685d7299a190431983e3052a3cfc0e4890c849311f447983a5031a062c2e9801f052e0f2c14c890d2bd209241cf80ad0bae17142e685d3299a249c34c8691078a34dc9f387d088fb06a444e835729020f2c4ed847d12c6238c19886fd1f7111f60a7847c8f774a3470c470b8fae235c00c870b0f760044048889d01fa23ac2ce88f70362263a47bc011003e0ea40c9829901891eee3dd87d711ad1eee385889d02e21eec479870b113a03f41f783f511ee1c2c44e80fd0b8a175c4a3817303624ff4a47898f13e2272c37283550d9a38fa3ddc70b113a03f41f783f50fae235c3dd88f7856204144e585990a5a17142eb93fd0dcd23ae385889d01fa06c40cb83a9131d1eee3eb88d70e16227403c8947291e1eea3ebc70b0fad1eee38580fd0b8a175c1f789cb0f76235c9fe8e470a1a1b9473248e9876e066a471c5cd0bae1c1a243d3cd0cc2217c3f384868e63238c2d2873091c7424c37d8962911715dc421c6cd26f920ae3ae812e90530e749b6470b81fa17142eb83ef10561c2c471898f06ae1b9c295888b13951c2e41583f107ea223c07e85c50bae0fbc38594112d12272c3728828905703f441589cb1086251c08493fd11ad210ea0088430e15238e18f80fd07de0fd447189cb2822210a471c9f107e20fd444789db0b8a175c28586cd28e21b9442e876b10524e740a78ffb0a6a3ca2447c5a51ced222e1a894811051210e07e85c50bae0fbc46b878306ae210c4a3470b8e161e0a421c109139620c6295882b0dcd1c2e46b85e5134a03f42e680190022175c00f9481209e06144ed88f3029e258c38581ff0dfa0cc47b9818f03ca3a744938295018120ae1f783f50b2e149a414c9630b9a))) (q (q (ReplayFast.packedGroup 6 0x6b443848ad8baa171c33e81bf1166236427788ad03923d824d2c58f2699268e09f919692e3246c4c885d50b9e005c00e858f2312034c34d84ed285e03343498971221e3b6c4c244ef91be198c45644b389de12ca4d0c5cf002e448a4cfc00f003a03042519602933713b42dc49958e460edc869498f801e0074060927d018926264a686d313a524f6366893c9153239405688a89307133c9a7497d8dc24a6a4bac619243d25a60f8912692c73ecc389902a92bf169c26b92bf150d256600980090185255e094906a92a3477c235842508323ff24a5c3d1236d249e26a8419098d23ce4938c7f11e606dc65049478f0e0a7249fc3d111dd23ce4938c7f127e249c63f9403187e0e442c989650672168c2da87570faa0f4460188f322b924fe0d88a6692770e4c606491fa66a247c9da492792ca249c49bc3a90b264b744898196924f249c6504845834a551c4224927924e06cc53349278752414464b8579124e24be40a892b89b216aa493d0650fee0ea48288c970af20f2c4b28927194a4cd461f90a524fe4f542b08c91034a068c9d1809d176e04ac44a49278752414464b9481193a13eca0093fd187e03f43698512922754b44739482920314a4a26852491e755fc3e548ef8b4646dc00881a291db00a4102805528aa07b2475c08b010a008a473c09d00820042471c1a506f206623eac5910b460edc0cb92dd287e46dc0d1809d002101ce2f780530faa01ca46ec06d08491936326861f0bb5235e7078ee09193168491e44a7808a129c20a85ff8bfe1d12327c64f014211d2008c01120d9099e008826691870044a6a48bf80224c6245cc0111f2122c600890ec83f700440fd48af8022372a455c01129b5228e008927a912b004491d46b780221ada444c011297921f600894d0848b004412248758022428a422c01128f520d6008936682c300440b04831802241ba36cc0110db11dde008908e8dbb00448c245e380221b722edc0110bb5008e008802286370fa4a8840818c1601541078029063607b42f183330101178e2f192870ee90c6e02a85e3041e00a43cc879d0f1e0c6c0e7833f010112e625c8ee5096e3fe225cc4b509723b6232dc067246917e60138d991ade0ae46fb424fa13e29ac0d48afc8433160c9c940538052014c04041ef843207bc406824f0baf1c942b68571216a562a127d10b043307bc315880d1bba009c41a85d7046a17e432d8d7b1b1e1ddc68c8027071615cc1bf856d0ace0e242b8843f1ad2375c6d085ff2482086442282df1ab637441369477056e093c5994777804e18ac11a8d19004e0e241bf86c305c220d421c8d691b5a00a441885ed0eee1e3490e869f241a358a2fccddd0e461d540f7862b101a009c2eb8235106a2dc43918b731bba1c9c2b685670b6611ac5b586611ba219ec2fc93ae906b009c43a88351acd21d601382110416359217bc2f7012d218e979854c8baf07bc406802706fe159c39183890ae2218c2eb85e505be21d4ac548798e4a159c39185710dce1ba42ff852690eb1ba48dd852690c720349d781ee906b08441038d7283df373c90c81ee9063363c15c8dd68eef0e241c283151b1e35ec3bb8dda902f205c4188ba30cc22eaa418c6670cc6317a40bcc61175a199463941ef83de34623bbc203169107be0138d691b9e2034323821f0402205c0f787771062376c3bb88311bae0e241c28315004e0dfc1708d8f1af60ae41788c3690630e141c4921d062654ca3bbc0291b1e375c6d685ed00ae05dc3bb41ef9b9e377439190910eae07bc14b9308902f373c40b95972b3e4acc2b9856d0ace15c40709476902f373c30c82e901b6351a406c3031bb91f4e13788348fa3009c10682131ac9196e68c84411b79182628586088c431a543478c2a8bcf1c9430b87048bcb00ec03181790125175e2b683850345174e27f852489cf072412a432b8656286419c8a1486570cfc1a18b4a85bb0cac16e43f582424e0213ed063271d06ae1e7814f069a4a9a008c01104fa06dc0d543ef8ff21f9219dc4d90b990046273801106760fbc1fa827d0356504426c89830c4226242e6c6f90b8b13ec2bc85ab1026418c3ff874d0e9214dc1b9944689cf004445f81af11e50cee19d88f288f71b342c188628677004444440218ace15b42db40198ac252aa008c01908f651bc0088561214a2fe419d94ad04fa2fe42f38755206d0046008827d101a00842f28755207111ee00c833b04fa06ac0d9878704fa06ac23d88a32aae17342eb84f30d1e08a43aa880d0b4a1c142e98894803309f40d5801909cd007e1a4912680330cec14a85c50b9a006400f81fd00431bc4a40881711c5007e14c833a80230cec14a833b00420064008801f053248fa2e2c5c50bcb17342eb94810e09171619d827d03560a54458827d035617342e2833b0532190432d87d10c6617923e8d5570d2240ea32dc27d035606bc46e454f8d0e4bfa273c1b310e912f62d5913722850cee00c833b0022196c04884e70a9e512425e4683aa1e08141098f8a8cb70cec13e81ab052e06cc43c942510f912f613e84f487e708541088e2286770fcc2e6801906761f440fe433ba90217342eb833b0e0a205a19dd48111c617342eb870f002217141f981dd04fa06ac25e833b28de17940d7865b1f7117960d788aa86770cec0d544bba5fe0fc689b93b48677) (ReplayFast.packedGroup 6 0xf2ca41933113c625ac27782950516245406080ad0e1e1c043478ec489df030c4b588f90b9e07042ec892d053607941d390d30e0a274c6c2425d837e0ea496f84ef07960a6c061892d11f207144c2825c89df0ea42c9801d07920a5486994b703de15b42c990ba837f030c0df875709dd18763f188390d5513be27781bf018617542e785c70bb2071430e8957134e196c1e886970f121a3c6fa88b88cb717542e7869b1236005c00e887101a64e2230ec0c3037e13bc2ea85c707661e1c33d8607025e06dc09789790cc237b43e190d289df13bc30e86070c3a06fc097857d09d606dc47e83a10cc646c230ec1bf0cb513be0df829d0186171c2ea867d0b9e003c00b801d018213bc3af895711fa22ec33180ad2166217c4d3877b107a0f448db94270196338c26d94c301d23a9475586af12f210e423544ef92ae171c2ea867d11fa22ec33180ad1d8506fe061861d07c206fc1d383a90b8e175433e800f003a030400b80d3237204bc35981af09dd06fe30e83a707520e941f083dd06f2030c14b85d50b8e19f4007801d018207040df88a91f1a22b433185cf0b8e17640d781a9025e21dc11586410dce1cfa454c8e51152198c761461d8796434c2b6861d11a52cd61f18b34930b2ccc1f189848c3b030c2e385d5052a19f41e581c121a615b45a0861d29120a2c34789ac8c3b15b414a829711ca5224331828b0c392d0606185c70baa0a5433e829707c626146f6866311c926162e785c70382361c4c282070c82379a59ac1c1001e434c2b68d87130a068c102928b1a452cce2ea85cf03821a643488b05a1a626b64d68d95040636024c7c3af0242263c9ea4afb87a22212188d2110621286e2cd8744861b1be4635936a81db0c34183838c80b301c4671400781da016400346698cd2068a4f8c7350aa519fe2e8867e8f8b13ec23487c48ca702842498652909b15f4367884d135127861db935293b70d443844995801a00240b347d782121f5a22fc03508bd0c9619294dc844300ec11047d5932a1f5200fc3c7003d174e2c685d2851f0ec414749bf84660fe24d8c5f12bf507462f781d0848b0e0c122464f91e62bea24cc4990c9d19ce33992a8935b009c6b649a1804e34324cfc0271ad5262e0138d68930b009c6b8497f864e4c4a4b8d547218109461e08250917f0ebc45f496186664c0a4a9c0272541250e1e2950c92670f1483d42cf804e0b3a491c31f1d3d09161c58244916b140c2934899855a05248d747899342509c3c4895713624cc44c2813f12a621ee193887a910b1c8cb384881827e21ee15291968cb7030c3ab43218cb21d749d340c3818621ec4ca8321283e4e9a190c0c30cb60c844c5887b132a19643e1c99109d60f443e1432190f626540618899036e0f441e794011286248c4b08391064245744f087ca90f7196c06187898f1206dca0e47c3923652144c840c3818626541e887c3110a21ec0d8889e90f7030c36585d9076e173c4ca83cf0e0e22143e188810baa1a641e9893310f622d43488fc92d0e559c1af4933836222123e1c88507a6030c1db89950f860f44a56829c910b030c4ca83b712e21d4c442940320a21f0c499897f0da617542e785d926620f444a987070d3221c4822488592e21d4c06189950baa173c2ec8885079e0f444a987070d3221c437d83331f920d7cab4829c92e3030c32d899507a259da3e1c5c70bb2500c3e148b387624a0a438c9910d22246a32dc723137d030e2d180c30b221c8c0e181c5037e16d43a98871076a09b41c686590cb60ee40d69587132121c63a980c30e460a741e890d3071e0ec4b2989b10b4626b44388991110a22ec47e868f212608ac05689530df63b12438c1ad10e2424c0a889311165030e391800f0386071400e80c1133e030c1da875313b6132c235838d07a20f3c4d689f112e222124f8c9f1035a236450ac6312bc1276e4cf800f003a030c06086790b22276c2d9856b0b5a43624edc5a3001e0074061849d0b65272e71382071c9923162c891888cb7196445d88d90cb64e6433c84cf118926864ab893291970d5c465488186860cb4440496982c65a4a498c339065a24c24abc1ad0cb5234e00e94aa919f0d2c4b448cb838a06fc50a48b58df62202459cc0d119d196e32d887107a626b2385c2071a1d196e46f870b116a0cb432d88cf072e3032421c4191d4d196e0a888df0e16210c469857d116622d44ab86c30d9a232c09485cf13b614ac32d818292af15f419683bb26f9210e46f85cf0b8e005c2ec85a11086160c2c389a111962314373812909fe4d6cadb910e9087168438588b5065a237c1dd85cf0b8e176445988430dca1c1c8f6484392ae210c46548b38e1622d419688df077622cc4e5937c934316842bb858311964d6c2e989a123c5285616f812919e91c2e46f81c1038a51cc998814f079e0d34469831d116615f438549f78dde163497e49f1835a22d244cc1b1036e22624f0d57f1245276e2e785d90e0e15424ebd06527dd23a62cf88e893a71bec4b549d188aa14aa4c4c98913e619944e049898cce198c4dd493d93121b3c49e49cb8d9e237a4e2c9490d9e27ca4dfc3cb0756434a4d9c9b31c6e05cc70849b382ee05c477a416b82d605b40b88ef282d738440b58e169363168c00b801d2492068c1e880d2934f26b44d38884935b06c40d488ba934f)) (q (ReplayFast.packedGroup 6 0x1dce45c83eb11f2243c2c8918909960efc47789df285e509c06583d10ee624a2487c5a311f2424c0d6887d11c225b4a0186fb26b2253a47ec3e707da4cd436a916291f306c445c88a0888b0f9c1f4807b088923d636783390b0e4df246fc03f00ce024a221c631088522e61df83e907d6133c45c9074918b478c8da85b88987130c1f588c5099613b446f89bd035a236c47a89f50faa0f4448c892891eb06b446d85a307d62464a61892912220f444a581a311cb164c1d990a9001e065a46fc4c3077e234a462c8e511be231492188e091df0efc475c3ed07d21be4473d59b26d5234e83a87ef11a52396472858d2311239646f84c3248621f446648df835a130a455c7c11155230e97f88b69153133c99247db8fb6200429c48a5a746199c404c85f0fce122a261c4c30abf168c45144c38abe230c40488a5138627d427284c2914b22a40c583a3114a168c37788a3136a12bc4e748a99152160c34b85a30dde2332439d48110e522a645487db0fda237a454c36d1152215c3f588df91a6236634b88da91531a5c2d186ef263e2332404c55f1186266440492431179202646183e707da0fac0c5858b10121f8446c897b09a222a246cc5a30b1e16ca469c3e907d61a3cb1e44af87ce0fac27284ae8b6f168c2c985b6915302bc242455f8d8a168c1f683e907d6264c34784db097e1db443590db210e41d4378895507720dcc37c87d50abe261c45e858502c622a2465c7ff0fe9230e26584ed0986230c362c7530d89230e1f483eb12f6264c34784bf0fda1db443588c30b1222f43ea83b920e9230e3f183e707d61f6c242818b01561b2c45e44c387ce0fa41f584c3133225ec461899289870fb41f483eb0986270c4de86970d1e231c25f818b0b164b42261c3e707d20faca4184c30196162405784850fc21fac26048c38b0e19843478483235a12fa261c69709861a3c46d44c387ce0fa41f586972906238446d80cb0b0e198426191ad090514fe1f683e90df214fa45fc68f09b64c9245dd5f711731a3c99648b1910e26049d088bc915b4ac424248ab90ce4daa454d1ed130122961f683eb0b062024aca48a38b1e42ea44fc2ef1ef122562c58587118d222633092a2895f1984257487d87ce0fb4366858322c651c243bc3e707d2113c22a8fd090eb0fb41f483eb0f8221d2287c6cd0b06143a43ac8010ee921c62d2935a8a2f0e948b945158a2a155c28b48459f8639b41048f8a8783156448c4275878209d23edc3eb07da1f023e2c5570eeb1be429b47738d2a4c92179c32d06660c9c52a40738b221d12029c5a30bf2068a015c6130bde00ac03980530eea1dcc5ca878f0d3e1f6c9569159039e47dc96a944b0b020e6411c82a505e61f1241ac39307a91fce2be87f290630edc8f748299ce23f241048f8e8f873fe429a8f268f4b1e9471b82051e791e9610182091c3d1e2679a820f1ed51dde02484128e97008c0998139016a1e9239fc0472c411c3e11e82908ddb0e0486b46e5a0ea136c879400f801e239a36cc00f11d51936007864c8d6f003c49f46b3801e23ba34dc00f12251a6600788448d2f003c49b4011801e0042133c00f04cd1a0e00788c28cfb003c45f467b801e22c21a9c00f06a5196e00788aa8bf3003c45145e3801e22522edc00f0d6d176600788888bab003c43e45cf801e21d20b0c00f02c1171e007883089df003c36c4315801e1dda172c00f106909f600785e284bb003c2ed4023801e008a10cc561034507ee1e2907c838b15a429641c38b26478a0e0d3571c360b920dfc2392af5030ea8f8f751e8e0814721401d8d06543c79c820d1ebd005ea38827d10ad003e06185c70bb200744f9800f132206dc0d681b113ce236444f9403266225244e286e712ca24c41dd882926fa27342c3920f024626ec295849d2399003e061801d13e606fc4f3800f11b206a42d1952d113e424c0a8896513ba4c144339065212e27141d288ca801f007406189f3037e279c00b83a90382227c1e590d30386523c007835519e9070e2e385d912921b9c4e2833f1b2e0f8c6fd41c1a60e03f4a379403139a25242c186cf263e21743fc90bd290227720dfc1af0366236444f83a9290251bc1e589dd139a434c27d856724aa429407e82191291005e061801d13e617542e785c70bb20e3c1d1839d074223644a4890f0532003ca6681b31196227a007c8f5291e27344f985c7001e005c2ec9403113e02441e5807921a61b943668d1e803b06fc061801d0baa173c0e281c1125a1a6434889970b8e17640db81b113da255c4529403076641443768757127a411a0e0c9970baa173c0e081c307a21a5c34795f7052221ac065876d130627043c38956838b06fc061801d132e0a8414e89151be6265c1df84db273257dc0db81b1131221bc4f68957114a07ec3e7940312620f5200ec1bf018617542e781c1003a27b40e288f904ba0a6c1e486970d1e06bc46f83a9166a2c1212ec0c3037e071447c83a7052a24b41e58b351665071606181bf003a27b414c83cb0b9e171c0e085d9038a06bc0d988df114a0ea44c7835b290251bca3990d30dda25344f1870f12d61c042fc401d8796030c0df801d052e24b414c8915047224b41e2869103820714a4180cb2af641dc435955b0e9625ac378834f062900760df80c30b9e003c2ec801d04ba237c0d488a52902) (q (ReplayFast.packedGroup 6 0x22f40cd88d1022223540d98872888704440db88d487df1a5499387ef099108661f483eb0981066e257819b112a0fb41f48219027e14e44018869029e230a10cc19b022223542bc88cd043222f42bd88c711b613ac44a853107ce0fb41f486f90a6e20143ef844311820ffc7ea8fe310ee276c0c342199176066e44a85150336086408889b90fb6167c088946f24aa20744e480fd01560fbc27289e88433225428a819b04324ff41f383ed01fa048c45689b5088b14443fb892e8433225428a819b07ce0fac271857b0d9602ac3c1419b84321fd4287819b11ce0f9c1f581b712f6138c2d5848d102a23fc3f183b327e212120cdc50f0fea08644738111137204444c68445139216640cd88090cce426c485480987ce0fac40496848337044405580b103360ecc485450f8fea0864473811107ce0facaa880ab116226e428784d10909143e088946f0a1e2722458c7f52aa251bc10c88e71162136492a856107d20fac26183cb034a04fc065942a916302ac1f383ed07d20fac4da84e3090a1f843ff8539027e130a3fac21911ce0f9c1f580fd0246048445887f50156236447089b509c61e0a470c8d911ce0f9c1f685110fee205447e85ab09c624e246cc111139226e426883ee9163048409181111162048c09088d901fa239c47081b7130123861f383ed0a221fdc40a93848feb048409182190fea23664da87c512711fd6090812302221fd4458c8b113911fd640e856109c604441e581a3027e23642798dba843304441f383ed07d2270c4f784e30af6238407e812313aa14441f787f5015602c43ff89170a720ecc09f81b7033208644cc48e1822227bc475955111c123ae08889ef0af6138c1f383ed07d20fac05584850fc21ffc29c813f036e130c4cc48e7822215f42c389b89197178c0cf48ad822222b44e48581137122c63e28944914b0f9c1f588a48fcb199c245850f8fca1fe428748ad8af215ec4da4515912a1454458946f115a2384456857d095d039ea37811107ce0fa48288195241e0dec1bc80b72942178c011819f00da01843ac8fd31c9e12740738ff2916322b42ce88b10f0e065448281b71302495440e8113016e178c4509425124122c645688cb0afa16741f383ed07d20fac93f8195036e1f1445889349197275446588e1836e2662465c1950af216741f383ed07d20fac458d255103a03f405b85110bc613643fa92530fd6032c26048ad822227bc088927f128a1f144e4946f0fb522861e885d5033d1f162c188fc8a2b2254456946f0b3a42949fe80fd0a2a12bc475857907860f14450451582220f9c1f489c9128a1b4c25787c511961452456c1110fb622540b488ef116215e425748a192b6176c4904895912a044444d88a109b21be434788ac917714c445d47838f0616aa10cc3cb04311e0e3c1848491a70f2c1d493a724de4d7c903829b071a03c42ea489583661dd2441c6f9122121f63ad812e8eeb0fb41f4887d10d2200c3ba487d8df2044486d89e88fb723bc4c6469987520f2c34c4773876e167c25388e9009249cc20a85fb13c114fe2fc946c89870f2c10c9254888b044443e898c87df0f9c1f683eb07dd044629f81110986062c2c284452a5a04fc3ed44c382221dcc26188c1088a0fac4419483100a032c3b694e8910711141f683e9112a14e243ac0cb29050446088888311a21dce34b8444895f21d41b988ea888b04443b983ed07d2261c2228887266225541e1870111cd11163b984c312e6234c40287df095e1112469c1110ee6261c1f683e90a7204fc0a185a311a522b61f683e907d612fca1485368a7f22b44708111290654b434b80cb027e234429f88050eda044446884c311820faca7448e1915a04443b983ed07d226044c388bd0df214dc3ff8849291e24d447083b907861f544aa899926621b3c4438911867e1c72470c773022223ac4c348d98b0e1f6a469c8f712a922b63b983ed07d2220c37c88ad0a6e200c43490db13251c663188718915b220c0c5952d027e1f6c2c585772906032c2d184c307da0fac8c488b7099650b44d748838222220c998895d125a277a441c1111105225609f952c910706a444943ef8b0212141f7851088870f9c1f484428a1f0f9c1f6850e895f1dcc26184d512e5120e237825c8223220c26185a10222164c9b84111910616843b984c307ce0fb41f58895022222f44b9897b0316137c05788ac8223168444188b7022206a448884832902229a241c4af29022232088c5a11106225426188c1118e236c08886590cc24f3c470411189be0f9c1f584830fc620e408848b78b221d4c2da48958aee16d43b988950ea622f42c4897a912b225447085891385220e46c89290ee6234ca1b9481125a22dc0d4888291a722f40d48887284e0ee446949298b42163c2d988d909961a5c494492d8786234a494c773286e25542618a1512e523663b9899311b224460d4948111411f6e1f683e90fb51dce3b981b11222228245dc8ef11a11dce45d84c30ee6267448dc5a300a3163c02885b2922b171c01184090a4d22ee26988ba922707bc2ba48bb87d20fac45d4911898626ac26a83eb0b46424c4b3891912520f444a594270196277ca7487ef2609243e21184250b7e002420848f98a9a22e631182e88ee7168c3b984c325021bba3b9c7731172273a35bc3b3215202d40cb80bb0d6d) (ReplayFast.packedGroup 6 0x2ca434893310eae1c248819108909f11140738c0b198e1a449988c7b0eae1c248c845118eae181c22244e191ea2f4a222c2490a220f4c22281af09c2213a43ec1270309213e14a8b291586201634788048f8b1b3c3668c6289c3039c28883d3088a2364a3783c9052a1f8ca9384e106e20f0c3e2451190fa06dc28845cf914215a4089924c8a2314442e780e68a23213c44981ad164e1444614484f836e224a3d0c3b30f411f8e1d488e689c31384a618cef114a561a270cbdf17a61a3c27045cf998a15f40d78b0309b2173c5df94c3196a065493f8c4713521fcc4308c7b0fe2053c9da88a1197a0ab4a5045cf8b9e426c4708c46888b224c22282488f9342cc8e9884e897755dc67f4445835e11141e58ad70afa039c594875520e64f7c3e48866888b1f8c073946f088a1674416819524fe495405b81130bc602f4929806109b212ec610891f17dd12ee25d8351030d12eea1284ba888b0ea4a37844511cf424c4609430888b11145e984e3097511161d084450cce414c610915b17fd11166728445191912ee5ec84bb17652396a5188e386b60a6a46dc0bd10591f8e3c387e309e61d5434e86212039224e60588db1125238648f8cbc91b733140d78b0310ff21fc60548d98b3a20b40ca9255016e044c2f188a091ab1bec5d948d1a52a12c2466c2152b8d231e37d959891871bec64648c18ac252d245ec8bd016202bc56148bd97a602b458b48bb89d653ea452c6610cc62f4a3edc11f01765542073c7db01ce229454a48b18196252a452c1b1199206a434b8b2a8ed3025c70c40e78fb6039c3b488a5150606b45058787146e5094525894b0196471454948a5835a282ca618a370d6e20be13b8a4a8d6f164c35b480b905e202a073c1b10ed1001e07380068d93039c364476781ce1d9a405c0e71015207e073881e8b7b039c2de476581ce1d92446c0cb027e49223b4c7db0ed229c44468a930d2e282c14a90ef146d22363b487db14e2292c54988a5111a282c2d183c50d2222c48ef8a8b2636560c42b48b194f218c437248a594962a0ca4180cb114d223613b8a830f0e509451b4769911a22940d487db11621f6c2c78b290b46520ca9680cb09b61a3c3b48ac3052a0e9c26d806907962b5ca5594df290a02940518c150cb2466c25880270532145c94a48b196522c5c456d48301961a3c2348983117e1fb41b394ec914f1a4433084e522821aac1b5836720e1229644681a91605226e2298524912b02ac82a488d8fb6223434b8cc70d2e252c2d183d103462394aef8bbe911b1f6c34b8c0b0d2e2234449d425177d22461d78052911b1a5c43fc78704ee32d23edc7db10fe221e54881b1198921fe3ed8877836606dc53848738f0e32d2404c5d52b791f6e3ed82488a2320243c38ced04ef144413b4809a84a2f723f2ca9103522c9a3edc7e50fb606cc549868f052a28dc402c3a123811fee4168819232602dc2fc88a08feb52cc38247e58fb606cc52583c5035e282c26c8a930d225214270866315061e1c51b47e389d6138c67747df97be509461547db83662a523e4d06513522b9a3e2cbb31876323464986d527511e0e37d832d27f11dd614383188dbf0a9cae945398d3a3f2229bc0cb027e494a28ac33103ca07e47b9450f854e38b20fcd3dd03f201bc92944c987a2252c0d181470ba9014e2c992dd032e01041e78053013a46da257d3fd001e1b2a245c7c90dbd121634a84cd26551116987931e82234ff408986cb287e228405b85e281cf039c0d7811087db090c2fc411182220fb44c681ad01cd110e37d909887db044407383ed0352226a1f6c1110eea0fb21f7c7ef21b50fb6a4089d887d70f2c2d284af0a3d069e2d28161034d0fa624e8772817b02dc05e802287cf17cc2f889e08237046c9fe4219a0a20de4a13412d813a060ca7880390045046e2d284ff023604b410c944102c2008c20f88708433169427f8599034206944718161070a48820cdc23903f5039e0cd844307d20fb407381b307ce15f42d281b7110e0f2c28f86992a8e032c44887c510fe176444684e30b56204c3f5821887cf5204a13837920a206dc2be83e707d626043e2893527aa49fc05583ef0f0625ea1f7c4e312f5039e07389b7090a25043e289c707de15f484d8445241d121607389b7291e271c2be83e707d6122c26685ab102a1f8c3fb84850992143a245c1b7130d111605588a5120d039e07383ef8366224a073c72924fe25043e280e7138d0fb60cd83ed088a0fbc44944458886111426083ed07d206cc453444587d206dc1f6888707df06cc1f443ed87de0fa4221819b07ce0fb424589e527fa4e8407e89c70af21112245c3eb0916047c089948102a2228448e84d91231122e9fe948113310fbe0db83e98886066c08883e907d62764245889b284e50bc1e880cb07de2492288c76d10d64c9a245c11107ce0fac28889ef036226341d485151216169428f83cb0d32068c4e485830916065caa8859d01561f944dc448b8b0604441f383eb01fa003c287882d0ff626e43f386670162122a28ac1110362263428889ef0222169428f83cb0d32068c4e4815b0f0e239c08889b907d623f44a2812b0baa249426889188a23044426081b11319143e1f383ed0b061442264c0ab277113062d2851f07961b2c9fe84af801e068a246c50702b6046492844438886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a748058025090e0f2c2cf9255103a0bfc3db80152cea1c8ca6f869d0c421a5c40783ab09ea128424e842d13c250ec166838d053608dc1008087105e032c0ce806d00d600ac25d8c28805706cc6e98fdf1cc63e147938ff900563d62417cee501b6398a3dbc0bd01de54fa17fc80f004a1c8c2cf84870796207434b83ab106252dc9aa95ef24a6027c0b3838d0a2e03b417f87b7052e0a44ae687c721f6457c408ce19170e06cc51047b78f6e06cc6768bdd0f5a30a2407c4870d2e1e1c2798697052a1f7c310869d20151f7e26c84db19fd1d9e8818ec8890f121c40887df26621d9c2d1880f114620bc0d68b2915ee206c586482f90221f7c24385a30ece203c4519331198e31ec655881b89b62852407c7df101e06b45948ac328162c5a408c025090e1d9c368829c8ecf121c2d187670fbe4cc440881ad16522bdc1dd84db1036228c50a8b0c90372ca458b846904ee22fc4588ad690234cc42d18cc718f6136c40788a3142a32aa407ccc709b64cc463d8cb508d20f0c45f89190196252c60547df8fbe06b40d88a0a8fbf2c0c0d48a708ecf009424387870d9602d43b381b1295a4d7c36893fd0b46164439187350f6e214c0898475229e15d49d085088f6f20bc54147678da221fa38dc4ed07fe1172368c3d10fa913f619884fc8b7b1d9c5ee4487804a1edc2de8cc519fe121c3688bdd0e3604443b3d42518511c6e67688bb27351b463c3844519da09dc61446c78176008a2dec7b7004a06dc0d78cc7160613ac4278c0b088a04442de8bbf196a21ac347866521d116f62ed87de89fb18cc9b186d10e3503fe07f87670b7a1b1c27e86f7101d1f9e34991ca8d7b1af407b85088fbf421c63d47c58cee19c412e47b790ee221a38cc1b314e11abe34989828cd31bec63d45118df63272270c6fb16b9121e0db81ad164d11161e8823d07661e8407388a10baa178caa781a481cf051c0898668804b1114012848717c2039c68185a32662327c1e184db2bc2561c318866519ba228c67843f189c60fc2222c0251a02138401280e7090e2f846808d03284a30b4275844511b233c43f1868f0cca327c1e190f0890f144414a80251a06039c2438511185a54b49988299027e327c5c5955b0df61a2e0f283312a2e21a2288c0251992121c28881ad0d6e2caa288c025199230b428881ad165514463c3827719e1121e0128d01090e1e1c270c1af165511160128444890f00942228295004a33c413b8c2c888b34040db8cc88887170c92341918b1e16b42768912804b039c27084452a5a110ca4180cf0bc64cc43f383a30b16009414a8487193a2f7c97f80ad10ce1e14832819126364fb407e8cf90d861442243c0e7088a13843f38443004a163ca9685a3052a520c06785e3028e204426d8487293e24542e384090a220144361909710be20f4065829707c61a2c0c4863500721abc32c94e4890f111422184e101ce168c01288a309b61f9ca9692db052a0f241159483019e0a5c1408647090d1a2e8e28b38890f168c45181ef0b1e54b42f181472906032c998947f00a246241f083e3071a121c3e282af212e1afc42e885f0aea1dac3bd848f252603a405688d50e31121e06582a9024a123c0c49293007a0704361909710be1dec07480ad031e23543188f10804b039c22284e10fce110ca969483019e178c0129331079206340b4822b0f6e031c3408895031a22f4065826f074622949518ec3205a217c1f1828b050e230c3bd8e991d7e3a44a4684e5090e03a4345843f21051ede27082950887111440d87e701ce168c99884430fbe014431084db21d628545d9444381ce1114270881b0b46228c0f7952d027e4cc4a4183cb0fce0e9c14c88ef11d61f1484b88570f6e231c6158c9d18da0f1422148eba662168c2c794ab014a028cb338574918f1f1484b885710be418c3db883d11d62ffc5f788c721cd23ae34888eb2ab6432c2748c8491df0a642d188a30b1e520c1e5835711de4254ad394ee91df0e9c1e594ab014a028c154838c91d72dfc5ae931b21c6556a40dc4e1088a039c1e59483266208ac40d8c2b19de327482986fb17be0a649ee8b89066207947c988e787c63dca40dc44509c20f2c073822b2662206c34088a5205a231cab588c29037111427080e70fce520c065933107460a6440d8621233a306464688c311270794a91481b9686229c5bb47e7888a13843f386972906032c59491c5052a2b0a3f3c44501ce138434b948326622b5c59480cb15ee1a44881955b10d221ac3dc907704a206fc55682991585161e4498ad689c3161c0d684e08a23102429544e18b0e039c222851109c20e5c2d183d1266206940d183bf019e178c0ca878315ed161e07384450a22161c3f38b030b460f4499881a5034631ec06785e325fe219c8329097218e4c6c3618c47103632f23f3c587088a14443c38bbf0fce331a2c3ccb50b0e2c0c4708cc68b0f32d407384450b0e331a44acbdf298633ba3f3c8b12389161ea018c47073a164c2c38661279a217c3f394c3292622545df44e1a66213846778b17191a500c35b83bb18b6229485544e1a662530c27083bb15ee1adc5d944e1872e4cc42708b2915ee4f3419690c489c3500c35b84e1174d23861d1858b0cc253049e6489384ee2c5a439c37929bd213ea12827710e62efa288c44501ce144442781ad15ae) (ReplayFast.packedGroup 6 0x25b628f80cb090925ae3478a4e91fb0e8c47e48df91be11d24b3c6610cca28f246fc655071912161e2848485b30f0c9f942c985b20b2228bc3c70a2d112e22588de919f018493145eb879a233a22fc5eb08bd2596199966885bb05a416e495d819607ea1dec3bd07762fea4adc4d7160d255e2bd857919d125562bf857b15a5253e64093a3175d25364fe8a511112293a4a4d5f715b525160818c44928305840d148e9836e23a249fc16103411d3e1e286950d0e1d3a474c12b036629b452187ad145d11ce1968a4083c311cc9d5404383c2011c02188e8927b18642a54939a2fa409249bc9071216024249ad1bb2879245e48b855092630fcc736492f82fa05ec02685bc925b0b2c3754929a86a190220ec41d0c2e1542492c56123e12486231845d0bea457a324c5c30c912476a728fc6922f1414383491189fe242c4838092921700fc01d8526920f018c033935a920b0624939846091df3d4c3d2c7a51c6a08147b447a5841e53e23c4c8ef0f4a1e2242dc03f27852116422885b1c8608347ba48ff9ea623fc10882031efd23fe7d482071ed123f61ce8aea91f316fc93848f58afa15ec54448ef8f4a38aa054c23f0151096e01383a704b64b2a475c59712f9213e311861708c51b8e371884e91b313fc2a5807123d90b5616a948a91ab18642a848d389d65212468c4eb09c62c6a33dc59b0cf523362be857f1611231e2bf85791601230e0a885a511f24782452c23d15f5204601f918e82ab204405c8022829705540a588a48ce319c495c89e085e7029423a416582ca0bcc461416585e6231a0aec16502ba008a463c3430672294a461ca5f067e30d245dd1d1189a1b3462248b189d6138c65c48a786662d5a452c6c70d95225615785cb03fd221e2b1929c90ff16fc30b841508c10c76153831c902320440114877a6d2234242dc8cd1089144e36685128593009c1644853877e0f14a4b480f816a203a427c4071f8d204636e9228901f02ec0b045bd82aa16f2363c0b50d8d1f9623a85d10b921c1a3efc75d25ad1d2e1c195470db9056e2d283d1034a068c0ad85d484a31bec12845bd8296008a2aac333267104b601186d9281d04ae2d294370b7a0ecc3c3812d07a208f40d281a3019e12bc0b080bb0256064c82a80470ace09b41c692e525a504b62de812d0b4a13041e581a302b6147ca4085a70e961f7c2aa474b8796551c1d980d329be002c3a595508fbf16941e581a302b6551c09586dd29be2074aa8856705a115563aa94a289330f0c9bd43f584ee2a22054c0b50152159482a412d8b7a06dc09681b30f0e29b413b8a4287e309dc53641d380da008a096d42f0196509c1c081510b7a0864a1b85a5036e0fc409683f5285e50dc10c85a50b4e074c3ac86cb0f5246920e9c7870932074a1fad42707021e84a17815104320ecca1b85a50aa90fc60db85a707ea1d741ac878709320c7c0db83f10df64bfc434886d0ed61fc43ef91d10e391f7e6218c450f6f138c9da43f587ea169c3db41d38dd2074c1f8cc7718f230d464084e3123d074e0e992ff18860fc462247b78f0e1d7424c86e90f6e1f7c0e9d1d103a51f7e5fb8c7f18ee229c64047b79886312c62688a717d115561ae848d2802429409093d50ac602d4011806d0aaa567413182e6825b1234090812d27a912662cf86cb274e4b5c24c867726510fd61d983f48b7b16f41e894270b4e0a5489e45bd8b7a0a640db918b035e50dc577942f0196509c1dc81510b4a4bfc43687f1160e06bc0db84eb276a2c049ad841710b51a2e97991ec8cff1a5471293268b7b16f48c5942f01963ebca1b81b7035e2bbc56782758df64bfc198886910d61ee483b8ca306ea09d22ded4370b4a52041e581a3027e06bc0d9919913fa280437d868b25fd13f671290728977009424387530cfe12ec67f84fd0fca326c1a89431029e1f7c2de8287052e0c643db8b868fcb33fc2de8297170e1f7c88344fd890e00943a984bb00561f9225dc67f004a121c01584bb035e2b0c59484eb09fa0d44a18814f284a2b5c14b8287155a0c643dbc633233d13f659484eb07562bdc88192ff10d221ac436876b107a1fc49da8b1f0b2e509456b829709fa2ab225dc02b097519fe2438295004a121c3a9802b0cfe33fc6148691078a0a64aa68b868cff0a640d78b2915ae2ab4348907309d643da25dc1af0366282a250d4b7013e0bfe1c68139a8364b4c4f085c30cfd044600a8009027100ae012859f090e0eac34b83cb24aa2074a1f87df0056414407382ff022211142ed8297114257bc27987730e1205ec0bc94330c8e449217fc02b090e1a5c012859f079649543ef881d0c421a7417f8013013a02dca9f84f302f2204217fc025090e50fc015880f07960eac07385e300464d8414d402b804a121ca1f859f103a49541e583ab0e460bfc05b802b24de0f94aff88d306c217e4929402b890e1a5c01287230b3e0f2c92a943f103a0bfc05b880f075600aca479193062a12ec2ea88a12846018c3db84a090233b7406d8e568f6f43f4969828307191286250882e897716f40d98a37284a292a015c4870d2e00942cf881d05fe02dc3919255287e12841d5802b0976008c2ea88a1052e018c037882f07c643ec8af928d102112ee1e580ef01e303c49059252894312840d9868f19fd12863478a928057121c34b87df0c42)) (q (ReplayFast.packedGroup 6 0x20561989376898b136406684c48cd3028c011465f8df219a21f8c3f1036e06bc40a865e8fd31fc43f4905d0b5520561e593df290212ec1e0d52b10da1fc426c83c10b551bce1e590a50ac2538a32fc6f30b4e20540958b032a5621b43f8892b1042197c580492b960654ac43687f1161215f449546f3a80249fc6e683c50bb204ac24384d90df21bca2ecc121290e1584849940124fe4f546e684d90ffe50bc24385d90b552056a128aba8bb3204c40a906320ca4c144a78c7687e306bc0db81b313c60fc42ec8a0f11a641cc275865910da579c3f893b5141117662d384c109b21a742ec84f30d2a402a2ecc02b0bb2273c38486950565278e1f881b30b4e2084537857913d24c9a474c33327050fc647481b314060fc43c39425145d23d607e847a91d30e940d988f511d204ac4e4942513f523d601289eb13c623d434a84d90979278ea4780250f0e509426c8a3513c617124f5c025078a28449b5857d13d321b43f8892a93cf272447449cf87960d2472e94229393167492a83eb03311b061aa928e81ef1b0408e80f72435271e40988370b56432c9e445118df2144248ac1590d8120863ae88208fff1d0c8d147cd82424f54a4380bb016a15842f181a12c1e06023dfca650e022a4238ec6cf0e3a212442587ff20ca2d9a1ccc2a507321f343df87b12cb11f2e2ca89148f7f1f2c3e687bf20ca56ea160d3350daa042416044ad867e0afa0a4c1492c85120e256912b080e120a4e1c37b24b103ee1bd80fa938338ec0b88ef684132704104820b042a38ba104cf89041239aa4e0cfbb1c7608347b749bda8fa39424ddc0ef22dd04ce0048132937308e449949898cb64ff24b9c6fb078625cc433930a92cf0ab408b936e927f169449f494d8be6513a481c20d1c7922b61a482a723421904a278617003d1f5e4bf874c8edf1a3c0cd430d8c660c3233dc3692191162600a80092111041e3eb876f0b1103fe08380fe8ceb19d433d4043876e167c9d880429153230ca17488d8df24c4ca954859a86a47ea41dc469282d13ee27d930d2d29094634882512ab520d61df90de8ee31cd4ac74589873655d21dcc39b0e5a1b4c3b84115822a04940114329939e0ca4a4180cb0b1250dc1dc8a8714c620d454491c514660a5414c8a4704ea28721dcc589106a1a5ca1b8859107622b414a83b8907720ec4dd4859a906032ca1b8a9b132229a241dd647129a4c3c52048358b4222da3f7c13f0f5b1be485c8859263d162636280250b122a1c5448697140e0e8c1e585a3290654b4aa380cb0df2473c34791c521b6418451988670cb20e9c83282952336431ca55802714b2028c9418c148b131b142c48a9b13860ee22c4c6c5115a520c06589d91372436c3f789828a2743fc51344cf8df2501485c448989f61b3437c90972a5a215c09f90a088e71be480f43bd89f6144a19ac90326d50ca64e78329066a2a1c53681ad140e1adc1d98053148e0ef417c8a62866b273c19a8a7504ee1a3c521894b01962704b2583c30eda297c43594372286121a19ac9cf06520cd40d689bd141d0cd613b848907a20f3c34e89c7066a2724520847321521a3c06586612492294440784870a621bf43848fc92ad20d7a17cc32d2ab621bc3e7886b20ee21a43dc86fb22ba0dac1b4957b111a0be2244c4cf236d0cd61df84690d1e22a2194c9cf066a0ca454383b9a98628ea194c335065228bc4c48a6c86530cd419493a514650ca61948335866a2a1c53a8a3b153606b450786d10f5a293a19ac33514da28cc54481ad140e1b443ea8a4707720f3cac1883514c50cd619a8a7712ce502219ac83b145e199405883350f5a290a19ac4e50da2252c50180cb08d21a3c2c48335091120ee14e894b099f133c06583bf107520d63e5832d10692796384901a93131ca44c445818b0222aa4a0c5a51281273e542882b13ca09dc4e7425190d641dc43487b904a1279654b8a851472199427280b10d1e561c355837106ce43924f1c6f9146d277e37c8a4a93bb1be450549d98df22a524eac58d0a51274e1be8243296d22ae27d88aa939f0a545264677876a19dc2f98744939b280c537810914a92726a048a4286570cac19e91d888e711cc52149c7948606b44fe49c5816202bc4fd49c3852a26ea4e0c469115126f635b89bb84ee293a4dcc68f1535213637e884c89cf198c13991d309cd26be4d790da936f165c37095f4936b135c3a749afa7ca21b24d5c68f097911f61d2847c93530d2493c49a78486261a1f6c3ed25051f0634786868a670ddc88644bf82861bf429d43739026205483187eb08d21a3c86d9075097e14cc1b987c0933b1c042e24999a87e469c9fe498f931e23a40d981b714d923a64c788e903662a1c4cc812b146613042758a8904e6198c42f8297107a4d8c50e49998366263c4c949978c660a5c5544993835e281a4c7c1b30b4a23a41e881a50196264ca1b815b08d206bca618997287e2a6c4c78a68932f283c4c78a00932750dc0958a3b145a2646234898f878622fa4c6c1b7145d2626a618a76930f0f348b94981a5de26a2474c8e9130206cc523498191d204ac0d99425146525b62bd933a91d323a44b68981098206cc4c2c1af13f926064b6812b03662944a618a2892fb06bc4ff496d92da23a24bdc1af14211a1e3438748899b13342a749798cca4c524b9c3c513d5) (ReplayFast.packedGroup 6 0x1c8c9fe859f0bb60edca5b824305fd0cee0da85cf0c3a0fc42d4833b00565204a1b85a70eb2035c37484cd266a1b544308df90fe206dc3db83c0899b15e40db84cc8b5306d42e78831285e00ac9fe80fd0b5218760da866b0cf915de0a785772861173e0da80e707e2173c3429481036e1872342c1b50cfb0cec015461d89b215e448f874f1821173e0da80e70b9e00aca40829c8b9f4ff407e80e70b530fc426c80fb8af216a2073c19501ce051c40485e281cf0f4445081a30226039c2b480fa8b5316a42d545cda126053c2e745a9a44a1cc22bfc33d269115de1a8877489332aeca128ace878331dc5dd8973180d06d60da857f0af216a44c99481163e27d424c83c10f991266a408b1f0df20a5c87f87e2836b06bc0da447d89d62cc20dac1b513262c8c275948113562c7a0dac1b5290211f425d802516520eac27592d90a9e2bda23ec1b5142a13640a783512862035c23e87432cca04ec0c2447d86a2053ca18828706321bc42e243af8fe60eba0dac33b090e19ac0da4403836e2b7a1d7c1b71611095e193884c820f0a941938106836b06d44ad874f159d06d61f883bf036a503443741b5a64e25220d3c2a50646465a06bc4030afe15e42bd849901ae06cc503948f1501035e158849907e2100c2d4857f0afa069ca4781b5052e06cc8cc8a1113f6579c32c8a0f26c61a3c9bd883910820dc41b3896f0fd2035c12b41b5834e523c24c84030afe15f41d78a03036a2c221d7c1a70b4e20820d3c499080615dc2e683af032e187433e82b107e20464a1088a1139e069ca8c802b01a211f22e6c5790afe06cc504449985620fc42018577214a15ec2bf85cd220a3f2caf3828f0cb22bcc24c8b1a8b9b169c34285cd06ae0a5c5258a408b9b100c2bb90a5036e1732342c4030aee42940db85a90af215fc7b688c70e460ec4342829725062aac4fa910715e917362d388211199100e201895f0c3a263c24381b309b2462ca4781b70b9a29ba30ed18b291e0ac41f8867d034e0344a118487036e06cc52f899d14dd0e7e332861d073d264e0d781b716010496092808b0311257e4af90a50ac2500420182b107e20f44a139093090e1c242d387592cfd261e01c8e1892bf0ac41f886df08060ac41f883d1284e121c201895f0ee101160d180451465257e4f493048ee306dc75846df869a1b7a201c40314a60e944f3802b05620fc42d387710eaa29245134771874a279c01582b107e20a5cae6872327fa50fc08c88a10baa0fb423ec70908f91cde1f1878888fb1be473380db1dd1100e52982b107e20f2414b83a50b4e29a41538349149211f43b88723134e261c51085f9050228a4b0081a50e6e15ac4af84b108064dfa4afc5a70366257c4c984f3138a3aa2534c1b309b2153c0d78a00933b13644ce4a63874241a2529c357074a0ac41e583f1284e555425d86df14a6295627589aa942b2854529c1af0c9e13642a74a4b82521b84a6c44cd9902133465d4a4987921d5423e4a4186ae0e9414b875527d528fe15394789263023c0c343f387e624c472143f387e6584c7a343f3841e0fcc7af4153854e054c4d381148fc706bc5554797819e03443f142db85b648da386c1a504861c32239c70908e51a1614b83d127be0d5c1d2838704860a043b8819f034a05342f1856b022a580416f928f0f2d189690895150c4a15420f3c055040a42040f346758b7e170433a467d8b3a1a1433e492589ea249251bc4371fe928ce0cf81a3237e4dfa022d37f008a2492467c8cf2b9d28a61c3837d2be5289e29887092cfd02460328090908b211494c80c294430a9c1d291130fb914d680f8f230a6a3fca31dc63b0c7a097248bc9170a99123627f95d8834f0f4424694210baa56f40d34a038afa15fc50849c7a0c6271a4fac57f0af22c8a4b6c96d10d91f8e08a81888f9b15fc2bc8ad48f83119c15446f38afa15e461345d98d1e1aaa1f8c1b707e21f8c2ec86f3035e2b2a379c1b707e21f8c2ec8be929022fbc37c946f17da2fcc27585c48bb3280c2ec81af07964f7ca4084bb0de6255456984e30df21f0456d45d99406301c271857b0bb2153c5fb834d0f9a27d22ecc1af0bb22b3a501ca0307964f7c2d38755035e2882334d6650cd128861e593df290212ec93f8adb09d61be43e0857915aa5294568863121e9280e93f89f5835e2b3a3f1c3f1140627d41f887e2930b15ec27189aa8fc706cc4c283a513ce00ac4ef87e2942b13ac2e64a03836628fa3f1d48f0fc629224fac3f1036e06cc52147e389b217123edc5cb2c311a1e5d58c5f274631ca1f8c3f10fc61a1c3ed81b713ea0a641e286f90e9a21ac0d7883d15d62a8427593d88fb704ac0d78ae68d0f1a1c3f181b707e227d40548787019613643ed869120e627fe3f4886c8fb709dc62f40a98fb602a42f1925293eb27d40d78ade93eb1e1c13b8c4293df2adc575880515d91f8e4f787e313e9239635f82ae8fc70fc434383cb0b4e0ea447287550e464ff42cf943f0d960a6c4ff87e3094127fe1e586870752039c05b80bd0bc64d824fac3f1035e509455b49f3815e02b45d149ef87e206dc4f5d42517411a1e1f889eb125604ac01581b314ba1e1c37c84eb0d2229642bd868693d70fc40d989ea93db1b3457249eba84a28aa4f1d1a7022254fa4bec7432a3914fe29f894faa62494a495c1b312f9))) (q (q (ReplayFast.packedGroup 6 0x45e43e81168dff1bfc424473187521fea38cc29500651c3626c8c11123e3022379c68f181d1b96191888087e752041f946d7879616741d4882d24aa20644f144ad8da612b2358c64f035a31fa342c1b314ed0df61be92288cfb1e1c019466f931e04ac019461d8c662a7a2e6d437004916a637c91028b2b273429b89448af3109496d806d033d14de0808105160114d62b081988a1b14c428645338aae21a443688030fd214dc29d450f8366473c3a7450d93be26ba271c75d06be059437c95ea89c322745084485981e121465c44ab82a2060a24cc6f909c1122e60484851965054e1a6815283cf00a40f34473931e1c62160c39b058110261d288ac877b160c1de42fd879e0bf2201c5852ab10fce1d489e6875f0ea44e4437b87e22fc207cc0f911c90cee298895085ff188c43f42fd869a143a12bc68f0dc9071636c907f004506d64b1902c832b065441680b7025904367bb8fdb241a3c6a079cfdd1e12143481540eb867a07243198f4325c23efa068c66709164e8a064c0f3027503160a796168067031401980c901a251bca4080c7004a12ec45e83ab25b21c240d7876681a303140198487043206bc0db866b0931032601980c501ae03241e59481004a12ec1d5810d052e03ac92981a301a2033c2b485c70f9656dc0c1800d29dd03ae2ca83ab0e821b5caaa92d90796051c0bd833b055e002c23985cd03490326062803301ae169c243942f0192011427f85a502a21534461806d01a656b4238809d20b6598a064c4ff0b4a05442a683d1228a230c03680cf06f5011627f85a502a215348f686230e46447c237827d2b5a3f1c46182fd01920de450d4033818a169c0198045274251bc340875b09e603ac0da81b7178506d634080eb036a138c80c81b70cce333a0dac1b7197103ae2759019036e03ac5dd8661178903ae27590190cca13ac80c81b70cc632ea022c1af006613642d384f3018e011458d91111d5101160228985157d011607580450df2509487a899715a503ae0db8aff15762c1c022c66501621a3c75585331d5900ce062803328de039c14e4033835e03ac1e58033018a16542d384d9008a534c0da814f28620d443a191bf053606140c3808f046613d42558523039906d655c94251599011601980c5036a053c849943112ce15a402241b589b2193c37c90f50c660a5c55140eb8066031406b84030ee2053c849943112ce15a40e2804581a2033c3e54033835e031406b85a7006603ac1e58257036a416c17f92530346011406880cf0ad213d41bdc5c72b6d0bfe01980d701d60f2c12b81b506f6169c3aa80c5028e0ebca0c85d5034a15a420495b702f205ec14b82ff07e6253442244098b4e13d426c9010875f051c0a680d720b60f2c2d380c50b2a14c40938409075e069482b856f0a02539425486e72c2200e427a85bf243e1182239c28110f20e321d7c00b0b51095e1bd82a501ae14c417580eb0b4e1d54384810d04ae1bf41c78add16622b246fe86b0836b035c29882eb006603ac2d387550e1203140da925301a2033c2e3949909ea136446e8534836b00cc1bd80d70a620bac07583cb0b4e1d5438480c5028e06d42ea81a50ad20ebc14b82ff06461bf47e743af82f6486a1bdc0d713dd06d606285310b4e049ca4c84f509b211ca075c3af080500ce17580c501ae169c39181b50d860dec1e583ab0066534c08687352cc64efca9f814701d61aec9e585e2821b238c1f240eb8796002c2e694aa8067035c29882eb036a1b0c1bd83ab0af21c041e580c50e12165428581690b4e09bc14b93b30c3a494c0d180d1019e15a42b585c70f96003407580c12cc619bc39a827d1e5a3d9478c8605050e0514019810d1f261df434f81eb0392081c26c95e1158d187606b82eb036a1b0c1bd83ab07961c8c062814706761aec005838d0b9a0a040d245cd828e05342d4c5690f9515e61f884d915d60a5caf0863315410dee201870112fe4c120dac53105d61c24062859501ae0dec1f881b5038a0f2c1d5870103461d142b48578838b531424c41b586f61c8c17585310e12165409f81b507960eac3a281c50bc61c042d485692c4640cc0d245a98b2a15e6292849b09b2403a0e2c5950016049c20481c529550dee2ca85a707a215e40d1819f0ad2034406785c7293214b420485d529420dec3a0875d052e53bc1f181808af30f4439182eb027e05340a381b507560a5c2bc85d50bc6090c1c688952c7115e61e88595024e102429685692c46133690581a4836b06d420141179142045c0c2433b87a2051c2f185d50d761c3217fc25715650b6609f81b5864e0a9416c40c5867615e42e6833b099a15e40628b99182e530c61340c58af206d406b872327fa50fc3658831076e0314a18809f0b520f2c17f45a9867613342bc85a90b9b09dca128bd08b5306dc60445798b5206d40ca84cd07e20cec26c8579105a02dc2f192530196173461386f31139173e99389d710cd16a60da8195099a0cec36580b70bc616a401594810af306dc2bc45a9836e13642bc9253019616a42e6d3270d2a27fa2d4cc250df21a3c4ff87488af33024a128bbc899b0cec0da80d701ce0f0464a84cd0af2136444e4579867606d407380d707823254335802b09b21be42a785ab1932204c0a785cd20c6047c9c684c3198513365d28c59298631a21e0c0e707a2) (ReplayFast.packedGroup 6 0x6de09181b70e520ea43aa92d8836f048c0788351052a0a5ca3785db00662e3c5f28d050f661ba407541b3873a0f549be855b0731048e0918729035f1d7c0404123806603c422283c1298a3332078c0f10d2e06cc0789403035e2fa40db8bf50246005c5f641b7835e03c4a0181b317d20efc9d08bed26622f9c1968835053a0db43c393ff17d506be078869701e2500c0d99331035e0a341568123824606da156c397002e30341968c38851b06bc0d980f12662164ca018853051906be14e81b301e2500c3c381af04ee31820d7c0f105ca168c85480b52a8e0e1400a909b0f0e14c42c994030ce206ba146c9eb0766426c0cb88f5188909ceaa1872e845300cc3948248836f164c2d1916b10e6065a0d3c033034d06cea6280f126621a5c37c85310e120ac40db8947036506de3ab949f0dd222ec82541b38d2e0a749fe81130d964e842c987230a62168c1588671016a06be23a85750a121ae4a5641a784ee323a09cc033105503c60198531025e09243ae96490d3a03c438480d7206104ae36583b70b3e1282078c6cb029e0d444a7818681af00ccaa540d18d26033426d87e70d5e1aac13c90cb0d5a1a24263868d0bbe19b402f883303d902a60198cfb0ede2f6a040c12f006706dc0d78081006602a406880f1025624ac14a80d6825706cc26c857d0e521382078c1b313fa173c1f840d1815200cc8c540a98066020407880a9036603443c380d7025628ac4028a5c8257034441680ab0752206426c872907e6009414b891f025604e43989193114204fc1148a25034e23ca114c27309ce215caa08a1682732a3c2738a1e82570ea440c8787146a284c3989193145a1b9445040d182560a5406b8a2b01a22962095c5a709e613641f983a9052e57341e482b1073a247c14a87c71ea604ac2cc94f50d32274ca5b94b52bde15b4929838d182a499418387a5052228949eb8a1c82572a0451a80d181620342054c1b3006629d434784d7010215f4054878714c628ba054c03314ea135c2d380810e521d6c53684f30cc248bc1144033806602a414a80f081f70a9c1d392d906a2096c93c40f189b202042be80f0815302043948033025600942be80a914aa2c1a078c89d07e102a6019844500661e1c84d8729025600941f88485019a1c32040c1b3010202a44bd8b0900660a540d9897b00660a64559847d16622b74839869121ed02a60d980a90d0a2a6c1f984eb01e2294454d89d9052e144a078c1b301e21e1ca128a3c81e306cc1fa40a98066426c3c3812b192a00ac054871909b216ac40980f120c64c9c61940f18b5626d41b98c1e815300cc3c3909b192a333c3a089b5182102060d9828d010202a450784eb0d1e0f2c078812b286e169406b8a0103460b6449540f19416277425e8533228502a6019829500660a6409583f10152128c86684bb0d8613640788adb15620cf444640f18df203c430e90f481e341cc34889b510d615643b684c4815300cc09588d101522b6c5948b1b12da54aa054c033053204ac2c386f9015241cc34889c6815325544d74081851a0eac0d993fd287e03f4054808101ae0ab409c83f3005613640788a5d01f62a3c8c9873111420b6432740f1855a13641f9802b0d9604e405b8081287e4ff41d585a701e2464c18a87310baa228419087090df251b446b84f5093a118431590f481e30f2406b93fd07561c8c4cc80f12ce904e615683c90102035c2cf943f27fa1b2c1d587230b4e19bca5a95ef26aa274c015838d02720a5caa288a109e60c2c37c88d6855b020406b943f27fa1b2c0d982ad016e0f2c1f9853f29561b5c01584d9062a0c841cf8a4f12d6277c286853321b50e7e0d9839f284a28ea1cfd32710d620f426c93fd0b4e1a4446986ad0cb218ac4f0852308c22492190c06d00e2494a156c1b30102167c36583ab0e46169c33791cf296e52d404f83cb24a60e3434e84f3182a0c2c156896b13be406a156c5a709e606cc8d582ac81030a54095802b0d9602d43c3943f27fa06cc9af853f0d3a02045278a470af61432040c5a709e606cc8e7932710d641dc41e8081055b2a1c2bd850e81031a444698e570d5a196406d862b04c60f8c13c8fab0c6202047a940a980660a54019812b00561b2c9fe81130d8e19f4a378773016a03f4a1f80a926be14fc1f884d90d3a01ac03682ad240a0c8407d854f17f90c8601986cb27fa044c36380a900d650fc05a85e3280251bc1a8831910b252b2156c5a709e6136415689570e9d0ab6839869110d6395c7ec8ff11f0220f4219826307c61ab47a980811f590a361468b07231613ac019812b090e26ac2bd94bf15fd0a360d986cb287e122c53a828d005611cc09585a502b602dc4c68a4302c21a4411c895d03410a360d9848b14ea13ac36580ab076e50fc9fe87230b4e14c43ac80d7131a0c84521868f073e29b405b84e307a217e4450819f23260ab488a8a6f051a4e5c2e2439f8af60e7a190c1b3091629d42d3832111a51d661db943f27fa1b2c39181b30f0e29b42bd89b514860f4411e88a5222a1b1c2ea9423283652b2245d3fd0d96169c019909b02261e1c09586c7116200ac3a0869d09e6121406d848b0de71a54379448b9cae020c14f44858b4e13cc34e88b124ba121424585ab136a204c60386f31b8620ea3a4c8831092212c83187b1273e1d323a0c4450065)) (q (ReplayFast.packedGroup 6 0x274069806b0fba02ac26180fd05d6010c37287f1060e136c1e281fb0cfe219c435948504ae0dac1ba87b10ef6177c30580e902ee23b415d404381c6494c1e581a30ac2207404e82b301a601ac3ee894f0d2e20841338787019600ac0cd91c309b61f9c02186f921ea18ac319854f069e08d2185c7e903361fca159c0e324a60f2c0d18561103a0274261804101eb175414080f484cf038c92983cb0346158440e809d098601041d494b502be175411e80f482bf1a5c1e581a30752494c2b094b5103a599405f40e38056039c1e586970752057c07194890ac215b440e9255008217e404f838d0616099caa282970d3a2084159426787520f2c01580e702be038ca44856d0ac2207492a80410bf2027c1c69265061603b40ac86c711b60ca434b826706ee443414888210df212e673881771f91099e0ac815f11b61a5c01580e701c60ea4a448561103a1b1c2b69255008217e404f928301da0f2c1c6926509e6099c402804313c24654a1985790f12134c14b869d104212e480544d38c8e0924269426787520f2c01580e3291215b42b0881d24aa01042fc809f071a0c2c28c40e38056039c0ac815f11b60ca434b84af04ce038caa886c723d614fa343c9c102ee05cc709453f93660d243d986e91cca05c478540e382be099c257802b01ce056446d83290d2e0ea400781990ace20ac071853f0d0e196a071c349069e1ecc374852f1cca3ae4071900c8a7f469c3d986e9007614fa415c15f02b2236c34b84f28a7f39940bb8fb6851b1a0c2fc946d00221a5c06b8561103a003c38488d701de178cac8869709960f8c0a584f5051a18ac29f87efa1ea187229fcfb902ee399a008c3cb291200440d14019816a0f2c00c925481eb0f2c1d4853f2912068c07a8011071a159c92a453f87960ea42b0856d222a495205fc0bf010202d41e580bb128212ec07383290d8e551c2b0925509e61d7429f83e30f7f0a5434e88211f5914fe1e5894102ee0a5434e88210a7e395a3aec4db09a2129a090c0e702425184015468781464a0a328c457007e104a130c9e1076e0984365431d87620a9c39a875d069257ca18bc723272a579c86141fd8e460ec494183cf0b46164415385d10b92194432a8705272a579c2ba90c30a120c5c18e8015069607f210cc687043231cc3df86c518951efe1e981b114ba06b41568aea8433086452e86870f7e2bac34b81b118951efe10c81a914b9086634387bf15d608640d68c4a84331a1c3df88fd0432319ca40952d0fde31b23dfc69707cd08663438219293d00ce01987be904700ccb26482180665922194c0330651085e0198216902700cca7e47b380661eca404c0332995201601995c48ff700ccaa947b580661ed23f9c03314711fc60198b9a8fd300cc52647e7806630c23f1c0331a091f7e0198b2e8f9b00cc60047cb80662be23dbc03318791e960198c8e8f4300cc643477d806633523bac03319cd1dc60198a8c8ecf00cc65f475f8066308a3adc03319f91d660198cda8e9f00cc67f41b9806606e23a0c03314e51cc60198ccc8e5f00cc65b4719806632b2386c03319951b960198ba88daf00cc62e46b98066296a357c03318c91a660198c488d0f00cc6374685806631c233ec033112d19c60198a908cdf00cc532461d80662a5a2edc0331419173e0198a988b8b00cc53d45ab80662ed22d3c03317c9167e0198bd48b3b00cc5e0459980662f8a2c3c03317b515f601988f08af700cc511455b80662e1a2acc03316a5153e0198b448a6700cc59d453180662d7a294c033171d144e0198ac48a1f00cc587450d80662c62275c03315d1139e0198b2089c700cc5c044e180662aba26cc03316f1135e0198b8c89a700cc5b744c98066306a263c03315b113160198c28897b00cc61744a7806633ca251c033165912860198cfa891700cc65044858066338223ec03318a511ce0198bca843311cca408219189606b45754473806631bc9988c3f0b1a46242d184bb01ce2bac0d68c4b07961c2437c9547260a219c832803318de1d4c19d8c5f0d0e09dc14a8bf2888b0a54a6943f582521b8429443f39f62081c7b543f180c252e21f4c0cf0bf10f9e2c990a505590f0620c84d31fe10e7e7f692db1e410e662d088a2872f1c94393825c86fb0df454e80b115510df605680af166d0dce052852086db00cc14c882a847f0e0c11f88ca857b00cc15e427b806609ea0d3c033034e3002190c593290d0c1e019907317350bfe49c82e58d86208c8be902685b350dc1ae42ad81ce00ac078866b053902f62ce80bd00460df40cc428d88c60fa42304249937a0924803843d1fb50926220933e81e303c40739481005506de0db8b850d9e2d420dbc6cd0da62d520a5c0330491048e602810f84ee329a078c0f1021e164c07393f70055043e073802b01e20b941d985930f421e1c82890a923c6168425386710e46004c073802b09e211d4087841f010a0bfc23083e706a503c60d780e700561f7c9fe81130d961b1c1d99051029650dca17963300da1542073c0e701e2048c1e493df2802500c3aa41238246039ca0181ae82475004073c0e70d2e039c2c981230eae51fa097c5a30991048e07886d101cf048c0788033088a039c1e08ba918ba530c6384123851a06dc07881230792039c019812f025758ac3aa812b27f90a3607882950245) (q (ReplayFast.packedGroup 6 0x90c39183c9071a49b42ea86ec82930a1c41f944f04fe07d42f9955f004503b644c83090291030602180e900220a5412a84a50102191c14a80c70b361c8c1f080e9079209ac13880c1048611c407689bf08ae12a441f945c81db061c076926d052109c60208039031109ae0748295013a46fc36c804103110956a188287130e46fa104c7230c3a054c40980110b32128c0569431029e3a1c8df80412d39081e0748043052a08242cc848b0c3a0cc437d83c3002219ac25187090e9a02b47a288691d3a1ee43b593bf0e3e081c17d8f73027e0a1c14242098c660824af6866e841318cc07482090cd61c2406b8fc124da1a3c7e4425389ea3ea2104c7fb0c6619ac06b93ba838f02ac0e382090352004425142458c66095a104c209035218cc00895ed0f9508260d481da838f06a40558267038e03a402182950102076c1a2801103b613ac28984a301d707249f4926d01d5071e04081a9038e076e00884e0838f03a414a82a7136e10240b4872307c2010c0c98589017e444c39b4193934e49e4153865b1442444c0318e18830303e41c6415382a649e2075c68f1e81010e074829503264f048ed92e125c64a24978808107c21f1c021813d01d616642518219015a060408484a12392579440240eba7824bc409e928925c64b840e380eb0cc6202428986e52392161c16086d50ea2042410a8f0e81d74f04978813d25c203ac2d386e50e8a165c9a1858681d74f04978813d25124b8c97091db0cca03ac34288050fbe4724056875b021206067418e7f042a3802075ca1b0e8a1b5c2cb87750da603aa09ec4d70a66199433184d9143614a2021c29503264a2497091db2782076c26b8081052a064c8ed93c107c24b8c944804303024b840ed92f104a614a450d813d09b1076e122820883034f0494492e325c2009c29987f3041206040ed827f01d9094e39487c725124b849e081c704a6082412a84e084a74f0494491db048b0a1c25941938326052a0ffc2812a4a17520c9c193074a0a5494783c91e5e091426b8599094606a405681ff0c3a13cc063875d0dbe3a4c198848a848b3cbc122847709ca031c09e85330a2618cc0d483290cd61b7c06b90f4827b139423b8665016204f2122cf2f251e07fc3ae84d90a1a18cc0d495e106521b7c3d241ff804e19d42cd8a1b251a12c4165856b0999064e1d2946704d6064c14a93d3001217f432c8027038e0914ac281ff0196094c13885330b4e144c26d819b8c66066a138c255238a1f7a12ac0ad04aa25bc3d3883910be42cca64852884a716643f184a3015a09c4951424587920e941f281930cb20a5418e82450b32128c24580ad07861bec12a87a30e99091614a82452b7e14c2122c63309b6561caf0936306e20d9c2d58253107107fe1e4844303f60914148851703fd099e055801102be12f42a7863329024d44262419ba16e4a8a0afc4c703521fa2055c15f0296057c14b82990fe202ac00884c70336208434e84f503521fa4a40808f098a1be475b93bf234a50c43848eef01b639c20cdc29702be0a6404083db00221fc405584c7097a208434e84db1d5a4efca6f81a9234a16943f484c528621be44f240ab815602b436584c682bf1b1414b85a30796537c14b82990336099c008815f0d3a1a3c75b41358e8604d2133c2970532099c0cd8011156a0a0c47086a9172d0a0e14b829904ce066c0088ab50e5223845cb82830c621a82141c4db21ea578437c85cd1725099e0cd8875238907ee2df95aa83370a6414b819b0d8a30ca0cdcb9d0e52168c00883cb29be551c56d80ad0352293c84994811806009438093010fc2525460e88a318261094115884282bf2b740568b9e81eb2afc3318b1c81c72b1c4bc8b1a817f14bcae540bb8712009c16f404387c61a1a019c8050d02038a008c3cb00221694aa3851f09820ebca408697075200cc05d954500861a0c14c80be81770044a4083af0652130434b80bb01d22014340868707d6038e279875d121902fe06784c90fce530c3f840bd8d9a169a05dc0330022147c06583af286e1a5c14a87cd0992264425e4043807600e4aa8403384de004428f80cb075e50dc34b8695034e19fc0cd827703ca167c14c80e2803303344dc40118d2e00ac0738033002201bc02180190f9a50942d5406f8fd250943f94019803200ac0a180110d2e1c04192930510d2200c85c806f291e5094372406fa84a161a00cc02b028600cc34b8701064a4c141bd8869291e200c85c875e8023010c01580e707960ea40088995017614d40d140118056039c3c38033008601bc60a8697075200640778011017e14d200cc0192aa101be0af8033852a010c01580e70d2e0ea40c682972b9a07ec03780330c9e187426b8701065e01e43848e4080df010c01580e707960ea44ca881924a623040d14033875207ec26d802b01ce0a5cae680430d2e03d4a4492530ac2305440e9255296e03bc05e806f04ce0a0c019868f00861a5c06b8709097100ce019857b0fde1a3c414862b295e1eea133c0f524a652242b0925501de00ac0738043182a0ea4a5b80bd00de15b41e581fb07ca0e3414890fd055e523c14640f5819e03d20fdc69701d30f8c04040e389b209dc2a740438d2e099c3c382b3008612f4035d4250b31010e34b802b01ce038c92980cb0796068c1338787056620841858561103a) (ReplayFast.packedGroup 6 0x19fc1f1806b0d3a095c105890286170a640fc832f0646010c04081e507c62084185432f85fa1edc040948109761c044498042842b085417e847d0102520425d83cb052a1a74410857900d613d41e0421585320cbc1a8829528621a74410874329de01ac27a84db0c8e1efc72b821520290cbe040948105320cbc3d0863709aa1c2406b864709ea405a197c323008609bc0f281f90e12035c4734325819a010a17ec36d052a0bf4a40870901ae010c0358691052a1a74818431d874a26a2185c69d1ee1065e2c9916b032e54ec03091b886131674183c1ad018109eea1280c083571cbc0d6850c8243303424340a7814e0e32058c26b0162167a035c30b027202041f181ab0e9e039c035804304f501ae0d5874f01ce09ec13781ab0e9e048424587010e1201ac14c851509ad06aea4081af0612500413d4121861604841848307286e50c40a7874f0296032c37c87290756010c33f893304de09dca1281e3046e1d0c096859906321ed48668299249e4a7c26b826d129e3862090c30b060e04840d5430b8c3a06a40d884a300221c320d5c2a7060e09eca3981ab03c61bc4a91804286130ab413d430781d204e217dc3872b5d0956137804282b30f3c94181a302b21d2a10bcf63042e095472542f98da62c92176d2f7026d0b9e2e1957885c71f6c8fd42df85be0b8c59f8b7c85c7198c3308b3685bf04b459e8667172102c605880ad0a190b06307922285771bec57742b38b2a14dc56f42a399a619945e742918ba60124835413d8432040409e428d881a3cdc2ff4285a45616d2141c4df09d204b213fc2010ed109c608186ae84d702bc05880c084cf1f2c0d4866e83b7076c0d4857a84272b4417c8b10841b08347bd82051e9d0836109820d1e65095621a8e5e84a73d4c9d68e531c51085e2208a368413158c94b42078686229a0fac37929ed07262c88676838f480c0389432832b1ff4207908d1435064e2b2924a82a7221c8f141498b7e47a2096c1491972004458d812d03520ca20a4c12d028b06c4194412d82a6129c0a4821928062c6c0a2812c82a7129c0a482192806054a0a4c4a703260f4c1f38148832732e4a4084a71972064c9988c90832733bc1528327094e268ca964153997205260d68b1a825b32442538357074a168ca969555290204fc3a98cef0e1233dc26783a30b1633a40968272828b4cc425340bf817e4daa09ec219020a2c8a096c6c30dde42544df82fe822f0cfc08b412b8b7246d42d9411f8a8a1f942ba41138df2501c40390da81db0ccc08940c181d6144c2d180ed157622dc564952d027e03043678117158650dc55c83c30df61f5a08bc6f90e3903b608b89fb01d60efc1c8833707aa41640764117822e520455d866b156a144c9988ab907860be45634117958603ac289933115720a940609197027e54b4a628aba81d703ac08b875701d62aec1df85130b462b1c347907510d620f408f894b019654bc55e956511462afa08fcab501d62aec1df8ab70a26168c39183b1158e0be455c83cf286e4a0c0fe949b0349045e0758abb0a26168c0d889fb2662527c55c8ac10df64e34433906528e22b242c885b481db57dc56340eb8a262adc0758ac32a5a04fc37c80ed15722b1c86d8869022e200c85c8ac0822f144c2c682a7069203ac3628ac9158654b409f83a52906168c433886920ca200c29d84f90aae045c01380bb03de0b8434d852323be1b0c6988da1157e12043954117a50615d41408655293503b62898ab701d62b0c37c94832a5a01a409f83d305d60f0c982870910d21ee4401876b21722b042c680ed13f606e4094878b0efe000478640ed85d60e940b484bf12c225940b384f905461b0c08e82e705c61b0429640eb8a26520c06585a3286e2ae41e180eb01da2b042c684ff03de2b1c2ba8467117d03b62899437157252044fd952d027e0e941e5948301da0f9418f811315921c8c02593cf058e481c1c641138df603fe1e186cd11d24bd433d884881db144c3a99337159103ae28985a311462afca1b8ab92906032c4c88ac68183144c19f832713f64cc455c40bf900e501a05bc34b147d010e0a5826701020f8405580e9052a0f240e380bf0af6010c29880c127fa5004095946f01ce047c36581130ab202dc271855b064e04b4369821726e5030629883c30a6615f426b84e1031603042ac866b0ab6136caf090872b0e18b4317886710d2196409e865d0fee200c3b595e70d86138cb348585280e0bb485e88ab028a11b407f40c18a6613840568531064e0a941dc84e30cd6045c4d1855a8087020414a85330e460f8407480430792054c076855909ae136c34785770de243d486d821710ce21ac3c2883d0d56199426c80c109c2039c0ca855a818302b439684e3029e045a05fc207018202fc02180e901020f84391833d02a6020410c86330cd64d4425d40bf8182081c040872307c203a40218295067a1ae420482a7032626dc8898589017e248a060c20701021c8c1f080e900860a5410480c10fe618cc0a4801101d5064e204819281d70a543f983e101d2010cad280eb0d72102415391131c31052636585db015a3a1c74b81c908121ae2060c0810e460f84074804307920304076814928620a1c2ea8e190116085c26d8252829303a432381490116053c0c341498102191c1e480e907c21c8c0768149038a))))) (q (q (q (ReplayFast.packedGroup 6 0x9140ed409f854e02a41d88723013e09bc4d3810f27222624021913c821f0d2409c409f879e0a9c0548723013e0d2489e93fd05ae098204fc72307624a0c11b80a9013e50fc091409f8e460ec49418237079e02a408781a5033e15842fc809f0332048e0af806b019a55da087ce5d0cd102a61d8872301520d341e792832862053c0518e5d05f6034a054c0a9008604e2054c13904de043c035808109760bf414d80d70e1241cc435883d20ee21a4401869106ae0bf4137952f0002023c8248123015206fc13c94070b560bbc29c412381b61a74738410fa90204e200cc3f70001005e05281d28003005c00c8719000216342d181c52311041e0b182b510e222e4b494051867e1be43a44001821e000400c801700a232c41d18123195632a42c287190d9a067484b819b10ba4cc43fc840314d5014600c8017024632ac38c85a3021e0004109819b0e021c240838bb9015a3aec02880c6820f006400b8215180a229438c821303360f0c2c881231956168c0878001195216140c5810718821f0445542158032005c38c8caf076a048c655821303361c041e185910b46043c0008ca90b0a062c34884fb2312014438484cb194e0a349a384791fc5084e00c8017021e1c64998824e8247006400b87190b46043c127866b00a2048a0cec6cd04e5006600c810f033a000200cc10f000206a42d180190429067600c819c828b5944b2e4019a902084c998801903360a9419382130d8a54b44d180248033084c00c810f00020f2c362952d293e4f7c012813f18a2133c62b401980321d4c10940198032066ca408025028a12142d1952d027e4c144348803280e3364a0986ee828b520401280190336043c00083a30b1608fc2d1952d027e0f0c9b5961f04e6133c12f886720ca4a8c0a2827118aa4d0444486ef08d6313a0a2cbcd1792096c0a2427186ae0f2c11582990c8e0b9212fc10f00024dac267833510ce41948598cd119ae096e23586ee847f043c00094810032066c035823f12121d6211fc15508e50066a1b933100321d62109c15508e606cea12804280334cc40aa80430df20062087c011002e1c6448d8017002206cc0878c04836700440d980170d6e084c5dc410f8022005c0874213802e329c0d986d1298632c20d9c01700221c620a2c2a30cc2198c5e341218df2121a00bc2130b460514998819b0366164400b81c523c5005e10981452662066c00b8001065a0e541e98120828b427c00bc213028a1b4400b414587a6084c1f3814503622914a128a30828b1e1c0a24213835a084c000422387a604e2109c3d304460ab410942238426500400bc1b3033650dc1df83d3002e523c24382ad26d6429c109886f00a61f3c1c783d4802f06cc0cd9437002e168c9988222802f12143ac80170ef906ce1df832d047e121410981ad000206cca4790a511161df211fc23f035a000211fc5a30366500c111c1b1042b014419441b387a60ab40d981b114ad084e0d885c483670eec19681b1065229fc3c386cf036628c20fcd03720521c4481c41a78cca4e2a08bc26b15c504261358b15015a2f42076c16b065102ae05585db0d7204243b840ab904609c42754019803211ca000c50f00022c4c3628afd01564cc40cd832d0776168c109866b07a22c340d18835027e0da48cb40ab8a1e000458986c5049d000628780ed000205a40d38afd022e2b841d2952d29060f2c0f781b915a202ac58841b983fe0a0494189948157069c57e850f2906032c00080ed161a02ac1e2957704720c3455e8299154d02ae1a28aa7053202ac588876f018100060d38afd0a1e045c570952d027e0f2c0768b0d140a4cc4115819b0df24c140dc88690f16200c3bf90b900022c2c0948f0c822f069c57e850f2a5a04fc0768b0d022e2814998887b0335045e0d38afd0a1e54b409f80ed022e2c320f2d2b528e903b60d38afd0a1e50dc0cd9481140a16840768b0b23ca071602884f081db069c57e850f2a5a04fc07641a78e520f4c85781a7049e50dca17866b284e066c1df80cb11862b441c09425264e13fc55e886710de2c2c33f90650f9e160c17a81e52a0a0f545708aa70d860c7c9ae41a7961a0f4c127850f0b46424c0cd8729215e0cb41e9824f0a1e168c849883503371e842d180511912069c63a87a100222bc43628c8b1906139433081c50532066c5ac41c5834e31d43d0801115e21b146458c891906198427280af0d02031c2788eaa834f0f4c0d881ad14c22bc41f387a0833b06a42e24155852a0a640aa82fd0ab20674040948109760f8c2a7806b0d2214c4380869d0a621c241938fc8833b055400882990a9e0f14040948109760bf42ac84e105d601ac993886b20ee1db441e961f01a10556008829905fa02041d39481042a05541a88295212650c402180cb00d620840ce81e309f90676a1887432cca0714009814f030e15a418c81a72336088c0ce41a785ce077a0aac21507960a6404083a706160214045829503f20f8c410869d135a05541c6825b047e097c8cd4155842a0c2c045829505fa004414c80850d3a208404083e303f20cbc1d382af24a6051c0aa832527a2069a157c0f910421a744d6808b010a599406982af0d7602942e181df233606742ba873b029506760458561033a061409d852507fe448492b875d11fd0c2e14a808106161f3434a80cd078a) (ReplayFast.packedGroup 6 0x455422f8ff91dfe183c007805d1e390db631e81ef09ea13c42c782310bee17d42f985c104020db477389bf1c163b3476b8ed300ee015415780e10bda3b6473d878d298e017c34f85410c223ba21b6c5f70bea17c42f98201137e036c73285dd1c8e387c730803706da43ec73143ed8d1e03da04ec0a5013a12c21f5c5bf0c7a0fac17491550be608c42fb85f504020fb41fa89bf1c8639cc7248e231c9e00dc2f6878d0d3e46321fac2331ce90fb603b83ed1fd20abc80243ed80aa0fb47cc8f4b1fa617b43c6869f0c2247dc7f582eb0c910fb602a82af20063e947a8860f0bda4aac3c643eb8c7a45542f885f30bee17d42ee8201137e3bac06d8e731cea39bc7248e23006e0db21eace371f2a0abc7ce43c19fc23fec1578e64877f520c8dc80730ead0ef67ea8e51055e3fb21dcc541265d0ebe2d7891287531b3c4c043a18c7a085a183c30717750a36731900b051a0b5c15a90231fbe47fc7fc439f9cc20ad47fb4393833e3fc2188d2db01d5086e10d8310865b1cd497542f985f22bb2188c5a124220c4430640a7814e15d2182ce611fba0abc7fb42139ea6527401b8e4481eb19242a285490425038e07180c10cca03d2080cb250202040e634810315d90b9e1a483a5054e46843239101043e007a15fcf0902e63eca13dc7dd243a007a130c1d30e3d095e09c825584aa010c137829b02aa02041f1806b20e621ac83b806b0d220f1427085db00f209bc34e80cd04ae250c1058ed521ba38f212ac043053209ea055c0ab04c206a4133825509cd09860d484ea84ab02ac3698554815702ac03585db0cde1dc435c839b054a1b4c19382bf21161eba11dc91d001e14aa037c12300de54b2114d2690085048e09181b30fe5048e33883290452173c04f90cd0d7203dc361868f0df2450c434876b0afe0a642bd406f824601bc3384239815a08e2091c1230d8a0092091c06f0246157c194406f84aa01bc07b87e9019a136c33e832908ee092c1308729219a1b0c83994852aee0f1448c82570df221a41ba823b0aba18bc31682738d6a202c33642618eaa0204091899b0651048e0cf92db027e03dc177839f09ea520c34791751ff103de19480f714ea455c1df8a0f0f0e28ec1c98123152650dc3c18a6682470ca43c38a3b00d6531449d8219065a224453340f7865201ac2c78011141e168c36294832a5a0f2caa38a9b027e03dc533943715261be41d08a8f23be16d446e819f04c214f418282e7220220047ce8ff520ca1c5c84b40f780d600443628a9b141e0ca417580f7073207bc0919321151d048e1cc94830d8a168c8f2911f08e2123c34194eb091a1f6c174812281ef0f0c175806b0022283c3628a9b0b160e8c1e585a32a8e54b41948a9302ce0e84139961f151e1b0c07b8218874301ac0088489141d07c6247852083ab0a9c2f581f107da57cc046924f03a908e611c87c8872b163449a906a833304dc0cc4391833e392a1c7ced71db20ab4771438781d200e4a7343819d66039e75082ad1d45028669082fe8057039c015405f8142017a019d27f00650dee81382ad1fc50dde435930486e30d64074431ba3523a5200bc58d09fe4d6c00b857483db1a3c5b4405f892611d2017c61300be06ec2f4802f0c961e3434f831b0dee07b21b6c1bb0c1e016c32587990f3e1b24942436b813a056c06943698b42447a1a9c08f01d10d0e06980692a590c1e2cf83d303620ca41f3830686830d14323828500fe38e219ec3d722a505b6795816d1ccd0cee2c980e725f600aa19bc5d129350c2e1d183a1018105f62dc92f708aa15a493040e9861603a40be952c866b1be48134331a9160a82197d2fb0ac6221c979860c864b16842dc85b5089e53ca191c19f1fe90c362d0820910c6054a185c17d01d2168c0d183d1053d03a60748351027106be0cf8ffc81d303a405480e906b902a605481ae861310b431c42fd885a0fea000c63500010bee21f800080fb01f4000407780ee000217ac4df00010bbe274800085af10f400042c18876000215ec43900010ad621b8000856710d400042af88660002156c43100010a8e2178000851b110400042858c6e00020fec1fd013d06760ce89cc817f0efc05f42838b2e0fd202dc05b058109e62a286bc81770dfc05d42718bea19420dfc1bf2729098619d86ee84bf0e5c1a9425ba466531c0e24133841256da00ac0150265094625d848727c20092127c1b10de5092646f8574847f1684142407b80f6000211bc81b0001085e26a8000835711ec1de86cd0b060d9c3fc93648163249c00040338066027c073802527aa50bc33587fe806700cc184809f00660af4a6181aa8067010c13780b1018e027c14d808f006502c604f80010162031c340880509ee0a0c75541178b76478a06cc9f3022d035606a80d92ae239e210ac18913660ca2109c0010a96440496640ed830603b2103c69d0de6197c81841d38c6200020e2c24908ca00020dfc591013d06960139119256a123c88f419f883200020cec1690565066e77c81711c7d066637482dd036e3be20afc5a9035a197a06ec0dd068a0d041988a5e81bb081c71040d981ba036470141239192484c148407f80fe0002087c463042e0002075d2cd0001027e054809f027201ac00882670786043c0af825103b60a6407581a900dd03ae14c801105625094075410f852e)) (q (ReplayFast.packedGroup 6 0x8240194193832600ca095c12b006510fe97d803286430c84019412f825e00ca1f3c3e7006510f6368803283230644019405380a600ca21dc5b7006510e645b8032886f2314019407380e600ca21ac8a3006510ce4d28032886327dc019442fa8fe00ca216c8c9006510663ea8032881f1acc019440d8d3600ca204c94b0065100e30380328043008401943ff8ba600ca115c22b00650fee835803287ef4c1c01943f5aa5a00ca025c04b00650f16aae80328767520c01943aba93e00ca1cdd40300650e2e8f1803287134f3c0194385a5be00ca1bbd1b700650c9e9de803286274d140194303a39a00ca17ed24900650b569218032854b47940194275a3be00ca136d1d70065099e8c4803284af1bbc01942558b4200ca126c58d006508e62d1803284531d4c019422389da00ca107c5b90065081e2da803283b716cc01941bf8b6200ca0d9c5af006505c62d6803282af164c01941558b2200ca0a7c58f0065052e24f8032828b16fc20941398e12081a04cc3ad05aa06fa03ac1711cc1006e00d8011008300cc391856d0ace4fd200dc0330ada15cc2b885670b6a0ebc0c880270e4e0e2c392872300361d5c03a84590c7626c42268303030e062407781450812055cb0881390bce06d409d8d191b1e010404c826d05bd05162b685712402152c68c8d8f013212646ed4099841e262a03ac0330e4615b42b385b50ae615c41d78757032205140a5807507c6241404c414b80660514391856d0ace16d42b98571075e1d5c1f18d1908aa373c1c2872307124ebcac585d702960c4c0ab817901760b8a0a5c7232b3a1924ab9812923790516019856d0ae615c42b385b5075e113c18181870856052a09cd6111135024610c8aa116aa23845a7401b806615b42b985710ace16d41d78191003605142278459101a02ec01d8091229215346e7802707120b841c583850e46562c69087f4812300cc19480910ada159c2da87230ae2151c3ab82990271024605d803b0ada0e142b8822101221534aa487090297562c6e741459a3200cc2b985710ada159c2da8191065205dc1818d8e803700cc2b985710ada159c2da81910652009c1c587230036052c6ad8145026e151c13687230271052e0b88d18803700cc2b985710ada159c2da819106520ebc392872308b2115400d8dcf2ae6052c0a78bb1275e00cc2b68567245a16d20a7c0330ada15cc2b885670b6a0644013838b0e4609b4ae1951282971c8c34081399ba2038e0d480e2803700cc1c2961b0076006c35940bd8d8e02f2091c03307664dd2075c4d109b604b206bc46101d503463d582fc817b42a401940b193421c2c68d40ab8e3600ca054c0330b42005a04fc6b70065020647c926680d705449ad4043833e121a019c13904aa010c091801100660ac40a780ab065216941e5808100d61fcc3aa8723088a447a035c2550086053c337806b210e21ac41e8033054a0f0c09c80110bb60e6c0c588670ec241943d8868f065242cca4885cf0cb209341d58a1b0d864eda021c14f029604e40aa8229052e010c04083e3006601ac39483c50d3a1a3ca40870901ae3f24993886b20ee1db441e832701a100ce1118255036600cc05487408067010c019825501621fcc04f806b0472004412b40b184aa00cc19481230f0e053c28f82670532032c0ed8275008500ce0d9809f010201ac0aa803304ae010c11c814f290216ac25d83770eda06cc0aa803304ae010c04f806b047208a4040948109761ca41fa8857212e033434980b1209202f42c343f58366055401982570086027c0358239029e16ac04094812a8212ea04fc1b30446027c39882550b9e055402194250b4d06ce111869904aa1ae40aa81b30dc9095609c8011035209521f5c1792c090efe0d48b0087530ea410b8767266231e466081d32bc10ea666087670b46228c659846909a24cc463c868f07864c9413b80cb129630221d0c5070c190e4e7f08ffb055a4092007c647001e44020cac03f03290e0e998814e86db55243ee83830eae195c27742f5867e0ea20b7c17702e605bc7278f010bca3c7a15cc00f0c8d01de031807684f71d4c1f340f1a80603c20a7c3cf0272004412a81a9286e01bc0a7815506a201ac040822909760a5c410869d09b624c427a8579072509be870827a8493029c124423babee1a3c879421f843e0044150421f843e004409c421f80221adc14f4213835206c457f40778b1a024c488899480bf191c007863e80bb3f7481082ad1fed016e17782f50259003e10f90fb0bee0e840078f53046217d42f9863d0b7e1774100805d084e0ba488b821300be3df402d8ed11dba189c765405b80b6402a02fc7990f1e073c7d382b91cb2036c76f405d874217d431e8233077901567a482af1e99003e007805500ba26fc10f8e3101b63b3a02ec0550c7a13d42f885f3077d0156007863d0b7e0ba402a89bf043e3de41578e2a80ab003c2fa821f1eed003e31e82310bea17cc2df820107d60db4174800f137e0f02007c9bf0bea13d42df82e90be213c42c7809d0bee0f540078e471c3e392c01b85ed0f1a1a7c41292d51c2e09bca54400f8b7e0ba427a85ad09e211dc2fb85f50be217cc2e0807700aa03840078ea11e923f4402f85ed075e1e3434f88250c223c6c7f1823b04f1003e2df82e90bee0abc7a68ea30bda1e343ca869f0fb2) (ReplayFast.packedGroup 6 0x12c37c84870eae08fa04ac2af1cc5012e014802f02aa012c1c58120809700a41f38029005e08e48498647137e08c43b1815e8053191c1198231009600bc2e583d50e260f040148e690452584402bd0951a41012e323823104660624920804b0c2e012489f842d004a1be4017c6171ffa015c7338095005d015e4df802f8c2e00bc7fe82b52432399a017c617201d00a63238231005e089c119820100be186430d800f00ae00a47fe8095855e3f8c95980e11d75015e02a924100ae0ad47a98f7d293a403c781847d23020bc40ba87990f3640443c787bd25920d1c12580df0e6a07ea02bc2171fd901561de82b505ae3f42014c647046200bc113805f0c3200a488d811500a900a63238231005e089c119820100be186430d8615001e015c92092b3005203847474029a3020bc43cc879b0f1e1ef432382270052038474440298c8e08c411989b3031203dc100802902b6072c1a3824b07a64b1c04a415b856e038474040578c0a0c140bf82af00ae3f947bb8f491fbe18440de80290bd2192c0ad417f8c0a3ffc7e88ff91e9a3de401b85ef0c9606ec8c0815b8f321e3c40f81cf0dea0ac425d842d28690456323820100be186430d86050be6446c08a8fff1fa23de439a85ef05e207ec12588ec822b00a42e582af00ae3f947bb86110e6a1e6437381fb0f1e0ac412581ca805f191c11382330402017c30c861b0c2a003c71b83d51ed63cf47ce8fb91f6a0ad47d392b31d2a00bc88d8fb2812b191c100805f0c0a07a43cc878f046608c430c8615001e00a404a80df051a1a941cf40dfa0123e9c2f48339039d025604a83d51f3a3ee47da8fb3256600bc74a40958672079c2f483052566038475a406b8066105c12a814f086a01ac27f890b10e210b40f7809480d7520403540899f620ab47ca406b813a01ac23c866b285e1ea4069406b811200cc20b83e701be05e4186806b09e1037ea80809d845e03a204ac2550b7a15142364089807e104c8468271286e00cc20b86490c8a0bfa041c2a5064e13fc278848f032100ce0198083011e52040a8942711520cbc1bc84ff032a1d5a041c09501be00cc04481c3011e020c117825503b607340a7820725e6109c17f8d21286a1cd408a809d285d022606f8033011e13c401981e300d709540a78207044a08bc04180892a02056c0358151285e05fc2a880d314fa02720f1c01107cd076e047808904aa06142de8543039a07bc23641cd811e13c20e1c08f04aa13fc23181790d15054e0a784f081bf00cc0478246812b08cc019c0e9090a090c01981c302a6064c22b83090c56037c0e68479012a0b049f19453007a0acc7d381851e063d4c2a481e2839b097c315825503b605541f580e9224a0734a1b959c84bf09540ed815504120fac074808b0c560954072909323c250bcace836b0635037e1218033090a097c7ea808b01be0394750836b1dad0c2612180330412097c1848451111d0c26045942f06d63acc072900685d7180417f425f848600cc123c2091151090e07487a9285d00ce0748033007654020f1c1e3031e1c5475d41e38422074c558403382a2025422c844f01d2061401992c11f3a12047fa4033812a113c7a68095048e113c07484891f3a113c0f18f79064a113c01986d908ca15c42a880e9030a12141f5862524ee0c3c121848106da21520f1c2110bba0c942278551090a0fac0f1860b04be0bac78e91e721f6120434f8ff914fa209c7fb86a30611122604a844f08b23fd21b6c2db24e9091e227845909123fd4192844f090a0fac074848b048e3e7412fc4650a0a154487c82111ff2097c5b087170d463fec53e8ff684bf227c78e4247864a113c01986d908ca14142b8856f0ac6154412a848507d603a4381825f048e3e742408a7d22d21bac1b683cd0d39122e22780330db2119428285710aa212141f580e90c4a49dc187824322d212047ce4489889e3d321f5c255049a0a9427f89071216118c1f58094890b095424282a5120e4a42242c06701d23e741388067007e3fd42428eff02f211941048455211a1202242c25500ce09c47fa803f01d203f4a73843510b6120638b8ffa80cf00fc033945a88fb3d4c78182b71f4d11ee12a891688f3002c009809488e73bfc77e82ad1e0d045e2fa811688db053c868446b84aa017c007893c88cf13fc2314437a01a40941608fe08383017c00788d482a70e2c0aa814f086e054c47c805f08ce0e2c0aa814f02a611b43b1415387160a9421b846b041e070c0e2817902a629f424a817f82f205fc12a803b02b606840e09665027511b647c9267011e017a21bc4372a0208241a988a8886f062410783e3086d119e1c582a506a605ec0a9884f08d6119c0e2446b80924472233d26706b610da1d0d08d05fd028631180a085670e847ea8fd105663f6a1d0c3a11fda0ab480343a185460b047fa4033874200ca0e4c1c9006509ee13d803281e303c401943af875e00ca03bc0770065086e10d8032864b0c94019417d82fa00ca19dc33b00650cbe197803288cb18340194463a4c200ca1b4c3690065005e00b803288bf1aa40194343868600ca1cac395006504ce099803287330e64019430d861a00ca22bd25f006511164ea8032847f08fc0194291852200ca0e1c1c300650bb61768032832f065c01944418d8a00ca0a9c1530065045e08b80328413))) (q (q (ReplayFast.packedGroup 6 0xaa424794d3032a0a5c0ba40fda902007401484f1004a006c02c838301fa00fc209848f005a04260a7823907660f2c22f8575029a0f840c040fd803a5204919824281870e0c3844029803a520486a82b90052190a02bc1d3204d01261238109061606ac3d680fd027e061200ec057018601241f181212902012406183e3041e13c44ed835106b60d5c02b849b252a0e2409a92410fb6060c21491330386007424c413580920f8ca4089db00ae07e2024c0c3290200ac02b8189030e03bc96d810f01ae13c4247849d248201240a7813502f604ec1d281e529c205c4154417b80ae5204061818725b6043c00d80d7031208e41e58192826b053c30192b5005a4b3c43b40c3a90200ac02b80c3021e035c00d8223026a0f8c1ed83e102e206cc4828189030e0124077817b0276064e02483b306e6103a0bdd481005a4af420a82e10b820aa417983b2826b015c061810f0446035c09a802d06ae4f7c95e890526ad04d602b9481070611041d586e90e1207e2061c0c3026a05ec1fa417d8ba259820bdc3d707ba0d441ab820f003652040388ce30b9658541c683b3029b028c1408342826b030ca408057030e01c4671844107560282061c0ed018503461118266818752041f1818700e2338c2e485cb0856062407783e107b608a442380570186071400d8171036603441d982f30aea142401685c725a640ca068c057003e1f6c17f40c387c6061c075842b00ae111c892405781860a5c02b85630ad2081c1f083db087215c4a40869d076652ac4ba80a3005e0e3421a86bf01a1030e1c180570ac615a410383e3031252040c380ef01861424016812707c20f6c2b892d3071a04bc3a5829a8187170cae440578706015c01780c301db08e421a40c380ae016409a802f01da083c2299481005605f411c844107ea0ecc1e5814d04b6020489793df03260a5409792e1009a05ec37c902d01860b7a0c9c29b0e860e9cb10919a82fb031c4ac8295234a0eca076c3e301da10340c440ed87c606240c3813504520204a4083e107b601640be80ed003606cc0b881890766033c2ba82490f2e11d42e892d282fb0a6c11c83b3029a52ac051919b05921cfa09ad4810056016414c8297018e04d41ed80ed003606cc0b8956d076504d614b835b030e0624077948100560ecc1e583ab026901661c194810e11015e00886192902015c02c818681db12ec37c80e480af05fc226948106b6071c0bf8449089a0d6c11780570862064c30c926708ae0d5ca4080ed09ba338a074c35b01d104ce17c86cf13d904a60a7812587c610fa07dc55101ae19243bb40d1853218ec34081e0810b1be4310402d87360ac4285812904be4124099826b074a0d5c84a80bb024a05f404282832522274422c8171044e119c12d827104960a5407d86dd04821c241d983cb230e0e3416586f90d3a40c4068886504fa3bec74e8f97005a3cf213ec68f04162d1a068cf111d7a3f9c7ae802d805a0342138c12f053509ae12f90490542097c824812902660934076827104d61c2415583ab04ce1d5caf386e10f8a14ac202844708a604bc34e93c50c5103b60768353030909c6126843f11d61d5a135c25f02520a3c1a6875702fa425212fc27d075607bc12f826b025209c41b88233050605c42479131044a53fa141c24d04cd09f6135825f2bce0a0c24d820884e304a40c483570eae0eaa135c12908c6082413589bf025209342318569040e14ac370875704d604a4233923308c615a412d83cb0456090a0bac511093200040ba426b8252119c0c4818306b2191c188425f89e20934189805b2bce04a4181820906ae417c231803f212904ce111813284b7121c21c8024832f065c01d85e52a3a0bf2123c24704d602b458e424784d62f5a00dc37f0035090e37c8194847f13fc2358014846b484403686ec8393072449490cc843f1a74145840883a30b4409b40d18bde03440e840e581ca45ec703420d841a087a119c189007e539a118c14f04cd045e087845d0092045a072c0e501c2396a117c229041d087e4e58e1c82df05bc7d2404781de011c011411d847223da083c1a103460f443a14103826e45bc1d295068203040c15881050201037e06f8a190352087c55240df843e06b40d889f8802b071411180d708ce04741ff84ff049a095406f846f08e212442498107002a108413e83850eae0c9a083c46707fe035c885910f062a188c3ed96930712427402383270e72041c1af8235066104761ff86db09fe093408e81290dc6123412a8223122211ac06b80df08de11c412e84210045089e126811d1169015eb0e912d06ae015a0f4c68f262d079e150870f053d076e1438408839b0a9c87093db2a91072e37c8a7080bf066c0b98e14805f00bc02f4145829e123c1dc4123828a0ba201cc039230e048c8f5419586f63ff20bfc61900bd0486734902905f63f9204acff9012a3f7a06fc3af040d016e02d805f09e223e40aa826680b7037c4f8819500b605fc27881c525e6048206fc19509e2037a0cac17f09e20aca0bfc17f07c613c40ca41c39cce409c15e8ffc832b3cdc126830304120cb20bfd2e910220852044c0891f3905d637c837b2001056e0d481b1159d048621b900f0e22401a08ac255049a244202ac3bd00aa391c1518e4a81bf0a94487825a8097100c1e784190ead00be01786170052) (ReplayFast.packedGroup 6 0xe3c032804f1eaa3fd47ed8f251f0606ec2f78037104a1e643ce8b950f1e45640e7824b0562044428583fd08ee0ca4b4181410702026c3b24007813a47d2001c015090e000c19140058a06118a001c047002a035c03880431fa200f47a681bb229a0adc108878d0f221e4c34f87790f02001c78e806300f23de4305800301ce54ec38a80c30329000e01a818f0836042c00c8003000a07ac3e980b280f3035c10e8099012d001e34f8fd1006a035c9068f79247208741c0829f050e0e3c04d8006807b0c7c06b8225007a0bda021c0150085011e06b816923ea011c04440719dfa0ab477f401581ae007403791f501120054023c17308e5005606b85e507e900260cf816e8003000403c801480030804323807f00f2031403880090402043c06b849b093a123c867800100fa0e44243825506d206941bf948a8003035c08783c50402522c1d6813700fa384402380011cbd01fe03c8201053e027c1504079829e034403c406780ce26ca03cd2a5018a002406b810f044601c40a7820100fe095403c8295251e03a413f8301076501fe062800901ae043c24d822300e2053c037825100fe0e4203cc0c50012043c111807100f203dc1f680010d3a408a03cc0c50012043c111807f050a397a02ad2b52482040a019c3a507ea0ecc034950a802b0804038801506c60d94111814f04020a7c150823d079a0a9c8fe88850ada1d5c0df4015818a002405582230402035414f82a100aa00542008033053e0f3415086410c2e449c0e483028067080470c803321624a5200ac0d504020a7c150805500e2037403c80c50446005426d88ee80ab088c0628009051207dc339825d0802015206ec223040201c4062800901aa0374490820106560a7c15080eb03b242c2075cd17216103760628009044638cc0758e331c6a080414f828b01f10356038820101ba0a7c15080d501e103e625b8e0881ab0804062828901aa49b470c40d5818a088c145826301a903c610082a100e2037411180c5001203c47198f9b1f4603e403cc07901ed03e635386a51f3e3e84132883f1e7608147b340f1840201c406e80c501d601e407b80f1040201c406e822309b63eb2078c07107d903ae1118e35096a38f2062c071040208c4058c223012d01c600480710162088c062845b00aa005411640c58162088c0388201018a519421940c580e20804a8d40b180e208040589295005a4ad2058c00900e2080432380d7007a027401c94e680e308c405880708173399c1578ffc81630804111864680e3002403880b1021e127406b40b180e2053c100803901a20e1a038c0ed001201c401c809d040208cc0448099016208441058f33055a3cc2058cf5504063e0a038c0710402026600e81db053d01c6087822301ae126c00e8201041a0a84a4583ad076a067c100801d1c320b64012406787c6083a023c13d01ed00ce05887d1133e08146be4009847210d4004401584ca098c13640098066011c0338009002a23741d940098402515c13293c100120a6c1d2910f079207ec11483e480b708041a04015808e0e240bf820100663c4c033801d00b6053c00a809900e212c4175928c80e3096403880a1221d026621583f480cf00cc023806700e200741008f130132108c03785bf255e05aa04cc129008d019e0a781250849011e02d817f0066019c04c825504023c4c0a780b90542099413184b129ca11c4090847f0a9201c4023910f0a4e16fc3ab82ff125a229204cd10b0402009c212932f248a108c96d80090b7e0c6405c81dd03be08d48564067840200cc789817f00b6019c2128423001216fc0ef81dd04ca098c04c87570241019e10080331e26019ca1b835d05a612aa033c03304020d941618363004e02e41e691fc806705fc03382552216105c0a782010066386407480c4806700cc04b40c580b605fc03382552216053c1008e19038a07bc05c80c50a8611b42ba8493125e058c1b140c584aa11fa05cc201053d019e91980c480b7080490180b90c3e4914918805b0012019c07590fb082503ae12a8407090613fc1cb849680cf491412a81a5093a45e49188071248a095410080672216053c70c814501d603a4a4583ad13860d7205cc20100ce442c05c8e8c81d70a84074c3e3040d02e605c848f004e0f141b488dd07662374100910b053e0f440f340b9840202e40748603251a10ca074c20100ce03168858e8c81730804033910b28ca085c129405b8bf6193202cc1a90265015622e8054807305e4015c23908fe007414e803904720bf4030847f01a602e411c847f003a0a7c01c81a30056016433c875680730bf411c81a306f200e40ab80f1296900e611c847f05fa068c01580c500b61d1c01c8059803a0162062c23908fe023c01c4059853a08940fa402b8056012611c847e80570074015829e8073007414f402b885e083c04781528053008c23884f0803b520400e8029041e12ec1ed822f005603a411c83f50766087c133822b04ae05e40a7803901d61be480d8f051d5e063c0f48295009100a6220801d0052023c0458059074e09c202cc059003a03a4aaa4059876606cc0b883e107b60074014808b003605341c6948107060fd40a385e3014a15d407c86bf005a1422014c01d2902009400d802909e2053c91980fd0b8608e41c183f507660f2c22f8059029a0f841c680c5005a)) (q (ReplayFast.packedGroup 6 0x2c00483b3052a0d0a01ac467072a112c216402382fa0bca004c023001200d403d803d02d2065c021875709e210ea021d48f076e014c0b2835f1c6d00d601e81690046523c201804b0eae05941af811b087a1c2434e8fb9010a3ed2011c0870013002406a803c8013008c20181b1004600f40d48b07006a121c021831f067e0ccc56f8aef079e0734004402383621d5c0f7803d0352033c58382ef00860c7c1a2833f06662a9456f8aef0762579c37082a7122a07cc32c95f3004652144d38ace808700f40d48b07006a121c37c86ff04c100f602881b10352010c02d803d1602136c0d480c11612198cac6885f107a176202dc1a903622c1a021c1b10112053c028803d00b6121c0368043013e088c3ab8062813f0f3c1bb83ad03de42c43a1811480b701440d48b01007a2c243668583160e02241cc943703de0bbc0e982f515de2b7c199805b0e422144149883d209a056a044c051010d01b601e81a916022c2457786fd0286039a013c3ad004e075c08a4043807a06a40d8804315be23ec584405181f200f604480510ee600f41d880530d9650fc04f8321023202f4030843d0e46055416a80a3090e01b425794ad0206194c127882e80db1c2403082fd020205b403680850f85028e16a8321023202f405a893f101e13c420f83f1083a11ea04fc089087a0a72044c051010f06a40d8803195fe2c1c0438030807b00f421e809f014e599417e403d836206a401e40518352033c04481b1007b2c0456f80510da600f2028c1a902d22c0456f819d0df20cfc369805106ce4f1a044c3b10e4602dc02d8089079e0474a1b80d106960a9c1bb81e5014603c42f58104811302dc06781a902d206c40448237160d016e0b4809702220d8c02d80de82230f3c15391fc816f033c391839902220f3c15380b723f9044624381690362010c9c38088816f0e641d8872302aa0f3c08e80d1016e0ddca69811103fa19e4a4d40cf887a251a05bc0cf016d0436086908c826b053c0aa8680817302e47f141338a8604a40b0403b847200ea00bc239002d04ae11c819281d308e40744129847211b2092c239075d01de11c8076824708e40d241218472092208fc23905d9045611c8158822308e418b410f847204aa064c2390191043611c9130821708e4aa34107847225c2082c2392955040e11c90c2820308e48a3408f847215d2031c239037d018611c806100c60682045c08f011604bc14f40f5847203d207fc23907660e940a69283086a07ba07ec647003a03aa07cc757080503d646e92db034101ce0a8807281e3003c90e800281d70a5c4be40e7866603fa041c23900ee020c11f40dd822a08fa06ac23904e9034639188b2819f0d2c0ea40cd82d20662050c619014103161d2833c818709344804055803a0152059c007039502c605888ce815b00741f6409f813e2662055c09d2459029e04f9674805700ac0c140218036008204fc27b0675026e1e881b881330f440ff408994be06a457740318d1e09dc4c18031159d021e3f6876d20ca21ac3479075010e0d9c9e68b08810f1c8c3f58837034e03043b6886b0fda1ec423b90db20ea09dc8a186f105760d9c1b78acf090e0e0c4b48329160242c456f819d095901fe11c824d02fa1474976407d8562007409b86e900fa04040d481331e1501f60d4807d16462c5433084e5056204cc1ce873310be20f49b18aab162a0ac4099839d16461ccc42e876b0cc20cfc374807f11d22bd203fc34f05321a047e2407d8daa041415886e9003a04dc78540798d02038c74240738056061a014c44d02fd004e126825509fe0a9400d807300f201f42ba8029073201fc009811f11b101fe0778023014a0eca014c4ff049a09542ba80ef00fe2364014407f84aa192407a81f1082101f61528255064e13fc23383fb00360e941268575091e08541ec82c7049101e60988467080a020a039c2a5003613fc12a83a5049a0d241e382a7014e05742468131042901c6280851b0e0a185c06b406f874a0ecc0a6928280cb0f9c03283e715fe32ec1d1838318ee0f0c037886720ca1d5c98f83ab075101be83a812c80cb084c194838318ee04b44bb872902aa099c26583c30df6019418383b500de301c348955b10d221ac83b883d0d561a3435686590bbe01cc36180cd12324fec344855d06ea09ca037c38318ee0f0c096824505262d92032c21306520e0c63b86fb025a2bfc12580ad018e0a741e8822b0d1e087c762405d88821ac2027c1ad0d1e110463b818d047209dc5fb81a908fe102419480cb02a2260c0af83ee808f114c89a404383620efa01ec487286e1554577403b849a13fc49b40178e86599400b81228073095406785d502c244ea01bc08d010e008a01ac4ff02d201ec0e9811508d6397a018c0cb08110066104814a802b08e40834007803a01ba001c2b301ae005424380070112000c01c80970402089406b8039242a01942f280070112006401a8031241a04341568f78806b3c741568f1a80631e643c780d7000e02242f2801900724854009803b0062039c134805d033e177c06b8039242a00ec7e88f4d006e45642f681cf1ffe092c1c982b12d0644e4088851d032100c63cc878f172a1e7406b8039242a01841c78065009e026c0cf8fd11ef23d342f08031037a073c3b282b10282044430483288033035c01c921500c2) (q (ReplayFast.packedGroup 6 0xc00382230026057c38480f50171004e002800f03c6000c0088007044607bc0a788a902a20114039866b095615bc00a829f06b20322007c005000e088c00c84870df203d40d78001000e088c00c80f703a603d4001800f01ae127400940198002001c11180f703a6132ca1b8005000203dc11d801c8007001400080070446132c030800303a60064049823b002a006c0b1801dabc2297a00dc0050002001c11180610032024c00a803f0996000c0e9823b090e03d405980f1035d00660028003000e088c0f1838300d6057c07a8709005e015a001c001000e088c0f780f707060274035851101ea1c24017800305ca40d4247803f0219004e75980e11cbd0046002814f0eae10ba005c029005d00260028040800f043c002c3b3000200741948007000a11041fa943708be020c1f18009052e025c323800b01ae0284174400b80020014003801d0652053c1338009007205340f783cb08be0f841c683e3286e0fd404184410022123c09180550816419c0844009800200741948005043e117c1f18007286e0fd404181ef079604143a180ad12fa04a4099809504f244fc1d04005800200740768328800300040a7801880030024220800507ee004c03e8001074a0e9c063803c8003004c0048441000200144d9800b00320f8c00d81350aa64b9447c829901021c1c0fc401b80120f2c08583b3000200144d9800b02d2006c14c829506c2254c8cd401b800200144d9800b0032158c0b580090796042c0b4801f00360ecc0a6838d24ca086c22083f7002601f4063803d06aa0b3c14d8099009a011c746837d05be01d403c401f801200040028066802700241d98441000200140b589b3049a0a0c217801b07be004c00f84450046023a00fc24d00120f2c00581690ade13fc08340138036093400483cb0216002c0008169002626540838c15264622ba005c00b049a00660028001001203a44d9400b801600241e3810b286e0fd41d9844102d200641d38299003e0f8c9328021029a0e3200fc025063e0d1400f40198012110400586e9000a000400c8025004e05dc02f4027801200141fb8058804b1ba4004800507ee000402c819a803f1ba4004800507ee000416e80cd036e05dc70a401980120f1c085943707ea0ecc0b483e3069e0f74932802124160a6a005c009286e0fd41d98441000a05a41d28349063a0a9c05d85170136009c19b8c7c800b00240028229000205a400883b307ea01a400c801f026e427414180d50016006c03f80d30522030c25d8295004a1be401b4025885601c200fc00907ea03bc1d98069002205a40128167003e01443a19148803f00241fa816901de0ecc034802502ce0a9c1a483a5000a08a414b83e9052a026c0ed813102921c94382801e804b00241d2801907ea0ecc034840d079600440028229000205a4a1b8013073245244dd800b01a60a5414b8025240200cc08b801b07c6053416d8034806f1a04004801101c640b201ac6810012004407181b4806700241148681000200a430c80e5225a0f8c0718962804b0e6423081c50a92150c0d9801b02420b1416682fe803300241fa80ef076601a41e58011000a00040b4807b006600d48a489bb001600dc01280d70a8607142788e5f024a534c14b8018804b0f2c0124037801205a40b3826f05ce000a01ac03303de00241fa80ef076601a40008169002601bc0b3403383de00241e5801102d204dc126812b04ce00cc06e84f0806700240088169026e0fd484e800b079607bc09583b311ba000c012c647052e0412002c00502d2047c0088008800b002400880048033074c14281a9156100161d58009074a55540b4800907660f2c010814d03a100060008169012e002407583b2800300240028001006e0e641fa81690075001600483f50022006415881690002023484e844100fa0a0c01a845513a20014973951905320d3c012400182d200241d9957d007e0fd411080190562110400890dd000201f41d5852b25ce0a54055802581c60afa000c16900120ecc86e957d00320cfc15884410022053c01980b1085e0a5422180010156033200cc00907ea04fc1d9844102d20064019804b012e55f41cc80b1004a489c86e80ff052a0864221800102262d42025c009076605a4075800907ea006401b8169073200ee60a83b3052e0d0a01bd43701da00241d981692a3a00fc07a80fd000500ce00483b302d203540758096803300241fa83b302d20064126804b074a00ec1aa82252a120144019807709fe0a9401b801b014a023a028c06f00360a0a01dc0090796042c1fa81690076088439e831d244d012e00c800907ea110400881690432012c04b803b04420a0c01289d107f2024417186330669012e0048441076600443a382990d02205c06c8eb4803300640258009076605a4075404b8032002400883f5088205a4046914900960a641aa868100a20afa025c01900120ecc0088747053200f600484410dd20044340804a803300241d980110e8e11040b4957d007a1a0400c86e90097205c06c80591d81006600483b300221d1c0b4809707ea0884abe83cb02161cf401f803d063a265486e80510096114422c92010031014600484410022038a025c1a900120c7422086810766032c00880431d6a3c247ab80f31ba20df40b9814d03b603141f9404396462c544c88af4807b) (ReplayFast.packedGroup 4 0x20014008829e8003000c0008359001d000e00b8013002a001c09d8013001600240068003002a02a200bc00d0056000200ac00d0029004e00596650023000c3358000801f000c0398000801b000c0a880008017000ca1780008007001c00780050006002c0af810f00221c2424384f100060014000812d0eae022c10f8017001a004c0d680af0031005e0078003000a04b400b818b035a017466083c327fd005e0018005001e001c0968b070c9e2c8c23483bb1bb21602005c0050002003c001800702be00443ab8709021e121c005808b002e00c410f80130812012400680cb027e02fc02140138006001c0f48e7101b6038400940198002001400180070116043c3ab821f001a1bcc14e8ec51ce20ed44ac946304c6036c8cd8eee801b00040078009005a0f440978409001a049c20282810a561ce496140178002003c0018007000a121c008870902be1d5c027930510d21dac0d68065015e3aec09c8815043e031c818829303d9002e000800b00ad004e7778ec50e86461a008c005001e1c24b3f8486801f0e0c000400783c6000600180010651000e0088007044607bc001800f0706004c00c942f02a2011433584ab0382005c07d4019800e003c001822301ea00141c1870903c6057c01781c280270014007838303c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32221 : (runProg 6 (evenMask 217) (s32221,get4 s32221 0) p32221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z7785,(R u1 Z5 1)⟩,⟨Z989,Z4909,Z989,Z989⟩,⟨Z1750,Z5527,Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z6714,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z165,Z4074,Z165,Z165⟩,⟨(R u88 Z1177 88),Z5022,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨(R Z2784 u120 120),(R (R Z6910 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z471,Z4332,Z471,Z471⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5855,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),(R Z7264 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4527,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5398,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R (R Z7818 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1023,Z4946,Z1023,Z1023⟩,⟨Z1811,Z5566,Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4107 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5075,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1966,(R Z5698 u120 120),Z1966,Z1966⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6994 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z497,Z4395,Z497,Z497⟩,⟨Z1414,Z5173,Z1414,Z1414⟩,⟨Z2180,(R Z6025 u64 64),Z2180,Z2180⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7370 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4564,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1509 29),Z5432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,Z7700,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7842 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4967,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R (R Z2676 u120 120) u124 124),Z6837,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z4151,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1333,Z5095,Z1333,Z1333⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5734 u120 120),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,Z7028,Z2942,Z2942⟩⟩,⟨⟨Z516,Z4447,Z516,Z516⟩,⟨(R u60 Z1431 60),Z5330,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z3207,Z7518,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,Z7721,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z4992,Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5623,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2748,(R (R Z6864 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4183,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨Z2991,Z7150,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z556 79),Z4494,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1463 u124 124),(R Z5359 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),Z6224,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z7560 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z934,(R Z4680 u120 120),Z934,Z934⟩,⟨(R u88 Z1647 88),Z5497,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2525 49),Z6660,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,(R (R Z7751 u44 44) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R (R Z7798 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z997,Z4914,Z997,Z997⟩,⟨Z1756,Z5535,Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6737,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z181,Z4080,Z181,Z181⟩,⟨(R u88 Z1181 88),Z5027,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,(R Z5668 u120 120),Z1948,Z1948⟩,⟨Z2791,(R (R Z6952 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z478,Z4350,Z478,Z478⟩,⟨Z1401,Z5146,Z1401,Z1401⟩,⟨Z2133,Z5960,Z2133,Z2133⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7273 u44 44) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4532,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5404 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6496,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,Z7618,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z1029,Z4952,Z1029,Z1029⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨Z2626,Z6810,Z2626,Z2626⟩⟩,⟨⟨(R Z244 u77 77),Z4126,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),Z5079,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z5710,Z1971,Z1971⟩,⟨Z2852,(R (R Z7009 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z501,(R Z4407 u120 120),Z501,Z501⟩,⟨Z1418,(R Z5179 u120 120),Z1418,Z1418⟩,⟨(R Z2185 u108 108),Z6060,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3158,(R (R Z7380 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4574 u120 120),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1529 93),Z5438,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2450 16),Z6560,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3536,Z7706,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7851 u64 64),(R u65 Z70 65)⟩,⟨Z1091,Z4972,Z1091,Z1091⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6847 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4156,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨(R (R u39 Z2003 39) u47 47),Z5741,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 Z2950 60),(R Z7036 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z541,(R Z4454 u120 120),Z541,Z541⟩,⟨Z1440,Z5340,Z1440,Z1440⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7524 u44 44) u108 108),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,Z4655,Z894,Z894⟩,⟨(R u93 Z1581 93),Z5466,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z7728,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),Z5000,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5636,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2755,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4277,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1359,Z5122,Z1359,Z1359⟩,⟨(R u8 Z2049 8),(R Z5798 u120 120),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2995 u124 124),(R (R Z7156 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z565,(R Z4500 u120 120),Z565,Z565⟩,⟨(R u29 Z1469 29),(R Z5369 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7580,Z3331,Z3331⟩⟩,⟨⟨Z958,(R Z4695 u120 120),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6676,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,(R Z7767 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z23 65)⟩,⟨Z1004,Z4919,Z1004,Z1004⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z188 u72 72),Z4095,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1200,Z5042,Z1200,Z1200⟩,⟨Z1953,(R Z5676 u120 120),Z1953,Z1953⟩,⟨(R u63 Z2796 63),Z6966,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z485,(R Z4355 u120 120),Z485,Z485⟩,⟨Z1406,(R Z5153 u120 120),Z1406,Z1406⟩,⟨(R Z2158 u44 44),Z5988,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3054 60),Z7281,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z696,(R Z4538 u120 120),Z696,Z696⟩,⟨(R u29 Z1501 29),(R Z5413 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6512,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R Z7629 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R (R Z7828 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u88 Z1033 88),Z4956,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1821,Z5579,Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R Z6817 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4136,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,(R Z5084 u120 120),Z1307,Z1307⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨Z2893,(R Z7015 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z505,Z4422,Z505,Z505⟩,⟨(R u60 Z1422 60),(R Z5188 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,(R (R Z6076 u44 44) u108 108),Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),Z7491,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4584,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1533 93),Z5444,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),Z6584,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3564,(R (R Z7712 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1116 u24 24),Z4977,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4167,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1345,Z5105,Z1345,Z1345⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5757 u120 120),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2961 60),Z7120,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z545 79),Z4464,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1445,Z5345,Z1445,Z1445⟩,⟨(R Z2239 u108 108),Z6184,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7538 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z908,(R Z4660 u120 120),Z908,Z908⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5474,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2515 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7734 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z5006,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6879,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4293,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5805,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z576 16),Z4514,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1474 29),(R Z5378 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z7584,Z3341,Z3341⟩⟩,⟨⟨Z967,Z4704,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3686,Z7772,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7811 u64 64),(R u65 Z27 65)⟩,⟨Z1017,Z4941,Z1017,Z1017⟩,⟨(R u39 Z1770 39),Z5553,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4102,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1238 88),Z5049,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R (R Z2835 u120 120) u127 127),Z6987,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z491,Z4364,Z491,Z491⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨Z2170,(R (R Z6004 u44 44) u108 108),Z2170,Z2170⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7292 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4547,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6528,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R Z7696 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4961,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5591,Z1828,Z1828⟩,⟨Z2651,Z6833,Z2651,Z2651⟩⟩,⟨⟨Z283,Z4144,Z283,Z283⟩,⟨Z1322,Z5090,Z1322,Z1322⟩,⟨(R u39 Z1987 39),(R Z5721 u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,Z4435,Z509,Z509⟩,⟨(R u60 Z1426 60),Z5321,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6092,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3197,(R Z7500 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z4603,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6600 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3575,(R (R Z7716 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),Z4982,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨Z2734,Z6860,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z357 8),(R Z4174 u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5772,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2979,(R (R Z7138 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z550 79),Z4480,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1453,Z5353,Z1453,Z1453⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7548 u44 44) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z930,Z4675,Z930,Z930⟩,⟨Z1639,Z5488,Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R (R Z6645 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4064,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1171 u24 24),Z5015,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1930,Z5656,Z1930,Z1930⟩,⟨Z2780,Z6890,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨Z2083,(R Z5839 u120 120),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7245,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z593,Z4518,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5385,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6420,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R (R Z7598 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z983,Z4905,Z983,Z983⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6705 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3710,(R (R Z7778 u44 44) u108 108),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7793 u64 64),(R u1 Z9 1)⟩,⟨Z991,Z4910,Z991,Z991⟩,⟨Z1751,(R Z5528 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6720,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z4075,Z175,Z175⟩,⟨(R u88 Z1178 88),Z5023,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1945,Z5663,Z1945,Z1945⟩,⟨Z2785,Z6911,Z2785,Z2785⟩⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨(R u109 Z2116 109),(R Z5858 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3045,(R (R Z7265 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4528,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R Z5399 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,(R (R Z7612 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7819 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u88 Z1026 88),Z4947,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1812 u103 103),Z5567,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6805 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4108 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5076,Z1254,Z1254⟩,⟨Z1967,Z5700,Z1967,Z1967⟩,⟨Z2841,(R (R Z7002 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z498,Z4402,Z498,Z498⟩,⟨Z1415,(R Z5174 u120 120),Z1415,Z1415⟩,⟨Z2182,(R Z6028 u64 64),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7376 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4568,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6548,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3528,Z7701,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R Z7845 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4968,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u44 44),Z5599,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2677 u120 120),(R Z6838 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4152,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,Z5096,Z1335,Z1335⟩,⟨(R u39 Z2000 39),Z5736,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4450,Z522,Z522⟩,⟨(R u60 Z1432 60),Z5334,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨Z3208,Z7519,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5460 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),Z6613,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,(R Z7722 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1133 88),Z4993,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1869 u108 108),Z5632,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2749,(R (R Z6865 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z366 8),Z4184,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1356,Z5118,Z1356,Z1356⟩,⟨(R u8 Z2045 8),(R Z5784 u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2992,(R (R Z7152 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1464 u124 124),Z5363,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z7563 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z936,Z4686,Z936,Z936⟩,⟨(R u88 Z1650 88),(R Z5499 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),Z6664,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,(R (R Z7752 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R Z7799 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z998,Z4915,Z998,Z998⟩,⟨Z1757,Z5536,Z1757,Z1757⟩,⟨(R u49 Z2579 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,⟨(R u88 Z1184 88),Z5036,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1949,Z5670,Z1949,Z1949⟩,⟨(R u63 Z2792 63),Z6955,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z480,Z4351,Z480,Z480⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨(R Z3049 u124 124),(R (R Z7275 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4534,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5406,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3470,(R Z7622 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R Z7824 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1030,Z4953,Z1030,Z1030⟩,⟨(R Z1817 u103 103),(R Z5573 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R (R Z6811 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z247,Z4128,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5081,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R (R Z2864 u24 24) u64 64),Z7011,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z502,(R Z4408 u120 120),Z502,Z502⟩,⟨Z1419,Z5181,Z1419,Z1419⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7381 u44 44) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4575 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1530 93),(R Z5439 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6564,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3540,Z7707,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7852 u64 64),(R u65 Z71 65)⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1848,(R Z5604 u120 120),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4162,Z300,Z300⟩,⟨Z1342,Z5102,Z1342,Z1342⟩,⟨Z2030,(R Z5743 u120 120),Z2030,Z2030⟩,⟨(R u60 Z2957 60),Z7060,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z542,(R Z4456 u120 120),Z542,Z542⟩,⟨Z1441,Z5341,Z1441,Z1441⟩,⟨(R Z2236 u108 108),Z6152,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7530 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z904,Z4656,Z904,Z904⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5468,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2512 113),(R Z6625 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7729 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5638,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2757,Z6869,Z2757,Z2757⟩⟩,⟨⟨Z406,Z4280,Z406,Z406⟩,⟨Z1360,(R Z5123 u120 120),Z1360,Z1360⟩,⟨(R u8 Z2050 8),Z5800,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2996 u124 124),(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4506,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1470 29),Z5373,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R (R Z7581 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z959,(R Z4696 u120 120),Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,(R Z7768 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7803,(R u65 Z24 65)⟩,⟨Z1005,Z4937,Z1005,Z1005⟩,⟨Z1762,(R Z5547 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4099,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1228 88),(R Z5043 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1954,Z5687,Z1954,Z1954⟩,⟨(R u39 Z2797 39),Z6984,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z486,(R Z4356 u120 120),Z486,Z486⟩,⟨Z1407,Z5155,Z1407,Z1407⟩,⟨(R Z2159 u44 44),Z5992,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7289 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4539 u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,(R Z7632 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u1 Z43 1)⟩,⟨(R u88 Z1034 88),Z4957,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1822,(R Z5582 u120 120),Z1822,Z1822⟩,⟨(R u60 Z2646 60),Z6830,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z272,Z4138,Z272,Z272⟩,⟨Z1309,Z5086,Z1309,Z1309⟩,⟨Z1976,Z5718,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z506,Z4426,Z506,Z506⟩,⟨(R u60 Z1423 60),Z5314,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2203,Z6080,Z2203,Z2203⟩,⟨(R Z3183 u61 61),Z7492,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4593,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6588,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3566,(R (R Z7713 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4170,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z5106,Z1347,Z1347⟩,⟨(R u39 Z2036 39),Z5759,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u60 Z2962 60),(R (R Z7121 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z546,Z4470,Z546,Z546⟩,⟨Z1447,Z5347,Z1447,Z1447⟩,⟨(R Z2240 u108 108),Z6192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3306,(R (R Z7539 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z920,Z4666,Z920,Z920⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R (R Z6637 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7740 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R Z5648 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z6880 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,Z5129,Z1377,Z1377⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5807 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7181 u44 44) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z577 16),Z4515,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1475 29),Z5380,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩,⟨⟨Z970,(R Z4714 u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5517 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6697 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3688,(R Z7775 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7813,(R u65 Z28 65)⟩,⟨(R u88 Z1020 88),Z4942,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4103,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5052 u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),Z6988,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4378,Z492,Z492⟩,⟨Z1411,(R Z5161 u120 120),Z1411,Z1411⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7355 u44 44) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4548,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1506 29),Z5426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z6532 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,Z7838,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R Z4962 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨Z2664,Z6834,Z2664,Z2664⟩⟩,⟨⟨Z290,Z4146,Z290,Z290⟩,⟨Z1328,Z5091,Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z5723,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2928 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,Z4436,Z510,Z510⟩,⟨Z1427,Z5322,Z1427,Z1427⟩,⟨(R (R Z2212 u44 44) u47 47),Z6096,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3198,Z7513,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4606 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6601 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3577,Z7718,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),Z4986,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1865 u108 108),Z5619,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2736,Z6861,Z2736,Z2736⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4175 u120 120),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1352,(R Z5111 u120 120),Z1352,Z1352⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5774,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2982,Z7141,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z551 79),Z4487,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,Z5354,Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7550 u44 44) u108 108),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z931,Z4676,Z931,Z931⟩,⟨(R u88 Z1641 88),Z5489,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2521 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3642,(R (R Z7748 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4066,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1172 u24 24),Z5016,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z5657,Z1936,Z1936⟩,⟨(R Z2781 u120 120),(R (R Z6894 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4308,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1384,(R Z5134 u120 120),Z1384,Z1384⟩,⟨(R u45 Z2084 45),(R Z5843 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7246,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z594,Z4519,Z594,Z594⟩,⟨(R u93 Z1485 93),(R Z5386 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7599,Z3395,Z3395⟩⟩,⟨⟨Z984,Z4906,Z984,Z984⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3712,(R (R Z7779 u44 44) u108 108),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R Z7795 u64 64),(R u1 Z12 1)⟩,⟨Z992,Z4911,Z992,Z992⟩,⟨Z1753,Z5532,Z1753,Z1753⟩,⟨Z2575,Z6726,Z2575,Z2575⟩⟩,⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R u88 Z1179 88),Z5024,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,Z5666,Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6912,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z475,Z4343,Z475,Z475⟩,⟨Z1396,Z5143,Z1396,Z1396⟩,⟨(R u109 Z2121 109),(R Z5864 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7270,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4530,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5401,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6444,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,(R (R Z7614 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R Z7820 u44 44) u108 108),Z35⟩,⟨(R u88 Z1027 88),(R Z4948 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1813 u103 103),(R Z5568 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5077,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R Z5703 u120 120),Z1968,Z1968⟩,⟨Z2843,Z7004,Z2843,Z2843⟩⟩,⟨⟨Z499,Z4403,Z499,Z499⟩,⟨Z1416,Z5176,Z1416,Z1416⟩,⟨(R Z2183 u108 108),Z6036,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7377 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4572,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6552,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3530,(R Z7704 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z7849,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4969,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u44 44),Z5601,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2678 u124 124),Z6840,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4154,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,Z5097,Z1336,Z1336⟩,⟨(R (R u39 Z2001 39) u47 47),Z5738,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z2947 60),Z7032,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z532,Z4451,Z532,Z532⟩,⟨(R u60 Z1433 60),Z5335,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,Z6140,Z2231,Z2231⟩,⟨Z3209,Z7520,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5462,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z7724,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),Z4997,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1870 u108 108),Z5633,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2750,(R (R Z6866 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4254,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1357,Z5120,Z1357,Z1357⟩,⟨(R u8 Z2046 8),Z5796,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2993 u124 124),(R (R Z7154 u44 44) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,(R Z4498 u120 120),Z558,Z558⟩,⟨(R Z1465 u124 124),Z5364,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7566 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z941,Z4687,Z941,Z941⟩,⟨(R Z1655 u80 80),Z5501,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),Z6668,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3674,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R (R Z7800 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z999,Z4916,Z999,Z999⟩,⟨Z1759,Z5537,Z1759,Z1759⟩,⟨(R u49 Z2587 49),Z6743,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z183,Z4087,Z183,Z183⟩,⟨Z1186,Z5037,Z1186,Z1186⟩,⟨Z1950,Z5674,Z1950,Z1950⟩,⟨Z2794,Z6957,Z2794,Z2794⟩⟩,⟨⟨Z481,Z4352,Z481,Z481⟩,⟨Z1403,Z5151,Z1403,Z1403⟩,⟨Z2156,Z5976,Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7276 u44 44) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4535,Z671,Z671⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5408 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2356 109),Z6504,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7626 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R (R Z7825 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨(R u60 Z2633 60),Z6812,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z261 8),Z4130,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1292 93),Z5082,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨(R (R Z2865 u24 24) u64 64),Z7012,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z503,Z4414,Z503,Z503⟩,⟨(R u60 Z1420 60),(R Z5183 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7397 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4576 u120 120),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1531 93),Z5441,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R (R Z6576 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3543,Z7708,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨Z1102,Z4974,Z1102,Z1102⟩,⟨Z1850,Z5606,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6850,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4163,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨(R u39 Z2032 39),Z5745,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2958 60),(R (R Z7088 u44 44) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u79 Z543 79),Z4462,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1442,Z5342,Z1442,Z1442⟩,⟨(R Z2237 u108 108),Z6156,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7532 u44 44) u108 108),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,(R Z4658 u120 120),Z906,Z906⟩,⟨(R u93 Z1590 93),(R Z5469 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6628 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z7731 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5003,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5639 u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2759,(R Z6873 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z408 1),Z4288,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,Z5125,Z1363,Z1363⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨Z2997,(R Z7166 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z570 16),Z4507,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1471 29),Z5375,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨Z960,Z4702,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,(R (R Z7769 u44 44) u108 108),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7804,(R u65 Z25 65)⟩,⟨Z1009,Z4939,Z1009,Z1009⟩,⟨Z1763,Z5549,Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4100,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1229 88),Z5045,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,Z5688,Z1956,Z1956⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z6985 u44 44) u108 108),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z488,Z4362,Z488,Z488⟩,⟨Z1408,Z5158,Z1408,Z1408⟩,⟨(R Z2160 u44 44),Z5996,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3061 60),Z7290,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4540 u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5421,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,(R (R Z7690 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R Z7830 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1039,Z4959,Z1039,Z1039⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨Z2647,Z6831,Z2647,Z2647⟩⟩,⟨⟨Z281,Z4142,Z281,Z281⟩,⟨Z1310,Z5088,Z1310,Z1310⟩,⟨(R u39 Z1983 39),Z5719,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2916 u61 61),(R (R Z7017 u44 44) u108 108),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z507,Z4427,Z507,Z507⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨Z2209,Z6084,Z2209,Z2209⟩,⟨Z3195,(R (R Z7494 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z796 16),Z4595,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z5449,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6592,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3570,(R (R Z7714 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1118 u24 24),Z4980,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,(R Z5613 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2726 113),Z6858,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4171,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1348,Z5108,Z1348,Z1348⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5769,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2965,Z7124,Z2965,Z2965⟩⟩,⟨⟨Z547,Z4471,Z547,Z547⟩,⟨Z1450,Z5350,Z1450,Z1450⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7546 u44 44) u108 108),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z923,Z4667,Z923,Z923⟩,⟨(R (R Z1628 u24 24) u64 64),Z5476,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R (R Z7741 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,⟨(R Z1169 u24 24),(R Z5008 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),Z5653,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z6882 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5809,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3002 60),(R (R Z7241 u44 44) u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨(R u29 Z1477 29),Z5383,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6412,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3352,(R Z7587 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z979,(R Z4715 u120 120),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6700 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3707,(R (R Z7776 u44 44) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7814 u64 64),(R u65 Z29 65)⟩,⟨(R u88 Z1021 88),Z4943,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1799,(R Z5555 u120 120),Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6797,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5073,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1963,(R Z5694 u120 120),Z1963,Z1963⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6990,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,Z4379,Z495,Z495⟩,⟨Z1412,Z5163,Z1412,Z1412⟩,⟨Z2172,Z6016,Z2172,Z2172⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7363 u44 44) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u79 Z768 79),Z4555,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1507 29),(R Z5427 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6536,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3505,(R (R Z7698 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7839 u64 64),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4964,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨Z2670,Z6835,Z2670,Z2670⟩⟩,⟨⟨Z291,Z4147,Z291,Z291⟩,⟨Z1329,Z5092,Z1329,Z1329⟩,⟨(R u39 Z1996 39),Z5732,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z7025,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,Z4442,Z511,Z511⟩,⟨(R u60 Z1428 60),(R Z5323 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6100 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3205,(R (R Z7515 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4607 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5457,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,Z7719,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1124 88),(R Z4987 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1866 u108 108),Z5620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2738,(R Z6862 u64 64),Z2738,Z2738⟩⟩,⟨⟨(R u8 Z360 8),(R Z4176 u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z5113,Z1353,Z1353⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨Z2989,Z7148,Z2989,Z2989⟩⟩,⟨⟨Z554,Z4491,Z554,Z554⟩,⟨(R Z1461 u124 124),Z5357,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7555,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z932,(R Z4678 u120 120),Z932,Z932⟩,⟨(R u88 Z1643 88),Z5494,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2522,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2522,Z2522⟩,⟨Z3649,(R (R Z7749 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4068,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1173 u24 24),(R Z5017 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R Z2782 u120 120),Z6896,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1385,Z5138,Z1385,Z1385⟩,⟨(R u45 Z2089 45),Z5845,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3009 60),(R (R Z7250 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,Z4520,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5388,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3412,(R (R Z7605 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z985,Z4907,Z985,Z985⟩,⟨Z1737,Z5525,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6709 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3715,(R (R Z7780 u44 44) u108 108),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7797 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z993,Z4912,Z993,Z993⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6729,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z177,Z4079,Z177,Z177⟩,⟨(R u88 Z1180 88),(R Z5025 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,Z5667,Z1947,Z1947⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨Z477,Z4347,Z477,Z477⟩,⟨Z1400,(R Z5144 u120 120),Z1400,Z1400⟩,⟨(R u109 Z2122 109),Z5956,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7272 u44 44) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4531,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5403,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3454,(R (R Z7616 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R (R Z7821 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1028 88),Z4950,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1814 u103 103),Z5570,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6809,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4115,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z5078,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5708,Z1969,Z1969⟩,⟨Z2846,Z7007,Z2846,Z2846⟩⟩,⟨⟨Z500,Z4404,Z500,Z500⟩,⟨(R u60 Z1417 60),Z5178,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),Z6052,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7379 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4573 u120 120),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1528 93),Z5437,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6556,Z2435,Z2435⟩,⟨Z3531,(R (R Z7705 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7850 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z4970,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z5602,Z1845,Z1845⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6841 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4155,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,(R Z5098 u120 120),Z1337,Z1337⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5739 u120 120),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u60 Z2949 60),(R Z7033 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u79 Z539 79),Z4452,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1434,(R Z5336 u120 120),Z1434,Z1434⟩,⟨Z2232,(R (R Z6144 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u63 Z3229 63),(R Z7521 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z883,Z4651,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7726 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1135 88),(R Z4998 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1871,(R Z5634 u120 120),Z1871,Z1871⟩,⟨Z2754,(R (R Z6867 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4268,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1358,Z5121,Z1358,Z1358⟩,⟨(R u8 Z2048 8),Z5797,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2994 u124 124),(R (R Z7155 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,(R Z4499 u120 120),Z562,Z562⟩,⟨(R u29 Z1468 29),Z5368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6360,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7579,Z3327,Z3327⟩⟩,⟨⟨Z957,(R Z4694 u120 120),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z7757,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R (R Z7801 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1003,(R Z4917 u120 120),Z1003,Z1003⟩,⟨Z1760,(R Z5538 u120 120),Z1760,Z1760⟩,⟨(R u49 Z2588 49),Z6746,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z4088,Z187,Z187⟩,⟨Z1193,(R Z5038 u120 120),Z1193,Z1193⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨(R u63 (R u39 Z2795 39) 63),(R (R Z6964 u44 44) u108 108),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z482,(R Z4354 u120 120),Z482,Z482⟩,⟨Z1404,Z5152,Z1404,Z1404⟩,⟨(R Z2157 u44 44),Z5980,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3051 u127 127),Z7280,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4536,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5410,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z7628,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R u88 Z1032 88),Z4955,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1819,(R Z5577 u120 120),Z1819,Z1819⟩,⟨(R u60 Z2639 60),Z6813,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4132,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1304,Z5083,Z1304,Z1304⟩,⟨Z1974,(R Z5713 u120 120),Z1974,Z1974⟩,⟨(R (R Z2866 u24 24) u64 64),Z7014,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z504,Z4416,Z504,Z504⟩,⟨Z1421,Z5185,Z1421,Z1421⟩,⟨(R Z2188 u108 108),Z6072,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7490,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4583,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1532 93),Z5443,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6580,Z2475,Z2475⟩,⟨Z3563,(R Z7711 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1114,(R Z4975 u120 120),Z1114,Z1114⟩,⟨Z1851,Z5608,Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R Z6855 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4166,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,Z5104,Z1344,Z1344⟩,⟨(R u39 Z2033 39),(R Z5748 u120 120),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z2959 60),(R Z7106 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z544 79),Z4463,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1444,Z5343,Z1444,Z1444⟩,⟨(R Z2238 u108 108),(R Z6168 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7533,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,(R Z4659 u120 120),Z907,Z907⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5471,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2514 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7732 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z5005,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z5643 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z6877 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4292,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5127,Z1368,Z1368⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5803 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2998 u124 124),Z7168,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4513,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1473 29),Z5377,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7583,Z3339,Z3339⟩⟩,⟨⟨Z962,Z4703,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6692,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3684,Z7771,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7806,(R u65 Z26 65)⟩,⟨(R u88 Z1016 88),Z4940,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4101,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1232 88),(R Z5047 u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1957,(R Z5689 u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6986,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z489,Z4363,Z489,Z489⟩,⟨Z1409,Z5159,Z1409,Z1409⟩,⟨(R Z2162 u44 44),Z6000,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7291 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4546,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z5422,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6524,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,Z7695,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R u60 Z2648 60),(R (R Z6832 u44 44) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z282,Z4143,Z282,Z282⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z5720,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),(R (R Z7018 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z508,Z4432,Z508,Z508⟩,⟨Z1425,Z5318,Z1425,Z1425⟩,⟨(R (R Z2210 u44 44) u47 47),Z6088,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3196,Z7495,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4599,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1536 93),(R Z5450 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2485 u80 80),Z6596,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3572,(R (R Z7715 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u24 24),Z4981,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨Z2731,Z6859,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4172,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1349,Z5109,Z1349,Z1349⟩,⟨(R u39 Z2038 39),(R Z5770 u120 120),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2978,(R (R Z7130 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z548,Z4476,Z548,Z548⟩,⟨Z1451,Z5352,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z6200,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7547 u44 44) u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨(R u88 Z1637 88),Z5479,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2518 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,Z7743,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4062,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1170 u24 24),Z5010,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨Z2778,(R Z6883 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5132,Z1382,Z1382⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5812 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3003 60),Z7243,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4517,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5384,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨Z3357,(R (R Z7590 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z980,(R Z4716 u120 120),Z980,Z980⟩,⟨Z1723,Z5521,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6704,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3708,(R (R Z7777 u44 44) u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7817 u64 64),(R u65 Z30 65)⟩,⟨(R u88 Z1022 88),Z4945,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4106 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5074,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1964,Z5696,Z1964,Z1964⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6991 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,Z4384,Z496,Z496⟩,⟨Z1413,Z5172,Z1413,Z1413⟩,⟨Z2179,Z6020,Z2179,Z2179⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7369 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4556,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),Z5429,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6540,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7841 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4966,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5594 u120 120),Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),Z6836,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z293,Z4148,Z293,Z293⟩,⟨Z1330,Z5093,Z1330,Z1330⟩,⟨(R (R u39 Z1998 39) u47 47),Z5733,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2939 113),Z7027,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R u60 Z1429 60),Z5325,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2215 u47 47),Z6120,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3206,Z7516,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4608 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5458,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z7720,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1125 88),Z4991,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,(R Z5621 u120 120),Z1867,Z1867⟩,⟨Z2743,(R (R Z6863 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4182,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1354,Z5116,Z1354,Z1354⟩,⟨(R u8 Z2043 8),(R Z5779 u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2990,Z7149,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1462 u124 124),Z5358,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6220,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7556 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z933,(R Z4679 u120 120),Z933,Z933⟩,⟨Z1645,(R Z5495 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R (R Z7750 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,⟨(R u88 Z1175 88),Z5019,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1940,(R Z5659 u120 120),Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z6906,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z466,Z4327,Z466,Z466⟩,⟨Z1389,Z5139,Z1389,Z1389⟩,⟨(R u109 Z2110 109),(R Z5853 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z3012 63),(R (R Z7258 u44 44) u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z605,Z4526,Z605,Z605⟩,⟨(R u93 Z1488 93),Z5397,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6432,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3413,Z7606,Z3413,Z3413⟩⟩,⟨⟨Z986,Z4908,Z986,Z986⟩,⟨Z1749,Z5526,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6712 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32221 ok32221)
