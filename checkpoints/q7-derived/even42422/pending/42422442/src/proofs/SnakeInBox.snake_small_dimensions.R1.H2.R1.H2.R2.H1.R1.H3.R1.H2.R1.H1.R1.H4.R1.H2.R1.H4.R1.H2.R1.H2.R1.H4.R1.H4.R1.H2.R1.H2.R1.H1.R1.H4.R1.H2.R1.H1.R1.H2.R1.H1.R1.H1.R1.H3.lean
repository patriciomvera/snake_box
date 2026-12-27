import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379400274593406222360) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 137997837041672) (lf 97318390292645) (lf 97318390292645)) (node (lf 680011) (lf 96768029392928) (lf 680011) (lf 680011)) (lf 3424599)) (node (node (lf 22541666230281) (lf 9371720694350722990108) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499305) (lf 10402725920) (lf 1499305) (lf 1499305)) (node (lf 1990887) (lf 13959594088) (lf 1990887) (lf 1990887)) (lf 112155286855696)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 1062958374113345606) (lf 614467) (lf 614467)) (lf 140203773485231) (lf 13691805772)) (node (node (lf 35736342732825) (lf 9298167914032467279916) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707854109071898132676) (lf 882780301540491272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3277079) (lf 963886879429279828))) (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (node (lf 11142328842320922066958) (lf 85221547245580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510321749) (lf 107759119400992) (lf 6510321749) (lf 6510321749)) (lf 3309923)) (node (node (lf 7379454317793297612932) (lf 9371864809538799108124) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 516139) (lf 96768164585510) (lf 516139) (lf 516139)) (lf 7852564549) (lf 864780748853870616)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 138004547862632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 65428660084791) (lf 783718705078321192)) (node (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 123159329734856) (lf 114358604791820) (lf 123159329734856) (lf 123159329734856)) (lf 3391789) (lf 1134990677302771728))) (node (node (node (lf 10000343173) (lf 7822284261949826400280) (lf 10000343173) (lf 10000343173)) (node (lf 97318457409704) (lf 96767426330644) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832803997) (lf 96768029949988) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362575901) (lf 108863463579718) (lf 4362575901) (lf 4362575901)) (lf 16040911015) (lf 878297595318222876)) (node (node (lf 18143619768341) (lf 139653010145376) (lf 18143619768341) (lf 18143619768341)) (node (lf 1477220814650114056) (lf 2056308) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 14093884496544902398014) (lf 819754099167117364)) (node (node (lf 88859811120685952352403462) (lf 9298167931624653324364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 1062963870799069198) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 14227767312))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (node (lf 99517749035156) (lf 85222218334230) (lf 99517749035156) (lf 99517749035156)) (node (lf 193520556818524) (lf 108864805060676) (lf 193520556818524) (lf 193520556818524)) (lf 116561319460899)) (node (node (lf 11678113926) (lf 112161863598126) (lf 11678113926) (lf 11678113926)) (node (lf 12953575599) (lf 1130512371275055172) (lf 12953575599) (lf 12953575599)) (lf 68726792233005) (lf 11544059948)) (node (node (lf 1269907) (lf 9371729710346070769708) (lf 1269907) (lf 1269907)) (node (lf 1053954476615417994) (lf 738665108095631368) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3482023) (lf 918839882200670272)) (node (node (lf 11879653541) (lf 1130494775062216712) (lf 11879653541) (lf 11879653541)) (node (lf 1761481) (lf 114359142252564) (lf 1761481) (lf 1761481)) (lf 3457353) (lf 1135006070465789968)))) (node (node (node (node (lf 548883) (lf 9297861658262689251352) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 698136016963354636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810635) (lf 891803990382395424) (lf 1810635) (lf 1810635)) (lf 3391835)) (node (node (lf 79790579942186610048679940) (lf 8264952078723155656732) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581237) (lf 262171) (lf 1581237) (lf 1581237)) (node (lf 1925283) (lf 15973613678) (lf 1925283) (lf 1925283)) (lf 123156241842192)) (node (node (lf 46731190542357) (lf 138550679928886) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 108862053990470) (lf 1663171) (lf 1663171)) (lf 131407344877742) (lf 14362001475)) (node (node (lf 53330676293661) (lf 9371909855430677545006) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 114358336946184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3473693) (lf 1135023667417153620))) (node (node (node (lf 7158066364012550996100) (lf 9297915701458217795608) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 16845471756) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820749) (lf 13288128544) (lf 6241820749) (lf 6241820749)) (lf 3309929)) (node (node (lf 9597722763) (lf 9298167905236374257692) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558540946620442) (lf 1130512369261789222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15369543845) (lf 918823944382414872)) (node (node (lf 7822230218758660702340) (lf 117661435084876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6912794631) (lf 10402840680) (lf 6912794631) (lf 6912794631)) (lf 2072827) (lf 864785697394393132)) (node (node (lf 99517413531813) (lf 9298113876334496874550) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734814781461) (lf 13959790604) (lf 46734814781461) (lf 46734814781461)) (lf 3522861) (lf 810733698323546128))) (node (node (node (lf 11074117765) (lf 7822338305145354944536) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 138002669142036) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 96768164167718) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 918828891447050372) (lf 105564659515436) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107765) (lf 11812429928) (lf 8389107765) (lf 8389107765)) (lf 13282128667113555558440) (lf 864780749122306076)) (node (node (lf 1261025489527685128) (lf 7379472340983537303592) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14027399367) (lf 7231790284410349322248) (lf 14027399367) (lf 14027399367)) (lf 140204511707326) (lf 954862087988478004)) (node (node (lf 8486322024707362447522) (lf 129752774959212) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12618104422856248672326) (lf 8707538824106122330132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506497) (lf 17046683664))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (node (lf 12282388647) (lf 1130534358420930582) (lf 12282388647) (lf 12282388647)) (node (lf 193520556818464) (lf 114362363592772) (lf 193520556818464) (lf 193520556818464)) (lf 107212852920336)) (node (node (lf 18143082831881) (lf 138550143057966) (lf 18143082831881) (lf 18143082831881)) (node (lf 17114325167) (lf 138001863475268) (lf 17114325167) (lf 17114325167)) (lf 1135037413930598604) (lf 12080930868)) (node (node (lf 33537319477261) (lf 7527082324569524437036) (lf 33537319477261) (lf 33537319477261)) (node (lf 12249124504285601153092) (lf 891787497707929608) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3211529) (lf 1008911876090257472)) (node (node (lf 792726454291169416) (lf 1130511267736879112) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101239449) (lf 96767089836054) (lf 15101239449) (lf 15101239449)) (lf 3457357) (lf 1135012667535654928)))) (node (node (node (node (lf 1204357) (lf 95667712540696) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 85221546655756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1827019) (lf 107763951239200) (lf 1827019) (lf 1827019)) (lf 3408225)) (node (node (lf 79791760605869320014209030) (lf 7527091322972686172188) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1581225) (lf 96768030367780) (lf 1581225) (lf 1581225)) (lf 1876069) (lf 878287699444989976)) (node (node (lf 83418980840616371656237074) (lf 116561118134336) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97926681079912863791333380) (lf 129756331991148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 24696963180) (lf 15033983072)) (node (node (lf 53330676293649) (lf 7527136372163099492404) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449665551) (lf 13959757832) (lf 7449665551) (lf 7449665551)) (lf 3309861) (lf 10200743952))) (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 96767426281486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241755165) (lf 1703968) (lf 6241755165) (lf 6241755165)) (lf 3457393)) (node (node (lf 24740957921293) (lf 98967321215016) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466523) (lf 137999850209318) (lf 1466523) (lf 1466523)) (lf 7986815079) (lf 1134996726496591896)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (node (lf 1035937878814244998) (lf 1130534364192292972) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2072701) (lf 954870334929666092)) (node (node (lf 8412490009117514285188) (lf 8265060184905422045248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12544308438262509879316) (lf 96766552965134) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3391797) (lf 11274616848))) (node (node (node (lf 13221798021) (lf 9371864807339775852568) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 10403086356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778327) (lf 130853024677926) (lf 778327) (lf 778327)) (lf 3539325)) (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 130853696135278) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 963877533110681628)) (node (node (lf 1253527) (lf 8265006128515753967656) (lf 1253527) (lf 1253527)) (node (lf 114912455598217) (lf 666607519426314248) (lf 114912455598217) (lf 114912455598217)) (lf 3187075) (lf 1008913530995081268)) (node (node (lf 1384489) (lf 1130481580922486792) (lf 1384489) (lf 1384489)) (node (lf 14430134423) (lf 1062930883167911956) (lf 14430134423) (lf 14430134423)) (lf 3195205) (lf 918828887084204048))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (node (lf 12953510069) (lf 90170355646496) (lf 12953510069) (lf 12953510069)) (node (lf 123709958095056) (lf 129755526299716) (lf 123709958095056) (lf 123709958095056)) (lf 92369915805712)) (node (node (lf 1224996691971768328) (lf 109963242962996) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1441187619047702560) (lf 138001863573572) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1135037413527748780) (lf 13087719478)) (node (node (lf 85837127663781805736280084) (lf 8264961094718503436332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 130306155323595) (lf 74774575579144) (lf 130306155323595) (lf 130306155323595)) (lf 3260685) (lf 963880284506996808)) (node (node (lf 11745468587) (lf 138002669043720) (lf 11745468587) (lf 11745468587)) (node (lf 15101141145) (lf 91269531746326) (lf 15101141145) (lf 15101141145)) (lf 3457359) (lf 1144052852273938448)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 138000521592844) (lf 1433647) (lf 1433647)) (node (lf 2056395) (lf 129754184122400) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 92919001325701) (lf 9298023790048298139676) (lf 92919001325701) (lf 92919001325701)) (node (lf 516157) (lf 90170356203556) (lf 516157) (lf 516157)) (lf 7047258149) (lf 756694357796782104)) (node (node (lf 117108257235091) (lf 139650862661696) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 13959913590) (lf 125907840344261) (lf 125907840344261)) (lf 137455262646450) (lf 17046986878)) (node (node (lf 1351843) (lf 9298113875234985246772) (lf 1351843) (lf 1351843)) (node (lf 123709085556937) (lf 1062924286635638792) (lf 123709085556937) (lf 123709085556937)) (lf 3309863) (lf 810731499300257808))) (node (node (node (lf 4630618117) (lf 9371756720948718764056) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 10403037198) (lf 106114751783085) (lf 106114751783085)) (node (lf 16980386013) (lf 15972810784) (lf 16980386013) (lf 16980386013)) (lf 3309941)) (node (node (lf 81000833945388945089052676) (lf 116559507521576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2056347) (lf 91269867946022) (lf 2056347) (lf 2056347)) (lf 7986798663) (lf 13087506460)) (node (node (lf 963870386017198226) (lf 123159664394326) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 57729259987013) (lf 138004682145902) (lf 57729259987013) (lf 57729259987013)) (lf 16980590812) (lf 864786796906020910)) (node (node (lf 30239724199943) (lf 9371900858127027437632) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832803989) (lf 792723703900438542) (lf 14832803989) (lf 14832803989)) (lf 3359035) (lf 12214255632))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (node (lf 11363464594523139899412) (lf 747682760361295894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 17114603743) (lf 1704112) (lf 17114603743) (lf 17114603743)) (lf 3441023)) (node (node (lf 95667109314694) (lf 98967723868206) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228309039) (lf 11812429942) (lf 4228309039) (lf 4228309039)) (lf 7315693613) (lf 1144021518205829148)) (node (node (lf 1253513) (lf 9371864816135868874792) (lf 1253513) (lf 1253513)) (node (lf 1663051) (lf 936831194992132104) (lf 1663051) (lf 1663051)) (lf 3318163) (lf 954870335600754742)) (node (node (lf 57727112224777) (lf 85221278220296) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761493) (lf 747678909788897300) (lf 1761493) (lf 1761493)) (lf 3162439) (lf 819754091852234768))) (node (node (node (lf 13356032135) (lf 9371702679952213475356) (lf 13356032135) (lf 13356032135)) (node (lf 12953510057) (lf 16845766688) (lf 12953510057) (lf 12953510057)) (node (lf 1990885) (lf 13960265798) (lf 1990885) (lf 1990885)) (lf 105564055535632)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (node (lf 12953567408) (lf 114362498113606) (lf 12953567408) (lf 12953567408)) (lf 8523735087) (lf 13422362691)) (node (node (lf 120956816408724) (lf 7896125292435443646508) (lf 120956816408724) (lf 120956816408724)) (node (lf 130306155323589) (lf 96766150901768) (lf 130306155323589) (lf 130306155323589)) (lf 3457297) (lf 954875276826345539)) (node (node (lf 11068532865973856059428) (lf 1130533257969762312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 761939) (lf 1062963871335940118) (lf 761939) (lf 761939)) (lf 3424597) (lf 6420169582758764707864))))) (node (node (node (node (node (lf 155653) (lf 7822122132363240767512) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 137997837058056) (lf 130304007577771) (lf 130304007577771)) (node (lf 104576584825608356753915930) (lf 90166933094432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473751)) (node (node (lf 40133852274697) (lf 9371729701549977747484) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499289) (lf 16845176864) (lf 1499289) (lf 1499289)) (node (lf 1892547) (lf 13959610472) (lf 1892547) (lf 1892547)) (lf 112163272884240)) (node (node (lf 15944596496403) (lf 112162400469046) (lf 15944596496403) (lf 15944596496403)) (node (lf 680003) (lf 1130533262130511942) (lf 680003) (lf 680003)) (lf 140203773452463) (lf 14228414548)) (node (node (lf 53328528777241) (lf 9372080991117006307372) (lf 53328528777241) (lf 53328528777241)) (node (lf 8117504253868195217548) (lf 107761266884616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3424537) (lf 1008922871206674499))) (node (node (node (lf 1597579) (lf 138548666662936) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 137998105378828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510321741) (lf 13153894432) (lf 6510321741) (lf 6510321741)) (lf 3342691)) (node (node (lf 900812294652502150) (lf 8265096193911231774748) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516123) (lf 138000521805862) (lf 516123) (lf 516123)) (lf 6778560549) (lf 878307490654584856)) (node (node (lf 6641530511650192507012) (lf 138551887888456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8412670172895966150788) (lf 130852286480488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826975031351) (lf 864783498371137576)) (node (node (lf 29140078370853) (lf 7822284278442500816950) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839167571) (lf 9395503116) (lf 5839167571) (lf 5839167571)) (lf 3440941) (lf 1143997876691730448))) (node (node (node (lf 11074084997) (lf 8265006119719660945432) (lf 11074084997) (lf 11074084997)) (node (lf 105564995961004) (lf 138000521658388) (lf 105564995961004) (lf 105564995961004)) (node (lf 16980353229) (lf 11812503588) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 112711552966797) (lf 95669054717996) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389140541) (lf 138001998282822) (lf 8389140541) (lf 8389140541)) (lf 15503777959) (lf 810737553593761820)) (node (node (lf 13745439023113) (lf 139654889193596) (lf 13745439023113) (lf 13745439023113)) (node (lf 1477237857281671176) (lf 2056310) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 14093884496544365527102) (lf 864790095440904244)) (node (node (lf 127005875314855) (lf 9372081013107238862932) (lf 127005875314855) (lf 127005875314855)) (node (lf 65426781003847) (lf 13959806990) (lf 65426781003847) (lf 65426781003847)) (lf 3375425) (lf 14362001424))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 137998776467478) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 114362363478084) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 89620398407696)) (node (node (lf 95667109314694) (lf 116559910174766) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114341567) (lf 114362363895876) (lf 17114341567) (lf 17114341567)) (lf 139104127590605) (lf 13087637548)) (node (node (lf 1269899) (lf 6715425585324827770924) (lf 1269899) (lf 1269899)) (node (lf 1679437) (lf 747672307484590088) (lf 1679437) (lf 1679437)) (lf 3514795) (lf 954868685058244672)) (node (node (lf 97318121808009) (lf 96767426232328) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761433) (lf 1062963871201722388) (lf 1761433) (lf 1761433)) (lf 3375437) (lf 1144013269854748688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371648634557661675544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 698139315498287116) (lf 130304007577741) (lf 130304007577741)) (node (lf 2056413) (lf 114360349671456) (lf 2056413) (lf 2056413)) (lf 3473755)) (node (node (lf 79791760533807327459983364) (lf 9297969746852769595420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482921) (lf 1269792) (lf 1482921) (lf 1482921)) (node (lf 1990851) (lf 130857722298476) (lf 1990851) (lf 1990851)) (lf 123158389325840)) (node (node (lf 46732801155093) (lf 139650191573046) (lf 46732801155093) (lf 46732801155093)) (node (lf 1728707) (lf 16845946950) (lf 1728707) (lf 1728707)) (lf 139654017663150) (lf 14362894422)) (node (node (lf 35736342700049) (lf 9371954891426951331886) (lf 35736342700049) (lf 35736342700049)) (node (lf 8707854109071898083468) (lf 1062963870396416008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3490077) (lf 1144030864524427348))) (node (node (node (lf 1089541) (lf 6641602569237720039448) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 698140415144149006) (lf 131404458762415) (lf 131404458762415)) (node (lf 8389369941) (lf 13959495712) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 1155085) (lf 9372080982320913285148) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 114360350629926) (lf 1564827) (lf 1564827)) (lf 129757741613220) (lf 954852741401444376)) (node (node (lf 7822230220957683957892) (lf 123158993305676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 98531217821732469624815622) (lf 16845291624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2089211) (lf 900827139401121836)) (node (node (lf 125906229502117) (lf 9371954895824997842998) (lf 125906229502117) (lf 125906229502117)) (node (lf 64327135043605) (lf 1062926485121990668) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 864776894657298448))) (node (node (node (lf 13221601413) (lf 7896125281440327368728) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 85222084116500) (lf 12282405043) (lf 12282405043)) (node (lf 6510338135) (lf 11812519974) (lf 6510338135) (lf 6510338135)) (lf 3441021)) (node (node (lf 918828892453707914) (lf 109962706092076) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094009373) (lf 16845766760) (lf 4094009373) (lf 4094009373)) (lf 7449976939) (lf 900827138327379996)) (node (node (lf 1261025489527668744) (lf 8264916056523206393896) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 114912455614601) (lf 7305577260705321746440) (lf 114912455614601) (lf 114912455614601)) (lf 140204511576254) (lf 954870335466537012)) (node (node (lf 8486285992611741450374) (lf 10402881654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12617996332616565440534) (lf 675621315750838292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522881) (lf 1134999473395925008))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (node (lf 12819292327) (lf 85222218432534) (lf 12819292327) (lf 12819292327)) (node (lf 193520556802080) (lf 13960249412) (lf 193520556802080) (lf 193520556802080)) (lf 1335312)) (node (node (lf 18143082815497) (lf 139649654702126) (lf 18143082815497) (lf 18143082815497)) (node (lf 1581121) (lf 1062957274601717828) (lf 1581121) (lf 1581121)) (lf 1135037413930598572) (lf 12080144436)) (node (node (lf 51129505521677) (lf 7822230229749414133804) (lf 51129505521677) (lf 51129505521677)) (node (lf 12249052438445024641036) (lf 114358336356360) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3293449) (lf 1135012670153392192)) (node (node (lf 1400875) (lf 891797947497889800) (lf 1400875) (lf 1400875)) (node (lf 1745097) (lf 1062931982679539734) (lf 1745097) (lf 1745097)) (lf 3490125) (lf 954875276826345488)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 738675560435449868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1826971) (lf 108863462883360) (lf 1826971) (lf 1826971)) (lf 3440993)) (node (node (lf 79791760605869320014209028) (lf 7527136358968959959068) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1581209) (lf 882795697320525860) (lf 1581209) (lf 1581209)) (lf 7315726437) (lf 10939990040)) (node (node (lf 83418980840614172431630340) (lf 117660629778496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115941660810297348) (lf 138004548681836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 24696963176) (lf 16912769148)) (node (node (lf 303139) (lf 8265006135112823734324) (lf 303139) (lf 303139)) (node (lf 1504262754990112838) (lf 1062924286098735112) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 3162407) (lf 756688302966505488))) (node (node (node (lf 4630585349) (lf 7084360455804573614104) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 85221681463310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8389369885) (lf 129749620686880) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 42333143965709) (lf 105564391079976) (lf 42333143965709) (lf 42333143965709)) (node (lf 2056371) (lf 1062940781927301158) (lf 2056371) (lf 2056371)) (lf 7047274567) (lf 1135014318682636312)) (node (node (lf 84023517546404981246148614) (lf 123159530176596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8486466154191170060422) (lf 129752774901868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 14020088513050675216444) (lf 1008900885470511148)) (node (node (lf 8412526037914533249156) (lf 9298077853035035983936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916741) (lf 891790796242812942) (lf 14295916741) (lf 14295916741)) (lf 3424565) (lf 11543085072))) (node (node (node (lf 7231862348606289805445) (lf 9298113859841822457880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 16845537300) (lf 1482805) (lf 1482805)) (node (lf 8523604055) (lf 13960085608) (lf 8523604055) (lf 8523604055)) (lf 3359103)) (node (node (lf 1140973575) (lf 123156845821996) (lf 1140973575) (lf 1140973575)) (node (lf 4362592311) (lf 138004682637422) (lf 4362592311) (lf 4362592311)) (lf 8389501035) (lf 1008895937198424092)) (node (node (lf 10268876937) (lf 8265042157312772997160) (lf 10268876937) (lf 10268876937)) (node (lf 13490495625) (lf 81372987424776) (lf 13490495625) (lf 13490495625)) (lf 3195139) (lf 1144013272338382900)) (node (node (lf 22542605918217) (lf 698139315229851656) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036119) (lf 81371645345812) (lf 14430036119) (lf 14430036119)) (lf 3227973) (lf 954857684640038928))) (node (node (node (lf 13355835527) (lf 6346436651858344083484) (lf 13355835527) (lf 13355835527)) (node (lf 12282405033) (lf 137999715434528) (lf 12282405033) (lf 12282405033)) (node (lf 106994141370981130044981282) (lf 114362497695814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 107213926793232)) (node (node (lf 1204243) (lf 112162266251316) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702560) (lf 107762542362692) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1957999) (lf 12886237248)) (node (node (lf 85837127663781805736280076) (lf 7527136367765052981292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912724082829) (lf 9127067656) (lf 114912724082829) (lf 114912724082829)) (lf 3162383) (lf 1135017068199903304)) (node (node (lf 15772016811) (lf 85221278810120) (lf 15772016811) (lf 15772016811)) (node (lf 1843353) (lf 936856484699471894) (lf 1843353) (lf 1843353)) (lf 3539279) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 112160387203096) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 882790748511567884) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663131) (lf 1441824) (lf 1663131) (lf 1663131)) (lf 3539297)) (node (node (lf 756688309476966532) (lf 7822338307344378200092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 499755) (lf 1062939682415673380) (lf 499755) (lf 499755)) (lf 7852630117) (lf 774708756306296856)) (node (node (lf 99516339658901) (lf 112163608428616) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412670172896167502018) (lf 16846028918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727329415221) (lf 17046683715)) (node (node (lf 1368227) (lf 9371900851529957670964) (lf 1368227) (lf 1368227)) (node (lf 14027423944) (lf 129751499767816) (lf 14027423944) (lf 14027423944)) (lf 3326247) (lf 819738698689216528))) (node (node (node (lf 4630683653) (lf 7527091320773662916632) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783081) (lf 16845488142) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101304989) (lf 950304) (lf 15101304989) (lf 15101304989)) (lf 3342709)) (node (node (lf 81000834017446539126980612) (lf 117659019165736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004372394033306) (lf 16845684774) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 7986798631) (lf 756694358065217564)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 40136939708425) (lf 138004682162286) (lf 40136939708425) (lf 40136939708425)) (lf 139105000063196) (lf 954870335063883822)) (node (node (lf 56628540203047) (lf 9298167925027583557696) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295802005) (lf 936839991487938574) (lf 14295802005) (lf 14295802005)) (lf 3391803) (lf 12885426192))) (node (node (node (lf 2617319431) (lf 94568469331996) (lf 2617319431) (lf 2617319431)) (node (lf 12148170917) (lf 96767426347030) (lf 12148170917) (lf 12148170917)) (node (lf 17114587351) (lf 1441896) (lf 17114587351) (lf 17114587351)) (lf 3473791)) (node (node (lf 9597698182) (lf 100067235512366) (lf 9597698182) (lf 9597698182)) (node (lf 8523341879) (lf 16845766774) (lf 8523341879) (lf 8523341879)) (lf 8389501005) (lf 11275624488)) (node (node (lf 1269787) (lf 9371900844932887904296) (lf 1269787) (lf 1269787)) (node (lf 630859) (lf 8707538817509052563464) (lf 630859) (lf 630859)) (lf 3326211) (lf 1135007169977540662)) (node (node (lf 11342766245) (lf 137997836353544) (lf 11342766245) (lf 11342766245)) (node (lf 15101255881) (lf 936856484565254164) (lf 15101255881) (lf 15101255881)) (lf 3211591) (lf 864790088797028368))) (node (node (node (lf 7305658333200028598407) (lf 7379472334386467536924) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953510041) (lf 107762541953056) (lf 12953510041) (lf 12953510041)) (node (lf 1876163) (lf 13288407110) (lf 1876163) (lf 1876163)) (lf 107215269134352)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 138002669551686) (lf 1597507) (lf 1597507)) (lf 909359) (lf 13423370312)) (node (node (lf 120956816408716) (lf 8265060173910305767468) (lf 120956816408716) (lf 120956816408716)) (node (lf 114912724033677) (lf 11812274184) (lf 114912724033677) (lf 114912724033677)) (lf 3522833) (lf 954875284275494988)) (node (node (lf 11068532857727317475340) (lf 1071941932593037320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 761931) (lf 1062931982680129558) (lf 761931) (lf 761931)) (lf 3473749) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 90119) (lf 7895909108658213191704) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 10402988040) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827037) (lf 11006148640) (lf 1827037) (lf 1827037)) (lf 3490135)) (node (node (lf 40134926016521) (lf 7379508363183486566428) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953493673) (lf 129752774836256) (lf 12953493673) (lf 12953493673)) (node (lf 1892515) (lf 1704040) (lf 1892515) (lf 1892515)) (lf 116559171977232)) (node (node (lf 29139004465171) (lf 117659958689846) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 1130534361642156102) (lf 1614019) (lf 1614019)) (lf 139654017663206) (lf 14227767363)) (node (node (lf 35736342732817) (lf 8264961095818015064110) (lf 35736342732817) (lf 35736342732817)) (node (lf 8707800064226900869260) (lf 936857583271591944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3391773) (lf 1008922877850550356))) (node (node (node (lf 1335443) (lf 139648178307096) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1062934733606715404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389402717) (lf 114362497417248) (lf 8389402717) (lf 8389402717)) (lf 3178857)) (node (node (lf 900812294652502148) (lf 9298113862040845713436) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1007679) (lf 1130511269750145062) (lf 1007679) (lf 1007679)) (lf 15906676933) (lf 900809545872900120)) (node (node (lf 7822122132367603810436) (lf 139651399532616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630279) (lf 138004682096744) (lf 1630279) (lf 1630279)) (lf 1024123) (lf 954870334661230632)) (node (node (lf 88255274378863047984037892) (lf 9298023804341949300790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8929188018558074372242) (lf 11812306956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3457325) (lf 10469212176))) (node (node (node (lf 13221568645) (lf 9298023787849274884120) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961000) (lf 882790749048438804) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832738461) (lf 13959987236) (lf 14832738461) (lf 14832738461)) (lf 3375485)) (node (node (lf 774704907278172292) (lf 98967589650476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094074925) (lf 13960085659) (lf 4094074925) (lf 4094074925)) (lf 130857387475110) (lf 819744752848519196)) (node (node (lf 18143619768329) (lf 6641602578033813061672) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912455614661) (lf 630578716770140168) (lf 114912455614661) (lf 114912455614661)) (lf 115457101795695841518534718) (lf 900818892459933748)) (node (node (lf 127005875364007) (lf 85221547401228) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834326425623) (lf 1062927584633618446) (lf 47834326425623) (lf 47834326425623)) (lf 3408193) (lf 15033171984))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 1062934734277804054) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348640) (lf 1062963874422947908) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 107212584452112)) (node (node (lf 9346855575561) (lf 117659421818926) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292335) (lf 138002669535300) (lf 12819292335) (lf 12819292335)) (lf 130307497500845) (lf 11678277678)) (node (node (lf 1286173) (lf 7084360466799689891884) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 96766150311944) (lf 42336231399437) (lf 42336231399437)) (lf 3547567) (lf 954870336271843392)) (node (node (lf 11342749833) (lf 138000521560072) (lf 11342749833) (lf 11342749833)) (node (lf 15101239497) (lf 81371780251668) (lf 15101239497) (lf 15101239497)) (lf 3391821) (lf 918839882200645648)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1130484879725854732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810587) (lf 91266444738592) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 79791760605864921497911300) (lf 9371756723147742019612) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482905) (lf 2056224) (lf 1482905) (lf 1482905)) (node (lf 1990819) (lf 15838658668) (lf 1990819) (lf 1990819)) (lf 138551552344080)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 13959913576) (lf 1613893) (lf 1613893)) (lf 139654017630382) (lf 15033720928)) (node (node (lf 53328528744465) (lf 7527091336166825705524) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746447) (lf 114358337044488) (lf 5033746447) (lf 5033746447)) (lf 3178789) (lf 1144052856904466556))) (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 85221680873486) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820701) (lf 129756331606048) (lf 6241820701) (lf 6241820701)) (lf 3375473)) (node (node (lf 15944059559947) (lf 94569274638376) (lf 15944059559947) (lf 15944059559947)) (node (lf 2056383) (lf 138002669289510) (lf 2056383) (lf 2056383)) (lf 1892455) (lf 1008895936929988632)) (node (node (lf 7822230220957885309060) (lf 138552156323916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1035945575462789314) (lf 2056296) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2056435) (lf 918828892922937388)) (node (node (lf 6641602578041397330052) (lf 7822338327135587500096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308438262509879364) (lf 129751768203276) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3506479) (lf 954848888546885648))) (node (node (node (lf 11074183301) (lf 8265060162915189489688) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 137998642249748) (lf 12148170899) (lf 12148170899)) (node (lf 794719) (lf 1062963872409681958) (lf 794719) (lf 794719)) (lf 3473789)) (node (node (lf 7527046286980775231620) (lf 112161729380396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8389107757) (lf 129754184507500) (lf 8389107757) (lf 8389107757)) (lf 16040960235) (lf 918841536836894748)) (node (node (lf 10268893321) (lf 7379481348182792060968) (lf 10268893321) (lf 10268893321)) (node (lf 13490512009) (lf 666607518621007880) (lf 13490512009) (lf 13490512009)) (lf 1148555359906676926) (lf 963869287243235380)) (node (node (lf 8486322021408760414342) (lf 698134917183275016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248672278) (lf 82473304375316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3547567) (lf 810742494416699408))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (node (lf 12282290327) (lf 10403102742) (lf 12282290327) (lf 12282290327)) (node (lf 15101321425) (lf 1062957271447568452) (lf 15101321425) (lf 15101321425)) (lf 548880)) (node (node (lf 1224996691971784716) (lf 100067638165556) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1441187619047702560) (lf 1130533261996294212) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1067481769849749676) (lf 12215148598)) (node (node (lf 85835946946058649289785356) (lf 9297969755648862617644) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12249124504285601153036) (lf 74773770272776) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3326217) (lf 918844288233209928)) (node (node (lf 3154485291) (lf 1130512367248523272) (lf 3154485291) (lf 3154485291)) (node (lf 1745049) (lf 10066591766) (lf 1745049) (lf 1745049)) (lf 3539277) (lf 1135019264605519888)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 747682759690207244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728715) (lf 13960085536) (lf 1728715) (lf 1728715)) (lf 3473761)) (node (node (lf 92919001325703) (lf 7822284264148849655836) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384601) (lf 891802896575283236) (lf 1384601) (lf 1384601)) (lf 7852597349) (lf 10201096216)) (node (node (lf 83418980840616371656237060) (lf 123158187999296) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97926681115943859833552900) (lf 138004682899566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986913395) (lf 16912449603)) (node (node (lf 319523) (lf 9371810779537410097204) (lf 319523) (lf 319523)) (node (lf 1504262754990112782) (lf 74774576168968) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 3211559) (lf 774702701744422928))) (node (node (node (lf 1409392645) (lf 7527082313574408159256) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 137998239596558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101305045) (lf 852000) (lf 15101305045) (lf 15101305045)) (lf 3178869)) (node (node (lf 42334217707533) (lf 109962437656616) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400987) (lf 1130533259983028262) (lf 1400987) (lf 1400987)) (lf 7047274535) (lf 10940022812)) (node (node (lf 819738705199775878) (lf 138552693194836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1035945575395639430) (lf 138004547928172) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14020088513050138345532) (lf 1135014320024813612)) (node (node (lf 8412526040113556504708) (lf 8265096213702441074752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916693) (lf 114358739009550) (lf 14295916693) (lf 14295916693)) (lf 3473717) (lf 11677319184))) (node (node (node (lf 1105927) (lf 9371900836136794882072) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 85222217744406) (lf 64324987412501) (lf 64324987412501)) (node (lf 1040479) (lf 129756332163180) (lf 1040479) (lf 1040479)) (lf 3383707)) (node (node (lf 3154255887) (lf 138550008840236) (lf 3154255887) (lf 3154255887)) (node (lf 4362592303) (lf 11812429940) (lf 4362592303) (lf 4362592303)) (lf 68726792478797) (lf 1134996726765027356)) (node (node (lf 10268876937) (lf 9298059825442386935848) (lf 10268876937) (lf 10268876937)) (node (lf 14027399305) (lf 675614713043927048) (lf 14027399305) (lf 14027399305)) (lf 3219847) (lf 900827140072210486)) (node (node (lf 57727112241189) (lf 698140414741495816) (lf 57727112241189) (lf 57727112241189)) (node (lf 999917328870719638) (lf 9932374036) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293509) (lf 1135001672419213328))) (node (node (node (lf 11208417415) (lf 7379454319987958022172) (lf 11208417415) (lf 11208417415)) (node (lf 12282405017) (lf 137999849668640) (lf 12282405017) (lf 12282405017)) (node (lf 1892581) (lf 1062963874557165638) (lf 1892581) (lf 1892581)) (lf 95668450738192)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028256) (lf 13154607172) (lf 175926223028256) (lf 175926223028256)) (lf 909415) (lf 12885450816)) (node (node (lf 85837127663780156267462668) (lf 7822284272944942678060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130305886871693) (lf 792723703497785352) (lf 130305886871693) (lf 130305886871693)) (lf 3375377) (lf 1135017070347386952)) (node (node (lf 1417261) (lf 137997836943368) (lf 1417261) (lf 1417261)) (node (lf 1646745) (lf 936857584211116054) (lf 1646745) (lf 1646745)) (lf 3375445) (lf 6198808653873847435288)))) (node (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 891797947766325260) (lf 34637770711055) (lf 34637770711055)) (node (lf 9224371956932425629850) (lf 891820483057057824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162467)) (node (node (lf 900803497552822404) (lf 7896125283639350624284) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 499739) (lf 1071946881670430756) (lf 499739) (lf 499739)) (lf 7315693637) (lf 878296495538143256)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (node (lf 7822338331541218279556) (lf 2056400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727329169461) (lf 17047249022)) (node (node (lf 1400995) (lf 9298167918430513791028) (lf 1400995) (lf 1400995)) (node (lf 15034097868) (lf 130851011411976) (lf 15034097868) (lf 15034097868)) (lf 3162411) (lf 864774695634010128))) (node (node (node (lf 4630814725) (lf 7822239225953552613400) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 698140415546802196) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804045) (lf 966688) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 81000834017453136398098436) (lf 123156577386536) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362575925) (lf 107763951951940) (lf 4362575925) (lf 4362575925)) (lf 6912794663) (lf 774708756574732316)) (node (node (lf 963870386017198214) (lf 139652339056726) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 57729259986953) (lf 16846274670) (lf 57729259986953) (lf 57729259986953)) (lf 139105000063196) (lf 1135014320159031342)) (node (node (lf 88859811084653856798556166) (lf 9372081002112122585152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510330671253) (lf 108861181181966) (lf 121510330671253) (lf 121510330671253)) (lf 3506491) (lf 13422362640))) (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (node (lf 12148170901) (lf 138000521674774) (lf 12148170901) (lf 12148170901)) (node (lf 139653010940118) (lf 15839133804) (lf 139653010940118) (lf 139653010940118)) (lf 3506559)) (node (node (lf 95667109314694) (lf 105564793733166) (lf 95667109314694) (lf 95667109314694)) (node (lf 8523341871) (lf 1441819) (lf 8523341871) (lf 8523341871)) (lf 8389500973) (lf 11274838056)) (node (node (lf 237595) (lf 9298167911833444024360) (lf 237595) (lf 237595)) (node (lf 614411) (lf 675614718815289352) (lf 614411) (lf 614411)) (lf 3350935) (lf 1144014371850010678)) (node (node (lf 11879653543) (lf 738675560167014408) (lf 11879653543) (lf 11879653543)) (node (lf 1843415) (lf 882786897804951572) (lf 1843415) (lf 1843415)) (lf 3260743) (lf 900818886352863248))) (node (node (node (lf 1122313) (lf 7895981168451274506268) (lf 1122313) (lf 1122313)) (node (lf 1581239) (lf 108862053597216) (lf 1581239) (lf 1581239)) (node (lf 1876131) (lf 129755660517446) (lf 1876131) (lf 1876131)) (lf 109962102112272)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 108862053875782) (lf 565315) (lf 565315)) (lf 8523735147) (lf 13691543628)) (node (node (lf 990878240020267148) (lf 9371900847131911159852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323533) (lf 936856483759947784) (lf 130306155323533) (lf 130306155323533)) (lf 3277077) (lf 1008918473160097859)) (node (node (lf 11068532865973856059404) (lf 1130534357481406472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 778323) (lf 129752439291926) (lf 778323) (lf 778323)) (lf 3359063) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 548875) (lf 8264843990133075312664) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 16845438984) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810643) (lf 96768163627040) (lf 1810643) (lf 1810643)) (lf 3359067)) (node (node (lf 40134926082057) (lf 7822230220953321111580) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953493657) (lf 138004547862560) (lf 12953493657) (lf 12953493657)) (node (lf 1925315) (lf 15839395948) (lf 1925315) (lf 1925315)) (lf 116561319460880)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 138001997791302) (lf 1630403) (lf 1630403)) (lf 1144045712696983726) (lf 14228676692)) (node (node (lf 53328528777233) (lf 9371765740242601426990) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854109071898132620) (lf 108860778528776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3440925) (lf 1135023665269669972))) (node (node (node (lf 1597587) (lf 7527028270378879615000) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 85221547360268) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510321693) (lf 108858631045152) (lf 6510321693) (lf 6510321693)) (lf 3211625)) (node (node (lf 1006739467) (lf 9371900838335818137628) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 891803996086911014) (lf 417835) (lf 417835)) (lf 15906676901) (lf 900827138058944536)) (node (node (lf 7822230220957885309074) (lf 116561923440716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 5839069255) (lf 16845275240) (lf 5839069255) (lf 5839069255)) (lf 1040507) (lf 819749701120606252)) (node (node (lf 88255274414891845003001860) (lf 7822338321638029361206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1744981) (lf 1062963870664851468) (lf 1744981) (lf 1744981)) (lf 3506477) (lf 756690501989793808))) (node (node (node (lf 10000375941) (lf 8265042148516679974936) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944616) (lf 114359612375060) (lf 105564995944616) (lf 105564995944616)) (node (lf 16980353181) (lf 1062939679798427684) (lf 16980353181) (lf 16980353181)) (lf 3391869)) (node (node (lf 918820095354028164) (lf 100067101294636) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094074909) (lf 16846028976) (lf 4094074909) (lf 4094074909)) (lf 7047028777) (lf 878301993364799516)) (node (node (lf 18143619751945) (lf 6715389554328785485864) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490512069) (lf 666607513789169672) (lf 13490512069) (lf 13490512069)) (lf 140204511707358) (lf 900827139937992756)) (node (node (lf 6715398561535624495238) (lf 11812429947) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 65426780905495) (lf 130851414065166) (lf 65426780905495) (lf 65426780905495)) (lf 3473729) (lf 16912449552))) (node (node (node (lf 9597689991) (lf 112160655638556) (lf 9597689991) (lf 9597689991)) (node (lf 11437512784544503578646) (lf 1071941933532561430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457348640) (lf 114362363576388) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 89620666875920)) (node (node (lf 18143082831885) (lf 123156980039726) (lf 18143082831885) (lf 18143082831885)) (node (lf 17114325175) (lf 107762542248004) (lf 17114325175) (lf 17114325175)) (lf 139104127393965) (lf 13087653934)) (node (node (lf 18143888187405) (lf 7379508371979579588652) (lf 18143888187405) (lf 18143888187405)) (node (lf 59928551661581) (lf 882780298318970888) (lf 59928551661581) (lf 59928551661581)) (lf 3178761) (lf 1008911880586788928)) (node (node (lf 11879653513) (lf 882790748243132424) (lf 11879653513) (lf 11879653513)) (node (lf 1843413) (lf 747680004065984534) (lf 1843413) (lf 1843413)) (lf 3440973) (lf 954868679756480528)))) (node (node (node (node (lf 1138821) (lf 94568200896536) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 698140415009931276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827027) (lf 11140382752) (lf 1827027) (lf 1827027)) (lf 3375457)) (node (node (lf 79791760605869319544422404) (lf 7084369465202851627036) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953395353) (lf 747687708499165220) (lf 12953395353) (lf 12953395353)) (lf 8929278100447367282850) (lf 734172511369134104)) (node (node (lf 46732801187861) (lf 112163071557696) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 16846028904) (lf 46734412161093) (lf 46734412161093)) (lf 7449976937) (lf 15033172035)) (node (node (lf 53330676293657) (lf 7822239241346715402292) (lf 53330676293657) (lf 53330676293657)) (node (lf 6375923727) (lf 114358337060872) (lf 6375923727) (lf 6375923727)) (lf 3195173) (lf 702645106632753168))) (node (node (node (lf 1409359877) (lf 7822194189957278826520) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 738675560569667598) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8389369933) (lf 130855843250208) (lf 8389369933) (lf 8389369933)) (lf 3408241)) (node (node (lf 15944059559941) (lf 95668786282536) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466539) (lf 91269867831334) (lf 1466539) (lf 1466539)) (lf 7449944167) (lf 1008913529116033048)) (node (node (lf 47832447000599) (lf 139651667968076) (lf 47832447000599) (lf 47832447000599)) (node (lf 963880284776317062) (lf 1071986464089030764) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056427) (lf 918841537910636588)) (node (node (lf 8412526040113757855906) (lf 7896125303430559924288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12544200348022960848916) (lf 675618011578810382) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3522863) (lf 1144000075715018768))) (node (node (node (lf 13221666949) (lf 9298077831044803428376) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 1062934734143586324) (lf 16308953267) (lf 16308953267)) (node (lf 8523620447) (lf 1062940779310055462) (lf 8523620447) (lf 8523620447)) (lf 3506557)) (node (node (lf 918828892453707908) (lf 116559775957036) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107741) (lf 138004548419692) (lf 8389107741) (lf 8389107741)) (lf 9224444023324234301610) (lf 954852741669879836)) (node (node (lf 10268893321) (lf 8264961092519480180776) (lf 10268893321) (lf 10268893321)) (node (lf 14027399365) (lf 8707529810309797806088) (lf 14027399365) (lf 14027399365)) (lf 1148555359906676926) (lf 1008905279020490804)) (node (node (lf 8486322024707295297670) (lf 698136016694919176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134471) (lf 891794094777696276) (lf 14430134471) (lf 14430134471)) (lf 3178821) (lf 864785690750451728))) (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (node (lf 855784546461073558) (lf 16845553686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305041) (lf 13154189380) (lf 15101305041) (lf 15101305041)) (lf 1597456)) (node (node (lf 1224996691971784712) (lf 105565196386356) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 175926223028284) (lf 1130534361507938372) (lf 175926223028284) (lf 175926223028284)) (lf 1135037413930401964) (lf 12214362166)) (node (node (lf 85837127537679366701088780) (lf 9371756731943835041836) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 114912724082885) (lf 1062924286098145288) (lf 114912724082885) (lf 114912724082885)) (lf 3244301) (lf 954873083104755784)) (node (node (lf 90068884478223274941366282) (lf 114359612276744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843401) (lf 90170020102166) (lf 1843401) (lf 1843401)) (lf 3359055) (lf 1144030862041055248)))) (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 96767426265100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728667) (lf 11812012064) (lf 1728667) (lf 1728667)) (lf 3490145)) (node (node (lf 110511187370119) (lf 8265006121918684200988) (lf 110511187370119) (lf 110511187370119)) (node (lf 864791196094234776) (lf 1130512369127571492) (lf 864791196094234776) (lf 864791196094234776)) (lf 7047258181) (lf 13087473688)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (node (lf 117111747322053) (lf 16846028916) (lf 117111747322053) (lf 117111747322053)) (lf 7852679219) (lf 16913031292)) (node (node (lf 352291) (lf 9371864822732938641460) (lf 352291) (lf 352291)) (node (lf 1504262754990080014) (lf 9127657480) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 3260711) (lf 783709901133381648))) (node (node (node (lf 2483134469) (lf 9297969744653746339864) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 1062934733740933134) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101305037) (lf 15838576672) (lf 15101305037) (lf 15101305037)) (lf 3228021)) (node (node (lf 42334217805837) (lf 112161460944936) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056363) (lf 1130534359494672422) (lf 2056363) (lf 2056363)) (lf 7449927719) (lf 10469531676)) (node (node (lf 963853893275631750) (lf 139652204838996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1646665) (lf 16846258284) (lf 1646665) (lf 1646665)) (lf 16980590828) (lf 1144021519279570988)) (node (node (lf 30239724216359) (lf 9298113881832055013440) (lf 30239724216359) (lf 30239724216359)) (node (lf 117112149942421) (lf 9529720846) (lf 117112149942421) (lf 117112149942421)) (lf 3424567) (lf 12080021520))) (node (node (node (lf 1006706695) (lf 9371909843336049639448) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 738675561106538518) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101321431) (lf 130855843790958) (lf 15101321431) (lf 15101321431)) (lf 3408255)) (node (node (lf 9961448974183116652550) (lf 139649520484396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8523358271) (lf 16845766772) (lf 8523358271) (lf 8523358271)) (lf 8389501029) (lf 1135014318951071772)) (node (node (lf 1253525) (lf 9371846801737359360040) (lf 1253525) (lf 1253525)) (node (lf 936859236700815496) (lf 7305586267904576503816) (lf 936859236700815496) (lf 936859236700815496)) (lf 3293443) (lf 954863187500105782)) (node (node (lf 57727112241161) (lf 1130485978969063432) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101255893) (lf 738671710534139924) (lf 15101255893) (lf 15101255893)) (lf 3342661) (lf 1144008871808172048))) (node (node (node (lf 13355901063) (lf 8264898035527627112476) (lf 13355901063) (lf 13355901063)) (node (lf 1499317) (lf 11812429856) (lf 1499317) (lf 1499317)) (node (lf 1925349) (lf 114362497794118) (lf 1925349) (lf 1925349)) (lf 98966985670672)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (node (lf 175926223011872) (lf 16845930564) (lf 175926223011872) (lf 175926223011872)) (lf 1040495) (lf 13087801408)) (node (node (lf 86321998758028) (lf 8265006130714777223212) (lf 86321998758028) (lf 86321998758028)) (node (lf 121510062301381) (lf 792724803009429512) (lf 121510062301381) (lf 121510062301381)) (lf 3408145) (lf 1144024269602144328)) (node (node (lf 59926403915789) (lf 1062934733338279944) (lf 59926403915789) (lf 59926403915789)) (node (lf 778333) (lf 114359276470294) (lf 778333) (lf 778333)) (lf 3391829) (lf 6346382606463792283672)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 114359612309516) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810525) (lf 114362363183136) (lf 1810525) (lf 1810525)) (lf 3195235)) (node (node (lf 900812293645844612) (lf 8265060165114212745244) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1007677) (lf 16845668388) (lf 1007677) (lf 1007677)) (lf 7315693605) (lf 810737553325326360)) (node (node (lf 117108257235077) (lf 117661166649416) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412634141899923931268) (lf 129752774836328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13724904574675183108148) (lf 774711505823563816)) (node (node (lf 1466531) (lf 9372080995515052818484) (lf 1466531) (lf 1466531)) (node (lf 15034097864) (lf 96766418747404) (lf 15034097864) (lf 15034097864)) (lf 3326251) (lf 954846689523597328))) (node (node (node (lf 9463472261) (lf 7527136356769936703512) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544936) (lf 85222083526676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16980353237) (lf 792724804888477732) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 112710479093899) (lf 138549740404776) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362575917) (lf 138001864065092) (lf 4362575917) (lf 4362575917)) (lf 16040911047) (lf 878296495806578716)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 1269876) (lf 57729259970569) (lf 57729259970569)) (lf 14093884496544902529118) (lf 1144009973803499566)) (node (node (lf 88859811120682653817520134) (lf 8265096220299510841420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990909030104334484) (lf 114358739599374) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522875) (lf 13690830864))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (node (lf 12148056213) (lf 891797948437413910) (lf 12148056213) (lf 12148056213)) (node (lf 1843297) (lf 936857587298123844) (lf 1843297) (lf 1843297)) (lf 3539327)) (node (node (lf 11678113930) (lf 109962840309806) (lf 11678113930) (lf 11678113930)) (node (lf 12953575607) (lf 2056368) (lf 12953575607) (lf 12953575607)) (lf 7315497005) (lf 13087604776)) (node (node (lf 1286299) (lf 9372080988917983051816) (lf 1286299) (lf 1286299)) (node (lf 15772262603) (lf 82472499068936) (lf 15772262603) (lf 15772262603)) (lf 3449251) (lf 918839888039215168)) (node (node (lf 97318121824393) (lf 747682759421771784) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101255833) (lf 936857584076898324) (lf 15101255833) (lf 15101255833)) (lf 3293511) (lf 954862082686615568))) (node (node (node (lf 13745036271623) (lf 8264916049926136627228) (lf 13745036271623) (lf 13745036271623)) (node (lf 12282306713) (lf 13959913504) (lf 12282306713) (lf 12282306713)) (node (lf 1925351) (lf 129756331606120) (lf 1925351) (lf 1925351)) (lf 109964249595920)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 138001997692998) (lf 581699) (lf 581699)) (lf 8523735087) (lf 13690830915)) (node (node (lf 18143888220177) (lf 9371909854331165917228) (lf 18143888220177) (lf 18143888220177)) (node (lf 130305886822541) (lf 8707745983091911983112) (lf 130305886822541) (lf 130305886822541)) (lf 3326229) (lf 1135019269370642508)) (node (node (lf 11068532865973856010252) (lf 85221278908424) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 778315) (lf 747687700647411744) (lf 778315) (lf 778315)) (lf 3408215) (lf 7084252369413516525592))))))
set_option maxRecDepth 524288 in
private def p18891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f60af817c836b06640da41b3833206ca0d7c199035d06c60cc81b0838f066c0e3431d860a0c72191c3050645133e29784ce8a7314a429c45378a5214da199c307066509460cf8250874b0c2c1d241ad833206b22e5c2cf0b950c7e182831e86370c1418d4d5185ce33fa31ec0790c79338e1828ce29977110c65d462586f60c7a0dfc4b5032a18940df4d4f80d6066c0ef822703953536261834d19b9352e0f3809a9a9312fc66e4cab83a2028a2acc4a50ab116f61728caa8b17162c15486190b79166e2e0859a84d309a415d4311807202d41884cef889e33ba312c6250991351e30885f78c9217da1deccb905d90ede1de83b686270bf41894d4581ca02326a1c3af0bee19246a0c61108c134fe24a8d22876b0ed420e40a980e602a2320c4a10756147a2b9c6410ae534b60aa8041014116e632a85b90551325e0aa8041013930ee0cd8c3a86430c141904559860a012c2ac46438996325a30fc0f50265177e24184850051175617f8265097234dc69685de8ab30dfc18f41cd8c86187c239409383360732048c5590ba900060488001012534f617e8033062534ee26685089a73065425d8265037d34de0ca84bd037d34d60ac8d3383ce028a116c22d01bd34c631484c89a5f0eec09245db8ba2176a696c60d0b3134ae145823e9a5301e465045dd85fa018c19c83c709721774099462b84ca18aa2eec5810bb912e625c83c7065515ae306856a8c5706543154d278022003409a4cd5801a04da315c4b500c206fa196c307065916063158580866301cc1984c3b80f233524b6c2c3057a0afc4b6413d88161014173854a827304f400c813897ab30ec602825717a913c65a38b7104ae2d82277c199009206b223bc4f108ee13ba692c64d0b4b18cc2d245a98b9a16a2691c4b3099134860f682229a3f12a40da43b7876e107268ec0b5174d3276349818b0de5227e29384f71939069605a889e806f064c01b81f70349346e62a8c5718a7143c62945bf8a76346a2dbc2a90b9a16fa133c2670cb218fc2db4d1b904234660bf886c9a2f110417b4d159a2a345c0c888169a2f208468ac18d03162452689c2e10a0d3446688818b030a1fca688c81702fe218a096c53b0259343e0b1815f018d02a605480da9a1b006c2474d0b85fe01941954d098336130424743d18a1a159a07fc0ff07a20e92312c50d0c4917662ec86410acd0eb61d6864b0bf318fc2fc4d078a4a3272682c30506a6011419042ef85aa0bba681c2fd0621340632085d8980f300460b81d5180d28f60c981a493ab033c4ea814113a5033e0a381451479032e1ad842306d5003e065800f019d33fe295845b0a9533b616a8cec99fb0b34270853499f7064467cc46719ef0bcc2e4c6170c32172267ac52b05c611642a54cf388b2153229ec529087e14f2678c42f09b632722a6c52b05c6153229dc18d030e1fca096c12d100e0614421412d82fe062c44b4127888614ea052c127002204b2051c0a5001a028a2aac04f0639154e00585550aa5103e295854b081e1462677c4670a8633a664d860e9813052c5d9c6130b0718fc2c14baf85d2153a070c05b00ba015c0758baf1766304c604805501c12f9e24c81a4975f03ac02c805b00ae01546748baf17ce2fa4070c22701c115fe183857e99d303ac02d805700aa33a460a8bb51816089c136863c99db0b0c1794ceb857e32522a7c52b0a9d33a602a832f860e0cba673c34919b93396182819900a200a231cc379073515662ac863899c712a4028831e99c318342ea458f8c86163a197c3d306920cba2bfc3d306920cca07dc0fb057515762ae857e99bf0c1c1974cdd860e0cc266dc4c3046132861838cda8be332842f84cdb89860cc20e7c19b039d05ee07c8134823f10ec0bd41198232047c0144179888205e2302c60508cd0cd618384c3066933460af8cd08c7b066c26181ce873310dc1cc83828adf18f42b74cd982be05ea2f7c6550bdd15f6315857c99af14a429d45d18c86174266ac4c3039917f632a85fc99a7161430845618ac217c22d0c6490b41181632386108c031864302455f8abe1802667c15f199d3346222817a992311146484c9788e6325c2e74ccf888e05ea2a4c52b0a9133360b180da8c5b18b42884ccb83e208c2664c47508ee1412663c5630c9d194e05584d1197918b632986550c59331665684dd0c9a1444318c5610c6132b61658cac9987326c322453f8a4e115427b853e998309bc1578234997f06740cf82ba997b07c41094c958a4e13dc64a4cbb8a52139c29e45cb8a4a172a65cc5c50b0b19242c2459d994a0bba2a8c5510b3a07ba2d8c6490b6132de184830b083919f633f867d005132d61d183b099670e8c1e64cb184b632a2657c4dd03f932b621984dd0a6932ae1258ca983e20aea653c15d086605c2652c6470b8932661fb8c989947046c17b45cb886614ca2c9c58d0a1b19042c9450b8a1611fc28640df81be005c07045658aca172a2d7c5650b5d18762a8861d08e53286319865a993f088c31685ab8caa16aa64ec5110a6a18bc323c6490c8d326e32a865299330fec1ca4c978c82187264ac2d708aa150c649c2f30ca619542e14c9182be030c0bd45638ac6162a647c15d016205cc07685778b0a19242bb446b889a119a0bcc15f023a05e217bc15f02f10bd617b829905e911a623583f708d1) (ReplayFast.packedGroup 6 0x103420d830d0712285c56682b504261b32702c16714ed380e2d98a849c030d246a44dff84ee024a6fec059028602226fcc5910ad60382693c26d1a4d2a560b0813f0286295c13681348e5b2a4c19d8a948c3f01640a1861e8d9b0d9c4664683856a084c20d8161081a058c5668a170d062a440fb86cd1bf20e22366ca9103ee05840b1872d06ce2b1455e83050052066c23e8aa1063e0d444f181e903a61c7a341ca17159a0ad4109841b02c2057c2068163033233940148389157a0d9c39786cd01621a0a6fdc16102c606c40cc847b00511cb60b081630e5a1cbc0144df9860a1b840144df7887e14e26eec1911bb937d605b81729b03108c05b81731b0237a26f9c4271b2137c666780471b3937be0c4818f0f1d37b6227852702ba109c2ab41c3838607a26f5c30506120e026f4c4231b89379e04080f09bcb109c0c38dde9bc711346f0c427030e377c2bdccd308cd07fe2bd861a83f707fc14d81fa9bbf0b2c05881729bbb061c4314ddb8d92061c33c4dd9873e0e12631cc6317120cec6394dd7888e335a6cec44705ed345e15f8d988c0f108c6cf8606994710ec6514c5d88b211c248ecccf06fa049a325c0ab02ed0ec61d8864a916b046c0bb45af894e06c2111c2230b5e0e523dec42f0a6905ee136807502f5168e1628249034609642d181fe8c03310c62e85b5894e06ba2d9c6011196367449187bd121a23c426e82cd04fa0a441498901116a206412481a3123a09642da85b30b4a192c6eb81fe923b0404083810b10ca345c48e48f1851223c26ebc5350b9a02ac2128865023e24826eac2db1b51374e2d582229ba3129c66b4dcf84760be26e6c4430a7136766ce8daf124136763de890d0526367440c4dcb89be37126ccc1ed03f91ef63de8d989b9310bc30345a38b66168a6e3c101075d37161ad836c9b870b5c6e0c4f708aa18b26dec3e7123918063008dbd1b310ec62fc83b09b7f170c64d8da88b77002c2dd4dbd8c021ef63de819107e624826d4c4551b5136ee06a8bc68c0318044864d9d831a1ef26cbcd9d0cb9237e164851d0a65180614988190f7a06344908cf5124a36246cb88df0526206427c827d07ce0f74480891d1982247c22983a30a4615141e6c6010799366e316851107fe366c3174db9888e055c17b4db788b20b9e173854a9b6b326c6d44db3894a0c826d8cca50a6936be21c853886d314d42e083689b5b136c1b44dab89820722624c1d3189136a627b85429b4f0b8c17c8da5999e111c1058cd69b1308e46c44da386b60e526d0c4f90c59367e3278d9d8bd61182316c62d0a85366e2f2836c9b3320640c587bc9b2f0b7446f4d9589a2084a6c9c4ff0a85364608381709b1f150c2f883949b1b0b8c17c4d8b82420bda6c4c2e105f1361e21d82f69b0b148c2a04d83858a10a405b8175821e05d22d7c5af0be536062f485888c03180432e45c18b82193a1b0c361083906b602681ac9aff01dc66f4cf18ad618a467840e1811e03840004d7d8ad618a46914cc588b2152a201c3ab19890d762e8805b032a00cc24b85530626340c1ae8429072a15842014d7b84a6055c0524d71895235c26bcc07504da024a2ffc5ff079135de025831c995f0d1c6574323895201441914d758066023a6b9c4af099134c66988d45805a015c6a24d7180a20c82698c56b1a6135be1a28d6a9ad3125c6b44555877615526b6c4a9069e35ae025860c9ad30c4c681842907460db42f48402899f097c0d943d1896e00b407283d086bf0d7c26743d1843e02341e881bc9acf089c06e41cb8986072a100c201057517662ec808a9ac700f419c8d63034d359623a8cdc9ac7163c3138d229ac312a40d94d5f895206c26aec2070361356e034814d013535660ac809a9aaf056405143b98236352a1c5c4b503ae06f21c2c38508120e2a1dac3b90769355623285570c21354e1f5812483e707cc2474d4b888a0bda68cc4a509d133f621b838099e312542644cc589420c4a660c91f025e2402657c3bb064132b62088470991f11140be45db8bb60caa0efc1df00d619225f3c06d19bd2a5e54a8a97083919561728cc0829f19540088069029e04da32ac069029e0272324c2290982072a31fc4971a4518ce26183328c4b109c23246238a4a33c2310c525198918661658c8e86230bf41884617859a32ba306c3050c49175601f8d4a80cb01942ea44b985fe12e2305c19317cd18260c68d188c0f149467e417182ba05c20d3c193034d05ce0ae817282eb05740ba416d82ba05b20b7c15d02dd0c5617e8314838306540e0432b85fe0caa0dec1950379151629385448a83149c2a045cd8a4a32b2299c5250a6514d629285348a87149c2a1457b8b9a15ea2f5c6190c2d170630c85ea83df17040f7455b8b82156a2b6c5c10ad9002e306800a8bd318cc2f445e18c6617822bcc6330af116ce31f85b28aaf19242ab42a98c920aa22f2c6490bc9167e32a859e88e7188c23945bb8c4211ca201c60b0805167e30384028aaf182420142a98b760aa20f7c59f03dd002e2ab800a8ab7156c0054d37897e0cb268fc0651a6d0cc61838330893f066468f4037893e00da07fc30b01fd049e29481268aab0c142aa432f80ee0cba2bfc0770afd047e0af811e8a3314b428c45478a56151a2a5c52b0a95072e0cd81ca8393066c0e4436186120d820bbc15f02ed)) (q (ReplayFast.packedGroup 6 0x19e58f80051622019c04ac35513ed019e0028b1100ce02261a48b0080cf019c0e88ad5159a17645278089165e0e440718a368113017c5758649098208a403a81c914ca098c64680f502861772033c4b300be2bac24b8005066e019c69884b3146e017402f8aeb0066001419b80890ace336c046408980ba143466680df00e208640de8ab280cf15cc512405f800a0d3c5884005800a380c02f8a3700e6019c248405f9c06001402f8a6500d201dc248405f80be2bac002800d1622022404a89f7006200b454d8a250952183204ac005011233c402f8aeb001a2c446738d27144a025401a8d2e8113017c5758b1119ca19f40e884af1566065402f8aeb000a015458889c902b6057c2068ce7144a029c542866d0f4a05a40b58cd70f8e34ec04a89f7011215a42b3855301ae03dc10e821b0b6e194429a4d3b9622017c5758ce7144a057c3d28167149e00140068a2e8113017c575800500aa00340448dfd027e34be5178a4e8cfb19f44fb8cf11a4f017c5758b1102be339c0518a25150a1e940b38153149d33c602f8aeb162233966738a2501ce2a1233ec05f15d62c4433e80e519ce289233ec4af15aa1ec2257ce03000a01e40358491960227dc19e8b1e80bf380c02f89f7067e2c7a02fc00500da2c0419c8b1e800b2c7c02f800509222bac701833f1a6a27da248c4af13ee017c002849103ce027a257c4af0ceb333451b44af82c6058418284910052066c559805f144a2c7c15a82ab01a2039433e833d160235245978235043e19d2248c16302c2339454d804513ee013c527805f144a057c1588b3304c2095c54280eb02ce1ea202fcb1f1622339c575805f007e27dc19f8e0280bf2c7c5888cf11602352459784af060e339c575849702c2057c0b18193018a28f4014833103ea2acc0cc8a371536017c10f803d03aa1242678cb1f19e2380a673c04b19cd33c6588833d067227dc575803f19cf0dec6874cdb81d62a1251ec16102c6066c03c80288923124451e457382be058c56682070189038e11380e281af15cc06b43f187e20f7c1964ca18326337256acab303ae2c7a071c16300e2038a54ec433059e14d2525cac9067a2b02341c6830ded072e03c81ca945f05840af8d2e94272a840eb8ac8929314e423b4887897e34ea1b2c3650b3d040e08189f290f729dc01b8a1701d6039c4f180671461174e54e8391145d0d46252804506a2174a439c35501451e9e0b38a4a8d9b010c6fd468383021a5a2ecc16102be013412f8157024515fe2e4846a896300b40198a1a8923164c0de4311806200b450941c3866e0cec6a48afc820727ac19c89e681730ad4155816301c6336c19840a580ba0caa04cc1d51521014e25285d2806f2b2450b803700a6026456080a513c6011455e83390205029601581d9067a075c02e8a91154201345208ad9014a04fc0a88a7714b603ac2ec84b8814b017401580b91a4e296c25c81430bb102660298ac9014a02644f140a580a600dc5648043069a2a440ea8ca1154102660eb8aa10986339c5624053959200dc08c80530056285c00282b5014a0cdc04c89e3067e0cf455e8ac5158201440278379041e2a44520831b0386069c2c8856b0d9a11fc276409982be01140208abd14820ce45608a7702ce333451880e7062202643d3431182be05ec52d81410fe505ee0b083d3026d0296052810380162b12052cac9006e04640158a1713c6029408180b90119046624b8499157a0144548410395b215ac31480e189621322052c05d00b601645608aa114b6130c2bf8ac480a700dc0158013002a2b2450b8005056a058c2488475094a129c55e820f0d0621ec4f18053067e02941d381190626175c2b680b9011a016c02c8102814b2b244f1833f1522057c05280e10b2235ec0d340e182be15ac6708d03158a0384046805d00b22b042bf8a5a81c30c440598872814b278c548815f03d2055c0bd80a514b6094c0d385910ad603840a28a7690f72b545488abd02be10341588417008229041df82610756095c443896b01621f7a341ca91157a2b5420682b1082e07644f1804114820efc13083ab04ae23d201bc16102c600dc014847b158a2b2400285df157a058c0b0803700520c1c56083390016278c0c98a1715aa1a0c0e881d903ae2a445508dff03651a0e1838ac10672002c4f1805d096600e453b80eb19e2023201bc005158a177c55e81931592285c15a8199041e1a0c19b8339158238041988ad1006e28c2341cac903322a440cd8aa103aa057c00581e90e3e1aec058867080170d5400545df894a0d3c2e9c379063d070e1dd8a4104ae2b520c9c16102c6177a081ca5b02f62a8201bc39119ba2b02005c5b314ed00163418005157a01440228a9113c6002c0ec8ac880170ad41098683159a285c0028abd00a2013c520804500562b145648a91006e16442b581f70326278c0af834f03861b3456082ff00ba0cf42e9808d10f6040c056800a8d9b15fc19886cc83872b244f181c3067a2b04700850f15a1070e54881f713c605842e98949027e050c0e1813514b51b3652d8a3101ca37f22e9cdf9006d001650b8acd0d0612741b386cd03ee2a4402189e3000a0cfc5644005809a290402189e30056340c2e985d70ade15b47048005017303ac53b40058116001470280b89c130134520804313c6381e0a38a768d9b) (ReplayFast.packedGroup 6 0x7a41a480b901ea2532023c06700090006025800100f2333451880e914ed0006029804b060e28f40238a410082012c1838a3d00a6012424b8079000a057c00085690ba2163c02e831300f63804622860b03ea003a03dc079060e28f4024849700f60ad40af82ab199a08cc0e5863d04fe2a4456281a70692043c40040019c0e000203dca950216069a032ca93148a129c106825f0369012e025805280bb0d8c071806e80972b0402e800502be058c0328005011e12cc4e380ab0082056c0af804b0092046455e8a9100f6003c0fa860b0b1a16446808ce10656340c1ad84511ad101ee002837d158901be1be837f15c50196015803300622af4548837f041a0332029c07b00a600dc15a82ab00e208c406f405380a6292c03d803700de01c4029805510f601040328099143a2a9c52f802d011a159c28681928133010443d803700aa014c03d807100de03dc032800d01320344020802d011a15a42b3856b0a1a340431481311a7e29aa098c4b30656114417f800509e601040ad84b9078a2ae468f813113960d740a840f7806e01ec037807100a6010407b816b00cb2bf45578a6100ca2ca20b5c05301ee00dc02a800d10f601040b585990ad6023400084b1005a00bc09f8a2f141505ae020805300f603dc01b806f00e205ac5538a5f032718ac584416b806e01ec037807100aa21ec0208099005a02342b38d0114b612e456c40f7961a0cf457c40999442283c50a8a27067a019203dc0531582014c01b8055001a21ec0208ac9067a01ec03a8099005a02342b3856b1a0218a401b807514da015425c80f71632003400281518bbe2bca07bc0410c7d0266259833d008200140ad89c5141202642b485670ba23404195838d071e287c2ef84b11ad2286a03dc037001a001403d84b1005a177c50f407b867a12cc01b805510f6010404685671a020cac1e0850d00fa01ec5508d1f04c6054409c40e3892e340a029cac5006e01e407182ab00e60ad4117800d00820014443805301ee2a82029c34500a503de5688311006e015443d80f70b3215ac046816995920cfc55e40f7896e06f407ac21f1461038e155803700e60ad403c822f00aa01040028ac5110e02545688abd154228c45648a17067e0f4204ac345012902660008d450131035e3028534812b0de46714041800a074404a80411426035c045803700f2010450981d101ae022c01b8071094e00741588417158228c41c88ad1099a146468440d79592076454840418082278a045c0490115017e028805e812b025400240cf939a039c4ec4095812a010406781d10836103402f8209009201441c18948819f27bc62281d91619029e0278a2e812302443204099942205145074095808202544ec81d101ea025453881d9150102560e880e3069203dc0678095001a01c403a806700be040c05381d90132295c1148dab028a091413d8790814f040c0af8a61144205143c887a502ae1e9a04ac0cf01ee038c1a481d101ae192404a809903b2029a081c0e901d6282204ac34f0129033e07b80e3069e0744067805f001a0252067c0cf155e074c54c40cf83ae076454740958412091c25381af00be0124026841b02c210341388287026a14e406784770732025207bc0e3069e01040e8816102be103420b89f313ce03dc4ef81d513ba129c02f82090bb2012400681af048e274c1df89ff139a09c41438167075604d44ea880281ef038c02081d102c2057c07b800d00e2019c4e789cd01ce1e940b389d307ea354a07bc34913d6035c32489cf072227ea071c0e30b66010426389f281c7038c31c85b3098e16cc0e882b505562b9c6948aaf03a62a6402f8209001a09040e18ccd0469038e2d9804101ee040c31c80e303b22bf419d8ae6820716cc0208639020503de0e880f5894e08240d78289048d038e39689dc81af058c6b340a794662bf41c88b228133106c209840d082e174c54b408f80ce2b12045c4a7041a06c2034c15f00d101060ac804080d31bdc0c286b880cf0df468740418082019c045806914b5022e033804103a200dc01f8193011e07440458d7914b5023e10686cc80cf0744033808f10e63112047c08f008201ac0348a5903aa2982047c0410132029c06b826d19560d5404740d78826105c53081d514b235341ea40a783a205842098417026a29840ea8a5918760f5204cc1d102c204dc53081d514b2077c533833514be029c0e382270131029e0ef8a6714be029c6a78098814f297c5338163038a036404cc3911455019e021805e8083074403380410131029668887908083028c1f78040813321cc53f4041808202540a08355148d02560af85bf0f21019e0e8806701350226092826080cf019c0358089188a023e55581d51619022e5648099154102260e884a70366017c0d8825f041a21ec3c88a7702822902033c1d110e5017e10485ae800b2c44002809501122c0402e805f15d6019c54d803d000a0cdc0af8b1f03b2022c047808d014a182454240a587de0012045c0671536001458f81d901122c0402f8aeb09460cdc6be4089800a0d245884067800a2c440448067009a293c015805f15d6001419b808b08062cca045c005163e029c2598067008627dc02e804d149e00ac006833702c2173c2eb8d010ada02941e0808b027e050c09b8a64814f019c02189f7001a012451280e50ce9))) (q (q (ReplayFast.packedGroup 6 0x40412c465385ae194a439c39f1861213615e8c94908f0b2418c43bd8f4e331c0e14267877a077a0b6c4750a0d03b6097826681cb234c45e886d050203b448a8413108603d42e2858501ca0fb40b6484380ca23e20b6c0b1059603d42e2858502da041c4104807866e0e7a257c443095d200e64a899281db03b427188bc9003134466b44e385c2373a076c0ed11a512be2718cd681db21b41e880b1095e03b208ccd9909720462306c60d130a0b6c4c5457785b6156e26e8dc084cf0b6c291826701ed0436082810d0ab5100e201864c844b13742bb4221844a0a8411047bd84ae172a3d3c2c7085a043c0b84553859e154a396c5cd198e0c622bbc0b10aee0c42366c0511ac11abe0108013018d1ab60848b4681cb0394436467d85ae36a231ec2bf03f915d64108081117910560068124876f008c00a80c481db15d407641dd887a0e2420a83be835713446e04065851218f410c81ab04a6306c12381dd03ce07840e88c0f186a2dcc6028065093200c41db467585b6370230cc12f127115d62ba86190bde3262329cc930a85194625384ea8c8311fc275463f96da2d8c0ea8b608c7b0a240d58d2b07a906960078b9f034a21fc059897a834b02c40d246398b0a377a319c4dd09f22cc2312c4310166082a2ddc4b903f906ee16b82f2837306ec0dc85ba8c1b0b6416e89aa8c17134409345a5930202c4454458b82ba162a2bbc5890b4a07ea0d5c28b0355107e6d28c1a87430e84618426d81aa03b2105c2dd09f2366a0d5c2890356306c6d2826d09ce082c146841f05ea17142c2886d0582019c495441f92a2210c44b89b1010202cc5a28873174109b614481ab051a14f465d8cd7083e09b44a88843112e26d44d88081021202cc2e9857701e1096e216825a8bb317646208c4916f117662ec81d703b230fa304c4551b1d09b629e8cd7083e0bd42e2858510da0b04136817100ce042442645dd885a0b0412dc10902e1081612d82048bb32dd40ea8b768a0b120c24385048ba702cc0b745cd859e019a2e0c2cf194d16be60781b711cd16660db8c0e8b27148c0978b5c83570a240d5459186722e12102c2050575080664d80f681730804103825f0171044608888e6835706ac48a407580ea19222a8cdab0a9106ae175893f0aa206aa1bfc44106fd163616982f08ae7020404288468adb028c5b9456981be0f445db40e591a60394499413d827a14e22b3c4551b2504565468cbe822306dc4834003822a000c0884407880e10541c4455995162a342de45538c8e1614219807b0ca614d22a8c2c3192915060618c8e8a330c9c61244e5886614d21afcdc90b820d7a270cd17097316942c444038166100a1afc42f09c20d7a25bc02301b512c616a88e6895f13ec47344ab81aa0e52158c4e505610246048803a89471c44247449f89ba25ea248c389069e0e1a20dc319125509361268028835706ac4a044038bd23712119c08b04c108c611884030465105e6158c4503aa302a0f9ccbf03e60aea209c2d3120d100e03880928097012c247802301b909b64518067137d044e13682608013002408943d581be2ec41e8c0d511cd080612d8200878b1114618837d19b10ede2c981a684bb0df41ce41ab835624520e3c4db186d01ae03581c6835709740d5435d83e20004658820e84bb0a2c1c6828b06ba2a2c26882c305ea171432385350866107c29582e91952097460d820b02fa21b21ccc39d18b10e3e1218c1a871b091c60d438b873a30c20d5c1ab0516091c46984dd18310dfe090817c83570a2c16182f50b8a171c2c286470af206ac1ae43518c8e0b0c18c41ab8a560ba40f8831912560d441bf81ab03e20ba4145852b151632a412d8215015601ec6f38876835707c4174828d0a561abc40386ad086605cc055821504b606ac6548417082614645d78503091d0dfe0f8815f018632a412d821486bf02d46e2435d848a306a1a8c50106bd0d1611b8c1a866b1594179432b8092357218cc4db0f790c462198dde85630c6425542af8b9a10cc6638dde84ff137461b426d855e0852131c0b51bcd08be16e8da0844f149c677421d8596360210dc4a31ac5083616e8d9281c3125407041ef830637ca0f4c1911bdd077e1638d90832f065c0f741cb832e15420e2c2cb023103de16d80f680f70b3c03d417b80ee05ea0e1c42b11bd00ee01d8402837b11046c54193809e32ba031c063097105ae0288d5e82d3111c29c415b80f218ca0a8c051093d04c62118466823310c46fa410388560424167817081ef114c6c240f5857e0bb2072c42d1bbd019e218806681a3113c23240b9881605f204cc44b0c49023e0c7846880fb1194674854080f710cc0b9406f809e0edc6d94067816605ca032c05b0715017625f850480a7040c50880e5145900fe1bc84e88003014c000806d069a00fc650400b82b20272000c00113c62b14564800506a22b0455e8339001500fe006803f006d014e00089e2809700746864047808e1e6408487a8808f043c085878e800300140298001066e15640b440019592014c002815f02c6012c000802b006600c4017806f00ca0334023820d18890006029804b0002001455e8ac5008f12946b7400180a60014000800d011d0006000804b008e001415a82ab110e333411740478002012c029807d00820ad4155823115422b1456880470092) (ReplayFast.packedGroup 6 0x66418284a9091d226e57f8ae9067627d2143c497092a2bc2095c125050e04aa43fc4db0c311fb626f84dd0fd921ee31f81d903ae2ffa421c4f9044d200e16684dd0c311fae08481830b82334c04c42b1856222f23dec20702d512f625e8d0a8f1316143b3c61108d5105600c84148af715ec0b741a99a8e118a089c1a9022503b612480ec8da713dc23586758a2218c430a45d38b9211a21d8c1c30a3a0ec22b3c2c702e110c621885d2856b0b742b341ef858e07ba000c2b51b2a0002018c0311889186621280d68c1b1ae40c186968c03109421386d68b7323fc07b89188b5f113c225893c8b4f113c3e444c38986123a2d2c44f05ae33e22cec4690aef172417a401f803e0044064457586ce2e822b9c0fd024908460cc82108ad30b5c1134563830619a2299c2c102e508460ce82108a07109421087888a030b0c0dd44b189a20002257c42308421faa142c2850f65128e2128421136d124621384230842226a20dc45f0b7e1e4420bc1830f4901f6227807c88271ec40c6880c88231ecc3d281c50f7d103e059885a87a31094213842111490e66252831a813f01b4021809e83d302d40588866825b117c0f4812d0f56060c3ce434189020e9218acddd0f7606243d242ed884a108c496424d82be32fc12682ba856322cc0c887b0852f1c043718dc90e2d0a166e487c6849f0b5467680f511a908b622f8d150f22063c3dd41af8bd611a20cbc083068104660e28cb901e9044605b84df023101062068801008103961068cc3063101ae03580e500ca0a3468a40e581ca04446488399032e04440728c9111f236940358915057a104c49f859d0835065e03581110506093a088c1af00d60394128824711f222f446981a3188501ae144806b05c60be413e806b05c603940d7822d032e08e464883d10aa20e745dd81111179065e03580e505c609f40d78251052633fc09c8197117a23e446981a317dd094627781ad02ed08b61168548849f039468a88a8832f065c4834245888233620f5c279050a0942025c0d9009506be0d7829103d634541fa887a83d7306c0d7c29103d601ac0d782e9046e0a0414880e500ca1524279816911a624544b6841305e6171c318893f044b137428841af852206bc0f5c2951a2906be148824301ca037c1e88c910961065e30c882081cb03940cb838c834b1b4c0c28766832f0c5407241758a3a043c5a840e5983603940e8806502ea07d403581a5048a0864174854b0a92101427981af03d6082466b819683d7039403581d1034a09141748549045201940d7829707ea07aa0d7c0e503a20694122806b05d2152c208840502ea0a0c11281af040e0824248838a835f01ac07281d1034a09141748cff0a9208a414182b10a0614040d7824f081d0ac60cf8025003604dc13741af81ca06bc0ba422583a2028c2b9839f16d506be0d781eb0562128a0cbc91510fe104c17685c30b8a16143238843127e14944368623032d07ae1cf8416835f0e7420b41a582ea08e42b4417583d60e340f580e503a2091c0d2806502ea12bc0d78c0111a6068c47c41eb80d605d417181ab8a96101429c417582ea06ac123838d183506ae0ba81d1071a03920bac1ab050e23e449f88d3044a06ac45e84dd034621b405881fb0b4e158c0ba81ea844b0a3c0d541eb87da24ca0d5c5bf00ca23e42df80e503a201940d589810b4a068c40141ab8b7e234c07281ab10d901ae4a081eb00d6375c2688dc3044905d61638174844b089448a406b844a0e340354175885a05d2112c29303d605a42df806a83d724fc0f5806b0a660e34648857505860894495457583d624522adc3f50b6514ce0f5891505ae156c469438d922a061443642558b42185a0f5c93f00d607ac6c482550c1a0c5464888e7125613e421784db0416188c28880e70536327a18ac2930b7d095613d827111ce16fc27c8c911256188c16488f8844b13dc31141eb84fa241c4698577127d01ae03589408357068c112406b908601ac4268914832f1e9c54484330f7a14d4299807b194e301426b84d304aa02b405785b9032e175c18a86cd184501ae14981eb1b1206ac45e857516e609f403585af120d07ae0f581ab05d60e320f5c1eb108516d60d18c0483d706ac03288df03d6254412389770346180426884dd1bae26ea0f5c1ab00ca25240f58dd70b6a134413e8c05034619d44b841eb9292234c0d580650346200c0558cd103d525260b481ab1296257426e827d0cea253a46fc8d30356039403281a311be30142dac5b50a6d237e07281a300ca301440185b504fe1692401cba309de30121a2c1a3180106ae0e88941068a039440182d70356375a401c34505d6019446f899d0586200a46fc84d068922a6648838a9147170c44bcc9b0cf922261618534910f042c65a42a983da0b14154449f9b3a37c40944345852224520f5c477186e07ac4e084df130107ae26d849e81cb22f40f5834501c921fe15e82c1111121ee1cf8c5883d707ac45e47bd8f7a329a1eac43d071221fc1c341eb83d60f52272c4a709d107ae0f583d101be12c61ce8bb481b3008400d80d883d7039465d886d127e019447c82cf0a4a0574072887b09620bcc2e185c50b0a191c03d8ca709ca172c05584d104aa16e40f581e1042921ee43d891490ff0c5c1cf487b852222f2396c2cf0e590966124825890ef)) (q (ReplayFast.packedGroup 6 0xef402a403f8752167a01ec03f186100be1f586fa805b10cc235805d00b600f417d8309060a183c30886150c3616ac2f785850c8e01442bc86310b8201ec2e58a9d020202ac01684d10b9e175c0ee83890cc2102c2068687055e134c056844d0e62017c28d85170e96044c392802f01aa13ec11080ef03ae144a017c731059e0574292873b039600bc2de85b70eca0b4c3ac405f8942024430e810d09ea034c194839680bb00f402e86110b0a191c03d836715390176219846a80b711a401e86fb0c2201441f5877a80ab1a2c032875080a3161432385c10756172a021c52b08b232da01fca8b08da11bc5468cb6807b0c14611403b84d609a201cc2cd09ba109429a402f8472154a016c49d038100ae266816d09d1001e01e8312800700ac04684a9060a14bc29680031a12001c0168b150a1e2c4c02f8ac6805b00ac001852f060a14b42548d09167a00ac02885df000e00262878b36800f00ac046816b005a03e45874003811a00ac0b5800301f22b1a001c08d005600b4004834f0006355c5034003805600b4004834f114a0c3400184c5064a03840e6803e80070234015805f166e00b40048abb00b600b424984f3011a00ac25480bd0f7a00bc1a78d71074e338c1b186cd05720ab40b580b904a607d400385290a56075c4aa895710ea10cc5298a2903b606fc001803585b6089a004c08d0056017c45284ad0d9a094c00385290a562c5c556805500122c4c58d84950a2a0d4c1a3832313e22bec1d381d70a3e087c31a402d811a00ac366816b0f7a12a405e825303ea2c3c5268a23069e01b401a8ce31ae227d41b183a7012900ae01c802b15fe00b401c800703c100e601c802b161500e601c8907167900e6016850f005600e45818651158500e605d852f0a56017401c8651000e0d242d98a868073066401c803b02a2129c567403b800e2a8c0eb80430696027a01ccabf0072125c0038d7315a500e6003808d0c4e1744567808b143200e40718363032500b62978529005a081c0158afb161e023401d8aad00f2143c58a8649158d00ee0158afb162e2b9401d8b0f0a56143c11a403b961e12d40ca849705fa0c1c003808d0a5e14b40cc80bd091e2c6c52484bf0a2a00ec3218b14846b332458a421f9a02143417f81951a3e12f429085230c3a257c26a8958840f139458941db87d60f9c4a941c1807224aa0c9c52f0a521392036c00700d901d62d98a8c805700ac5a1406d86aa076a031c18d08c5010e03689f88057064c5968b3d15ee2b7c0e08b370a56332424b8007011a00ac1958a2906ce038c2e785d11a02189c0318d2314de010c10380751575081e0eb8d5b140d010e297852d002a010c6848a07039b075c55d402b811a00ac01c81b1040e28a20e0c65115bd064e596850f15be194459b40bd809a133a05dcb210ca22b2a04fc5b314f101b632889e4805b023420c840b0706022c1c0400780da00b40038337011a226c4fa816b0d9a338c6b881f504a60d8c1d38b0f1ada0eec5118a4d005e0256541800381d6059c0a380bd000615f42b8406d800e00b404a83371ae20f9c036409591be27b419c89e880db001c016880700d901de2df841b0f8901b64f8833d15f501560048ce2805b0cdc0468d56800f0cdc0468007013e01b2003c055066e023403b8ae919c62b2c02f80091642001c24d8b268013023420c840b00be1ef41c3400780ee015457484a9066e35ac511802d114a12fc59280951642132c046816b033205445588195165635c41d38ce306c612b4366825303ea064c5268b270a2a147c31a863b000e18742ae80830011001e31a86370c3a15bc00380ba80ef015419b8077098e00fe192808d0332070425486cd114a35c40a88253097e0e9c0e6803f162a2cec59c85150a3e18d4286862b065e29a201fc4a9011a143c01f805f166d073648a850f156d07064838aef0a1e2bb43288abe80ef0c94070828680db01544f4833713e2229425f89fd011a05ac25489f5056e02546b588f9042501560e6833f0332015419b806d0a5a14bc183848f097e27f447c89e480db023404f4055839a0cfc19b84a708ea125c17e83311aca015403b807900da275c4f089f91402274425a890713fa132c10f8a03032a145413284730b3607020e6c08d039a27d419b809e839b0bf419b808d161e2c9c59584a10a2a0cbc531805904be30ec55882650976241c0e6807319be0f741cf41cd946a2ac40ca82b7055a14ac5928235043e07044c3859509fa073212fc2ad056634a413741e18692076e2d98a8282a314bc2968307098500fe2978529159e00fc563408d83b60784551808d03ca281a046cb2d03c2023419f828b157e2b1c0a880f980a20adc49f40e18926125459a8b17012a2c1a046c1d103c22cb404684b500b62afc24b8ad70992125c31386290ba215ac69e803b11ce0e9c521813f009a097c09480f914ba051453c408d965a07840e8808d15b6038456b408d958e18a42b5805b011a35b450c80eb14f10236046802d1ada286249fcd6d0bbe084a017c02d005e2832495c3671a0524565568aa51552025455a46518a5e14a432849078a5e14ac02e48f98a5e14a428789f90ca3082432848e7867e35d246fc33d067e2b82469caf70676281a0c9c4a9032522f618a838d0f8921b60968821122a060443648a987a635fa452c52f0a5a) (q (ReplayFast.packedGroup 6 0x8e4665402d801609f4013848305c207c42718230802b1b0402e873c8017002c00a86b88017001c38880c7002a00b4306800b084e01a4308858500aa19cc165817104b60404049868680ab001c38880c7002a00b421380690c2216143078c9b0c1a002c6ef80650e6e109c02a87311b52024c14c810102e101a60038711018e00543068468805b1a743488de30cc9002e00a80c7000e1c44016806900161afc048c44d100501a604886d71bc61cd2016c1f500d200b206ec2991b51015612d8299059636a439b40438596096a00ac48708f6010c223801501f1010e0218015802a001c02a8155073e1c4403283e108b9010e003871101ba140c226804281bb11040af8055196e37dc06e80070e22112437188030e2d0376063800703ae1c42066c6390c21031e1fa8015000e0e7a048c1c10cd10236227822e81170b8c2a440799b3e00e2016c6d703061aca00ac01500aa00b40aa8206805b0054243847b06120c14202838109d605a41034015890e11ec2768079005a0c1c1828c7518ca31fc19c876d0e56005401180c91a3a19fa03cc02d000e1c4400a8023011601e40648ccf039604da03cc72b09be1db2016c48708f60c1c00a830509da0d5c0168c450362078c62a8c53004e315a016c48708f613b40468015060a008c6eb8c87019a01e40168ba8811b121c23d84ed0116321a036c2dd09fe0354304405580da0c1c046805516060c1c0138b050a1e2bfa046ca3b004e0e4459e40558a52121c23d84ea805b07dc3974007800e11bc11a40079b5e0fcc1f78055005a001c0b685b3011900b6243847b005a36bc04884e8805b047c00a8023005a009c679871d003a008c06e84f7018e02e605c86e6818f009c5e340b981aa19ba016cd89019200b4003c46d000d027e21583a302160ec2003c00701c501a6332805d0d2100de02d81ee804f14140138269006e0782021c4610c22191c14b4037813e010a013c0b900d200dc28281cd076e009c0f0848708f613ac2958459018e10dc237808b1859031e243847b09d60c2418280e6804f121c23d84eb076e14ac013801506120c1409580650e22116406380e7996e0e240458004818f121c23d84eb076e0074011843708de022c5d38be301b6059c5e080e70cd1022e045873509be1dfa05cc50500ca0f9c388406980d2141201bc505006e01a604f81e080870fcc34186b8806f00dc3348505090e120c28482e9060e009c00e801504d61c4422c82e719fe0fcc1f786c70da21a4409d86cb013a020c097832716ad00de28281e1006e01a4243847b039a13a428284830a12008c00a80c7036609bc021846f0172061437b40b9860a0984380403780d2121c28284830a12008c00a80c7036609bc00e8037046e356405c41b383e20ba4295847b004e00542458239006e084c10782bb09a207ac1ae81b284df19ec0e6868d001606240c0871107e619920e6c505039a10e40f041cd8a0a09ac3888459039909ae032850480d319bc24384830a12141413481870e2210dc021806904723632134c50500ca00f43884261983e15d4616425f8cea11a211ac01d002a0fcc1f7809d02da16cc01e421f85320c62088c2cb02210386070878c843b113c38e421b89be0872103c48708f60c2418283b707060e1422184ea8397072c35c41f5831a158a0f0c0650e21076e1618cf8811f15dc0474137860e0c1460f8c25067230aa032c15703ae01942ce86f680cb055c013801d05c633fc09b866f0d2e005413e86f100ca0a4404d86df01022d7a0ebc697031a19ba0e6c52b196e0aac2a541cb830e19ba0e0c00b0d1905b6183830502da318c19c8193867a2df20abc15705261bda0abc3f508be0e7c1f1830702ae1c2c28c86fa82db0c1c1828c5f005e31ca0b5c5e90c29055e0c8866e82ab057c2228cb682a30f146eb41258a3a2f4a086c0ab1b8903e62768cd681430e746164093860a0c2c21f83be80f331ac1b38ba880b7334c2344007800e32dc0498a8b02be01e41f3830515ea057c0138015024a016c5284093800e32dc0ab830515ea0c2c52883bf00b70eac3834007860e0c1415980031616001c049805b02aa234c2ad8a8c80b7000c54f830515ee0c2c52983bf00b5024e0ab8260800f0c1457b8027002a001c1d383ab01f2294c0948003153e0c1c585830515ee120c00e827705162cb4049810d0435001e1828af70942000c54f8307161614ac00e8015061605441df83eb07b205ac0b680070d4e1ddc3b887470ba2189c0768755165a0a0469181d90142281a0b6c30716160c1400e8015013a234a0b5c003153e094c1458d2d165a281c0ec821a82a3000c54f8483003a03e43a5827705162cb43928093021b075455d40f980062a7c013801504a6095c0948a5281c70c241858b3f16821072070c00b0db1034e30886470385033e0c181090af502f60c384628177062c37b4037803a005468780368173333402980cf139d027e0af843b0085025611c8cbc81233244275408d8eea002c365408b89b6137439740798c1a1c42036c01d096d0196097870a80bf0df4667405d830e002a02dc3ab04ae1d2a028c5db01c500b621b8dea80170c140288307183a00b4610833d16ce0cdc0054055803a005404e4051805a0cdc028833b06722db4005c01d002a002a028c307185100be19f8590805b00b401e802f0f0a) (ReplayFast.packedGroup 6 0x13e40db8c50808319ac0208daf045e036409b41c9884e09340d2c2d3089a33e209bc6b5039204dc0208daf0246109c16081a50f1205ca0d2c19d033202ac05980b1034a1bf20e4c0410de5069611a86e0826f36bc09b4123834a06446ed40d9999e122423e8261083e0f1427640419b5e01040e5870d05c20b8c16884470e321b9422784f900a7200431640419b5e010406c870c8083014c294812303a208ec0098021018a0b8465f8a1100820722091c2e10472048a029cdaf0e1a036402982d105c608c206cc1870d69014e2948cbf01b2073c02082f900a628140f386da84c3375c0e7424d8d8a02c43934249858e019a11fc3a506c108d6273821484631b9438c86b5084e210a117c6f30cd60644386412585d6022609283f3002600940cf819907ce0222108c57f05e907ce212846a83d70a541458c1b03a20494349818f0e19078e2f5846a83b7111c0be41d7859a21fa0e8c28903a21c4c0eb852505f20b8416f82e305a21b8437487190dda1b94227824909fe150c32b8add0551075e04e870c83a305a417c8539088637dc17082df05c60b4437087190dd2149c16286fd0e061bb437286b51b0609240f6858a82eb137438f413b8332310a04dc2930135048e0ce819f042212c415d409d87e604946d783e7013a004c012812902461a7c355813b05221a6209dc6b10a3a066c0cc813b086e0bdc3478175021e2f5c0e98bd882771ac4244847d0336066427486a909b6313c62381d317310276009801b07de0272091c01307e6006c1f7809d024a0a4400d848507e60494091847d07ce004c012812907de0c841ee833303a204ec2d986db010e33d40eb81db0e821d4c2c9874c83af1d5c3c585930f01074613e812482470fcc0098025024610ec0e84123804a0fcc00981231b5e11f400d819907ce0fbc0f18321013a07cc335808317aa1a7a092c3f31b5e075c0f583e70d421dac3a18013004a04a4092876283d7004c01283f307ce04a46d7822f03ae055c3318685021607aa117c1570ced075e0eb822f0d6a0604379422f87e61a4a0f9c19916ce2d1c2788b7107561d220f1c013004a04a435287730e8a1dbc092c10b024907863af818b0d51055e0ab81d788760fcc009802503a30f9c09482f682af07cc1f98d1103a200941f98013024636bc242847d00360f9c1ee83ef03c60ccc389809d0642055c0f081d717a614743a241578ec6055c3a441e387e6078c35541f388b2122424281f284530fbc1cd41d187e6004c00d81d10136066c0cc8d11045107ce2a581f30a8d06160c286f2845321ec31f8c0d03a6300a113c19b0332301410ecc0f03aa30d2103c48908fa32442748210830b061435a41fb89ba1b820fbc6d509ba1af20fac4dd09f2322a070c0e105dd055e3c386cf02ae1e2a0f5c7130a3a07d438c82d703d507d60cd8bd9027e006c0128db7026a1bb45e5826517c907ce174850883d7070c652805c83c736bc34f86b1077a1a3a0f0c10902161b0a0ebc1e10216075c04186670ce2078c5e78181052219e20f1c33d06762f720f0c6770d86020c0bf86ac83b7021c08581d796962d2419c8b4c839f004c01080c519761aba0e6c2c70302099a0e5c15f0a5232fa0a9c0d50dc903260098021018a352c064412b85020734095827d048e2e7a095c0130042031413e80c9088a057c242847d0336006c246819f03320bdc0e781cb047e0b940958a7314ea074c4ed81530ba9073e13e815f039e121423e848d033e1c84172812b048e29e20e7c27d043208fc0e586da839b1b8405880b501561ad466886fc839706640cd8c0683931c7c05886ba838302d4059888083771fb43e884db0fa906ce1b58401075d06c62288327072d05be0ff80ee82db112c01e4167816216ec6f24159858636c417940e181c2170a0abc2d703020af4219826682ab0b5c03e413780d61a22039c07319bd00ee260822900760722003c007049904ae00381f28053001c01440d7884a113c06b40f988560ec2022c045063902ee02780ba80eb13ec27b898880132cb40048b0b01f2281c19e807480132cb458e812b120e2cf4004852f0a52143c68c8b3680130de4004412b80ea2bdc596833f140e03e60ac8d3315bd02ee1dd812880cb04240b7401d834607ea008c01119a9001e00e871102ae001a01ec42108cd009e2fc85e6803b0fcc003c01d0e2200f43378007004e02ec351402783161a5a00ec1d7004e0074032871c803b0b5c00e40e785ae113c071c42503b50076227801d08d1038664d82b481b703442e4800a818f0b5c22780b98582109c67c405d857a0bc202acd97041900b622c8546804f001c37b401d9b6a183a00ac4f7044d002e16081ba800f19bc003871100ca002c0038711004e075c00a80070e22009c0eb801c8017001c388802703ae121c241847b0916002c025839d01722ed2005c02d001500560058d891976001c388860101c201a400a40278016009c016c2390059009e3738027000e1c440e58065000e1c4435c871d084e01a2013c0070e2201940058c91004e017402a80070e22087438e87010dce0b7427c862d09a2136c6eb871680470204077401d804e002c011801d01b6001c1838c91073a2ed461783911849024e227820c80d30b74421405d8016009c241805d05c208e40f8828f04f608c202ec483003a09ec0e7405585c2))))) (q (q (q (ReplayFast.packedGroup 6 0x159417982a3089a355207cc0f903221c3a0a6c2ff06020e4a08dc11b0d6d04760c884688237054c0ab81cd023605346ce844b05fa0c0c080811d03aa350c3bc414d82ae073408d8d9d0202047466780ab029a1c1208dc71503d6046c1498155089606dc0b58680836f112c0f582fd060206dc3b084610c221794325836a836f112c292830306020b0c0e9415585261c5407c877d02aa1da20b5c17701560bf4180816a82371c540f582fd0602040408e811b015606e422581b702d61de20fac5e51a8106de0dc844b03d606da0dcc0f90f0605343be41b785fa0c0c6a1411b8e2a046c08e80f9036e06e43c141b7823a112c0db870483d703e4212842f0ef9075607c81d50f0610a43be41b983721d3a0eac42108461de20e6c15702d205e40e6870483a706446aa82a319f1073638a83b9039906e621581b882af1a540ab86b683a30c0c180846503aa183c14f829d0b3d055e0a981d102ae074c37a818f0b39078616b85d300b90756181830119f20a8c1528d5483a7074c17b84410e0905ae0b5846083a70404097866d0dde0634234818d0c26160c09b82790db905ae0b5836a83a3054c0d4815308960bfc18183cb0abe184c23441b788420bf418181770202350a0abc0f902ae1c3c0d4c18d0cd9055e35b81570e2a10ac07c830305fe1c3c22581b902da1bac30785fd079604bc13b86ee82af0bf4181844702a6112c21081a902ad054e07c870e829b0bf4181830103a103e607c815319ea1c6a07cc15303a60bf4181852703aa114c0a6815d085a07842fa80f9075e148c08786ef04e21baa0a6c6b703ea10dc0a681d508a6074c1f782fd06060bdc08086f90cda07ac1d78695036e17ea0facdaf0e2a1bfc0a681d305fa0c0c0fa85e70bf21adc21d815683eb0bf41808dac829b075422982ff060207d43018561029907d60e9842b03aa114c0a9830305fe0f242918daf04fa1d6a0f5c15303a60bf418182ff05ee040413d83af0bea17f41e485230ddd078618183010a4e114c2cf40f986060bfc07c41d587ba1c220e9c3e70e090746214802786d6009c1d7415382a61bd20e6c42b03721baa0a9c66d02a60fbc1f9871b08b20b9c1ee86ef027207340c58694839b1be434a8709010604bc5aa8d3517d106de2f081b683930cb466f8475001a0c7a0dcc2fd0606070c28e83ac81f303e42ff41b785fa0bfc0cb419d85ae07320cdc267063906661748cc4830b0c6444b864482eb13dc32941579b8e0bda0aac2c3085e05520a9c2d71b5217c40a9415585fa0c0426d836882a7115417f8301029b13dc1c9414b885e136c0ac413b89b62a7209bc081029504d606a82d5032211340cc8cf908d60a6c6e9860e825711a40ff8de6824b08cc29e4123849a217a036c06907f601b208ac08901ff334c12440d1885e034207cc3010606155a06cc2cf0c3103260e180f90c9e0ff42f5803c818b0de41cc409d889e24da02dc05b0205022621180d080c30afc2d240298a460552003c0070051004e0308d38800f004c00381368027001c00982070db602240f586f28113001c10381d08027004c36d82910111012e26e804a813706dc5f8404b884a341a020c0b709c20712012c2dd084a210a010c4251b3e070a003c00700821c4a00dc0ff0839001e04d804b0cd6001c00d8125030a122424282270e4608dc09a87388037048c009ca8d151604ec0128cbe800f0104335804b0136122423e815f192213a4003806b0026064409d80250229004e3af84db01b1001e23e848909d2004c0ce801b0042027465180c509b6078409d8006818b327461b409b809619ac020824301360314095872909ba11f424484eb186e055c0648c9c82570864009819d0036008409584dd02ae032434d818b000f00945468006825711f424484eb186e062c0ab80c90d250316025804108fa1224275866b00d605341618191025630dc26e80c4829b1ca426e80d9845e30da062c7330e4e10940c881a48137012c020866b0026008406280d90586049404d40d988fa122427587290d9213740588bac813711f424484eb00d6048c0958c37174613740fb81c90e51012e0208489090a11f406c81750096053465f8507013613ac37287190c661b8204dc0d9009632fc11e809b0db5012e246847d091205d4242804b0cd6054c51c41758082122423e823909d605d40fd800482eb036465f804108fa122411c84eb0476026c0ba8b3681b311f424482e105c6075402080d9047a13ac38c86e503ea1b8206cc2e105c60b7c0ea871903361bb436d80d90dc9026e0cd801300362aec0dc81d30136281a064c11b019222d2042c4c7010a0d0a00fc01f093d099e0068cde84c30c7c190837706de0ecc20e424d90de070c434423583de334c115423188b60ba42a542078082081a115c183013101962168064840b06042ee41b980062a7a0cac1950371079e0018204839f37741c641cb823a15020cfc2e319fd066616a83f707f60e5411185f305360cd2044c089045d05360ce819f0a560b8c15d413b8432122424281358a1213ec61c4025839e072c09d82e9187a0b940cc8c050336303c00d802503ce09945f68135052a05345b981d30db5079e17281cf09ee1d720e7c1cf18710756244848505c6344a0e7cc1b09121214115850883970ba4372413b89ee1cfa09bc19b0276312c0ea8c5a81b3) (ReplayFast.packedGroup 6 0x1ecc26f801f0f8e0b3444f401f9bee0a2400f40f180aa014c07888d70f9202d40fe891909c604ac46040f180aa108c22784670c22179414280f10576113c233861b0aca0bd446440f180aa0a14211844f08ce18442f282bb00aa0a141488423089e119c30a857900aa22b404080f1053a1b4c2688dd705350a16211844f08ce18443238585082205a414242bb816a372a15cc44d08c10ad643b81da836b245c30388c880a706d40cf8052809713ec02542b39036060c433405385660ad402988e0856b0acc49742338f7e063440d405380a60acc40d4053856608cc0c18867089e024c32e85eb056a13e416e8447089e014a15ac2ed08c10ace15982330f6a063440842b3856a08cc15982b7831a1f2215ac8250567024c21182b281cb0b3c07242b3889e365a156c7fb030e1e6205eccd301790aa60598065819e01941ff85890bd20aa41b642ab80f607144c142a989a214da152ccd300850a860ac8df705d90a7605a840e8537136c26f88d484670f8411941c183821ebc05b87d68437117c285839d191213dc27d888304362582098c44d026101460c1805080b7060c02d4115830e04520bfc53102fd0a660c781928163015405841678596059a05ec42701790a5e16a82d711d506d602a81b4851f108c2108848836b117c1ce8243045a3052024c1b5009a01240ed401f803e333a143c7f5104e1cb441440cf884e033a13cc06d128503ee0b080fa840b1094211884e8217042c102846284df09bc5db4051807a334c081403380660142137c0d511b9015602a83e104d109ae2878c3484d3117c4394267858621fa12ac45f0715032e16b82d31215019e3c48532807f109c0ae844d00ce02cc1ad8431053e00fc065424d884a109c44c423388be0e82083c7ab0f4e1f6a023c0470f5a1e7c08387de845f136c4444227858606920c9c2d700b901be1cf838300de0e1a017cc63005e064c62f40c982160322112c2bd0b19087e4d989ad038626420fdc1fb11e505662108423124d015622f805507c601da02ac3e300aa36241164055843205643da8c910f7e067c2d387c9084601520acc219031a0f8c4088c91031a206c0cf8169104a0564411421987c608b20fac1f51bd102c6012845f19760e740f587c31b1202c406f8bb4840f00640068128840b2ecc09b41f79b5e00920f5c0251b5e07aa03ac00f00ea2e8a0f5c9390f8607ac0c8891283d707fc3e181f703d621aa0ffc169004907f615f8423016a137c0ff813107fe0db42f685650b5207f20ffc2bf0c22186c2d0856503fb07f415080f483fb02d426f81fc83ef07dc01241fb884603e20fbccbb071507ce22680d509f6368a0f5cde311a103460c385cd19a603420a9c2c702e5009649d802507e6054a0e9c2cf0866136c201831882a7054c49c89130f8606440d441d19a4a185a0cac18710d5056626d808c82a70a4c01240b181aa239203ac075016a02cc43e407592f202c444e40259276207c0ca807502fe1f0c012815311a21f0c0c5815903a203d20a9c8d10586062c0a985c70c6211645d784f30449054e1798db702a50656012817f00ea06543e182c302b2062c17981d18b86326c33e893c832b1f0c0c583ef1b6e04e45f68c1b198208dc041856c82b30b5c49e407580ea05fc3e182eb0486062c60d407580ea05fc01288e50f86062c67685c50b0a056410283e712610566648886a8117022c0ca407582fe009416187c302b2116403a8623125105660c582c302b2074c2e28647063224a20acc18b12520b0c21784db0c46056427982d10a9d073606a84fb03e505fe40f81eb1226009443581f70f8607340bf83e512620a241de88f6839b1f0c0e888d10472138c45d80a3039907de01287c319ea037c03a850b1b7623920f9c4db0c46144414d8299193d07ae489802503d6324408f80ab19ea24f446884dd09ee370428882a104aa18ba0f5c025023e02ac67a893d1252075626d842f1b8a178c2f48c9b0c9a087c6d441d399da14044c4411d8072193c2f5811c826b13ec09a41d182fe0aba0e6c08116f5012e166804a83730b2443f4025927200943e1893b1a2a244c0d4c44d02eb10940b5c57708cd054e1698904804b24e43e181a9004a24ec0a98d8902e9054e49d8425035216bc0a9816b0472119c43581b78aa618420d4c18d103d0096012893b02ea363411e88bb11ca0b8c13e85510b322412012c93b11ca009449e4197818602520bac42502a6234422482cd09ba15342798d0682d707cc308864702d60b2414488f682d70c64648892882a7200c46841198232137c05b81c5054212e431e411b85aa33e207cc4f70ad1030606f8bb68117022c08d8708811703e404586f50182054c213844b03a1046e1ec80c10e0a054c08d814d889a00f208dc08b0dea046c38d8d510dde0b4c06080f9058233da045c14d05d60304045414d8e36046e0a980f9084e030418183011bda1d9a060c0f902a6061c336408b8dea030407c8153084e118c307808b0bde0532060c44d02a5025e04b8ccf017f02fc060800681f3046c07c815302d61c240ba83e30d2905d6384844f0352109423286150bc20bf417f866d032e0f8437c416b8d6e05a438a4157857a05d20a6c4f3029905561698cf881f31adc08d81690e3603e4384819f0de903e638a866d02a6109407c82c30a4a0c0c180811d0c36)) (q (ReplayFast.packedGroup 6 0x1043f94033806604b40ff87c3004a21ac0ca80b111a2044407c860b125100ce1f180328383012c46b4033806604b400f8dcd033e117c02a81d300ee06ec0e28cd1015607020e9c1d3036a0154034809111ad074e1ec818483a3024441141c7812211ac1528934838b203c0c687b2838307b40e880388377208c0c687c6836b01a44a141ab807222fa0cec06310950626212842710dd060e13c87c6806707ac0b7818306c600ca0c2c425084224d2019c45f00aa090c0198c14830708b41dc831482df0f8c00f41678122245a096c8d900af0a3446c82891022059c0b7812d11d2237402b80b1016e09dc46d416f9b9a018a0b3c063045a32441c7405791ba1ed4474811d118500ce06f839f17620cdc1aa8349069e2d946098c171822015c259803282bb0ab40c1818d0f51055e308816c82ab13ec12f413d85b207b422680d51a42088c2d683fb03c504ee040812b81aa05bc2354129838a20c208dc2c10312109c08d4121884a109c445411b889a046a08fc3c7185103e60f6816681cb0b4c21382c119f502de22581288093111c6e8804880570ba40d5400f904200ac40d80e5001e02dc411879103a61fca05bc457016e03e2072c43b001e115c23880b787b60e6a01dc0d51021003e40d8daf004a039c229803b1046136c0078d89016e1e3c0728796807736bc073811f01560754411400f88ee003c01d8bac81f310e4238402b904200ac40b881b014a047c055843b01f2209416b81d51b82200441140f984523172073ccf5104900ae0158820816f1fcc3128810816b0464407402b9b5e00aa059c7ff1082043c419402b9042039c411802b08ee02cc13f882c8167039c0158477038e208a01dc03b016a02cc3fb403b8f1e02dc3ca402b9036208c26d842f1b1200ac08f8cf50156204410588248057208c6c484db007603e409084f9186e00ac61c41218f2e1cb43fc403b986e2a345458cf31b1a08f410482030076301410e82870f2503e63d1872d1015039e411882101ce205c40d8db703762052073c8251046205c40d82c30309018e0738063003e04840ff813d027203e2094c42505860552090c0e7003e04e403182b3125203e65f6812f1205039e031823301cd03c6055801d89ba00e4692801c81cf018c13e808f121d031e031892f00c6007c22780e7027603c4063818f030626bc4d0889301da04a46ce8991074604844d640c780c6007c0f581491342031c448815701f210840954157889e055c4c64149889e0b6c291812907f201f2095c1bd134d03c6031813b01e2063c48740f18276039c0a480f10255049627b851081e3018c487815d024a0564078415d80c6078447941498276018c13b8149084e219a0a4c867121e0674479413b80c6007c13e8929089e018c0a4813b05650526227814907f204a448141498136080448140e781ce04f603182328277240c07b80ed025e148c32c88f30abe06f4659892681cf0bb4031812b125a04ec073890e8277018c04d860f193603dc13e89028257018c00f8928825303dc097829a821304bc47f40a18a3a221a031c063031e095204dc44b08c9018e031818d04a9018e0508063013604b40848ccf0156007c489844b1192108c26f81f48213007c050806301360424489409b8512105c0b4801f0f86112c23b809b0896181c26f827d027224240978bfc8137108c46a809b11890496125812106fe09cc0924109889606d2050c063021205a4050410980c6108c00f87c3089601d623286110b0a1042031c0750f76018c00f8289082e369c3e1844b08461edc3e3809b9b3e211a03ac7bb1b1201d4031801f0f860b8c09c87b505221ee43d88551025e026a03ac7bb04e2018c00f827d122623bc09e8423089611943088647108e245a02ec29700b9018e00f806300ea24f40c7842301e3112c0b5407581e2018e031807512310226044860f0c22326c2f7828481f71f3c0e287aa819f03ec094406380ea0adc00f806303fe1f24211844b08ca184c2c1827d019e0a4446040cf92160196097814880c7007c032818d00c6003c0e080cf025621e4271821a819f0634084844b04563784067861112fa16146fb82aa82130634012897f1bee2e94088826304762622031c065031a108c058844b00c60a240c6842303be21c2032c423003e1ebc3e1815d030608ac225860f0c2216142fb864702761fc46fb87ef00ca0e8c084825b075e0a7c1b24075846201d2150c12f0f7108c600f823103fd0a6e29183cc80eb08c403a42858846014a03ac01f0f8606343e180b100e90806100860e83f30b140d1801d03f202ac15382b483bf18442c281df11f908c62258423021711843078611193617bc029c52706b613dc29f8da907260f0c1518556803f007c40d805304620154085801f031e24bc67588cc8217042c00f890e8217042c00f82328217007c085881a829302040a4410b8216067c00f892e82170154029801f089e0a8446687bf100624b46fb828909c6249c479810b116d0336066846884c7108c0e285890af2098c154895a80cb108c3d780650fdd06ee169814a81e3108c0c780f8814311dc22f81bb0141007e078801f102e01543c8822d03fa203a00fc19f01e2209422780550f22203c6f087f3050a007c411428581e20154407835f0f2103c6078823100a503c602a842301e206343e4822d0836) (ReplayFast.packedGroup 6 0x16ac06a84fb0362055409e802301de088428984d900fe06fa045c2931022075c0458293015e208c6488233039a1e42057c1d701160154012844b0526046c0fa881301a606e4164881d1036186406184d108be037c01d83d503d202b61b78bc281170a4c4088293023607d408981d705c607f429d80b10896204c3f980d908ce134c26b86110b0a191c148807b0b82172c13e80af015a041428d8551102a022c60741fd85261e420fac293104505ce02d8172818300ec060418780521e6205ec187017a1e9a0d6c44b089e215a095c083025505f627781ad02f907b66eb825d199d07a61f58dd883c70a4c20d41d79b1a0a4412041d38f66068c3d841c1934a02844d141b388020e4a0c4c11b102505c622684aa80c3064403040a1885602820b6c1910b39059e102800e800304fc000411b84a6046a019c2530065015e1298056818f04fc0634063827e018a01fc187007d05361a7826081f31ed46f0885c81eb0624437878902e1038e2268020819b061c066405b8526016a033cdd51211016e02d8067119101c6225891280cf0f8c02d89130896016c03381ed0c0e245a013c911004e0fd4486406780b601c4487405b80b603d403888cd00ce03e407288c5057a112c071887f11a9038e0bc8d9d199e233c08080ab004e038a033c0f5029a235407288c5057a01c446684230632019c327414d80b603d403888cd02f2367466788cf020202ac013855a822f06440fe402788460c3c08b861108c20ffc1fe8026822f17942fb81b281eb0f8c1f6807101ca03d408b81eb089605340eb81fd0f8d045e4798929124e05b430d8565044a07a207ac44d00e203d402d81691276181c49440f5832201c40ac805b01ca112c08b87b70f8203d46678dd7015613440fa414d80e2016c66780ab1bae1344225815903e9045e225807100b60394479892702d2008449640f580421f1a04bc8fb034622fa038c0971192025c0388dcd02cd025e1f6809700e2016c07a86110c8e039446288cf038605a446a40f5829a233a069c0d302d9025e0388097089a200c6e680bf87da24d204bc0711b9a10842268467050603d2048c09111f501c603881d3119101c60e0807103c6245a038c05b0382039402487bb11de117c14a8ccf1b3a045c05f82470562068c622839f012e2dd40748bb900e217620f6cdb900b507060c881c10f8e078e01c864f0bd6109415c41c180b6064407280490f6e117c0e08c4503460a5415841c1923a016a0dec8e3038604b2098c1c111d5046601c8942822326f44dc83bd132902de4db809112e9024e6e6838a80eb23f4049812c80cf17ac15c405b862a0444033844d10c6109c23386110b0a016c6ef8131049225ca033c111062a046418a842700ce113403a4067816e019a098c0e503c5044618a8111084e039409888c508d618442c287a7037904c66f180911b9a1f1a088c31510b611346e6811082330394098811883d30a0c4814119918a23cc08c885e8263219c098861b0aca0894141886083cf22143ee8de512cd03fe07f846683c7378c4b241e18896042a0efc81d031a1f02072c0e505120a3411641d5921e06443df41d383221eca0e8c7b9031a20520e3c7c91bc221c20dec3ed119d06ae1f588ca834b216c088c80310dd03ee169890881eb184430d86470aca03d41698087121103e61f188d081cb0a3401440e387ea232a05bc29d03d2233205ac9a901ee270a02dc0fb0fc900a613b805b051202c42258001016e00a410284670c22191c40b8041903608bc4114029800202dc129804100b60a24058802b016a06f41478817104a00a440a40b5889602d205bc05b051202c42258001192202d640b8791102a03943f9400180b6094c02080b50a56000454585bc8003016c0318c9104a6010402d828901c602c400082370312026c309861b0b06159417a88ff0f760194459400180b602c412980410512038c05a80010156062404d86110b0a03e4299886f016e2182000c2e903e2000410981e7041d03e64318553122d038e05a82530056010205ac05b04a601042ac80b4819704e45f640b580c6016c65d8289016a112c07c81110196038a05ac0b100b7016c14480b5037a06140d282770122232411388c6834b016c14480b5037a061448b88d5057e09dc0d2890880b702d40b9828900b6113405a8189038e06ac46888c9016e09dc46341c7816a24ec43789170aee08aa02dc1c707b2016c048885a80b7024402d88ce838f02d40c4886f11aa0f640e341ab8c0a00e205ac16905123734031881b102e02d43f9401592220b6c2108014833b206c4118dc9101d04a600f819d025220120cac1ab115905ce0e8880e82930fac134411b80820a24116403b80761e42089c425084e2022020c289008104464848149128502e601c88ce810f00e44634041806604b4020811b010e205c16a844b01c6208a043c0870222112c0c4809b0c36159416a8ced017221ba043c0630222093404d891710c6184430a87eb059e161432385e1122205c40b98535020202ac268811303ba22cc1868317121a021c2638342823704b40ca8169102e046c3f94195808232ec03141119922018a020c033025a01040ca81890221065608881bd0309044604d86110c36191c2b2824f119200e448b40f991fe052448c4041825a05a46e680630a6e134440d8817101e))) (q (q (ReplayFast.packedGroup 6 0x1de00f806d0846112c23382930aee246203ac01f104901c600f87c880db02c402d406990121e9c4294061935a045444a4057803e1fbc3d7804b80ee1e9a019c033003e05bc40588510f4606b407f4033803e109c21188a08057007c2138421114d008601080b100ae113c01580331186200c4744033803e01a421281828057015c2278021016200ac019843d0096017407c88c280bb20040464057804202c400f88d700ae012c098894280af007c22681c6809705440154021806600ac010844b0096015c036812d102208d4076885d08d2236c30985831bee23a440188c30a82040409b8281115d012e00f804b01ca23f2025c01f11d600cc015802100ae209411a887108d21844309861b0b62191c2c1856500ba2464025894302321094164853511ae13440618541020204dc460823d042e068414082591215012e23486150c6215e430785ef003e08d4438815f0782117c294845d0095015e1f6803380420184058805b0066113c036812d11c6230c40880f902d20324474403380c202c402d80330042007c49b88fd11ae209421080c9019a015a030c0e5004201c4030818500d204b447480d311c50186010802b00e232ec02d806d025a204447188c301da108403088db04fa2372038c44b003e24dc47e80d3017a015e4a1816910e100ae015801f00c6008402b892f11d620942118df7036a1cb40bc887080af01c4034805705d901c6031812d1022238408a817910b9015e04684d10a79010612488708057007c0b785af00420564233860f0c22326c2f785850c8e00ac02b806903e624ba015c01f00ea00ac020820d037a23a2020c01f125e06e44a1402b80c600ac106881111c204546dc885c8057018c00f892f104a09246dc88708043007c2d387b50f9208340d7865c803f00ac0728021003e23bc0c887b680570394010802b0082021c010802b00e20484058844b02d60102038c02b0082008403880878f6e231408e88fa80e300ac02080210162112c648803791e6099c47d402b805600da020c021003e23ba01bc037004204b40388001008101c60108189006e04b41468041826a1eda01bc01f010d0086020813f0042007c22f886d008200dc020808f003e008443140418042007c22f88bd008214c403880b102e501c60208071089605d2020c02100e2010441182bd10de03d408780be80e3007c03880b100b6205a038c07101a6007c40b83ed122101c600f89170083117c049402180e2007c010805b045a06a404b4021804237dc038801f00aa32440f580630896027c057842508ce184432383ed008102be00f802100aa07ac2258c9100c637dc03882bd05da208c3e38cfb050603ea04fc1790459008600f802100aa016c116807102d2027a045c05b0f2a03243e94021803e07ac010808b012208b2045c01f03d601c404b80d301161f0408e88ce812f05a404b409f830a084204bc07102da1f1a045cc91004301c4031802100b61e44407811710350086225807108be09540c887c100421f1c0f68da518b101c600f80710432007c0f5844b00e208b40bc8911004205a448b407181160f6400f8071011637dc04b809f192202b648b88031191025e00f8071011637dc02d81cb012d027e031883f0372211204bc9170372243a045c01f02d2022c02a84a3016e11ac30886470386245a045c01f02d2022c0f58c91016e034c48b40919922016a045c01f04a6128c0b7807108ce1844323821f0372245a043c0df04de1eea03fcc9100c501de2c2815680df223c12489a0809710fc22f826d09f6012c0558171062e076c1ac806e8047041c3f3401f8046362402d80e5003e117c03b816902ba024a03bc0e500ee01fc0c687b680ff039404888c480f31f3422688030fc101de02d80e51025007e00f802300ee362402d8169083501de00f8077027e018c0c6841b19a21f1c64880ab038a0074148841280ef007c129802308be362402d841b10460a44209825100ca00740d180ab188a33441ce406580b6203a00fc01f00c6373401182e300ca08e417c4065803e018c129802300ee11140cf84e3004a05f403c84690c22184c323858300fe065413e8065010d01fe12988d5012e301203cc01f033e0094129807700c6111401184e302fa01e4212809b0073184432380390f6501e63ea85b50f9501de00f819f004a113411a81a4803f007c0b48076803f008c6c4807900b6059c00f80250896119c3088647033901e603b8c9102e501de22f80930046362403b88230fe61e44157880e80ef008c02fcd8900b5008e011805f00c632ec0eb405f88be017c149807880bf008c65d812700b601dc06f803b00be2f0a03cc39d01be00ec5e140778046117c65d805b00ee0302025c4fb04da05c428880ab06b21344203841c8047022c09f811b004604b43db818d11f61094148813b1161008e0458063004601540128235052201e421282c9013e012c0c6809b0c22184c32385830a6a134403f85410186040409b88b9115e117c06f81e907aa0354056407f84fa21640328860809708d4025806280f3015401282350f8e063443788bf0a82020423481011811012e64887a48047022c0cf80250896008c212809f0096063404d86110c8e01e405c88c3031a04ac0d5404b8f66012c3da40238116067c01287c711aa23a40c684690c2a18c42bc860f0bde) (ReplayFast.packedGroup 6 0x411984db084a211c071864d03be17a40868244802b002c116800080170a4c001800108be002c0e787aa801714c402d8055004a112c212801f02f2244407184610112183c64d85b88007002c0018001031a208c14989168007005400181e30001000e00a800b000636e401080e5000236740808ccf0156111c0c6881300ca09f466b8291102a13442d1880c804336242238001031a017440840158016000422f81cf000208b46ce8101199e02ac02d81791922009c487400b80061e94000800b002a0a4c0dd40158fd2002e00580150f8605bc02a80e500921edc148891d03a6311200acdb901ca09f400087b70f2203b40e8400b800208b4227805b02f2324402a84af0fca042c0ff4003803e250c00f887100e200040c6801f1b722092000c0e5001600540148023006e03442278033084a00840018001055e119c06c882b12d2184430a84d10b0a17842e0807b020202ac0ee830d062e079c04180850686251428780350502258a005c0290046002c0154037805200ac01185310006002c03c40338056008c02d800b005100ae015801580060052011c00311f637dc010c02900461094010844f0006000423286110b0a1704019800b00b6011c6f0896b00a220aa011c029084e00842278003003e119430786111936161401180c7007232ec2138021089e119430885850c1e326c001803d1bc200dc4b5403d8f9a010c3ef4039933200de06e825a8047008c01484270042113c232860f0bde326c3088003106e061c6f0882b016232ec0298834804700a42138021089e11940018033006e008c47d40378c1e326c03680f70c2217942c2800304f626343ec803f131d00ce010802b8052109c06d800311dd00a6001800110bd00860018001003e1f8c4468021133e0abc4b7800b02da2652010c01f00061f8c000802b111a008441c80c7019a32ec4b740218006007c4cd805b1976000400f8003111a01b404c86110bca161430787e3007e265a005c021016208e40db8098800705240008021003e000c1e880390052113c232860f0c22186c64d85850aca00dc163803303de054c3d380f7015620f405a805b01ae13440058095134500e6000800307a20084014844f08ca184430d85850aca00dc16381ef02a6159c3d380ab050601a402380d706221344005882f012a02ca01bc00300020f44014844f08ca184432381228053000c00f8037005201b401c844b009604440ba89c28053000c01b8029089a00ca01cc0370042007c02d806d0472012c04c81b7138500de000801f114e22ac06480d300da202a001cdcd000500ce058806d0002109c23286110b0a07bc2b387a7008e37844174029803e08d40258854804732ec02d400380021244001844f08ca186c2b2819300060004248844f08ca18442c2802300c6000403680b10251008e00084910006113c23286110b0a183c64d806301ee00a401180330ffa1e6c08a883a8067017c010402380de008a014c00304fa0004248844f08ca18442c2860f0bde326c01180610096014c44940038002018c019806d00ae00042488063006601b422584650c22161400f8041125d00060148001000600dc00a844f003e031c4018c91118900de01b80030052000447d807700f900de0018029000200dc47d8029089e000400188f5007a00a400f80c7088a1854318804c806f000c0148001002b007c47e40038052005400188a305310056001801f02da1f22001c067059200a40648425000600dc227801f018e008423280d70c2213443238197002a07fc1ec80b8802b00e4010801f0052031c0018067059200dc06b84d1032e113c21284650c26160c00a844501da0bdc4018101026e0a444a34067806e11a43078615193618c401c8067006e007c01480c7088a013666b84d1024900e613e8002802b000c01b801f0052031c01080150592035c2688197089e109401c8464802b00546fb87c6802b000c01b801f0052031c01080150592035c26884dd032e022a00ac015000600dc227801f0052031c22280210f821f1c3d9803d19ae184427184d10b4216c40fc87b0802b01fc0144003806e113c00a85310052117c010801f018e000416480d709a2000c05681f10186085410982370d9a07a2001c037089e005421284650c2217dc16480d709a200a406485310002007c063813f0042200c4ba80b103e2030c2a0821501da0704026800305ca033a00ac075002a00dc01483d903fe03b447f401580ea005203ec3d903fd01de00f8029018e14a41e0815f08be333c6ce853d06ea11741da4075922e007c01480c7192200040248281048e23241a288b2802b00dc00a88fe806f00dc01480c9027e01d40bf80b107b2007c4be809d100501d601484250a62007c063809b192218443238119003e235a01bc01f00ee250a014c07702e6324401b8029102601dc01b8075089e208c0dc881a80ef054412a407580ea00de03b8091010e01b4047803705da0b5c225807d08ce148c308890906a2240a01bc08d010e01b4047844b04ea00da047c08f011a021c16b809307da0562049c06d00fa148c14688ec811f023429480870042016c0af85bd03f502364268086811309ec13a88ee810f02440468087011102360bc8158811301b4225801f08ce183c64d82930b71021e036844b04f60224487407780b6007c03b8c91125d)) (q (ReplayFast.packedGroup 6 0x9f40288025025e0054484851d11d9004e00280770022008c026802f19be001c026800b00da07ac01e801304ee081c03a401380e20a82007c00500ee004401180070016051400f803d02d20134002802f00ee001c0058011004605140398065003e056c03c8025001e012c018879d0f4200ec02187968023001401780771151003e03b800500ae31aa006c00500ee0082004c05b04ae0102003cc31000b01dc0268011006634dc0098005000e09ac61c4007802201dc0268cdf00da002c03e8087001200cc0038091001a023c1b98cd9082a22a401b8018801b01b40088077009a337c006832d08ea0c84005803302be003a009c06d0016013403b808700fa00240088033000e337c006832d08ea0c84048837d06e23364047800f882a012401c400799be003400b816302be05840078415000d004603b800b003600440518035052201d401e40118036004c027807700da0074005804d02ee0124008803d006f00dc00f404f80ee014a024c04d0016057c01e801f04fa04e44ea401380ee002c02980a7002500d603b800b00da028c1458034803730f403b804d0016013c02480a30522006c0f54049809e30f403e8077009a01b402f80c500360122027c04d001604e413e804d03d601dc0314039950229ec01c805714fa00cc4ec4019810e01ec66f832d007a0064240815f19b20e941b9808e807f01dc026814e806b081c64b401b823e2fb2008c00900fa021c0088321063a11e41b7801a80630194291879a80472d645fb805717e500866428c7900aa2e42002c021000a2e2c63f805518e90086002807d009a008c0244013801201f40438555009e0eec1bd836f029a023c23c801301fa02041d24013809e33642b94005800a004c5c98035009a34da009c8a900ae30cc00980e901d62f140548baa8027015c033800b0f21001601080130062001403f8c7e8063004c6364021802631b40e4803f001a337423a80850635004e0098b7f009a0222009cc71002600840e4800500fe00a41dd8be3028622a45fc4021802600141e9802100fe01a2010c5550041004e002805d00fe020c04483c1010a0f4c6b88c8d17f231140188d2900b212640ec8c4d04ca004c2ca85970b1e16040d3861f0266094c5f180f301750226036802999be00a419640838102020c0448cdf005311d4014405d8002020c02e407f80fa021c1b7807f011e0f3c048ccdf065a00641a0404586a6011203fc07f010e0ecc047405380a631ec6308057170d014e029803900aa2e0a047c0090839014e5cb805318dd003e0078000808301045f0402d972a00b45c0405b9902016c63b404197be00e45ed403d80820292001c03d0005023667e8002807f00fc001402b8056000a045cc5d000502261f88002810f11b4001408587ae000a041c3e9000502061ef800280ff10d4001407d88de000a03dc437000501e66348b8f00ae320a03bc3ef0005002600183ef001101d66c3800280e3062c084406f97e62fd401c8bf680db0f9c001406b9992346a034cbf9185a05145c5406797f6051461940438586038201ec3ef065900ee69b8d7f0ca900b602b8b8c8047010c63e4021805a00840a3814116b5008601e8bc8803f00ec0108023003e019427b86210fe500ee02888228043203c010882508aa019c6c4850b0076037c27b8bc680cf000465d8061104a205c41184f7104a0b5c2a1865f0aca1402032c8250043008c0cc804d03ee0fbc06f803b0041018e0218c2880c3000464880a480bf017c5b38b6d00722da202fc05f1842014c613405f80aa015c60e405d87c6066a014c00d0641008601480431779005601083ef05261f0445c881d010200540518b9680b700e46334015898e005202bc33f0029015619e801480a70cec00a40398672005201bc039006d00a6026802880a336bc001404d87ba000a025cbbf01d22e22024ccd70049007e1ee804901ce0b6c0ff852307de005427b8327003d012613e88148083344402087ba808f12946824043864e0052017c357005e005602185b3009a0054025804710ca20640248923020636f2026c8f10096206400a85870bf20124491804d123e02846de404d87ba0052025c3f30029011e00a80430b6633d413e890107ba07fc49285231879010e4868043124a00542d983f3008e2062021c2d7008621946df82c105ae16cc17940438086324402588ca8087012416b85b30085012e2d98cea809336bc00a4017865a120423f8cdf002e006411f404787e636dc1ee8cc10195010e491814b123501060c087a4807f0f5c18e403d828a2d3a01cc147028a2f3201bcb5302822d7a01acb9b0a1e2e72019c34d17cd00b65f5802d16dd003e0bd800e805b050c5e8402b881232b2014c32d097e00b2013c4750c81003e4ea8a3f13b2050c52a40018002003a011c001104100860008932803f11442a286590cb6157c2b081b3079100761bd8d76802b0004490400b87e6000e000806b0f8a000600580010006063c0c887908017000400182eb08be22f400080030322016c02a87c302f2007c3e482eb1922075425781e08007000c005800102ca106a005c293000600040b283148007002c001841b0001000e0058003002a0a44000801f08260084063818d192233443d980e5015600743db402180020a4420980230042324466880f100c9008e14488128043) (q (ReplayFast.packedGroup 2 0xa400640038002001403b806d1a6a011c682804500f6022c0354001800e001403b804d0016000401a80a3007e0a2c0f28003006631140048812800700cc037814100810006002802f000e00ac026800b001e007c000808d0006018401e8169004d003e0028077001e00b40088023009a01b400982890522) (ReplayFast.packedGroup 0 0x6000403b804d00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18891 : (runProg 6 (evenMask 217) (s18891,get4 s18891 0) p18891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h72 h79 h80 h92 h94 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u124 (R u108 (R u92 Z3088 92) 108) 124)
  have u122 := (R u124 (R u108 (R u92 Z3094 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3097 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3098 92) 108) 124)
  have good : Claims4 f s18891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4911,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1122,(R Z6020 u122 122),Z1122,Z1122⟩,⟨(R u45 Z2306 45),(R (R Z7399 u24 24) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3719⟩,⟨⟨Z158,Z5101,Z158,Z158⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z6326 u80 80) u116 116),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u113 Z2512 113),(R (R (R Z7805 u40 40) u116 116) u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4015 u72 72)⟩,⟨⟨Z459,(R (R Z5248 u15 15) u79 79),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6582,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2828,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z789,Z5501,Z789,Z789⟩,⟨Z1971,(R Z6845 u122 122),Z1971,Z1971⟩,Z3427,Z4650⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4932 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1171 u24 24),(R Z6078 u116 116),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2330 45),(R (R Z7447 u80 80) u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3773⟩,⟨⟨Z191,Z5164,Z191,Z191⟩,⟨(R u29 Z1474 29),(R Z6402 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2530 49),Z4078⟩,⟨⟨Z504,(R (R Z5272 u15 15) u79 79),Z504,Z504⟩,⟨Z1762,(R Z6656 u116 116),Z1762,Z1762⟩,Z3015,Z4258⟩,⟨⟨Z883,Z5654,Z883,Z883⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6938 u40 40) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3528,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6186 u24 24),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2362 109),(R (R Z7506 u24 24) u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3866⟩,⟨⟨Z291,(R (R Z5207 u15 15) u79 79),Z291,Z291⟩,⟨(R u29 Z1503 29),(R Z6458 u24 24),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2614 113),Z4136⟩,⟨⟨Z566,(R (R Z5306 u15 15) u79 79),Z566,Z566⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z6708 u64 64) u122 122) u128 128),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R Z3234 u64 64),Z4422⟩,⟨⟨Z962,Z5809,Z962,Z962⟩,⟨Z2189,(R Z7147 u40 40),Z2189,Z2189⟩,Z3613,(R (R (R Z4777 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5061 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1358 u94 94) u122 122),(R Z6270 u116 116),(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7740 u64 64) u128 128),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3946⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5226 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1581 93),Z6536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2754,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5430,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1920 u103 103),(R Z6779 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3335,Z4519⟩,⟨⟨(R u92 Z1026 92),Z5980,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7266 u40 40) u116 116),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3656,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4919,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z6030,Z1134,Z1134⟩,⟨(R u109 Z2315 109),(R Z7414 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3735⟩,⟨⟨Z162,Z5122,Z162,Z162⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u113 Z2517 113),(R (R (R Z7814 u40 40) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4030 u72 72)⟩,⟨⟨Z472,(R (R Z5256 u15 15) u79 79),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6594 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z793,Z5576,Z793,Z793⟩,⟨Z1975,(R (R Z6857 u40 40) u116 116),Z1975,Z1975⟩,Z3455,Z4668⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4950,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R (R Z6100 u64 64) u128 128),Z1181,Z1181⟩,⟨(R u45 Z2334 45),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3799⟩,⟨⟨(R u65 Z221 65),Z5185,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1483 29),Z6416,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2558 113),Z4086⟩,⟨⟨Z509,(R (R Z5279 u15 15) u79 79),Z509,Z509⟩,⟨(R u39 Z1784 39),(R (R Z6666 u116 116) u123 123),(R u39 Z1784 39),(R u39 Z1784 39)⟩,(R u109 (R u93 Z3141 93) 109),Z4326⟩,⟨⟨Z920,Z5691,Z920,Z920⟩,⟨Z2145,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2145,Z2145⟩,Z3534,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5022,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R Z6204 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2382,(R (R Z7572 u24 24) u116 116),Z2382,Z2382⟩,Z3875⟩,⟨⟨(R Z296 u72 72),(R (R Z5211 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1507 29),(R (R Z6470 u24 24) u116 116),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2652 u60 60),Z4146⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5317,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u108 Z1849 108),Z6754,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z3259 u123 123) u128 128),Z4442⟩,⟨⟨Z984,Z5935,Z984,Z984⟩,⟨(R Z2210 u44 44),Z7183,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3618,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5066 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1388 92),Z6280,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z7746 u40 40) u123 123),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,(R Z3980 u72 72)⟩,⟨⟨Z358,(R (R Z5233 u15 15) u79 79),Z358,Z358⟩,⟨(R u93 Z1594 93),(R Z6548 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2781 u120 120),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z685,Z5434,Z685,Z685⟩,⟨(R Z1945 u40 40),(R Z6784 u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3352,Z4535⟩,⟨⟨(R Z1038 u116 116),Z5992,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2281 108),(R (R Z7295 u24 24) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3675,(R Z4857 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4923 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u94 94),(R Z6042 u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z7424 u24 24) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3759⟩,⟨⟨Z166,Z5129,Z166,Z166⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z6354 u24 24),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,Z2522,Z4052⟩,⟨⟨Z482,(R (R Z5261 u15 15) u79 79),Z482,Z482⟩,⟨Z1735,(R Z6610 u40 40),Z1735,Z1735⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z797,Z5599,Z797,Z797⟩,⟨(R u39 Z1996 39),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3495,(R (R (R Z4734 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4960,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,(R Z6122 u24 24),Z1196,Z1196⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3829⟩,⟨⟨Z261,(R (R Z5195 u15 15) u79 79),Z261,Z261⟩,⟨(R u93 Z1494 93),(R Z6428 u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2577 49),Z4114⟩,⟨⟨Z528,(R (R Z5292 u15 15) u79 79),Z528,Z528⟩,⟨(R Z1814 u103 103),Z6676,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3158,Z4344⟩,⟨⟨Z932,Z5720,Z932,Z932⟩,⟨(R Z2159 u44 44),(R (R Z7070 u24 24) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3564,(R (R (R Z4768 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5028,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R (R Z6230 u64 64) u128 128),Z1304,Z1304⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7629 u64 64) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3879⟩,⟨⟨Z300,(R (R Z5216 u15 15) u79 79),Z300,Z300⟩,⟨Z1553,(R Z6478 u24 24),Z1553,Z1553⟩,Z2734,Z4168⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z5368,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1857,(R Z6761 u122 122),Z1857,Z1857⟩,Z3318,Z4452⟩,⟨⟨Z989,Z5960,Z989,Z989⟩,⟨(R u108 Z2219 108),(R Z7197 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3633,(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5072 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1440 92),(R Z6294 u80 80),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,(R Z3986 u72 72)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5237 u15 15) u79 79),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6560 u122 122),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2786 u120 120),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z694,Z5449,Z694,Z694⟩,⟨Z1953,(R (R Z6790 u80 80) u122 122),Z1953,Z1953⟩,Z3376,Z4568⟩,⟨⟨(R u93 Z1070 93),(R Z6000 u40 40),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z2286 108),(R (R Z7331 u64 64) u128 128),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3684,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4927 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R Z6056 u24 24),Z1148,Z1148⟩,⟨(R u109 Z2325 109),(R (R Z7429 u24 24) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3763⟩,⟨⟨Z181,Z5146,Z181,Z181⟩,⟨(R u29 Z1468 29),(R Z6378 u116 116),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2526 49),Z4058⟩,⟨⟨Z489,(R (R Z5267 u15 15) u79 79),Z489,Z489⟩,⟨Z1750,(R (R Z6622 u40 40) u123 123),Z1750,Z1750⟩,(R (R Z2942 u122 122) u123 123),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5636,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2067,(R Z6875 u122 122),Z2067,Z2067⟩,Z3505,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,(R (R Z6166 u64 64) u128 128),Z1229,Z1229⟩,⟨(R u109 Z2358 109),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3848⟩,⟨⟨Z269,(R (R Z5201 u15 15) u79 79),Z269,Z269⟩,⟨(R u93 Z1498 93),(R Z6442 u123 123),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2589 49),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R Z561 u79 79),(R (R Z5298 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1821,(R Z6692 u122 122),Z1821,Z1821⟩,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4378⟩,⟨⟨Z953,Z5737,Z953,Z953⟩,⟨(R u108 Z2175 108),(R Z7083 u24 24),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3589,(R (R (R Z4772 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5057 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1328 u28 28),Z6242,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3883⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5222 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1564 29),(R (R Z6486 u24 24) u123 123),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2747 56),Z4188⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z5389,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1871,(R Z6771 u40 40),Z1871,Z1871⟩,Z3326,Z4488⟩,⟨⟨Z1005,(R Z5970 u80 80),Z1005,Z1005⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7224 u122 122),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3642,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5087,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1444 92),(R (R Z6304 u24 24) u80 80),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u113 Z2508 113),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u65 Z434 65),(R (R Z5242 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6570 u40 40),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u56 Z2796 56),(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5475,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1962,(R (R Z6823 u24 24) u116 116),Z1962,Z1962⟩,Z3395,Z4595⟩,⟨⟨(R Z1117 u24 24),Z6012,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2298 45),(R Z7372 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3710,Z4907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4914,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R Z6024 u123 123),Z1125,Z1125⟩,⟨(R u45 Z2312 45),(R (R Z7405 u80 80) u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3721⟩,⟨⟨Z159,Z5114,Z159,Z159⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z6328 u80 80) u116 116),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u113 Z2513 113),(R (R (R Z7806 u40 40) u116 116) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4016 u72 72)⟩,⟨⟨Z460,(R (R Z5249 u15 15) u79 79),Z460,Z460⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6584,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2831,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z790,Z5508,Z790,Z790⟩,⟨Z1972,(R (R Z6847 u64 64) u128 128),Z1972,Z1972⟩,Z3434,Z4655⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4935 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1172 u24 24),(R Z6080 u116 116),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2331 45),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3774⟩,⟨⟨(R Z192 u72 72),Z5173,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1475 29),(R Z6404 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2532 49),Z4080⟩,⟨⟨Z506,(R (R Z5275 u15 15) u79 79),Z506,Z506⟩,⟨Z1763,(R Z6658 u116 116),Z1763,Z1763⟩,Z3018,Z4270⟩,⟨⟨Z894,Z5656,Z894,Z894⟩,⟨(R u45 Z2084 45),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3530,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5007,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6188 u24 24),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2363 109),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3868⟩,⟨⟨Z293,(R (R Z5208 u15 15) u79 79),Z293,Z293⟩,⟨(R u29 Z1504 29),(R Z6460 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2617 113),Z4138⟩,⟨⟨Z567,(R (R Z5312 u15 15) u79 79),Z567,Z567⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z6712 u64 64) u123 123) u128 128),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R Z3235 u64 64),Z4426⟩,⟨⟨Z971,Z5852,Z971,Z971⟩,⟨Z2203,(R (R (R Z7151 u40 40) u64 64) u128 128),Z2203,Z2203⟩,Z3614,(R (R (R Z4778 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5062 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R Z6272 u116 116),Z1360,Z1360⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7742 u40 40) u116 116),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,(R Z3974 u72 72)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5228 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1583 93),(R Z6538 u40 40),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2777,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5431,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1924,(R Z6780 u80 80),Z1924,Z1924⟩,Z3337,Z4526⟩,⟨⟨Z1027,(R Z5982 u24 24),Z1027,Z1027⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7267 u40 40),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3671,(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4920,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,Z6034,Z1137,Z1137⟩,⟨(R u109 Z2316 109),(R (R Z7415 u40 40) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3738⟩,⟨⟨Z163,Z5125,Z163,Z163⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u113 Z2518 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4032 u72 72)⟩,⟨⟨Z475,(R (R Z5257 u15 15) u79 79),Z475,Z475⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6600 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨Z794,Z5580,Z794,Z794⟩,⟨Z1976,(R Z6858 u40 40),Z1976,Z1976⟩,Z3456,Z4670⟩⟩,⟨⟨⟨Z35,Z4953,Z35,Z35⟩,⟨Z1183,Z6106,Z1183,Z1183⟩,⟨(R u45 Z2335 45),(R (R (R Z7462 u40 40) u80 80) u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3823⟩,⟨⟨Z247,Z5192,Z247,Z247⟩,⟨(R u93 Z1491 93),(R Z6418 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2574 u116 116) u122 122),Z4094⟩,⟨⟨Z510,(R (R Z5280 u15 15) u79 79),Z510,Z510⟩,⟨Z1789,(R (R Z6668 u116 116) u123 123),Z1789,Z1789⟩,(R u109 (R u93 Z3147 93) 109),Z4332⟩,⟨⟨Z927,Z5701,Z927,Z927⟩,⟨Z2156,(R Z7022 u116 116),Z2156,Z2156⟩,Z3536,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5023,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z6210 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3876⟩,⟨⟨(R Z297 u72 72),(R (R Z5212 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1508 29),(R (R Z6472 u24 24) u116 116),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2682 49),Z4152⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5322,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1851,Z6755,Z1851,Z1851⟩,(R (R Z3260 u123 123) u128 128),Z4444⟩,⟨⟨Z985,(R Z5947 u123 123),Z985,Z985⟩,⟨(R Z2211 u44 44),(R Z7185 u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3619,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5067 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1391 92),(R Z6282 u122 122),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z7747 u40 40) u64 64) u128 128),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,(R (R (R Z3982 u15 15) u72 72) u79 79)⟩,⟨⟨Z364,(R (R Z5234 u15 15) u79 79),Z364,Z364⟩,⟨Z1606,Z6550,Z1606,Z1606⟩,(R Z2782 u120 120),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨Z686,Z5436,Z686,Z686⟩,⟨(R Z1946 u40 40),(R (R Z6785 u40 40) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3357,Z4546⟩,⟨⟨Z1042,Z5994,Z1042,Z1042⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7302 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3677,(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4924 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u94 94),Z6046,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z7425 u24 24) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3760⟩,⟨⟨Z167,Z5139,Z167,Z167⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6362,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u49 Z2523 49),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z483,(R (R Z5262 u15 15) u79 79),Z483,Z483⟩,⟨Z1736,(R Z6612 u40 40),Z1736,Z1736⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6869 u116 116),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z3498,(R Z4735 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1198,(R Z6146 u116 116),Z1198,Z1198⟩,⟨(R u45 Z2339 45),(R (R Z7474 u80 80) u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3830⟩,⟨⟨Z262,(R (R Z5197 u15 15) u79 79),Z262,Z262⟩,⟨(R u93 Z1495 93),Z6430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2578 49),Z4116⟩,⟨⟨Z536,(R (R Z5293 u15 15) u79 79),Z536,Z536⟩,⟨Z1815,(R Z6678 u122 122),Z1815,Z1815⟩,(R Z3181 u64 64),Z4350⟩,⟨⟨Z933,Z5723,Z933,Z933⟩,⟨(R u108 Z2164 108),(R Z7073 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3566,(R (R (R Z4769 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨Z87,Z5040,Z87,Z87⟩,⟨Z1307,(R (R Z6232 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u45 Z2394 45),(R (R (R Z7661 u24 24) u40 40) u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3880⟩,⟨⟨(R u39 Z307 39),(R (R Z5217 u15 15) u79 79),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 Z1554 29),(R Z6480 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2736 56),Z4170⟩,⟨⟨(R u92 Z605 92),Z5377,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u108 Z1859 108),(R (R Z6763 u64 64) u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3319,Z4466⟩,⟨⟨Z992,Z5962,Z992,Z992⟩,⟨(R u108 Z2224 108),(R (R Z7199 u80 80) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3635,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5073,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1441 92),(R Z6296 u80 80),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2505 49),(R (R Z7770 u40 40) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3992 u72 72)⟩,⟨⟨Z406,(R (R Z5238 u15 15) u79 79),Z406,Z406⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6562 u123 123),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,Z2787,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z695,Z5455,Z695,Z695⟩,⟨Z1954,(R (R (R Z6792 u64 64) u80 80) u128 128),Z1954,Z1954⟩,Z3382,Z4582⟩,⟨⟨(R u93 Z1083 93),(R Z6006 u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7354 u40 40),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3688,(R (R Z4904 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4928 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z6062,Z1160,Z1160⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3764⟩,⟨⟨(R Z188 u72 72),Z5158,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1470 29),Z6382,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2527 49),Z4062⟩,⟨⟨Z497,(R (R Z5268 u15 15) u79 79),Z497,Z497⟩,⟨Z1759,(R (R Z6624 u40 40) u123 123),Z1759,Z1759⟩,Z2953,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5637,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6877 u64 64) u128 128),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3506,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4993,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1232,(R (R Z6168 u64 64) u128 128),Z1232,Z1232⟩,⟨(R u109 Z2359 109),(R (R (R (R Z7487 u64 64) u80 80) u122 122) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3849⟩,⟨⟨Z270,(R (R Z5202 u15 15) u79 79),Z270,Z270⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z6448 u64 64) u128 128),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,(R u49 Z2590 49),Z4126⟩,⟨⟨Z562,(R (R Z5301 u15 15) u79 79),Z562,Z562⟩,⟨Z1822,(R Z6696 u123 123),Z1822,Z1822⟩,(R (R Z3208 u94 94) u128 128),Z4396⟩,⟨⟨Z954,Z5745,Z954,Z954⟩,⟨(R u108 Z2177 108),(R Z7099 u40 40),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3591,(R (R (R Z4773 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5058 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1335 92),(R Z6246 u24 24),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2420 109),(R (R (R (R Z7677 u24 24) u64 64) u116 116) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3884⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5223 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1566 29),(R (R Z6488 u24 24) u123 123),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u56 Z2748 56),(R (R Z4190 u15 15) u79 79)⟩,⟨⟨Z618,Z5402,Z618,Z618⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6774,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3327,Z4507⟩,⟨⟨(R u92 Z1017 92),(R Z5972 u80 80),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u108 Z2273 108),(R Z7249 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3644,(R Z4827 u72 72)⟩⟩,⟨⟨⟨Z139,Z5092,Z139,Z139⟩,⟨(R u92 Z1445 92),(R Z6310 u80 80),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2509 113),(R (R (R Z7786 u64 64) u116 116) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u65 Z440 65),(R (R Z5245 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,(R Z6572 u40 40),Z1659,Z1659⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5476,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1963,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1963,Z1963⟩,Z3399,Z4596⟩,⟨⟨(R Z1118 u24 24),Z6014,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2299 45),(R Z7383 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3712,Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4915,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R (R Z6026 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u109 Z2313 109),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3722⟩,⟨⟨Z160,Z5117,Z160,Z160⟩,⟨(R u92 Z1450 92),(R Z6330 u80 80),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7807 u40 40) u64 64) u116 116) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4022 u72 72)⟩,⟨⟨Z465,(R (R Z5252 u15 15) u79 79),Z465,Z465⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z791,Z5527,Z791,Z791⟩,⟨Z1973,(R Z6848 u40 40),Z1973,Z1973⟩,Z3452,Z4656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4936 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1173 u24 24),Z6082,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2332 45),(R (R Z7453 u40 40) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3793⟩,⟨⟨(R Z193 u72 72),Z5176,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1476 29),Z6412,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2554 113),Z4082⟩,⟨⟨Z507,(R (R Z5276 u15 15) u79 79),Z507,Z507⟩,⟨Z1765,(R Z6660 u116 116),Z1765,Z1765⟩,(R u45 (R u29 Z3115 29) 45),Z4288⟩,⟨⟨Z906,Z5661,Z906,Z906⟩,⟨Z2133,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2133,Z2133⟩,Z3531,(R (R (R Z4751 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6194,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2364 109),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3873⟩,⟨⟨(R Z294 u72 72),(R (R Z5209 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1505 29),(R (R Z6462 u24 24) u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2626 u116 116) u123 123),Z4142⟩,⟨⟨Z570,Z5314,Z570,Z570⟩,⟨Z1845,(R Z6716 u80 80),Z1845,Z1845⟩,Z3237,Z4430⟩,⟨⟨Z980,Z5879,Z980,Z980⟩,⟨Z2204,(R Z7158 u116 116),Z2204,Z2204⟩,Z3615,(R (R (R Z4779 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5063 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z6274,Z1380,Z1380⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7743 u40 40),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,(R Z3976 u72 72)⟩,⟨⟨Z354,(R (R Z5229 u15 15) u79 79),Z354,Z354⟩,⟨(R u93 Z1590 93),(R Z6540 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2779,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z671,Z5432,Z671,Z671⟩,⟨Z1931,(R (R Z6781 u24 24) u80 80),Z1931,Z1931⟩,Z3339,Z4528⟩,⟨⟨(R u92 Z1029 92),(R Z5984 u24 24),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u108 Z2279 108),(R (R Z7290 u122 122) u123 123),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3672,(R Z4850 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4921 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6036,Z1140,Z1140⟩,⟨(R u109 Z2317 109),(R (R Z7417 u80 80) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3756⟩,⟨⟨Z164,Z5126,Z164,Z164⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u113 Z2519 113),(R (R (R Z7848 u64 64) u123 123) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z4044 u72 72)⟩,⟨⟨Z476,(R (R Z5258 u15 15) u79 79),Z476,Z476⟩,⟨Z1712,(R (R Z6606 u40 40) u116 116),Z1712,Z1712⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z795,Z5589,Z795,Z795⟩,⟨(R u39 Z1990 39),(R (R Z6860 u40 40) u122 122),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3488,Z4732⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R Z6110 u80 80),Z1184,Z1184⟩,⟨(R u45 Z2336 45),(R (R Z7463 u40 40) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3826⟩,⟨⟨Z249,(R (R Z5193 u15 15) u79 79),Z249,Z249⟩,⟨(R u93 Z1492 93),(R Z6420 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2575,Z4102⟩,⟨⟨Z511,(R (R Z5283 u15 15) u79 79),Z511,Z511⟩,⟨(R Z1812 u103 103),(R (R (R Z6672 u64 64) u116 116) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u109 (R u93 Z3150 93) 109),Z4334⟩,⟨⟨Z930,Z5718,Z930,Z930⟩,⟨(R Z2157 u44 44),(R (R Z7030 u64 64) u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3542,(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5024,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z6212 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7607 u40 40),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3877⟩,⟨⟨Z298,(R (R Z5213 u15 15) u79 79),Z298,Z298⟩,⟨(R u29 Z1509 29),(R Z6474 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2708 113),Z4156⟩,⟨⟨(R u92 Z599 92),Z5330,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u108 Z1853 108),(R Z6758 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3261 u128 128),Z4446⟩,⟨⟨Z986,Z5954,Z986,Z986⟩,⟨(R Z2212 u44 44),(R (R Z7187 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3620,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5068 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1394 92),(R (R Z6290 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u108 Z2466 108),(R Z7754 u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,(R (R (R Z3983 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5235 u15 15) u79 79),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6552,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R Z2783 u120 120),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z692,Z5441,Z692,Z692⟩,⟨(R Z1948 u40 40),(R (R Z6787 u80 80) u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3359,Z4556⟩,⟨⟨(R u29 Z1044 29),Z5996,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3679,(R Z4874 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4925 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1146 u94 94),Z6050,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2322 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3761⟩,⟨⟨Z175,Z5141,Z175,Z175⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6366,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u49 Z2524 49),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z485,(R (R Z5263 u15 15) u79 79),Z485,Z485⟩,⟨Z1737,(R Z6616 u40 40),Z1737,Z1737⟩,(R u49 Z2895 49),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5607,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6871 u116 116) u122 122),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z3500,(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4982,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R Z6148 u116 116),Z1200,Z1200⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7478 u64 64) u80 80) u116 116) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3842⟩,⟨⟨Z263,(R (R Z5198 u15 15) u79 79),Z263,Z263⟩,⟨(R u93 Z1496 93),Z6432,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2579 49),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),(R (R Z5296 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1817 u103 103),(R Z6680 u122 122),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3182 u64 64),Z4364⟩,⟨⟨Z934,Z5733,Z934,Z934⟩,⟨(R u108 Z2166 108),(R (R Z7074 u40 40) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3568,(R (R (R Z4770 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨Z88,Z5041,Z88,Z88⟩,⟨Z1317,(R Z6234 u80 80),Z1317,Z1317⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7662 u24 24) u40 40),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3881⟩,⟨⟨(R u39 Z310 39),(R (R Z5220 u15 15) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1555 29),(R (R Z6482 u24 24) u122 122),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2742,Z4182⟩,⟨⟨(R u108 Z606 108),Z5380,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 Z1862 108),(R Z6764 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3320,Z4476⟩,⟨⟨Z993,Z5966,Z993,Z993⟩,⟨(R Z2241 u123 123),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3639,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5078,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1442 92),(R Z6300 u80 80),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2506 113),(R Z7771 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3994 u72 72)⟩,⟨⟨(R u1 Z408 1),(R (R Z5240 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,(R u56 (R u39 Z2793 39) 56),(R (R Z4211 u15 15) u79 79)⟩,⟨⟨Z696,Z5457,Z696,Z696⟩,⟨Z1960,(R Z6794 u24 24),Z1960,Z1960⟩,Z3392,Z4584⟩,⟨⟨Z1095,(R Z6008 u116 116),Z1095,Z1095⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7362 u40 40),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3707,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4930 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z6066,Z1165,Z1165⟩,⟨(R u109 Z2328 109),(R Z7444 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3765⟩,⟨⟨(R Z189 u72 72),Z5159,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1471 29),Z6386,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2528 49),Z4064⟩,⟨⟨Z498,(R (R Z5270 u15 15) u79 79),Z498,Z498⟩,⟨Z1760,(R (R (R Z6628 u40 40) u64 64) u128 128),Z1760,Z1760⟩,Z2965,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5645,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6880 u64 64) u128 128),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3517,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4995,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,Z6170,Z1238,Z1238⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7488 u64 64) u80 80) u123 123) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3854⟩,⟨⟨Z273,(R (R Z5203 u15 15) u79 79),Z273,Z273⟩,⟨(R u29 Z1501 29),(R Z6454 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2591 49),Z4130⟩,⟨⟨(R Z563 u79 79),(R (R Z5302 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1828,(R (R Z6700 u64 64) u128 128),Z1828,Z1828⟩,(R (R Z3209 u94 94) u122 122),Z4416⟩,⟨⟨Z959,Z5752,Z959,Z959⟩,⟨Z2180,(R (R Z7144 u64 64) u128 128),Z2180,Z2180⟩,Z3595,(R (R (R Z4774 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5059 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1336 92),(R Z6248 u24 24),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3885⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5224 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1568 29),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u56 Z2749 56),(R (R Z4191 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5410,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6777 u123 123),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z3328,Z4510⟩,⟨⟨(R u92 Z1020 92),Z5974,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z7251 u116 116),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3647,(R Z4828 u72 72)⟩⟩,⟨⟨⟨Z141,Z5096,Z141,Z141⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z6314 u80 80),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u113 Z2510 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z5246 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6578 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u39 Z2801 39),(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R Z722 u94 94),Z5493,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1966,(R Z6840 u40 40),Z1966,Z1966⟩,Z3417,Z4603⟩,⟨⟨(R Z1119 u24 24),Z6016,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2302 45),(R (R Z7391 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3716,Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4916,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1133,(R (R Z6028 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u109 Z2314 109),(R (R Z7411 u24 24) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3733⟩,⟨⟨Z161,Z5120,Z161,Z161⟩,⟨(R u92 Z1451 92),(R Z6332 u80 80),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2516 113),(R (R (R Z7811 u40 40) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4024 u72 72)⟩,⟨⟨Z471,(R (R Z5253 u15 15) u79 79),Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6592 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2835 u120 120),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨Z792,Z5531,Z792,Z792⟩,⟨Z1974,(R (R Z6855 u64 64) u128 128),Z1974,Z1974⟩,Z3454,Z4666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R Z6094 u123 123),Z1180,Z1180⟩,⟨(R u45 Z2333 45),(R (R Z7455 u80 80) u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3794⟩,⟨⟨(R u1 Z195 1),Z5177,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),Z6414,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2555 113),Z4084⟩,⟨⟨Z508,(R (R Z5278 u15 15) u79 79),Z508,Z508⟩,⟨(R u39 Z1770 39),(R (R Z6664 u116 116) u122 122),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u45 (R u29 Z3121 29) 45),Z4322⟩,⟨⟨Z907,Z5673,Z907,Z907⟩,⟨Z2136,(R Z7011 u40 40),Z2136,Z2136⟩,Z3533,(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5016,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6202 u40 40),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2365 109),(R Z7558 u122 122),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3874⟩,⟨⟨(R Z295 u72 72),(R (R Z5210 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1506 29),(R (R Z6464 u24 24) u40 40),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u56 Z2647 56),Z4144⟩,⟨⟨Z576,Z5315,Z576,Z576⟩,⟨(R u108 Z1846 108),(R Z6749 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z3258 u123 123) u128 128),Z4432⟩,⟨⟨Z983,(R Z5907 u24 24),Z983,Z983⟩,⟨Z2209,(R (R Z7169 u64 64) u128 128),Z2209,Z2209⟩,Z3617,(R (R (R Z4782 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5064 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1383 u28 28),Z6278,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7745 u40 40) u122 122),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,(R Z3978 u72 72)⟩,⟨⟨Z355,(R (R Z5230 u15 15) u79 79),Z355,Z355⟩,⟨(R u93 Z1592 93),(R Z6546 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2780,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z682,Z5433,Z682,Z682⟩,⟨Z1943,(R Z6783 u80 80),Z1943,Z1943⟩,Z3351,Z4534⟩,⟨⟨(R u92 Z1032 92),Z5990,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7294 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3674,(R Z4852 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4922 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u94 94),Z6038,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z2318 109),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3758⟩,⟨⟨Z165,Z5127,Z165,Z165⟩,⟨(R u92 Z1456 92),Z6350,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u113 Z2521 113),Z4050⟩,⟨⟨Z478,(R (R Z5259 u15 15) u79 79),Z478,Z478⟩,⟨Z1723,(R (R Z6608 u40 40) u116 116),Z1723,Z1723⟩,(R u56 Z2841 56),(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z796,Z5591,Z796,Z796⟩,⟨(R u39 Z1995 39),(R (R Z6861 u40 40) u123 123),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3489,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4959,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,Z6114,Z1195,Z1195⟩,⟨(R u45 Z2337 45),(R (R Z7464 u40 40) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3827⟩,⟨⟨Z258,(R (R Z5194 u15 15) u79 79),Z258,Z258⟩,⟨(R u93 Z1493 93),(R Z6426 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2576 49),Z4104⟩,⟨⟨Z522,(R (R Z5284 u15 15) u79 79),Z522,Z522⟩,⟨(R Z1813 u103 103),Z6674,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u109 (R u93 Z3151 93) 109),Z4336⟩,⟨⟨Z931,Z5719,Z931,Z931⟩,⟨(R Z2158 u44 44),(R Z7053 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3543,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z6214,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2385 45),(R Z7624 u122 122),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3878⟩,⟨⟨(R Z299 u72 72),(R (R Z5215 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1510 29),(R Z6476 u24 24),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2731,Z4162⟩,⟨⟨(R u108 Z600 108),Z5358,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 Z1855 108),Z6759,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z3263 u123 123),Z4451⟩,⟨⟨Z988,Z5958,Z988,Z988⟩,⟨(R u108 Z2217 108),(R Z7193 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3632,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5071 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1412 u123 123),(R (R Z6292 u64 64) u128 128),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u108 Z2472 108),(R (R (R Z7758 u64 64) u116 116) u128 128),(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R (R (R Z3984 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5236 u15 15) u79 79),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6556,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R Z2784 u120 120),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨Z693,Z5442,Z693,Z693⟩,⟨Z1951,(R Z6788 u80 80),Z1951,Z1951⟩,Z3375,Z4562⟩,⟨⟨Z1065,(R Z5998 u40 40),Z1065,Z1065⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z7319 u64 64) u128 128),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3680,(R Z4888 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4926 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u94 94),(R Z6054 u24 24),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z2324 109),(R (R (R Z7428 u24 24) u80 80) u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3762⟩,⟨⟨Z176,Z5143,Z176,Z176⟩,⟨(R u92 Z1460 92),Z6368,(R u92 Z1460 92),(R u92 Z1460 92)⟩,(R u49 Z2525 49),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z486,(R (R Z5266 u15 15) u79 79),Z486,Z486⟩,⟨Z1749,(R (R Z6620 u40 40) u122 122),Z1749,Z1749⟩,(R u49 Z2902 49),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R (R Z6873 u64 64) u116 116) u128 128),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z3503,(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4989,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,Z6150,Z1228,Z1228⟩,⟨(R u109 Z2357 109),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3845⟩,⟨⟨Z267,(R (R Z5199 u15 15) u79 79),Z267,Z267⟩,⟨(R u93 Z1497 93),Z6436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2588 49),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R Z560 u79 79),(R (R Z5297 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1818,(R (R Z6688 u64 64) u128 128),Z1818,Z1818⟩,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4368⟩,⟨⟨Z941,Z5736,Z941,Z941⟩,⟨Z2171,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2171,Z2171⟩,Z3575,(R (R (R Z4771 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5046,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨(R u109 Z2409 109),(R (R Z7663 u24 24) u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3882⟩,⟨⟨(R Z321 u15 15),(R (R Z5221 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1557 29),(R (R Z6484 u24 24) u122 122),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u56 Z2745 56),Z4184⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5381,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R Z1867 u116 116),Z6770,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3325,Z4486⟩,⟨⟨Z999,Z5968,Z999,Z999⟩,⟨(R u108 Z2269 108),(R Z7212 u122 122),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3641,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5083,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z6302 u24 24) u80 80),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u113 Z2507 113),(R (R Z7773 u40 40) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u1 Z420 1),(R (R Z5241 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5459,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1961,(R Z6806 u24 24),Z1961,Z1961⟩,Z3393,Z4588⟩,⟨⟨Z1114,Z6010,Z1114,Z1114⟩,⟨(R u45 Z2297 45),(R (R Z7371 u40 40) u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3708,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4931 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z6070 u40 40),Z1167,Z1167⟩,⟨Z2329,(R (R Z7445 u40 40) u80 80),Z2329,Z2329⟩,Z3767⟩,⟨⟨(R Z190 u72 72),Z5160,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1472 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2529 49),Z4070⟩,⟨⟨Z500,(R (R Z5271 u15 15) u79 79),Z500,Z500⟩,⟨Z1761,(R Z6654 u116 116),Z1761,Z1761⟩,(R Z2970 u60 60),Z4254⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6934 u24 24) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3525,(R Z4744 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5003,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1248 u72 72),(R Z6174 u80 80),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2361 109),(R Z7489 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3861⟩,⟨⟨Z282,(R (R Z5206 u15 15) u79 79),Z282,Z282⟩,⟨(R u29 Z1502 29),(R Z6456 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2613 113),Z4132⟩,⟨⟨Z565,(R (R Z5305 u15 15) u79 79),Z565,Z565⟩,⟨Z1834,(R (R (R Z6706 u64 64) u122 122) u128 128),Z1834,Z1834⟩,(R Z3232 u64 64),Z4418⟩,⟨⟨Z960,Z5797,Z960,Z960⟩,⟨(R Z2187 u122 122),(R (R Z7146 u40 40) u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3596,(R (R (R Z4775 u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5060 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1347 92),Z6258,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2435,(R Z7733 u40 40),Z2435,Z2435⟩,Z3886⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5225 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1580 93),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2750 56),(R (R Z4192 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5417,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u109 Z1905 109),(R (R Z6778 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3333,Z4518⟩,⟨⟨Z1021,Z5978,Z1021,Z1021⟩,⟨(R u108 Z2275 108),(R Z7257 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3649,(R Z4831 u72 72)⟩⟩,⟨⟨⟨Z146,Z5097,Z146,Z146⟩,⟨(R u92 Z1447 92),(R (R Z6318 u40 40) u80 80),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2511 113),(R (R Z7803 u40 40) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u65 Z447 65),(R (R Z5247 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6580 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u39 Z2807 39),(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z788,Z5498,Z788,Z788⟩,⟨Z1969,Z6843,Z1969,Z1969⟩,Z3420,Z4616⟩,⟨⟨(R Z1121 u24 24),(R Z6018 u122 122),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2303 45),(R Z7398 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3718,Z4910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18891 ok18891)
