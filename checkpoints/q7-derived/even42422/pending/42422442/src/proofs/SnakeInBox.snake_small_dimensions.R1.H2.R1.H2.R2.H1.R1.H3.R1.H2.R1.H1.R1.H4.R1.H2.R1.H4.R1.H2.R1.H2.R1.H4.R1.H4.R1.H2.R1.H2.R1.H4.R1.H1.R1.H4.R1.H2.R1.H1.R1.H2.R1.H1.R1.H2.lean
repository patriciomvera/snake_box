import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 3154468875) (lf 1135039055815114819) (lf 3154468875) (lf 3154468875)) (node (lf 99135754527527676485877768) (lf 139646433230924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080994218402152620) (lf 792723704303091732) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 4899086345) (lf 3441021) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651726) (lf 783718700582027304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130534359360454692) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1071953479344177188) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 1080971124496269356) (lf 3556941829) (lf 3556941829)) (node (lf 101717107957911) (lf 1144008871808598060) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738600517712) (lf 17181925464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140753864818872) (lf 891820490170613828) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 125906229436549) (lf 131954482479168) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 100062001102902) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 140746615881736) (lf 16577798375) (lf 16577798375)) (lf 3440913))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059404) (lf 94564442800144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 138005084799003) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175194343) (lf 101165002588180) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 98960543219728) (lf 9597722763) (lf 9597722763)) (node (lf 3691405331) (lf 7896107275837910876200) (lf 3691405331) (lf 3691405331)) (node (lf 16376168596) (lf 12349472795) (lf 16376168596) (lf 16376168596)) (node (lf 2007283) (lf 882795692824231972) (lf 2007283) (lf 2007283))) (node (node (lf 14429642887) (lf 1144009973803499566) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1080959575597252654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 792714907404632072) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 1071984266475061352) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96218610196615) (lf 1080973872671359048) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 9371909859828724056118) (lf 1614019) (lf 1614019)) (node (lf 13282160193960348811304) (lf 738667310608580620) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 963870381587218448) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 792724803948953622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 131948912074768) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785684) (lf 9297942734051098345516) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135254360342726) (lf 17181925552) (lf 135254360342726) (lf 135254360342726)) (node (lf 69826975162423) (lf 1071946878650351652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1548429) (lf 1135014320561684532) (lf 1548429) (lf 1548429)) (node (lf 352283) (lf 9298239972726016966702) (lf 352283) (lf 352283)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 1153061709118554302) (lf 1108015263054217324) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 57727112224777) (lf 138549404860492) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 138546787221568) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943819) (lf 140749837533196) (lf 16040943819) (lf 16040943819)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3539313) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 131948912148496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 138000521658388) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 1153055655092715542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898505) (lf 1144006675268616232) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 1080958476085624876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 1130531062973005892) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 1044936279760633894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078370853) (lf 1144014369366499382) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 9371846808334429126708) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 1107986672530669576) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 140750776631366) (lf 3514795) (lf 3514795))) (node (node (lf 101716168319113) (lf 1144031964036055126) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1144024264971223112) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429645) (lf 9002749776382260445198) (lf 68726792429645) (lf 68726792429645)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1080981565830070358) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030849709) (lf 819747495453573160) (lf 132503030849709) (lf 132503030849709)) (node (lf 1990867) (lf 138000521805862) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 882806693040783396) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 810743594733699118) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401323098192) (lf 1130538762238869612) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1007723) (lf 140750777352262) (lf 1007723) (lf 1007723))) (node (node (lf 8412526037914533249156) (lf 138551552344128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 95661806960656) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 1130485978969063432) (lf 1925323) (lf 1925323)) (node (lf 16175194287) (lf 1153051256911921172) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 4496818192) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9371846801737359360040) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 138001998282822) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072821) (lf 9076680879959936892964) (lf 2072821) (lf 2072821))) (node (node (lf 5972877333) (lf 98960341893155) (lf 5972877333) (lf 5972877333)) (node (lf 12416622761) (lf 9371846805035894243374) (lf 12416622761) (lf 12416622761)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 1108015262517346412) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 9298239977124063477814) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 9076536751577721241612) (lf 15638241481) (lf 15638241481)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 117653516058640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730827) (lf 96766418706444) (lf 16040730827) (lf 16040730827)) (node (lf 1657386792662138960) (lf 1153012774138593302) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961448974183116652550) (lf 139651063988240) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 810742497369554988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 16845832280) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 9076861023945032040484) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1564815) (lf 100060054945846) (lf 1564815) (lf 1564815)) (node (lf 1548459) (lf 819754094670823476) (lf 1548459) (lf 1548459)) (node (lf 7315693637) (lf 891809492369981448) (lf 7315693637) (lf 7315693637)) (node (lf 17249067249) (lf 140753998643318) (lf 17249067249) (lf 17249067249))) (node (node (lf 97318121824421) (lf 139646433067075) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430052551) (lf 1135024762163740736) (lf 14430052551) (lf 14430052551)) (node (lf 68727060930667) (lf 6051198666989325418510) (lf 68727060930667) (lf 68727060930667)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 1080981565829988368) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395921) (lf 138000521674774) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314353) (lf 7305658340891777351716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1225023080250851336) (lf 94568939257900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 138001997561926) (lf 1728715) (lf 1728715)) (node (lf 17249001705) (lf 9076861025044543668262) (lf 17249001705) (lf 17249001705))) (node (node (lf 55528894341157) (lf 10939367488) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548469) (lf 1135006070465986612) (lf 1548469) (lf 1548469)) (node (lf 1892455) (lf 882780299661443080) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 9076861048134287851600) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289417) (lf 131952334995552) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 1080973869248675912) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630956) (lf 936845489046421518) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 900812289282998288) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9372026971011221946454) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856897071) (lf 1153011674492731412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 900812293645844612) (lf 3506559) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080961229026328744) (lf 900812289283194920) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443400389) (lf 137999850078246) (lf 16443400389) (lf 16443400389)) (node (lf 68727329415221) (lf 1044936279626416164) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 95662612439086) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7896026214343152943150) (lf 105015642742935) (lf 105015642742935)) (node (lf 827459) (lf 140754334629998) (lf 827459) (lf 827459)) (node (lf 2056427) (lf 1071971072335528016) (lf 2056427) (lf 2056427))) (node (node (lf 56628540153895) (lf 139651063988288) (lf 56628540153895) (lf 56628540153895)) (node (lf 175926223028284) (lf 963870381587398710) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 792714907673067532) (lf 15503777959) (lf 15503777959)) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 1135002771930857488) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 138000521560072) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 7231862349700968775702) (lf 17114718439) (lf 17114718439))) (node (node (lf 42332338626565) (lf 5100822544) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929043885775664726162) (lf 963862685677174824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 138004279984232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 936838888352776228) (lf 2007221) (lf 2007221))) (node (node (lf 1261056275651919880) (lf 98961147322420) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 499755) (lf 1144009971320061998) (lf 499755) (lf 499755)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 140753998577782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322024707362447522) (lf 117653516156995) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940559313576148996) (lf 963880277192015936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789159081) (lf 101166882062348) (lf 132506789159081) (lf 132506789159081)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 139646432968720) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 1130493675953225742) (lf 16040681671) (lf 16040681671)) (node (lf 132507192107217) (lf 1098975076168925206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171595) (lf 900812289283219496) (lf 1171595) (lf 1171595)) (node (lf 103916265447573) (lf 819749696624312364) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549291054346977352) (lf 138004682702958) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17114783975) (lf 936845490657034278) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 100062001020963) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 963869282075672628) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 1062946278210371592) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 936856480538820676) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824393) (lf 117660831187030) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430036103) (lf 139646433230912) (lf 14430036103) (lf 14430036103)) (node (lf 68726792478765) (lf 828752500919402510) (lf 68726792478765) (lf 68726792478765)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 138546787385360) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 1130494776941264932) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014896) (lf 8707610890496253411364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 107213927055404) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1135001672419475500) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 140754334302278) (lf 6510321741) (lf 6510321741)) (node (lf 17248985273) (lf 114361558761552) (lf 17248985273) (lf 17248985273))) (node (node (lf 88255274414894044026257412) (lf 117653516083264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2072765) (lf 9298122882434240004148) (lf 2072765) (lf 2072765)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 1153051262549065832) (lf 3195149) (lf 3195149))) (node (node (lf 8560081976655523119240) (lf 138549404860512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 9372026963314640552008) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 140749837549582) (lf 132507057873069) (lf 132507057873069)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 783720896249823248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1144052852273938528) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503521126143666995246) (lf 936845489449074708) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1006739467) (lf 92369915805712) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1080956277062369320) (lf 1466419) (lf 1466419)) (node (lf 16376283332) (lf 1130534359494672422) (lf 16376283332) (lf 16376283332)) (node (lf 1675407238955417652) (lf 1107986674409717796) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10256777044238822162438) (lf 107214061436974) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 900815587818078254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 828739306377019400) (lf 942187) (lf 942187)) (node (lf 14020088513050675347516) (lf 127555160834136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811084653856798556166) (lf 963880277192015907) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 1144014369366573110) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 828752500785184780) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 98962489376784) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 1130517864806744072) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372026984762366017710) (lf 8560027923010472411158) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017446539126980612) (lf 10939531280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 9298239969427482083368) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 138005085290612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975260759) (lf 9076734923155465437220) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 221203) (lf 98966986031156) (lf 221203) (lf 221203)) (node (lf 516139) (lf 9371909855430677545006) (lf 516139) (lf 516139)) (node (lf 1990819) (lf 828753600028393480) (lf 1990819) (lf 1990819)) (node (lf 141304358887615) (lf 140751448506448) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 13087014988) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 1144024264971190336) (lf 15369543813) (lf 15369543813)) (node (lf 109412288176133265261412394) (lf 140749300662284) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506477))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 1080973869248479248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114362766901390) (lf 1130531059349127182) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192074417) (lf 1098960780235833366) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11745222791) (lf 92365419733032) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 900814488306450476) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 17181925560) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 1098975077242667046) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 1126004373065187498) (lf 1144013269854847028) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15638241445) (lf 936849886690279432) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402121) (lf 1135024764781297750) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 963880277192048712) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722662957) (lf 738668410120208398) (lf 62129722662957) (lf 62129722662957)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 7379472340983537303592) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 138001058660388) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1990771) (lf 936845490522816548) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 94564442988588) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 9298122878036193493036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523620447) (lf 1130537660848177232) (lf 8523620447) (lf 8523620447)) (node (lf 1153056760913526968) (lf 130854233178222) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99517145063557) (lf 6442999872) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 1144013269855109172) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 936823495189987336) (lf 7986798663) (lf 7986798663)) (lf 3211535)) (node (node (lf 1400875) (lf 139648916504672) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1135024762163740748) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091565) (lf 6051207677487115059220) (lf 139104396091565) (lf 139104396091565)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 7181033515) (lf 1144046257687216240) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485861384) (lf 1135039055815114828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1135039063399415980) (lf 828752501322055700) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715618958) (lf 810740296198815784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7718232147) (lf 1130537657895387172) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 1098975077108449316) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 9298239971626505338924) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348696) (lf 1130534363923857512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056315) (lf 1044942877501489220) (lf 2056315) (lf 2056315))) (node (node (lf 6641602578041397330052) (lf 138546787123235) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564855) (lf 1080963973643763766) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856010252) (lf 1135001672419213328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 138005219033115) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1044936278552674324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13624254603) (lf 100066497314832) (lf 13624254603) (lf 13624254603)) (node (lf 7717969971) (lf 900812290893873192) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 12349472891) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 8560172045895129923620) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429905047) (lf 1144009971319988270) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974313) (lf 1135002771931004974) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990885) (lf 6124994647185017716744) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 140753059053672) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 1080973869248479299) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 1080963973644025910) (lf 1630403) (lf 1630403)) (node (lf 13282160193960214593576) (lf 8560027917512914272268) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 100062001020944) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1130538755527983112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722695761) (lf 828753600967917590) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25839664226315) (lf 138549404860432) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973740197) (lf 9371729710346070769708) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211594469526) (lf 138001864130628) (lf 118211594469526) (lf 118211594469526)) (node (lf 69826975031351) (lf 1107975676206186532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12617678988) (lf 1144013272338382900) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558540946620442) (lf 9372080992216517935150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 1153012773199069192) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678910) (lf 140753327554668) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1333088032240467976) (lf 138546787221571) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12027736542807803314182) (lf 139646433067072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 936825694213242892) (lf 16040943787) (lf 16040943787)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 138546787221520) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 138001058529300) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856689) (lf 792724804888477732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361882121) (lf 810742495423397932) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 1135001672419377196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 1062950678270148646) (lf 17249001717) (lf 17249001717))) (node (node (lf 55528357437477) (lf 1144021519950659638) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107765) (lf 963869282075770932) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 140749837500424) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 9076861042636729712710) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 1144031961552699459) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 963880277863219272) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429613) (lf 9076536752677232869390) (lf 68726792429613) (lf 68726792429613)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 1135024762163822678) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574827) (lf 738671708655091732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849705) (lf 7379517376979811090472) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728659) (lf 101166210138139) (lf 1728659) (lf 1728659)) (node (lf 16309182643) (lf 891813892295540772) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220741) (lf 95668450885678) (lf 1220741) (lf 1220741)) (node (lf 100617327796375) (lf 810743596881182766) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 140753326931995) (lf 843877) (lf 843877)) (node (lf 2072827) (lf 114361021169744) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113556504708) (lf 139646432968739) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2089151) (lf 900819987475267638) (lf 2089151) (lf 2089151)) (node (lf 16040911015) (lf 792711609138135052) (lf 16040911015) (lf 16040911015)) (lf 3424531))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 95662612267024) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 1130493675550572552) (lf 1663115) (lf 1663115)) (node (lf 17114718443) (lf 6125057705276382412822) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740152582155) (lf 109955995164688) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282388627) (lf 92365419806760) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 138002669371472) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 7674737337554715590692) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972877321) (lf 98966985769012) (lf 5972877321) (lf 5972877321)) (node (lf 101717040857256) (lf 963865983540887598) (lf 101717040857256) (lf 101717040857256)) (node (lf 1990887) (lf 1153003977105915912) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 140753327489132) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 9372026953419035902006) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241449) (lf 1153011673955860492) (lf 15638241449) (lf 15638241449)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 6442975248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730823) (lf 138000521592844) (lf 16040730823) (lf 16040730823)) (node (lf 1657386792527921232) (lf 101166882144278) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1215997189231337478) (lf 774711505823563816) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 127555697704987) (lf 6510288983) (lf 6510288983)) (node (lf 17114783987) (lf 1153051257985663012) (lf 17114783987) (lf 17114783987))) (node (node (lf 12751913102) (lf 100066497495094) (lf 12751913102) (lf 12751913102)) (node (lf 2056381) (lf 8855256909476329340980) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 936845488643768328) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 891820484265033796) (lf 17249050865) (lf 17249050865))) (node (node (lf 101716168335525) (lf 139651063988300) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 1144031961552699456) (lf 15503794375) (lf 15503794375)) (node (lf 62129722712141) (lf 6051207674188580175886) (lf 62129722712141) (lf 62129722712141)) (lf 3506487))) (node (node (node (lf 13355786375) (lf 3162487) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 1135024762163740688) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 138001058545686) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 7674593222366639472676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1225023080250834952) (lf 94562496806956) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 30239992635415) (lf 963864884029259820) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 17249001657) (lf 1153051258119880742) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274414894044227608610) (lf 5100822592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 1144013269854945332) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1108015258624950360) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160329) (lf 131948912312387) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 1135017065582428232) (lf 48933703852101) (lf 48933703852101)) (node (lf 110016382146554406048989228) (lf 1071953477867782158) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 92364077334544) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9372081014206750490710) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 792724803814735892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131953275027628) (lf 92364077531176) (lf 131953275027628) (lf 131953275027628)) (node (lf 14161584277) (lf 1044926379994693659) (lf 14161584277) (lf 14161584277)) (node (lf 68727329300533) (lf 1062950678135930916) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838659603) (lf 963865983540813870) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 819750796135940142) (lf 135802505322663) (lf 135802505322663)) (node (lf 876647) (lf 140754334679156) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 1098992670099800144) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 109962102145096) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 100062001201206) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1144009971319816208) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 138001058430984) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7305649325995941199894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42334217707533) (lf 13086851088) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 1080956277062631464) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 138004548419692) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 8560226089090658467876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153937533648916) (lf 963869287243235380) (lf 153937533648916) (lf 153937533648916)) (node (lf 499739) (lf 963865984212058158) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 738665111585325064) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 140750643200068) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486285992611741450374) (lf 6443073571) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 109957605818432) (lf 15369576645) (lf 15369576645)) (node (lf 15638012073) (lf 936845488912203788) (lf 15638012073) (lf 15638012073)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 109956263641104) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 1130494775464869902) (lf 16040681615) (lf 16040681615)) (node (lf 132507192107185) (lf 140749300744214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745222795) (lf 92369916100648) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 8855256905078282829868) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 138005085356148) (lf 778333) (lf 778333)) (node (lf 17114783959) (lf 96768164036646) (lf 17114783959) (lf 17114783959))) (node (node (lf 352291) (lf 100066497658934) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 98962489475124) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 1098975075229401096) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))) (node (node (lf 128104984289447) (lf 1080981565829988387) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466154191170060422) (lf 1135039055815114816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930564993069) (lf 7231862345302922264590) (lf 59930564993069) (lf 59930564993069)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 139646433230864) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 96768029392923) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 101166882258980) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 963864889196724268) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 1144008871808434220) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 138002668650576) (lf 8389402717) (lf 8389402717)) (node (lf 16443580601) (lf 12349472856) (lf 16443580601) (lf 16443580601))) (node (node (lf 99517413531813) (lf 117660831105088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 9371909858729212428340) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 891787498916200456) (lf 7986864231) (lf 7986864231)) (node (lf 3244301) (lf 9076870070726705397868) (lf 3244301) (lf 3244301))) (node (node (lf 8560118005452542083208) (lf 138546787385411) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 9372081006510169096264) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 936826793724870670) (lf 139104127639725) (lf 139104127639725)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 819749693805658128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 9372081028500401651824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538450182190) (lf 96766956077076) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2885804043) (lf 94568939094032) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 1134999473396121640) (lf 3691421747) (lf 3691421747)) (node (lf 14094467220) (lf 1130537658029604902) (lf 14094467220) (lf 14094467220)) (node (lf 1675403390463279156) (lf 140749837729828) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12282159251) (lf 1080959579020197934) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 95662612414510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942147) (lf 6051171642093026263048) (lf 942147) (lf 942147)) (node (lf 14020088513050675216444) (lf 129754184122456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120682653817520134) (lf 963880277192015939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 963870382258569270) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 7231862344203410636812) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 100059853537296) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 137997836812296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 8707601875600417259542) (lf 1974385) (lf 1974385))) (node (node (lf 11610988683) (lf 6442999824) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 783720897457799212) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 135251742343195) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260727) (lf 1153035864822644772) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 221195) (lf 98962489499700) (lf 221195) (lf 221195)) (node (lf 516123) (lf 1080959575597514798) (lf 516123) (lf 516123)) (node (lf 8929278100447367282850) (lf 7305658325498614562824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153061709118619886) (lf 130854232637528) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 22542605918217) (lf 131952334995532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 117653516156992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 936849886958714892) (lf 16040960235) (lf 16040960235)) (lf 3522861))) (node (node (node (lf 2617368583) (lf 3441009) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 1135017065582231568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130855844003982) (lf 140754333843470) (lf 130855844003982) (lf 130855844003982)) (node (lf 141303419363537) (lf 140747555405846) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433743) (lf 107213658783784) (lf 1433743) (lf 1433743)) (node (lf 134702322458773) (lf 94563100786732) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 1130512371275055172) (lf 778323) (lf 778323)) (node (lf 16577650871) (lf 1107982276497424422) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 7896107282434980642868) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 101164197281800) (lf 16443613413) (lf 16443613413)) (node (lf 3416479) (lf 936857580050448454) (lf 3416479) (lf 3416479))) (node (node (lf 101716705222821) (lf 1135024762163740739) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 109957605851208) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 8560027918612425900046) (lf 68727060930637) (lf 68727060930637)) (lf 3440961))) (node (node (node (lf 1140924423) (lf 3375485) (lf 1140924423) (lf 1140924423)) (node (lf 7010555477762724118670) (lf 774711501327269928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078722576) (lf 1130512369127571492) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986913395) (lf 96768029818916) (lf 7986913395) (lf 7986913395))) (node (node (lf 945853788350218387) (lf 107213927219244) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437512780695877238806) (lf 9371909854331165917228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604055) (lf 140754334384208) (lf 8523604055) (lf 8523604055)) (node (lf 140753999134904) (lf 134152768061556) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 125906229469349) (lf 13087014976) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 900819985864589366) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 8560226073697495678984) (lf 7986798631) (lf 7986798631)) (lf 3244303)) (node (node (lf 3154485291) (lf 139646433230915) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1144031961552699468) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 792716007721582612) (lf 139104127590573) (lf 139104127590573)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 1144046255204073539) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1144046255204073548) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 7231862348601457147924) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 4899282953) (lf 3506557) (lf 4899282953) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 7379508369780556333096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 1130538757407031332) (lf 5839151123) (lf 5839151123)) (node (lf 16443662515) (lf 1107982276363206692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 1144008874291871788) (lf 1220755) (lf 1220755)) (node (lf 101717107859607) (lf 9372026947921477763116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348688) (lf 1130538761970434152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024123) (lf 140750643134532) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113757855906) (lf 138549404860480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 1135007169977516086) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 9076861008551869251592) (lf 15638257831) (lf 15638257831)) (lf 3490065))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1144008871808172048) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 1130481580922486792) (lf 7181279307) (lf 7181279307)) (node (lf 17114734831) (lf 140749837598740) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 100060054863888) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 8855337967672552390696) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 16845832368) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664576181) (lf 8707745998485074772004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 819754099167117364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 1144009971319963694) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 792716006916276232) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975676) (lf 1071986465498316908) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100616656707719) (lf 1135017068199903304) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 1135007169977778230) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 8781388846397831544844) (lf 15638257833) (lf 15638257833)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1080963973643681808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 140754333794312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657386792662171752) (lf 7305658333195195957270) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25839664226311) (lf 139648916504592) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716973740181) (lf 810742495222071340) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254360342678) (lf 138001998348358) (lf 135254360342678) (lf 135254360342678)) (node (lf 65427854778423) (lf 140748494929956) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1237135) (lf 100059853537315) (lf 1237135) (lf 1237135)) (node (lf 1564861) (lf 819754092523339828) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 101166882029576) (lf 7047258149) (lf 7047258149)) (node (lf 17249067261) (lf 140753461772398) (lf 17249067261) (lf 17249067261))) (node (node (lf 1333122667058085896) (lf 138551552344140) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 98531217821732469624815622) (lf 117654187327552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 9076861010750892507148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3195253) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221931) (lf 139646433067024) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388905489) (lf 81369766256660) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347153) (lf 828753601907441700) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1224988445433233416) (lf 819749701120606252) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 1144008871808335916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 140754334285892) (lf 614427) (lf 614427)) (node (lf 16577896681) (lf 1071957877524906022) (lf 16577896681) (lf 16577896681))) (node (node (lf 29139809902597) (lf 109955995164736) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107757) (lf 98962489573428) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 1044949469739286608) (lf 3178761) (lf 3178761))) (node (node (lf 101716705222793) (lf 1144031966183538774) (lf 101716705222793) (lf 101716705222793)) (node (lf 57730333745223) (lf 8855401035659521736776) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162339885) (lf 1153011674090078222) (lf 59930162339885) (lf 59930162339885)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1144031961552781398) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929839) (lf 8560027921910960783380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 92368171745412) (lf 3441023) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030833321) (lf 7896026211044618059816) (lf 132503030833321) (lf 132503030833321)) (node (lf 16309215443) (lf 138001058676774) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 936849888569327652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1482901) (lf 107214061174830) (lf 1482901) (lf 1482901)) (node (lf 135801968418983) (lf 819750793988456494) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 140754334613612) (lf 876645) (lf 876645)) (node (lf 2089211) (lf 1044949474571255888) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 139648916504640) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 8855337975369133785142) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 828740406157099020) (lf 16577781959) (lf 16577781959)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 963865983540641808) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 1130494775062216712) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 792723704437309462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42332338626571) (lf 109964249595920) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308953267) (lf 1080956277062467624) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 16845766744) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007269) (lf 891802892078989348) (lf 2007269) (lf 2007269))) (node (node (lf 5972860937) (lf 107214463828020) (lf 5972860937) (lf 5972860937)) (node (lf 516157) (lf 95663954690094) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 792723703497785352) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529086) (lf 140753461706862) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338427527) (lf 117653516156963) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953832472922519257092) (lf 9372080996614564446262) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145161) (lf 792724803277864972) (lf 16175145161) (lf 16175145161)) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 131948912050192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027382927) (lf 101164465217548) (lf 14027382927) (lf 14027382927)) (node (lf 132507192107241) (lf 96767090294806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1215997189164187654) (lf 92369916002344) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 819749694476828716) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 138004280049768) (lf 5973401673) (lf 5973401673)) (node (lf 16577880279) (lf 101166882275366) (lf 16577880279) (lf 16577880279))) (node (node (lf 1335331) (lf 100060658950198) (lf 1335331) (lf 1335331)) (node (lf 1564851) (lf 900818886352961588) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 96766150770696) (lf 7852564549) (lf 7852564549)) (node (lf 141304291885296) (lf 8560181070686570725444) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 128104447402149) (lf 117658683703382) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 131948912312384) (lf 13490512007) (lf 13490512007)) (node (lf 62129722712109) (lf 6125057700878335901710) (lf 62129722712109) (lf 62129722712109)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3211639) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 1144031961552699408) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 1130531059885998102) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 747687704002871332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 107213926957100) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 94564443062316) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (node (lf 16577798329) (lf 107764488994884) (lf 16577798329) (lf 16577798329))) (node (node (lf 88255274378863047984037892) (lf 117653516058659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 963869282746941492) (lf 1548461) (lf 1548461)) (node (lf 7986815079) (lf 9076680864566774104072) (lf 7986815079) (lf 7986815079)) (node (lf 3490059) (lf 140753326932056) (lf 3490059) (lf 3490059))) (node (node (lf 6789194545579406164104) (lf 131954482479200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 1144024264971386952) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824868412175078228012) (lf 140749300678670) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 963862685005709328) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1135039055815114848) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 8560036929110215540756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 109962438189190) (lf 109962102112323) (lf 109962438189190) (lf 109962438189190)) (node (lf 131953275027624) (lf 963862685005905960) (lf 131953275027624) (lf 131953275027624)) (node (lf 16443400341) (lf 1130531060959739942) (lf 16443400341) (lf 16443400341)) (node (lf 1675407238955417700) (lf 1071957877390688292) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5838659591) (lf 95668451147822) (lf 5838659591) (lf 5838659591)) (node (lf 135801968320663) (lf 8855256906177794457646) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 140754334695542) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 1107999869354557520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 56628540203047) (lf 109956263641155) (lf 56628540203047) (lf 56628540203047)) (node (lf 21475369022) (lf 1080963973643862070) (lf 21475369022) (lf 21475369022)) (node (lf 62129454243881) (lf 6125057699778824273932) (lf 62129454243881) (lf 62129454243881)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 98960341893136) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 1130511267736879112) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 7674584207470803320854) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 117653515821072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 1134999473396383784) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 130853695766555) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 8781587017975575740452) (lf 16980549813) (lf 16980549813))) (node (node (lf 153937533648904) (lf 963869282075697204) (lf 153937533648904) (lf 153937533648904)) (node (lf 1007677) (lf 8855401021365870575662) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 1153011673687425032) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 140750777417798) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486322021408760414342) (lf 10939531340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490495621) (lf 1080973869248479296) (lf 13490495621) (lf 13490495621)) (node (lf 8855486620552901755048) (lf 1071953477733564428) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 963880277192015888) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040648847) (lf 138000521609230) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363561) (lf 936849887629803542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 963862690173468712) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 9297978762848117375020) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 138005219573878) (lf 761939) (lf 761939)) (node (lf 17114783927) (lf 1044931881714122790) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 100062001127478) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 1080962874132135988) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 1107982274484158472) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 1044942872669519940) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 1080981565829988419) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1144046255204073536) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 7305649321597894688782) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 1144052852273938448) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078755400) (lf 96768030105636) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9445818464106941382832) (lf 882802294994272292) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 963864884029186092) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 963864884700430380) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369933) (lf 1130531063778312272) (lf 8389369933) (lf 8389369933)) (node (lf 17248886969) (lf 127555698294888) (lf 17248886969) (lf 17248886969))) (node (node (lf 95119098552453) (lf 6442975267) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 1080962874132398132) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 9076897092324469669996) (lf 3326221) (lf 3326221))) (node (node (lf 8560118009301034123400) (lf 138551552344160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 117654187327564) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 9076861011850404134926) (lf 139104396091621) (lf 139104396091621)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 94562295316496) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 16845766683) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 1062946279015677972) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 95668450738192) (lf 5033287691) (lf 5033287691)) (node (lf 3557187603) (lf 1144006672785080360) (lf 3557187603) (lf 3557187603)) (node (lf 16376283284) (lf 1130538757541249062) (lf 16376283284) (lf 16376283284)) (node (lf 1675407238955302964) (lf 7305793448880598712356) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14429642899) (lf 1080959575597277230) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 963865983540789294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 106994141370981130044981282) (lf 792711608869699592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 17181311064) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120685952352403462) (lf 963880284506996808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8855401025763917086774) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 7305649320498383061004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 900819985864507408) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1044909887320186888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 8781388851895389683734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988677) (lf 13087014928) (lf 11610988677) (lf 11610988677)) (node (lf 11363464594523139899412) (lf 783720898263105580) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 138005219508342) (lf 118211661586583) (lf 118211661586583)) (node (lf 65428660084791) (lf 1044925280483475492) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1220749) (lf 1135006073083625524) (lf 1220749) (lf 1220749)) (node (lf 1007679) (lf 1135002771931267118) (lf 1007679) (lf 1007679)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 17181376600) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57727112241189) (lf 131948912148547) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 6443073600) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1044936278015803404) (lf 15906726091) (lf 15906726091)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 117653516156944) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130855843971214) (lf 1130493676355878932) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363505) (lf 1153049058022850582) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9346855575561) (lf 1080956280485314600) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 963864884029161516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 1130517868833275972) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 140749300875302) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 1135007169977540662) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 900818887963639860) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 1044936277747367944) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 97318121808009) (lf 1135024766928781398) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 1080973869248512072) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 8707601871202370748430) (lf 68727060930605) (lf 68727060930605)) (lf 3473729))) (node (node (node (lf 1140924421) (lf 3391869) (lf 1140924421) (lf 1140924421)) (node (lf 8781505959783715651750) (lf 783718698434543656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 1130517866685792292) (lf 16174948553) (lf 16174948553)) (node (lf 7852679219) (lf 1044931881579905060) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 1080958476085887020) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332555800657) (lf 138004279394392) (lf 53332555800657) (lf 53332555800657)) (node (lf 135256306679992) (lf 135252279689334) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99517413499013) (lf 131952334995520) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 100060658925622) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 1153035862943596552) (lf 6912794663) (lf 6912794663)) (lf 3326223)) (node (node (lf 3020251147) (lf 139651063988320) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 131948912312396) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135039063399416036) (lf 675621313871790100) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457353))))) (node (node (node (node (node (lf 548871) (lf 3539277) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 1144046259834699888) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1144052852273938508) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399366828) (lf 7305649324896429572116) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524526761) (lf 810740298346299432) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761491) (lf 140754334023716) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 140749300858916) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 1144008871808360492) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 9372080991117006307372) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315920) (lf 140754334580840) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 1044943977013116998) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 138546787147840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564847) (lf 1144014369366474806) (lf 1564847) (lf 1564847)) (node (lf 16577847527) (lf 1153051256106614792) (lf 16577847527) (lf 16577847527)) (lf 3522833))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 819750793317302288) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 675614712708382728) (lf 5167996939) (lf 5167996939)) (node (lf 140203907735727) (lf 9076861015148939018260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 909820592747806859) (lf 10939269136) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148170899) (lf 9298059825442386935848) (lf 12148170899) (lf 12148170899)) (node (lf 65427317923927) (lf 138001864065092) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980549861) (lf 8781532974780047196196) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675913) (lf 819754092724666420) (lf 1543675913) (lf 1543675913)) (node (lf 12416639145) (lf 900815589428756526) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 7305586267904576503816) (lf 1876131) (lf 1876131)) (node (lf 1153060609606910140) (lf 1099008063262589036) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 127005875314855) (lf 1135017065582231619) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 1144014369366736950) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 9002749775282748817420) (lf 16175145189) (lf 16175145189)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 5100797968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 1130494775330652172) (lf 14027415751) (lf 14027415751)) (node (lf 1657386792662171728) (lf 9076545764274534137878) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1215980696489771014) (lf 139646432993296) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702591025331) (lf 7379508371979579588652) (lf 134702591025331) (lf 134702591025331)) (node (lf 135254360244374) (lf 138002669437008) (lf 135254360244374) (lf 135254360244374)) (node (lf 13798732086116386390102) (lf 9076843009546522525732) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1564823) (lf 100066497396790) (lf 1564823) (lf 1564823)) (node (lf 1548467) (lf 819754093328646196) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 882802293115224072) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002353) (lf 140753864425588) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1333122667058069512) (lf 139648916504652) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12027736550504384708614) (lf 1080981565829988416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1153051256375050252) (lf 1941613) (lf 1941613)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155303) (lf 117654187327504) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 140754333892628) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347121) (lf 7231871364596804927524) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023080250851340) (lf 94562295316515) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 900814489917128748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 1130517868967493702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 140749837746214) (lf 16577896633) (lf 16577896633))) (node (node (lf 29140078338053) (lf 5100797987) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 1080962874132234292) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041038983332) (lf 7674728314962298044424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211529) (lf 140751447720016) (lf 3211529) (lf 3211529))) (node (node (lf 128105521225897) (lf 131948912312355) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933166964745) (lf 9371909869724328706120) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 101166882078734) (lf 68726792233005) (lf 68726792233005)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 92363272028176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 9298239994716249522262) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574823) (lf 8707601874500905631764) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 109960357789828) (lf 3473791) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318457409704) (lf 819747497601056808) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 101166076330020) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 95668450983982) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 819750794793762862) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 1130537662861443182) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 1062963873080770640) (lf 2056435) (lf 2056435))) (node (node (lf 30239724216359) (lf 139646432993344) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 9371846809433940754486) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 95663954444304) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162635) (lf 96766150270984) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 828752501456273430) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740152582149) (lf 10939367440) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308920467) (lf 1134999473396219944) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 127555160834075) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 8560181053094384680996) (lf 16443547829) (lf 16443547829))) (node (node (lf 153933104447496) (lf 900818886352986164) (lf 153933104447496) (lf 153933104447496)) (node (lf 499763) (lf 1135002771931103278) (lf 499763) (lf 499763)) (node (lf 1892515) (lf 828752500516749320) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 140753864360052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6715398561535624495238) (lf 117658683621452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 109956263641152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145129) (lf 8560036924712169029644) (lf 16175145129) (lf 16175145129)) (lf 3424553))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 138546787123216) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 138001058463756) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363565) (lf 1062946279149895702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745222795) (lf 900812295390167080) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 7896026213243641315372) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 138004548485228) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 882802295128490022) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 963870386754863158) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 98961147297844) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 1044931879700856840) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371))) (node (node (lf 101716705222823) (lf 117654187327555) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503909063) (lf 138546787385408) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478797) (lf 792723703900438542) (lf 68726792478797) (lf 68726792478797)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3228023) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 131948912312336) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 140754333909014) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014928) (lf 8560036937906308562980) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82814444134824463330082835) (lf 94568939356204) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 1080958476085723180) (lf 65424633258007) (lf 65424633258007)) (node (lf 16778936522) (lf 1130537660177088582) (lf 16778936522) (lf 16778936522)) (node (lf 17248985321) (lf 108864000622662) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274414891845003001860) (lf 117658683621440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 8855401024664405458996) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 1153029265873731592) (lf 7047274567) (lf 7047274567)) (node (lf 3522827) (lf 9076861061328427384936) (lf 3522827) (lf 3522827))) (node (node (lf 8560118009301034123428) (lf 138546787385379) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 9298239987019668127816) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 936849887092932622) (lf 139104396091627) (lf 139104396091627)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 92365419511824) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 1144046255204073568) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291503) (lf 101166882127892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 109962438189188) (lf 10939367491) (lf 109962438189188) (lf 109962438189188)) (node (lf 131953275011240) (lf 92365419708456) (lf 131953275011240) (lf 131953275011240)) (node (lf 16443285653) (lf 1130533259983028262) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 1098979475154960420) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 95663954616366) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9371765740242601426990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843843) (lf 792710509358055432) (lf 843843) (lf 843843)) (node (lf 14020088513050675347548) (lf 140751448440912) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811120685952419553314) (lf 109964249628744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 21475369020) (lf 1135007169977614390) (lf 21475369020) (lf 21475369020)) (node (lf 62129453998121) (lf 792723703766220812) (lf 62129453998121) (lf 62129453998121)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 98961147199504) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 1130512367248523272) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 738672808166719510) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 117653516083216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412517) (lf 1144006672785342504) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511405016791359471638) (lf 138004682637422) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 9002947946860493013028) (lf 2023543) (lf 2023543))) (node (node (lf 153937533632520) (lf 98962489376803) (lf 153937533632520) (lf 153937533632520)) (node (lf 516147) (lf 9298122879135705120814) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 792724803009429512) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 1044949475108126800) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486322024707295297670) (lf 6443073603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 1135017065582231616) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 1098975075497836556) (lf 7449976939) (lf 7449976939)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 109957605818384) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844004038) (lf 138001058480142) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192074449) (lf 140749837615126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171591) (lf 92369916264488) (lf 1171591) (lf 1171591)) (node (lf 134702591025301) (lf 9371765739143089799212) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 17181376539) (lf 761931) (lf 761931)) (node (lf 16577781975) (lf 1062946280223637542) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351843) (lf 107214598307894) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 1135006070465888308) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 140749300629512) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 140750642413636) (lf 3326211) (lf 3326211))) (node (node (lf 128105521160359) (lf 1135024762163740707) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 1144052852273938496) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722662989) (lf 7674584203072756809742) (lf 62129722662989) (lf 62129722662989)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 774711499179786280) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396644407632368042000) (lf 138000521789476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9445818463007429755056) (lf 891809494249029668) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 94568939520044) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 8855401020266358947884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338135) (lf 1130534362313244752) (lf 6510338135) (lf 6510338135)) (node (lf 140753999134952) (lf 129754721550444) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 125905692598437) (lf 10939531328) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 1135006070466150452) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 1153030365385375752) (lf 7449927719) (lf 7449927719)) (node (lf 3162383) (lf 1153056760375722092) (lf 3162383) (lf 3162383))) (node (node (lf 8560118009301034107016) (lf 139646433230883) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333810761) (lf 1080981565829988428) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057823917) (lf 1153051256509267982) (lf 132507057823917) (lf 132507057823917)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 963864884028997648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 138004682096667) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192090799) (lf 140749300727828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 80396297311661228071944203) (lf 98966985670672) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7717953587) (lf 900812289551695912) (lf 7717953587) (lf 7717953587)) (node (lf 134154513055892) (lf 140754334040102) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549875) (lf 7674728330355460833316) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 95663954591790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 828740405888663560) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 1062977067220303976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059377319) (lf 109957605818435) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 9298122883533751631926) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 7674584201973245181964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 100060658843664) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 1130531058946473992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946257) (lf 1153011674626949142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567463469188) (lf 131952334995472) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716799950764785700) (lf 783720899605282860) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 17181311003) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1062939679261392932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1548437) (lf 1135006070465912884) (lf 1548437) (lf 1548437)) (node (lf 417835) (lf 1144009971320225838) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 747672310840082440) (lf 7315726437) (lf 7315726437)) (node (lf 1153061709118619838) (lf 140753059119208) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 57727112241161) (lf 131954482479180) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 131948912148544) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 1062950676525318156) (lf 15906726059) (lf 15906726059)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 6443073552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130855441318030) (lf 1130494775867523092) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507191877809) (lf 9076861016248450646038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898509) (lf 1134999476013858856) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 94564442964012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007711) (lf 138001863344196) (lf 1007711) (lf 1007711)) (node (lf 140204310323383) (lf 936849888703545382) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 8855337974269622157364) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 1062950676256882696) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 1044943972181147718) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289445) (lf 1144031961552699427) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852103) (lf 1135017065582264392) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 8781388847497343172622) (lf 62129722466349) (lf 62129722466349)) (lf 3506497))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (node (lf 8781442908838841073806) (lf 7379481348182792060968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16107839688) (lf 1130531060825522212) (lf 16107839688) (lf 16107839688)) (node (lf 7986896947) (lf 1062946280089419812) (lf 7986896947) (lf 7986896947))) (node (node (lf 3556941843) (lf 1080958476085649452) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 1135001672419639340) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600517712) (lf 138005219033176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140753999036600) (lf 17181376688) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 125906229502117) (lf 131948912074816) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 963870381587300406) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 1044909887320686600) (lf 16040927463) (lf 16040927463)) (lf 3408145)) (node (node (lf 7181017131) (lf 1135039058432458864) (lf 7181017131) (lf 7181017131)) (node (lf 99135164195684672269221896) (lf 138546787385420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9298240007368016167084) (lf 6125057704176870785044) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p32336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fce27c8ff2909721e442550eb8a9a1a6a3bbc8770eed21464388850a1d300f404948558c321eac3ea8854a1cf010404747cd91161f341a150e59c6a42ae8558d3084db0cac16282d1052a09b41328358a19f433c85c50e383720252870c50b0785437e0ac8fb0a1bb00f404750db8db60c72869c09921a5435e09490d6a1b307ac04a50d79c12435601e808ca1a7433c84a50d18786433e06490cda0be1fd2856c7e710f2018c85650cb80760232864c03b011d431e27484c0a18b0e8402383baa18716dc2f550c1891613ba85fc2691fcd42f61cd82f320ce426c842d0850ff142ee1cc83b09d6b3ad485cc575078542de43c87e720e541c683887aaa16b1b2c29d50b380ae4252189c30d06260d62858c4070b6920ce43c88330a3942be0ac81b48eab1d543f6486b8d92218c43b886aa15b1fcc81950ab82563ac2854c5bb0c01429e18381b4a14b128c1748124a1470e64850c02d07613aee37a8ebaa13f08341ac509d805a41ca84dc1510afa066a0ebc58503ad42663fc90850331425e0958e34a12b0e6c2bc84a90789424e1358fe6a123079404a508f8cf61b22846c1510c760a5475d824f033a0bcc3758eb8846f08dc1138358a11704b47045089822e0f12843cfb30fe541b643c906ca10b20843d450798ff241e42cc508390421ea4421819d21031664127863b052941fe2988638a0fb08ec05f507b8a7e167a83ad0750b3d41e64108842a0ef0f0c83ad013107541ce1cc854d076141c63ea87fb07850f061cd83c0a0df121c262506d8fce0ec2835c2f30f1941a601580291b3d419e2bc84af078941964108768a0c7019c049431f8b1a01ac1e9431d863a0d3418f478d82a21e32830c03f00d6024a82fc8710ef51e362b8805f03350b9e429878c85c70b9c1a382e2a0bb0f242604fb180ee3ec2363c51d0d8e20cc43c886ca0b7189439d4fbb87123eea565c35f06b60d7456550598076023400a80be9fd71b547f5460782ae01140c146038c0e148430150578e0a13d40598fff0bce088482ac8830f6f217c3db47bb8fc61eea829c56f0b3d41462b2818aa09f0c5418481eea09b124c277504b87020c5a447c25f0e0e223a824c7d5108905b643b87f1078500c60a78031043205b2823c10d05c1411605080be9e233c3c788863d1e19410e0ac81b78b1e06da3e9c89306861f8c3e9504185f240fe44687c990ea1f2281ec4890d19219643287f2a0771a5441e886590f2219281cc15b040e009281bc7350c71408e02b9022a06b006429d50338afa0f0e1cd83c2a06309b439c8638a05f0e6c03183c490cf214c433502d854a0d62815c1590b1614ea814c8310ec9409e0ea858b00d206ca812c8311075408e1cd83c3010e1fc443b8764a0430fec1f08c369f0b1c147c2501f8a761c3c34384eea03b002c3cb88770e9d406e1a187d711161f3280cc14f1f5a05c243ec377071d1d6e43e875b104a140a80bc35f0e310ebe1cc83aea02b0e6c1df501390ee1fc2808c14f02d91c663828718a01f019c047500d83de07dc0d0808e8e2f1c1438b500b8e0a0d8c38c46838e1e1a0a804c3990a860fb41d746838d0613ba803c54307e2167a802c6b50e49400e1c5874089af135c281500186ee3f827ffc3650bce1c727fec35f09e613dc7fdc50509af0e4c222c82b105a1f7a21fc43f09ae11127fcc70b0d521ca2393c4f50bb63e12340c70b0e4a1c9c340855b0a75001600480051fef10cc05b409782ae00fc2b182d503c2062204ac097001a02527fac70d0d961cfa7f9c5050e623fc67bf88228f2721d43c94fef87121d0a0ebc159060a075c0da4fed8a8a05b27f5c3850e793fa633682949fcf05642c281d303653f560e48231051d000600380011fa93f9635886fc9fc70a9418c4fe186be0e4a7efc87710753f7607881248e871c343a14fdb9fb2167a434c83b109f21dc42747558eaa21a27ecc79910793f5e2b2804d07751e8641087ec8f3321e43cc47598eb21e82133c26704c60d627eac5430b3e3f4e7bd83b09033214c40c4fcd889a3f327e8c60905013f3e2af86009f9b112c1404fcb8e1a06dc2c5858f0e853f262c781b49f8f05640db4fc5840a0a1c1404fc381b60a027e0c10b020a00927dfc0db040a0a027dec8130a093eee38686370e813ee60ac8591036d3ede3a28bce8ee721c43b9484d90e221327dac70b0e4d3ece43c87e69f6316440da480f9116203a3dac87f0f69204e7c08824902320b4409475d8eba20427d7c813105a1f2a7d6c7ed10421e7a40bc7e710f2205a39ec70d0e793dee3f388791079212628e8f7b10913eae03f8d2c9f5316ec2ff485d90ba191a7d3c7c310ea22027d2c20504f922260bb824490bb222444588568ebf1d7c42e4fa386a60a127d0c15b02ba0d627cfc20504913e761ba8f889f373e341c747858fbe039c3b0c7610f093e660b9836704853e5e16087d90f8321fc3e04f95874a0e9c2774f839f06192a7c9c5dd04413e461528f8f840a0d9c1ac4f8d9f021f627c5c367049609240b982949f130a6c17c483190ee1e8a3f0c38f0ec71d8c3f047518ea220c428e488f8e62223c3dfc85f0f7d1ef644587bc9f0f121c24e4f858c8e1c747c1c8591f0321fc43e4f7f911622227bec51d10763dee43b88308a130e4c1cbc88911161f5a1cac397065a0e52283c50909a6141a7bcc3750729) (ReplayFast.packedGroup 6 0x1fe2401c85f10051ff642f87fc8f63217c3d8478390be1e0a077c87501dd1f0e43a87c28f5f21d43d7478990fe1e223b7c87f0edd1db643f876c900321fc40045b9911616e23c5c88b0f151f1644587c49037214c439480d90e220323b8c8790ee1002e43b800a8b73211c2dc451d907214723e8c8370a391f3e41a851c89cf207c273478b9036139a3c4c81d09cd0d0e3e883428edf1f3c1a140ef8f1603ba3b6c78901dd027e3b7809e8e9f1db404f400b8e9e002a3a9c75300151d5e3ab800aa04f017485c500380ce432a7ebc06321350c7e1d1831e9f730f9c8594eb382ae4142758c159204d3aae387903c8063152c0184e9f8e1a416a746c06320651a36387868c841f056c107473b8e1a1cea39fc70d0e7d1d063868740836705640d941b182b206c20c5c157031506260ab8188830b055c0c2418782ae061a0d7c159035d171638885c48e4b1c2c39247238e161c8a1e9c3a307a50ac60ae82b08307055c0c147298e161ca21ddc3a1077531f60398c7c9cf3163487741d780e6075a735c06f217d38d638690029c1301dc7dc4dd787423f5a3f6c5711f9109de02e80631b99066e1a9834f0631013e0278e3500ce09dc0468eb321fa066c0278593211109de0cd8eab04ee018c73590e5009d0efe2b7839b20ea0efa0cdc04f1c6a066c8888e8c8f471ddc3f2419b9cd6066c73c81b9009e43f42048e9f07aa38d4886906d1c12375c75985430ae2054485390830fd9066e759804f21fa102474f8eb11cd615c4803883b10ee1e8c759857102a238d4886819b1baf051402d8dd6a1fb43f47464fc987e23f2288ac50d0c31444e354874ca22307547d8510f8ae20544698819aa0db013c71a8067007a41b2886c04f08123a7c75883d507923acc2b882e9009e38d40338125001e03c4704906d1f9138d671a8e8c849b01a40ac81d104d206ca123c2470692093286bc6290ce538d6758804f221a075403490d71c69443671a8e6b1d1a3ac40948e09009e017c13b806b007a425c73c51018c7a166287fc3f1076143f673c9091009d43e604c80c8a14f00dc1d850a58ada34c483550a183aa0252846c069214109de0278eb30b2639e413b8e3500ce3a340f28095011a42260208418a0db06e40464fdf8ade42947ef905284ef3acc7558eb107ca15bc1cd804f0b2612ac094906d078a38240dc87f910420254421841904ee43fc2cc42779d6241b40dc8e791d663aac2b7839b07ca12ac1e287f910421ea4746908d04ed41b67598eab1d620f9413b81290fe238242a0854321f93e462ae90c49d730a547c782968fe305442b7839b20a620ec43b87a30fe242240cd4d9f87023e4213bceb31d56013c735806904ee0f541ed8e9f0082439404947e781ea049213bce6b0fce367a0dac1d500d20564813858b04e209dc0da4d9f809e382401e8069214d0c5607883148fcf013c73580691d663a340ea8eb90fe621e43f390cb1b3e00bc1d88e9f20cf01040464eb9809e42ac75c81d500d23acc755856f07360f1483384a31c6a0c1483650e583a239e2855c06903aa1da23d5c7d50f5542960a8839b0f461fc40cd90a507890c5618a8124836b06d417fc2ff06b1429e73c90a183a2023284bc1e50119422e812859ca0e315bc838506d809e41a6092800f01193f2601b906d200d34c6812859e98fb056418a8fc88ef713a4264404f9a62013c0dc8e8d0ef6015c87c8eaa8ef7013c0dc8d311d663a340df8e6b0ef6425c758477b9d6634c402781bf1cd6056474681b91d560e6c2b783e918fa128c1e287f510e21dec758812b00fe38d41828073028a06bc6eb8fd3849e032a75ac24f019131f67598d311d560fa402781bf1cd6056474681b91cf243941828073035e3ad43fa88710ef639e47598d31009e06fc73581b900e605647468305035e09a46eb824f18fa049407a80cb04ce03740a08d9e860f0564183858f03613ade0ac81b503660bfc133476982b2429a027cd311d66013c1fe8eb0809f34c40278e6b00aa3acc0278e6b0ae23ac4698910d1c1242ac71a8eb71d3e422c42188210ed205148348dd69d6f3acc1cc8543005a3f4c803404f809e3a347588e791a62073c84b43b18732150c1d8404f809e128c7588d311d663aac1cd856f00ae0f143f987f910f220843f3884321ee3adc0968e091d66125c8508e9ea1173acc87f859e809f3ac473c8d311d663a34872804f1d7215b4845910f00ea441c7ee8e6b05d2054402a819b0f561f544229100a21f422c759804f1d7215b47588d311d56015c84a87f91042210c80390f721fb43f474f508b9a62422c7585107839e3ec2027d0e51d1a34c4184910d1c123f74027807500da3aac6eb910720d304f4834510d9d6204b469850fb873643ea836c83d0732150c83650a18a864282885c151033542660a890b904ae4262834cd9f20d2442606e8086836f01cc0ac8315036d3ad61358eb4a20f1dac3ea87fb1d6644162b783c2a12f3ec484b51038a1a1672880d0070b3e3a7c87fc54121fb125c75b4fb182b23ec287dc4ab078943e602a90f902b239aa87cc05500a639ac71a8fb1860a3ec287bc54120a541de2b79076a14f163c85350f58b7a13ba117c22f06b143ce1cc802d1fa541263b590490b393aee31b8fee9d673acc75d8e8ca1e31eac28e87d5107143be1d18075097e0f4a876c04b0775)) (q (ReplayFast.packedGroup 6 0x6e41ea8873092b398c73b882d092921ce0dc83d50812398c73a8543214a125674286eb1d0d0006002831f03720f540008dcf1cc6016c2b88e771d1a21cc8098e811076168c2cf907b0c7614f42a08e7f1d0e3a0c2dd87210bf9000604481b907aa102424a8dcb1b9a37646e98571000112560dc8e631cf639d42b8805b0a863f2488782e91c5a3f747004005800a0794748400583ca3744002831f092a079473244959c7a0794744854318f215c402c81b907aa167c88790a510760ba474c88312026066474682571d163a5487e858d092938f60f281b907aa10247458e8f105a3a3474c9013107620d474b86e31d3500160028e3ca24f20ec870d0131d1900067e48dc901e20494174800121c100160f280051c5d125622884ef0d0e1b8439a84950e0141d62b783c30a8641d288dc83b0b3d41b601b90ba800b446c00281e5063e3a440f28089011606e41ea804f1d1639942b78e8d20da404c174883b024a007483e8e930a7e190c2ce511b83ca0c7c04481b907aa10247328e911d12016c2a190fd01e20494174910ea1fb3a442b8911aa17b04f47064dff827a37fa3bcc431017e142e11d8ebe800b079418f83d5009e00147458e651b32016c04c80df1d1a42f43fa400583ca0c7c04481b907aa013c2048e89000a03c409282e9037244a428580df224e43f2285d12b1cde368c02d80990066031c3bc905f1f661e9c1d7850b221544ae896912b1b2944b604c8033217100160028e651d221fb47014005873239b47058da11d7a054402d802f01be02646f187e50fd2002c3b98004a257016c8705129a1ca10cc893c05b1b4643862a1910e8f4703243d183aca11f380c0948e8ea11338cc7188d9300ba0264219905ba1c2032218fc31f0129381670281291d410c7e18f81d503a239ca7ebc10701f5378e019905a90f31bb46f182f3211d0c7e18f8879012a07ac7394879a23e0c7e18f8dcf063e21e271ec1e51ba121e68488dd0863f025418f88791fae38f471681ef037239f473b8e631d1a20b48098e8510761b9c74188351cf538f618f8fd71c7a079443c8fd7009e449c895803b011e00540dc845d029611641c3838b017e170414686391d16161c732882d1d3138f60f28e2e863f0c7c04a4a3d9cf604a470048459cf612b4742431f80d60f4c2b4908910f23f5c02781b91c7a44a418f477d8efa211218fc06b21120f4c2b481b91c7a0c7c18e90c9147a44ae06f8d98947b295408b8a3ca2530794035808f00764214893ca55022e28f4881c383029538f671c8e2b1c7a016c12b864103321e9c41888511076440c30c5125868a0c82891c0410aae0eea890c62908b944662b8857d1d5d222e0f7809490f3013c43c888b2232447e0f4809490f321e4020806b011d447601b9072a2373a247018e911f923a3a88cce7b07be39da859c1d100d23fb27c9c80d0fd121e67c9806b10f242cc75083ed1d79168e2d1850b0b41445e6c984ab1b41443641d8598a1df01ac43c4c7b98f613ba7ebcfd7012943b602e8d951cce439404c80c721c31de482f8fb30fea43841d74fd79fae07640f4900f0372019c007812505d243b443c803b0082013c73b906d1b9a43f48728a52a1db019c7eb8879201e01047c9804ea10b037c6cb4fd79fae025282bc05d21da3a327ebd00f00760104013800f00ce013c0dc812505d2421482b8ddb1baa36246e9905b0fca20c47eb8dcd217f07446e75057a10a013c033900f008200ec0dc800f024a0ba482b90bf20da43bc87ec0df1b2e07446ca50ef8372019c174905720da017452990e503a239f42b783c321db1fd482f80c70132365a872cd950866399a85fc0271d5e367474e80df013210cc85cd05b0fd21dcc05b5085809e019c8078041007606e4007812505d2415c01383d310fe42242b490851bb636246ef8dd30c82416c7bd9098a10b019c0dc82e920ae421406f8da31b2a36946cd805b221619048129098a10b019c0dc82e920ae294c19390839d1210cc6cc5057a10a42e406f80992106415c75783ed1d39420e1e9887f0ad2420c02d910b0f4e42f682f80c6a173368c1f68d9aa1670fdc1f58ea2a14f3ecc85d509b8856116a84cc5430b3942262c483d2a10b376c1f68dd2a10739bc1f68e66a0db3a348428fd6a0b710cc804505787c20f5c7515051805e10cc1d64fff9ffe3a3281ec56f1f9140ce2748458a06331f46f15005a00a39ea445c88b1d5a0f8475e500589523a127ffc7fb0f5606627f6c26b1f97162c0d94f939f263ab41eb8ea09f270fac1ef8e9c9d6f214430c488b87ee0f7c757487f8b220f4a43cc58307a521de1d090ec90eb073c75b47278e0a1c9a439c575213121c61b2905690bf05647e548538e2213ba423c3651f2520e601d9096906f019484b431580e60c5241ac3e521ed20b603190bc905719748184821829e3fb240fc7051ffd207638590048e3f1c1438f416b829e05aa0b8c14f02e105be0a7816e87570e641d543ad87320eb20cec15103390f161cd83c4833305440cc419782a2065a396c7070e591cce38387328e5f1c1c397471b8e0a1c6a1e3c39b078d1c76382871c8e631c1c39847e387e2429a04fc7e3013d1e1e3f187868e9f20b43a74805905a20aa3eac82d10091e5641687948eaf1f543ab477d8faa1df23bac7d50ee91dae3ea876a8ea720843a947f99042) (ReplayFast.packedGroup 6 0x13c40481d100d20f5404e84951d5a198c2c881b3049e0b9c7624809800201a40e88fed08ba3a44000908d007a074403490cb063e10247f683d5009e15b430c87790a861fa47d98773107a31442cc86411b49032e04e80cb09291de60028e888cc739ec7f68ec08ca701a47f690cb1b49186618f84091d1114362b58809101a213c41f86190a1a166224acead081e3af2065c06907aa39ec0e88fed21963b040658da085cf19042b585430b3220f441d8fb3109e378c30c8da10b6e3afc11d81198cce0a5a065c6411bc610cc13b400b9ef61662000c00b1b9e002c0008e62801304f47004001863e0f54329804f001600043318e2d0012421409e8a3c8013002c73d800b063e0f54329804f0002198c71684ab07aa3a3402e8e730fee0b9c3fa905f077a125406580c7031e002408c4663a006421482b4653809e0c7c000800b1cee103c0358409219615268428e751b2e10cc04c8033217239f2285c06b011913f6218900884ef3e4c23c409d9d5a1024750400b80020c7c1ea804f0016103c20a809d1b9a37646ea8dd304ee15f427e8dcb09560f143fb881b1ba221e43798de089fb400c11c8d89004e10cc85683ac813b0c7c0058415081e00041ea804f013a39a47368e6700ba13f471584ab07821fcc3b88c511b2a04a46ff44fda00608e46ca802701be43b204ec31f001600041ea804f013a3a343f98fb30ee2194c27e8c511b4200ec86580150ef204f4705850b006e198c1d785491d7d142e7058037075e0a5c2a4850a98a3037c62844fd809e0c7c1ea86531d1a1fcc3b88fb3082a369c27e80df1b1e04f46cc86f51b55363e027831f07aa3a343f98fb30ee2194c20a8da709fa037c6c98ddd0252423c37a8e1089fb013c2c9807918a2363c09e911709f9363e18f859307aa01e40278d931b1e37766fc8037075a10c482c823b1c75364e74b8d929b4f1fcc3b88fb3200608e401390731bba037c6d383ad0de6420a6eed07318a2376e6d386ef1b55364e6c990511bf1194e18f83d5009e3a343fa905f00b6105432980df1b36400c718813d1c09194e18f84151d42164c03c86531c62363e25584fc8ca7400c6cd8099018d11ee1278290813b0c7c005840f1d5a000404e900308f638ca04ec31f0016103c20a8e9d07aa013c6ce803300b6380a005c09d1bb202740058001063e013c329841898a302640198ff6907318ec14b465387aa01047368ebd1d5a446402d8e8d1d1e1fd4809909720be20ec00a87771d7e41f46d080df013203241278257052a194c760426d8cba0a5204ec00b00020c7c1ea804f0832010404e8dcd1bb6375488c82770472372c25583c50ff6404c3d5883b0eee37746e88c510252372422e8653052a093c0ce82e904d9027618f800b0832010400083d5009e02747378e6900ba15bc1e1901310761ddc73882391c5620e406f8d9510e708ec82c48399cd212ac0008079142a070c3d787db072a292211cc0670119027618f800b083201040008079009e446411c809d1d5e425c0338e39095613f406f8da3025242f227eca151492071c3d787db07290276020831f212e005403383d5009e027406f883909fa04a44398e8d09561fdc40c84d090e7367409e8e0689fb38cc27e8e8d0a7e190c83c4839809e037c23988391d1a404c41d85990a8214fc27e812910e604f46d586f11b4d21ce707907d1b1d20e67198d9d08f704f40948e06813b016c1d483d5009e20e474687f52026417c406883b013a11ec31d8fd3052913f66c9907d1c75027627e80c70196027404c824f052a18ec2cc84790a7e110c4038763072a132c52448399c6604a4703810d02960e0c195482b8a82166211cce91063e002c20c804100020234033801522320f540278e8b1c5e3a3425587f72026206441d823901be366483e8e930eef14fc321859884730f54027845d09a23a6c32e8a6908ce2972005c001063e013c0358409001637347378e672196365487280df2259002e18f840900d600041ea804f0016376c6ec8dd30ae2150c6e888391b12378c7d9883d0b3218ec32086431bbe37946ee85890b7620ac11c8e991b9108e66289097052a0a5c007826504720d6407681291b9503b6180812480170c7c204806b0002013c02d80ed00163af475088391b42037c439400b863e01ac1ea804f1d2a1ddc74c806b1072016c0a88e3d1c7238340058da29c7b15c471e4e978252363a71ec0050a8638f2002c7e3000938f67d9883d0b3218ec14b836d02851dde0358e9900d620e402d8e3d0ae2150c3bb80df011a363c00787e3024a1f947d982e9106220f4840819c8eef150c41c88731b1e1f8c3f28fb30eee20f484080ca90e702646f188730fc93a5618f840900d60f540278ea31d2e01ac41c8d9b01be01ac41c8d9b013215c402d808d001e049417480c70eee417c41d87a7033a093c12b8ea7052a18ec32985990a7e3a92076c05b063e1024035800107aa013c7478e8901da432c71ecda30066380e06f80991d2903b602d8151011a00ec01e8d991c0603b40058e2e81db150c2b88e03006e1f8c3f48fb30ee620f42cc863b20063664841829701be026410880b8801700dc04c8433073203b40058e3c9d2f3a5c74cc03d212d3a5e7028e309d2b10cc4398e3d8fca0eb2439c777018d00166f18d8e80030c7c2d980051cfa00140f7831f0002))) (q (q (ReplayFast.packedGroup 6 0xb0c43a8267002a06c4107830306b10276167809c909f0ebc7bd859c907f438477447a380720f6c0b78fd920a51e261b38f9e8cc715640c34037806e1e22168c545077d093624384ee847b1fbc3ac816e805f00bc79440c9807e08e204ec23d0305025e03290c880bb15448088fad217501662b28188805f0b4404b8ee921663dcc034824d1bea02747b1805d204e1fcc3fa8fb320be198c6e28099005e3da406f80c9049e3f9c7b78de31eb20104846402f9ed6025c774806903a21e8c7ac80591c4e198c6e2802f049a37d48598f73013a3d8c81387f31f6643fc85d8f6f0a7a161420b88398cd616d23d1c04108260242331c24d1bea025c77490b31ee602747b190270fe63ecc0e8806900b2389c01d80910cc6105c2098f6f1ed61f8c7ac4663812e3ba412690b3013a117213bc565030d027604b8ee921663dcc0e8806900b2389c13b8dc500760244204840f081a3d647b58f6f1ed215ac320809c84ef025c77481d104ee103404a4277812e3ba48598f7303a20164713824d1bea3da406f80950812103c7ac8f6b1ede1f8c219864104ed025e3d182d100b2389c04b8f6f1072019c41f8f59006e198c20b840f1ed23d8c74687f31f6642ec1d6853d0aa210cc7648dc5007e08cc0c348399cbe0164713880982523daa04bc7a31ed601647138097037a3b2401f82390252397a04bcf41049a37d402c8e2705a21e8c4048ec90ae2164c02d80971eea15042cf883b1062066412782571ee609b437b48098ae2016c01a85450ef220841088809107620c40cc824f051d202641c859c8ef315c47ed4663a1223d02168c3d51ed60b447b783e507e23d8c7ac806b00821e8c04842d187aa447a02ccf6b007a09346fa80591cbe019c07882d11ec60174047808d07aa06e40f481d103ba3dbc7748ec90a8a3f7a168c067211a08e40478ee903d20f5420482d080b300f48468ee900b23d8c035808f07aa102420782d1881a198c7b74059807a4234774824d1bea0164088857d1e82079404a83d5092a1fec3d5877905d20cac16882d3029604f41a7838704960a3a3bcc1e5049a37d40ce824f04ae0a547b9865d1eed09360328779037209348338f58849b01947a09097049a3ba440483d50ef2009c01f8ec90aa206f44278f6e8f1342b485d424d9e8220241ea877903720194735824d04d23dbc2b48591035e1e247b183051b8a397c03083c30fe63ecc14a8de308fa3da2404d0e30ef31de43d1c1e51e811de603288091c4e1e8c7b78e6b1dd220fc7ac80370ef200fc7648551012a0f54427c40f217642b47b1477980ca02441ea8778907f010420a8090901b010484b47a38f463dac4048e271f923d6403290669013019486a47a38ad215c41268ee88ef30194046808f03d207447b78ee90f1215c46e28779107a20ec7d990e11bc63d8c2068f688f13019401d90971e811de60ee8ec90a8a167a331cf691eb2198c79485430ae2167c41e8fb31bc6371486581dd1d921dce01c90ba8cc706f47948ec91e8200fc84b46538ae206fc0cc454984f2162c7e3431f84f23f2a186c11b004900161c1831a80030004002830d1baa01a418f8dcb1bb242fc046803d0252372218fd1111ba10c36002800100d20c7c1ea804f061a023401380410076374c6c484331b9e3fb46ef85751bb20eb43f29013202a125425490311b95125603090fa861b001485f8000800b0004034831f07aa013c002840f03b2161420a81b3049e432c18680df210a02346ce8d9b0ca6009c2ba90270fe61fd47d98851075a42ec2359114861b000400281d900d2432c2c281b3049e0c7c20a840f07aa013c331805d0a920c3424a8da1013210cc019905a892b01a40ec85850366093c865830d00ba125488b83c10fe61fd47d9905f0192000c8398dda892b017404c80330192422482f84ab0fea0f02186c05d092a0c3486683c08a93198c02e804f000200140ec8069219616140d9824f063e10541ea81d718fa15246d08ec3013215e486845498ee6366402e85488ee701746cd90d31d51198e0008005063e103c034845d212639da24acea1095638c2002c00100d20c7c1ea804f000a0ef402e849503aa42ac86586631d8e368c2bc80df01320f0c3fa905f0192093c758845c8cc71254000806903aa432c002805d009e0c7c1ea856f07861fcc7d9866301be023401380410762366a331c005063e1254000804f00ba0f542b783c30fea417c03481d5219642ac1de84190082425c331805d0ade0f0c809883b0fee206c3fa905f00d240147428d970b32026428780c90d92093c17481ae8cc714346cb8eb101323ad230cc5030f1220922a4c099006610cc3d14495892a39ca286c6411d01125600283bd000201a40e88fed08b9032e09e82e2800b013c00280010196075403490cb011a01042a44479855a3aaa186ce311b36016487c42e7841a14ea08cc4e908b5032e0028e7280133f240044005800201a418f81d1000a425c0208419220e437c181814a800b0014000804f01be01a40e890cb1b3102763f1854300150016000831f009e032c748809d000201a40e88fed08ba000403481d11fda0c7c1ea804f0812164486f86190366432c846803d000a1fa43b98c511b4a36a42b5830d0702093c2a181d10c8214342cc8479107a10c47d987e30ef2383c62e8e11046e046204ec001063e) (ReplayFast.packedGroup 6 0x5cc16f4dcd890e130a6e2c18f05ed368e03780249b3b184c42e4d9b88d61c9a6cac885100a13fa42ec85d0e61364e40084409b0b057c1214d3b9f4e0b02693c2e51a470d4c1224a3d890e126243cc0a9048d2146361872e907f0a6c15e4811902222423f8c7d511091efe2b181848f2f220c40184408ee30ea421d47658092060a2a4c19f04f50bfe1c082ff0509014e029854900c60184691454980a634ec02f8d2680a7014c02a80571c890d0e20790ee816f155c858406d8aae21da017cf29005e01b40f38f40813b03cc158402f805e027476440b580de152204ecf2900da076c7a0402f805e36147b783431ec60fa42b7802b016e027405a844f20463da40718dc5027a1d921a1c09d08aa02d2118c57100aa194c118910a80db027405a845500d908c614d837b00e3097c3df834280db00bc6c2806d1d9200ac05a809d016e08c4038879720220844794826f051d01c60388f62846302d404e806d1d9215147b78f2904de196414a407180e2027405a802f1b0a11547b183e91ede02d42bf802f1b0a0f8c6f28a3c80db027405a802f1b0a01b41ea84551ec60fa41f18f6f1ed215fc2ac86570b6901b605a809d00da11547b1406d90a201b47b780491b9a3d02038c0b5013a0c7c41f406d813a01b41188da280db02740388e5f00da1d966ed8e2680db01b40178d85016a027418f8ee900aa02dc02480f1031214f47ef4071805e361405a809d063e3ba402a80b7024e389c024877080db00bc6c280b5013a0c7c7748055016e0034038806d1ec6397c3b28f6f07d208c43b8c1890a7a1fc23b2c09d00da397c00685590462062205bc09d016a06e418f80b71dd10c7e037831e816f00bc6c281bf1e82364c7b7409d805e361404e8ee910a202dc0dd8d9d00923b2205bc879005e36146fa80511b2a3d640168d9b010e1d9480987670ee2214404e8ee9027a371404c80b708663da405a844b1bbd366e0178d851bea03746cd48799b2a21e26eec7cd0f6608826cec851013a3ba40178d85037606fc7648f411b9a3dba3bcc779104136566ca8d9b9b3637126cac851013a3ba46fa802f1b0a36547b781bf0ae2125c7ba85411ed60ff46ee4d959bea00bc6c280dd00522144025809d1dd23dac6ca8f630afa0f9c81181bb1b3a3b226cac55710a2012c6ca4e03808a061a6f2c6571ed1377e7468f629b5701246e647738aa21dca342c685056136860d98d9f215d34260398305215d3146024856305b6062204ec09d1e510ec683288430b4502761d8809c8783170c10743b1816a09ac2c581b9036601cc628409d816a162c6fa83b11ede424c0e9865900ee01cc7b18e5f147a02743b290131ec600bc6c28df500a20f042558f6a947b00bc6c283d507ba36842da43b1816a37d40178d85076202741fd83e91ed2112c7b1409d816a09ac2c5802f1b0a014468485a11b8a0274764802b010e03847b4865f147a397c0398fc706220c2c11b8292813b34240e48045013a3d021d8c02f1b0a37d40288f41005e36143b29013016a09ac2c581cf036601dc7b183e9220902d61d880b51be90ec651e8da2816b36ac7b783b11d9215146ef8d9b1b8a3dcc2b580b5005e36146eecddd0b410a4613482908b4300a402891088763380c3b290131bbe36ac7b78f731c0a16843208f691bca0ec46fa90271ec5168670190651086377c7b98dab1ede15ac05a85a09bcb380c3b290131b563dbc7b986411bca3da2702ce0320ca210c6ef8dab1ede02d47b9802f1b0a015c7b185a30c820ec47b44e03947a397c0178d851c0a01447014e05947a397c6ef802f1b0a366c6e28029016a021c06e8e03828a37d21d8c3b11eb237fe2028dd687631d9c7d98ddf005e36146cd8dc5005236ac1d88f6e9bf3076c16a81889bcb377c7b98dab1ede15ac22683c31ec53786014856b01c6190482480869bbf36ac7b7802f1b0a0ff47b54ddda0ca210c2cf4ddb805e36140938da29bb3095c3294dd5880a43126cdc02f1b0a04f46cd4dd38aae10448624dd18aae36526e6c1e30ab2372e16981889b9315441d74dab9b263d026d4c66b082216d26d3c2a50635369687087649b47051472f487580ee21d26d0c5571eb136662bb805501c2095c0438809a052066205acf73101202d262ec66b052d21e67ac802f1b0a0fcc7b5480990123dbc0178d8518ba3ba40dd8ec900922146713802f1b323612404c00d037200bc6c281bf03823ba47a08f291d92013402480451eb2389c6e283f510a23d8c02b88091cbe0c140d7824f04d237d404c80dd219d21460178d851e8206fc77481b91f62049c72f40b59ee621446e280b5005e02146c240b5805e361405a8f6f1b3a3b240dd8ee91e82075c43c8e5e9b3b06e42ac81891e8200bc6c282d31b37389c6ccc12d1ed508c60178d85024e3d041698e26816b00bc6c2807f005206e468481bf03823ba47a08f291d9208c403b807300de3d8c72f8df5024e02648138e270fe60b4c3b88183042202d2118c23110ea147c0c48187058608941338359060606ba118c231059e060a6cac4070775364e37a8f769b1f16440d94d89844a0d62428c02f1b0a214476481c103763dbc7748c5d9e82075c628ce5f147b00bc6c2887982563daa428c1b9005e36147a088511dd206fc7948f6f0466198a428c1b91a123ca404ec09d0466061c303851f0a42)) (q (ReplayFast.packedGroup 6 0x435a8aac36713fa27e41a982c3054e092c12280a90cda197407280c1017a02ec01283cd08b944de5e88325174e0dd489b513b98321d3489d91550d62457c77f82970b661c028b0c3692051457e77f823522bb0434171515b8a7645340d58318a2b317747a1515782f614ea8aacc171e86176c600515386a6092a89dcbd106520c9455b8ba700fe0e5435887db0f261f5c3e2837522a2303408b8135025e44ec07e86b70952128437b80b7082a35da8a8c4872241453e0af821ea29b1b3c36c853aa29702cc110514982be0a6416f51478f7a1f5a8a2c13d05b9450e30e86210a7500161528004a283057c0fb513f88fa19d289cc17303ed44de2d68bd106be27f44fc86b10e021bdc1948325071a1adc55b8ba70fae1f643ee87db00fe1ef43e287b50f061e4c89d8c0d0d9a1b5c89b85c7180244fc29d91390be22cfc58080b31d1144fe2ae85f7160202cc07584610792106289cc9fd13f23004311853b0be216f458080b301ca03ac060846108b544de55b85ad226e2cfc0c782f7067e096c3049138a26f16b44fe89f9226e14ec89f8b01227b0d9c89e513f956e16b4314866f08c217940598c00a27b0a240bf8205048944ee55b811705f20bec0978299031e03f424e8b3f094213ac1c383b507663e3c0c3836905c944e623e866ea26f187c338866f05160a242308c01156e2c0489ac0b30bc944ce1e484c68c47187c311853a9b3b0dfc6ce4ff38e0e3fca17ec3db05f9416e2b8905a9f5f0d7c7d748758b2221d23d1c5510f4541d61ed9074a0531ac48144e3986fe38e2858c56b2161429e2a090049bb7153c8534dd986ce376a6d4c5571b511c2602a8dd880bb00e402e40ed81ea03b2077c13901dd16e638485b88edb04e43b6474f82761d3a04fc13b013d21461be8850a1db0dac876409180d602426e4c0391b9142162c39084816f160c05b509d87e64272738c3651ce144c67cd900a81e70b340794277809a09da43fc07710fd3ace0268eb2a25f13c423385049d1f3a3c10d512da0fe157c0c4912b8216050a814c2a5021a40a2825c19f2095214627d8850a2530d741c645d38bbe174a891c38701b6052a890c10d22331ac424e464d840a0db41218245017a02ec01281a103de07b4326806504fd445e15380a0a22b189c884c7491c69440e0919102a2033dfc398872d09c20bb43e650ff8996141a87ec5031fe33fc439745498702152287dc3791b3943e61c5873ea1df111428250ed8d561c8a875c6251c69368e1a9834702e60912050c27d050202846d14d2386ce348c16f50e586ce0ca40b98d231bb51cee31886d10e75438e23580e6a08701bc82150d38c5614ea868c6a30a7542d636890b4a19f0b74866c103207142fe1c5814aa17b0dd41c650b98ab6406217ec54321e6414a17dc2fd066e0bea079c0f30d09194e02a86528123103404850b79f661dca858c53f220142b62079122a153019c7ee50a7857605ba852c039214d422e84581989a6334c40cc43af8aa20eba847c5510072423a849c06508b13ffe0318ffe875f00e41d7508fa0e60aec11e5035807215448084fad803640d21d7c3af1f5a40427ffc57d1ffd42262a183aea10b16ec39a864f0c713ef67de871ca0ff011483f4ea380923a8a841c04d1d4542063aa90eaa0ff157c12081869d4708d4751507d8ab219ac0ef85b4812300ec04850798376021a833c073060a06ba6fccdf903120b4c24e505b8a7e06fc2ce4d8f80ee363a6f0c3fb0a8a07046f050578f6e1f72828c55d0082104c1dd50498746115a818c2430c0540a619282e0a047015c1e250198b7640aa804c3a107461072802c56d0b3d3fde0be82429fdb18f42cd4fe7a0320eba42ac85503313f7e1d1845e82db0f540b64fd38812101c0f84fd1a16e1d9a40ec36b10393f2e2ae855b09313ebe2798e2a9f4f1d2c7374f938db6048c26245ef8e960dc47748fb50d3e17ba7bec47d0792036c8904f7786ea0bd47bac3911ee71f243ed45c18e2217042774f6f82b6056413d410f821e1ac42504f29823a048401246b3890e126a2fac20b050117be2fa85ef0a751a9635286b30a75179603f80ea8ba717942e98f289ed713dc27c8bca9ed3141c0738f638f0e20ba111c08301d5087e1118331043d1dee3bd845e9eb319448544f418d523ba2794cf7d0b393ba61b887249dab0d747444ec98ac6062a763c3d108bd0a0e369873e84ff0a0c1a7827e9d8b164c0fb4e9f8e921b4c74f4d958da63aea40fc4f11b2a207a761c19f06393b061c78ebf872e1cba75ec281039e0a1275ac7bd04b13ac62c781b09d5f07ec4384ead80de06ba754d0df08b93a9e21580a69d4b02a410d4ea38abe061a295c52b20fd3a8627a871c9d3b03047e84e99865e0bd274bce871e5606162af81849d2b02cc2204e9389a61c72747c33f057d3a2e2b1855f0e513a260fd82209ce3179c27a871e9cdf0dc47da4e6d89ea207a735c6090e6139a608884b49ccf06a48254e5f8ea61f42722c5f70be214ea71ec3790e5d38ee2ad85fc9023204425a4d9390ba191c26e8d9310b138e630987309c670a941704e319f361c6a6c2c1f91b0938be0d283169c570e3c713cf8d0e3938467d782f89c1f1fc421d4e0d85f240fc3974d3b86c634ec38d4e0b8b1606c2703cf7f0e6138161558df5891603ea6f2c1bb1da9377e7c8849a9bb7) (ReplayFast.packedGroup 6 0x8ac8a250478496199c1214eb586ee40040fd8eb50fad1ce6081810900491cd613b84a08a430da48234315862a00bc8bb91330a421cd239bcabf1fde2b4239ace350e6e0a4c8ca86b70da61b8c36a873506be3b5c1c987d91f020d7c750860315da177477b4737a32a1cdc37186e906ce1ce414a8dd902e60a9c17182950e6e1c347d086d50dd21b4c42f81f30116022485490bf1f2a255e068802490bf06dc42f806f217d1ce68ca86d512ae0d7c76b83930fb23e0435b86d30e6a3a8439c495782e607bc0fb808910bd1ce636a86d10362473239ac35f1dae0e4c3eb87c5181246fc59d8ed71746045c17c82fb0532063c6ec8ab28a4344cc8bb802f062a148439c87350c120d7c4ab829322f63b5c1c987dd0ebe44747f285930b66191470585dd157e2b447f78a7aa39f02d442f914780e6052a88ed1470d62063488e91898b661bf28bdc2a506360c642c58073036616cc7f2514795fa2cec1bb81fb2002451c12d49578e721cd4304835f0e1a255c8bd8ed707261f743af8fe50b2616cc32285c7231147365c98b2d1fde2aaa8bdc2a506360c642c5807303663fd63588dd892af0d9c3048b3b06ee40043eb87bd12ae1ac437e85b3052a382c88e4957854a0c640c6825b03f20d62290c9570a4a149c29086af22f5255e4ab8fa905260e2c87c8ff50b0e473479585dd0c56471a8e6c62b2385447659d8ba315663fbe0c78ecc92af0d9c386838b21f23e847fa85870da61b543158fad0a76008c4ab89d1024a045c72b4315a23a44cc8bb802f062a3aea2e2c35306920b9a18acfbb0dc63fbc8de83890b8a036c89191cd052e05ec17191c5062a0a128e2c35306920b7a7efc0cf004917168de83890e1a471406d8fdf216a083421486030b893f7e1d28fdea39b0a0413f835306920c5417051cb81aa0684142511d8c6e44ca840d0812239472616f82e10092061a8e3c8f711f614ea8e2c3691f41470e4f489ed0a7547062ee8aeca37f2ff43f08afca37b18dc1c49195040a036c8918fc518fa0a128ddc367021a050c12082e29fdf1b4c7f751b9981246de7508bf4a36b10a42e251b3854e00928d8c2c9028546be1b38f8f1f420aa429d51ad8152050a36fd07f05c91b7636f86dc8ec31d843ef402fa26645dc8b8802ea35713a422b51a986520a3a8d3c04708410b9e7d082e706b1198e02286629daf0ddc76b519980de42ba82cca7b0fc22aaa824c24105c93b5e1ba8b129c9f0aa41ac4d8987420e8c20c4d51874a41223bfc36723310cc67ca9038836b0d9c1618d8881930074092402fa0b22f341988adf0bba0da4301870d06520c9454b829717023cac03f86eb0dea35440178f1f07161d0c0da8ed7037a0bcc73f80c91c9d0cc682c83310efd1a1e343853aa34b03048d1c11102950cc62e38329064a2a5c5c09169163e0a541bd818f230e1bac1c58330a343019485f4331979a2ef423587430c12191c393885706621ef412d477fa0b21dfa8bec18f1db91dfe5e68329064a2a5c5c0807f0efe0a5458f818f2342176c5de477f977a08141c48329152e01fc5e6836712ee25ec38684f50bb611ac7c782c70586092c05480eb0efe1e1c4008861087e110432586470752108c2c986090ace17148be51a19aa23b5c8cdc069035d41668cd9058a19b0424866519b86be0e543ec8f8123361bac8cfc5c70e321a3c08684a10aba0e2c3a1862b0bf946761b38143058a3e3a8cdc6030b8e0d7c19483950fb23e0438e84f50e1a0d9c7dd8295230e0e2c87c8e351f2a3e8437685bb1e4642d42af8e87037a2aaa8ccc24523170b0c1ac505986be0ca4192918b052e0e543ec8f8122d241648cbc3950fae1ef414b8afd15662e8c59d837503f6063c8c3825b0dd618248cac38b0e85464e34d88670f9d41667508aed1556177403f8d5120b246461b4918f821a050a8c6c1171811462e194832522d2462614a9184a30f3b7418390f8a30b0e543ee87b10f061f5c3de8367230a2ff45558b93165a01fc1ba818f038a070c0af8247048a02a40fc80eb0c82096a8c2c3950fba1ec43ec8f8106ce0d7c27a8ea10e362acc5d18b3b0d1e01fc0c781c302be091c1228353230704f417251818c6614ea36ec6dd0a7545fe7dd8292a2fb42d475d514b8bce452a8bdc7010df616a485a51798daa3aea8bbcb7722df45bc899517586ea3e6a8b9c3b30acd45be8b791718e9243aa8b7cb5306be2dd41ca916d8fb23e048b5cea116c945a675d86eb1f7544ce8998b788fc30d7c7368871110e0ce43f0516787060d6289dc28d02e6368c16e4f838bb611ac7c18ea18bb63a82899cc1917a20d7c89d91330b8e459c8b2c71d22c7221c89bc763072944ce5e886b1226644dc580835f22c61f641c9833910e230028b1cb011f02458a89bc28d21c944ce5e891330d6216b455b83950fb23e048b2878997a20e543ee87b10f061f5c3e2807f06ce44dc5d3837522d2063c3c48b3ea2d3070c0af82df05320bdc35b86fca26f0a9482351338b5a2f441af8329064a2e9c7bc87d91f021ac489b86eb2266171c38e916789ea3002899cbd1174e3de43ec87db0f261f743d887831f0244cc8b2cb0122c739b4600515f84ee061c01f8420a2ab182412d5133956e01fc8aa8367156e01fc5d38789167e063c0e1815f05ca03f40978111022e44cc606478985121e2405480eb08c2)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc2388d58a447025455986b100fe45746a283670466463a21ac07f23e9089e21a8329044d1e766c180ea844f10d41af82270a260de41c987d91f021cac3a68295064a488c03c879ca447467c7508d5723363b748fa8b2d031e2e4a8cfcab316762e8c872c07f031e3f6e6ab919b1db9358627d8e38886b144c113872b0e9a34f477f817306be0de41c987d91f021f5c7bf83671ac204348c7847f05c608ec79c868f1e861c6c21a84d317fa38e45964d6182e63a6c10882b31ac2358c0868e25025a3cf26b0c3d51dfe06e40f481d11e7e3b9c2a285711fb605aa69ec2951dfd089e1b38d3d02e6089c152832323a1217e08890be844f144c69e8227065205cc77f874d0716217c0f786ef23764392113cd3d06523b5c289835f071a1f6c3c987d91f021f5c3e28d3d0566474c113808117d23a845ed4227844e467c6b09222844f0d9c113918ea4471d3435892179ac607a43804d618e1a0d9c1c5885f1ac20d628cfcba31d422e4a6b0c173233e07a46b18d390dde1ba41718d6101fa0bcc097519f85323f948c2c6b70da60be408b91b89a7b144c14a8d3d064a44f61528eff194a1d341c286d50e860c6c18c858b023e368269ec5130566474c04a82951a7a1e762898295072a1f647c0835f23ea01fc6ab874d0dd6467c8c2479b8bee44f2289c5130f130a2410285e9870e488a28ac0bd0485144e31d821105661e244fa9217037205cc14683290b5e478c0fb80691ce63bd42a2816b0f361e743cc884d10ce20f42cd85130a2a15a42b6856b0bd21a5c7e38efd1df23bdc77d86cf2171485e3c48ab500fe2cf41bb8367072a1f5c3ee8f7f0f7a1f143d89171183240a488651eb8db6048c18d510d956a2cf48fe8ba510a248fc6058beb0cb3025432c4d838152463a3c4c35f0f1205cc146910d06f20ca42d791e303ee01a47cd8159051a360c8f58fc70212040c29680252072485a886c789051a05cc1b382b323a60ca42d791e303ee01a40478dc5817a00f47cc835305b9360e191836702e60a948e8478986ce40a43c4487980ca052a3c4c35f1dae0e343eb87d90fba1f6c7bf87bd0f8a3e043c187b10ffa1e4c3c49239221a025443c8b131a7f21448a88b3290f301fc7c08879171634fc8a88b9a8cb319640e24d3f89f613343978135095e2e4c27a84650e3a03ac21c83fe90f318ec428818f038a070c91d815f029e151443c8659133e371232cc6591b06350a43cc59317c621e46a18e091a7d21e692184610cda199443c80eaa487350469ace0b1a69443603f910d1626214491b8b32a21b0f5431d923f12a2255491b8b9b09f61cbc39886bf0d721854886825701ca03a45c9924189ea10dc38e510d838a070c2a2910ca47f0f5431d8851031e07140e1814f0a8a48ec6e29237139d371691e872d1b8a185c151910ca47b1aec360910d8ea2443291dc2030c2a096a32ccd830cb219b469b52399dae0e343eb8f7f151e21448a88ab09a8319646a052378b5a11f41e4841f08320104046806701ae46c681984c29b073ac470481af00e6131a3c4c2b323a6025476b835f071a1f743d88789236201fc8b88b3f174e2fb40c781c51a6e38240d881af1a92147c00683bb07b6351a69ec0951a8a21d603f808115451e2615991d3012a3b5c1af838d0fba1ec43c491b100fe0d9c0da8b3f174e2fb40c781c51a7a31146a188751a7f06c40d78d770a3e00341ed83bb1add34f67f4865d0cb234d67048ead08b9196669e83f71a7d06d6386838b24021d2471a81b51a86196469a81bd1b0546c68b88ab68f130acc8e98095246e01fc6b186670cd246c43588788a36319a46ae8c3306ce0e2c9008d39037a34bc112823323620d6291bcaa30102358c7f48d5908ca2aaa90cc2a523e2367c3879218a46b045c36182faa467096419f82f4a46300f416e522f8716217a916c7d9200148ae15380f105b947f68fe8ba4a4530d7c38d52278d561d2c774522589c21cba88ed11d06b1488e3148fc2a44340ac13d50ed8bf21d2c876521f88fe3ce290ecdb901ba37b290dc46b0c26191a8f0d1e10e5948661528d9f07021c448ad521781763e628ebd1d7043543468f390d105c5454e1b3915305b9485606e8d62a42716b420f46338c6618b48d752118bbe2ffa907c6af02f60b8a8fcced506ba1ed48fc520d88d62fd2905c20d2369088e2328222a35746ac261520988d62ffa734c6b71cd11a067ca8680a40f05e416e520582be0b7a901c3890c6609f42c79194a39f1adc75d485f90be473c8ca52018716382c42f9194a3ff1c343858c188e8f1d1c7dd51fd956a063c59e51fb8792117288bc34d06a6445a8fcc7d9072547de0ae91b28c4f189c71a4da386ce0a1c6d151f595663a8455551f38e2208241ac51f186ce05fc35782dea203440412d51ef8c1219ca8f6c76101d147ae1b3828d1b4705cc6d14ea586d21c143da876f05323a928f4c5dd03f608728f3c17f0d5e0b8a752c2dd02be3a940a151e5822242fc4abc0d712ad368e16e82e31b461a3c2e38718a3c716bc146817303dd478619f825305ed477e7c0871ca3bb0a9c7c7517d963e2a5c14a917c9fbf03547ef5133a2e244ca8edc18f1bce3ab476651d982fa02328ebc15f05b9475606090bea3a744cc8b88314a3a3043416e51cd817a00928bdc68f0e35420633d9080a2ef4134170511d86ce) (ReplayFast.packedGroup 6 0x37128c3c6ef05c544ce2d9808ea19b0d9c17182e102fa46ca846c06710f137161b390d5219602340be82dd06a6090a41bc17306ce3712045c08b106e073c6a0c3251dbd20de0458325219a4234113808b106e06d603f8b1f1702063c14a81b51a862f4437a866d207e35045d948378116433441b50d3812a48dc76c814a906f0d9c41b503fa46e2f14428903f24694336194808aa11b089c54b504386b213b40534fe98b1e01bc0d94f8ba42a370239dc73b21a61d02772c2c906b1144e03f8512854705f4171408b844e022c4bb897b05463b7c1528ee50636163c0d9806f02953b961528c8a9dc70d9c846817d24613b7e0d78e439d5a451a151c22712ee25ec15182a5062e322e08f884b82360d9c3e49039004a0d6405d84ed028a029a3e4c36702fa042416e42a3844e022c58f82951f162a5c03f913d04222e040c78513012a0a8c77345eb9c86045c273d23717890a8e1ea8a97163e063c6458bd106fe0a5431d897912ea1c147f486670cba19a476f8ee31dca3b8429f90b10c2a185c91e883d109620cc91b85eb05462f1427a842f05ee13ec24187c909cd3e2e1138a9700fe0acc3959133012a144c4308b808a27063c69c408b8116074c113828d179a2c7c4bd817306ce144c5e8874d0c263e2c15281a5034e0b748f986391a2243341ac4f8b8dfe06dc821814a8a2725dc4bd8513245d218615286d50631022e113897712f6144c113817323ca0a34430872b0e9a358c14688610e561d3411381e90dfe2f3458f86131e8a2f3458f86130e5625dc4bd817306ce161c31c820923e616ec1538f8b01161a5c033814a90c3089c5e89187044e05cc43091e580f202040f985b31765218611391e50e861824146817310c248040f986ef22b948064bb897b02e60d9c9008353040e0b7408481032152468401252018e1a0d9c1ac82a723ea022c85f48618e861c34113897712f60a340b9836724020d64154886103e616ac2d286ef0a760b8c2dd813d1f15218614681e910c148061b38353040e08248e282dd23e21a8c084853b1e52162426348618e861824386822712ee25ec0b9836706b20a9c04590bf02421a5c7c585bb0dfa1abc2fe408b979a25dc4bd81730182019404580e90f0e218432385c71f161a5e05e8696811725dc4bd84711766022c4ab51e582e61b8c8ae5187844e2f4458f90f90da62f145c0828d179a05cc08b91e503e6461c2d991ff81022eca8f2c17303720d9c10882b303d2479491591f4a3cb39240ca91e4a3eb019c09251e59c6a42fc72e8e3f0a8a05ac3cc883d0b3e11c42278f38a30f07cc2d98bb3099a360289ec227179d43463e482faa0d300ec121486390c602327fbc0db04f53b6e7218ed980ce41a2717c00f0249218e8658ff690bf1c3c8d7469786ce04f405d91b305b918ce7cc80bb239916561ea859e8a270a946ec836723e21a8c2164227844e0ca42ca442da3e614ec8a681a706310b4608f8e2e844f144c1138c15072a1f5c3de8633167a0ddc2ca817313ea27c41b382d1054a37648f882dd0d460424081869700f202045f585b303e606340d281a72072009429d80bb085a1c44053835901820e14130861318310b462898227072a1f5c7bf86330b2a05cc0dc8ba50d2e01e40408beb0b6607cc704922f18321d344288e9b1e7e0b4479a46978a26089c60a83950fb61e4c2ca81730372084415986971dfe358c74d81e903a23cfc77385450ae205ac3cc883d0b3e0f54238921e8d2f089c2ca81730a2627d44f8874d0d2e0b8c37191950c6218ac868469793ea27c407e81090206479409746338b2a05cc289822713ea27c41b38205050e090c05e8205194a3bfc3a683870c6e477405045958a26089c319885f167a0ddc1ca87d70fba1ef43d88295167a2ad403f8c1513e627bc159832523fa070c0e285950a8a1a5c3a68fda8d2f48048c386eb0de23b6c8ca8ed90cf6182434b825b10c6080c3a8485f844e0e543eb8f7f0c660c945d2885f10a24544605485f844e2ad42898c15072a1f6c3c987dd0f0601fc4fa89f106ce47fc60c838923ba217c5ff846b235a03aa6d1c2f90f1f1f143c74633844e2ad4289839500fe368c319872b0e9a358c8918ff5847201040874633844e27d44f89219174a0dd43ed87930fba1e0c3eb87c500fe144c60a91ff18320e247c791dd0532217c8f38bff08d603a406090bf02220be435b9195071218ca42fc0fd021204bc7ef885e9b470a546a2913d1b453e6e36a90f89b4747f48cd8ecc844f368c1948ff506f20d7c6d183910fb23e043eb8f7f0a261cac3a68227064a3e6c750832517264036428915117e93e6e1bc835f07221f647c087d71efe0d9c5598ba300fe21446048387201a3e6c660500d870e27b44f4820506ce3e3c1618bfd09ea1c742e3824b017602f479491229f37311441bd18f017a400c41b814a9b473fd41bc822706be40347cd810d1b4540361af8ff506f2144c1c987d91f021cac3a68227086a0d9c8068d62a30b01fc6b1500da31e400c8914ff59fea089c1af8513072a1f647c0900d1d4245a4600500d864a0e543ec8f810fae1f141af8c1717461c341c483751f1e0a648c28eba9feb0acc8e98227040a144c1b391f502e60a1c1228f99017a40342a985fd0a6614d42dd91171fe947d68b185130566474c04a835f24463a848fa807f17b6)) (q (ReplayFast.packedGroup 6 0x9a163c78301d50b167468f34858711ac1bf86131b2509062c981f2845f437c22f41a58482009c3858367059a0694102838706b247747d0822f233a0b1416382c30dd61bd405e80bb0e520e542fd85f304761f741658783062e236c8d78fdf1a7a009218bc0a905520acc28983170742406488b431780fe34846a38d4f1aaa354c07583ed21010696013869706ce463c18b85c7004e17e416686ab1dd21d1412083950fba1d7c42b870b109606941b38fa10f061bd419280bd01761ebc15386a490af2a045598aab24362ada352c6a50742009472185eb0a251a963528513036206bc2968073219d144e2898e7d1bca353a425c367069a0d3c3d7824305a6050a3d7c367027a4122289c513037e070473146a5815201e404a90cb00d603ac23084188663047c08d8330859b0904013870b06ce25ec4bb82cd040a0e1c8ee8f8f233a1aac15480bd0e523f7c2fd85f30476488414042cd804e0b3434bd0ed05290b3658f8a9704820b340134317804e0d9c3d642cd86ce1aac8768325179a2e04774807f177a0dec0c787290e8a11ac2e38bd10c26191c42e885710b2216c26e84d30f7a20043d7844104b6070c0548d848483009c18b8241059a0d9c3558729046a0b8c08480270e160d9c7d0820523ba3e3c15486ab0e5217ec2f9823b1f2a14ec7ef8ea70c6a00940d6c1ad05090b360138367059a090218bc02704820d9c1c382cd90960a52165c205062e0194034827a84833424013870b06ce34a47c78fa104820b3416581431f2a1c2c43185f3040a05f48ee8fdf0d2e1a9469ec1ad04f534a61c38d09804e3424120870b10c61c84694486386ce218c88e835305960912431c367048e0b6c0a142418e160d9c3948d3d06a6090443182e284830d9c16482409a7b0d9c1ac822d05bd34a60138e6f0bf234f2340c70b21f238d42c386809a130d3401386ab0a4121e606e8d4490bf3fbc5c0484b8bf21eb635a8728848309040a142d780fe06ca117c70b06ce3ba473782d7058e08bc0a145eb847221e404645159aae3b740dd8e86834b0d9c16181a48a2734b40de8d3689cf0444891417d86ce05f428a430386ce05f483441b58b1618e2013c027070e06d2113c0bb014d06d6013838b004e089c0da84e706060ca4183ce0917022f4454b83071c163ab40d7919b00e601fc28944e7836a089c01384e706ce0d340b982dd1bb22f4458f897b069e47c4351813d1f32092c1469019179a1d34291c6131e89139e0da822717a2009c2738d8f152e0d34771807f070605240a38b811c163ac4289cd290ef62f12273c227036a2a5c6e2807f1a8906d62898329044e009c2898383028e148c5e88b1f052a2a5c27380950369139e0138383044e2a5c03f8b81031e0d341b385eb09ce1b0c08b92351c8e1f2c373879505ca1dfe07e812e8bd72a5c03f818f02be070c3d687c5246a139a289c51302e6009c1b3834d23a1144e2918227163e009c14a8a970706051c5c0818f0a2617ac04a463387961172291c227004e0e0c0a38b810c660ca458f8a97031e390403f811703662f1404a92370a4518ce113802707062e041a7834d06ce18cc0b991451f3118ce8a38b1e8a471d348be406f9c8a46d429d4027909637a4037822712ee25ec013820506ce3b3c2c5877f10be448c291817f1a1201cc12282430c6642e48c14ecf804e37a47df4d298d86045c694484b844e009c0378de91d9e1c344bb897b10963e3c0d086329d9f37a401382050bd237a475cc74d1dfd37a60138de900de09a475c830502953ae601382271bd201bc134826b050e25dc4bd90df2246117c03984ed085646748ee91cc9bd301bc013826904d60a1c6f490bf1c2731f48ca4de9844e009c0378289227a1d346f48cd91b3d37a614390df05121d345e6826904d6448c039845f215e10a45de851f0bb617f47a1406f804e08140378ff6991718dc142406f804e01bc8b48c8a9b4338d437591949917089c013806f17a236843048c8b06fa0c945c04c8b844e009c1448bcd227a0d9c5de84f50bb611ac323885d10b213744008d83088101be013806f191637a4113802705120a1c54b897712f601fc66c8d631d720aa4891862f0c6a019c29d90d523cd37a60138da1840a362e06d82849917089c01382890e9a25dc4bd86370e1a47741028285232a03540678fdf0dc60424866477f8e2216ec3bf4863827a090a42fc85f2055212e102870d2406367c6d0919900e642fa41bc455098d0c5e1b3886281170a9418b406f840a3fda013c06f004e0ca46a04027844e022c0378b1f106e06e410882b3064a2e0403f8171036647640134837844e01bc1948a968f43019c8d0463386a60a9c319479f9aae01946f6417180fe42340d94027831e06cc73190d5012a023470983d5004e0104767855102e21e7c3d0906c8367063c69b41a5845a0d62037c08b044e0d9c4bd8977191601bc0b981b3054a069416e81091bd106ce113808b191601bc0b988371b1501be76f806f054a25dc4bd81b30b1e212c18d4c8b844e48045c082a5062e25dc4bd8c8aa403022c900817303da20de41b822712ee25ec8468de982e60d9c6f45201844e2c7c04591479fde2a5a867c957029537a634b8f9906a6433a6c5c1f70b0a01bc7e34107820e255a68ecd1d1b16038c6f4406f80de451a8f2cd1d1a2e037c6a54dc580d2) (ReplayFast.packedGroup 6 0x17940fd88711726028c01383290bca07ec4388c010146009c19483170bca0d9403f870503f60a3c183838d0fae1f747bf87bd0f8a1ec491f8095185e06cc6aa87cd035e0bbc0398d24860f063c1948307207e02540d945e5862e2bfc5808adf15a229ec1af838d00fe063c3eb87dd1efe1ef43e287b110a248fc57a865915cd0b5e01380a306520a3c16b8ab523fa179216bc0cb004e028c19482d703f60c5c147870506ca1cdc54b8ab7151e0e343eb8f7f1b2621443098ab1233e48dc43a80951aad1cde065802701460ca416b81fb0e6e21c45c94737804e028c19480cb051e43922f2c07f1fb50b5e1478ad121ca29ea065cb3f163e2c4c1ca87d71efe34fa057c2d7152d028e05180cb0e8a02ba295c48f09dd0c561b48109240d032e1b4902901950bae1cb91288197032c17581fb01460da435587290b8e009c057874b05260c5c18a8bd106ba44a43eb87d9194632843da8e410f990c560fd80a306d21aac39485c7004e02bc3a582930e161c1c3bd831506ba44a43ec87b51cbe0a64650876e862b0da43558729179a463c30985c7015204f4171815f043e1ed442c864708d62ef2189c6131b261f5a175c0cb01460da435587290b8e009c057874b05261c2c47d88f716022b7c57e837f0c260c4c152838310960b84721835905be2bd40848103027a0b440bd84fb004a0bac42e80a51b6a037c6f5431396022bf430985c715a23de477d8ef90fae1f742dd81b50c7215fc2c48f7f0ebe1cdc77a8eef1ac2191c2a08471077d032e0138b1f167e2afc05180af0e962cec1bc91290fba1e0c3ec87b505261d7c0658b2c85d716fc29590852056066a065c0b30bbe11ac10f85e501d6192c0af8a8100f23b12051c0af004e028c065879d05260c4c57f8bcf03f60ddc1ae83930fae1f643de838b05d61b544308743031a4552175c7b506ba0da49178ba519423b34651876f23fa0a6417682eb1dbe3bf47258db10dd21b4c8d690a903e90c4e1b490290146032c3ce8313004e0a4c18a85dd06ca07ec3828369245e463c33e885f01521c7442384d90f661ed4916885a90bf0d940fd83691106221c3db8763108e47a480080a902be217c0a18a97021207b40f787a122650c5618981fb0e560acc5e6831520020ddc3ec8be901020d946508d451d4a1e84084808e8627009c395836905662bf456f831520022b9c3ee847101020c4a3cec027157e2cf40658b3b06ca028c395836905662c7c8e98b2708e202043ce90291aa51e761b484bd8fba0c4e3c1879c819702bc3a480a3815e1d3475680a318320dfc3838bff004e2f3c57f835d07261f640fd80b30d62032a051cead014607ec25e831317a112f68b084bc90970e0c8f544bd9d5a028c0fd887106ca0da48a886b1231e043405482e302be086c3da84bd0fb2212a25ec365097a1f5c6c28bbc909736145c0477b869a19f63588520897b3dfc4288bf481470da481480a282f319f470182dc81473ab40138b0106fe23dc47d80af15a22b7c76790010fae3dfc4288af50ef6009c0578adf20021f6c3c988f711f6028c0bc80fd0212040c4ab90cf1e5204442158ea7025e0d5c04084ef15ce12f423e903282f3009c56f90010fae1f1456888f711f60da417082e305320d4c1538c4d0182255c0bc828f10953136013814b1d4e044479482f502f2063c82c40a386d204f417082e306aa0a9c0228957219e02fc05184ef097a40cc32d845e8ef70da41a682e10212040c4ab834f028e04f4753802507a21dec35b872d098618242748ec68ef71dec264865b20650a8673690551c1502be01380af054119f616e856305c102be875881d1d5a02bc60c8bd1004e2c040fd831386ee0d7c0138b01071a1f643da914b180102be01380af05430a4c77f40af9d5a1ac4771802706260d740fd837f0e0e02bc1c687d9019602cc5ff40cb8f6a0da468f821b189a057c06540af86ba07ec1bf8707004e0da46c287e10fae1f647bf8f471dfe335c147876f1a3e06e42d7829902aa19f405580af0df23cfc16f86b70a8207244db8f8f0e5a3b9c15086151a793e3e5558b930b5e1be435b86db0e5e13ec5fa4ee39d5a1ac40138313179e3abc5de434180ea0492189cadf15fe0d7c6c287d70fb20dfc7bf88f711f61c1c1b483131dfe335c147876f0b5e0a6437c82df05c21adc02481c902061cb4773895704ae37c2189c37f1efe1c1c1b481f9067e0d0466c8eff051e16bc37c86b70e5a34a41298ad106263b9a76fc369015204f48eb4df592ae0a9c6fa4ecf8d1e2b7c57f835f20021f647c0871b09ea2bb2756cead16790b461c182d09d5b009c55f8b1f0fc22cb2738c2a522cd347e3da8d1f0edd397e16f835902be07e410e4e47821a148417182a922ad390e16f855f239139068a4821c9c1702cc2f3821e9bd301fc55a41f783de07dc0348fc69bcb0da46c1484b95a2476c53d40ef81de212a6e2c2211bba1ee427287d50881364e1bf87bd220136161bc83929aa73b5c1c84d3d832a064c72f4d2986f63dfc3e291e10f9934860fd821a9a3f0a64902821a9a130194046486380fe04ba42dc299054a1f341bd8b8090af01fc540484ba03a05ba3d7c6af0d46450a352c3651ce241548a546978246052a18bc37b06fe2e9a166c47d24250b2e275849a834b038c68f4027834a0ca40138367059646ec39442cb8d6a))) (q (q (ReplayFast.packedGroup 6 0x18b48c746df9b6221e46f3462d81461b64013802f027a0dac394870b070e3e84194920f05c2010c1a982a9054e217c140827b1f2a40622c5c62d2301022e3518e2f017d009e051802f004e236c14b858b0d560c94045458b814600bc1b5802711b6463c1b586ab0e520a5c1c3858b027a1b7a46dc31701460dac017802701b6448c31486d90e52199c332827f1a2e0c14045486188be0f2423f481d8b7a117a3f8cdf31b8603746bc47ad85c2012416f46d98d6a028a351c015001a02fa18bc81d01450c5690a8df0845f0dac3d64181887e1fc4736417b845e0a12051c0a3064a00bc05182a5185e0e040bd83690c8a27d44f8818120960c5408d8c4d027a1964170418181460a94013817882f70da40518325005e0e0418b80270302067c145817b10c21d320bdc32507020a940cf83190d9e1b6432288db05be1a8c0ab817b0e6e14ec8e38f950bba343246dc32507020a9418c86cf0db2191447d86af157e45648e34181805e0a941928c2f0702009c69f8d3711b647240c082e10a4a347a46dc381064a34fc15286450cb21b8c00988db0632023403f8c3304cd34de0178381064a0a946178d3f1a6e004c46d808d230934fe0088fa111ae023403f8c329a6f00bc1528325185e0e0401386450cb247240c082e11a3f040c09e8c4c957f0e044f689e922b51e062f38bfc815f07e43048ebc8147028c18b80af005e37a41458bcf004e2bfc1ae8ba506ea0e343ee875f0fb21ed41948c1515fe2ffc30185df08d602cc6df821f1e86191c09e815f0e9a182455f82e2815f2f3c0138aff06ba2e941ba838d0fba1e0c0578c1517fe088e23580b301d502be017828b156a009c57f802f17fe02cc11180e517d6030489186291a6d028e18b802f004e0acc051828b015e1e045c080811716474c395874d1a7d1e06017831701460a2c194878106be0dd41c987d90f6a3e04358835f06d2009c8df8ea1231e043457680a905c617748a740af804e02bc68f4d3f97462b442ee835f06520de46c287d70fb23dfc7c086b10e3a134c39786b7021a1be40ef82e2815f00bc18b80a305160ca469f874d0e56009c1598603058e0d7c8df837523a60e4c3ec8f811d422bb42ee80af1abd34fe3588329242d1e06017897712f60ca41c380db0d62043433e82e3241e0d4c25ec2a90392179414242c795be2f345de836501663a8423582c71105028e01380a3004e0c5c14b802f222a009c06d91230c52044469b8d1f097a34fc3c08a969a7f0e543f087d718023dfc80644bd86d2009c56f8aed15ce0e5423284bc8f032ef45d980b304461e043c986b1021a04d47c384cd178934de1b4923708fa116c22e842b0682003c08180bf0285347e5c08ad10fc22e4a68ec07f1565212e1e491b0862f212c192831690e3036c68e4317909600bc18b86eb1d76347c4258329062e37a437a86eb10e1347e42580270652347c051c0a303661f846924d1f90960c5c375802f1d76212c18b86f50dd60ca4438c02f0e9a0e1c06d862921a609fc68b8d4d1aaa353c86f847d08be352427483e5095213045f14317804e212c194802f1a3e37a40518387062e07e44388d2580fe2aaa68fc84b005e355c89183291fe93476314827e9a2f3aa413f408b81160a94617838106d20b840848103027a313429291c9209605142a483571f2931360128fdf0416410a045c38102b23dbc0a2808a985f047c7334875831a044417a484b909600bc33e88750c6e0d4c7e1802e90eb21d475c4abf9c6a1b8c8ca48fb8ab617fa43ac67d06a617a4017485f9f2a3f7a0c0c10903020b8a42dc5090e61212e1c3802e8f3b082c753427d82b6056413e477b885209320bcc369231e04340bc47378abe17fa351c64505be05ec8e146818d861cca32cc2a50d5e1a8c8ad46458e22427a2f2c62f0c6a14ea2d8c6bb0d82464a2cbc1f905010c3608f830c8b170d4c18bc0db22460c5c039827a87831c3c7274043808601141714317850209ec189c58b215d0c1e85b883c814b02941e041b380fe2a5a051c07f14f500be01781af0145032e6d181348147028c19280ca82e3479468e80dd01c236ca065c0cb062e00bc013836b01461aac1948ee90e521d2c18381fb02e201fc54b8ab7151e2acc1ae91290e0e0c4a0b8c027019600bc3558ee90e960dac3948307062e360c017836b0d561ca42e3802701460ca414780cb23f22e0454b8171031e345c8cd8dac82e30ca409e907f05ca0d341948a971a8205c486581b2860f171c5808adf15fa0e5430987dd0ebe191c2358aec819700bc0d780ca85df39bc34085bb1c6906be35587451dd1032e0518325019500be0518325005d02be1b480af021200ec0a140af8f42023a017c1af245e0e2c013836901460ca4147802f167a2ad48fe8ba500fe05c469b90d5219646b46d6402f804e028c194828f035e48bc39582b30e0a00bc04a82ef015e0d7c76b838d0fae1f643da830703f621d469b8c2f1aae1f3437586f50e9235546a7919705da47a40de8a8e860f02545688a7b10ea06ca057c0af17010bbe55f8b1f15022c9c1b28ed7071a1f743af91711b422cec30485dd0b2e191216bc5b1227d06be01380a30652032c18b82d70e9a1bac2f281af18322f3c55a835d071a01fc3eb87dd1efe1ef43e287b1221906be01380a3065206bc82c8a96835f009c05183290196) (ReplayFast.packedGroup 6 0x19243a88081223517be38d8d3723710c561088f431c160a6c18a85930b661924235847117b5110e7bf837916ea2cec60a8ba306b60a6c6da84870886079c27286b70dee130435686a1079e470c214885289cb3dfc38392251a51110e3838cd71a522ff435b84f522f61bea0bacf4102e910b61ad839282eb032c1938027072a3ae43eb87d90f823e040ba42c786be1c7212ec43117b905d61938f7f02ea171c12e82c706be1c745858d8316e90b1e7bf837906b61c7426984f50e622cb43098bfc84bb0e0c12e8b3c82eb0c9c149837902ea3d0c1638b7716ea176c5b242c7864e3d0c35b82c7053208441ad831503a616cc0f4831d08fe358c0a28f3901c237c218ac6b71e7e1be429f856d0d1e0b0415f803510421e6441e859b20f6190c1ea921e858f0e0c66c823706320c6c6e081d1028a0c520bacf490db636ec6f540cb9e820b1c2168bd102ea18a41458bcf0b5e032a13ac35709dd032e33a84610ce2171c0138b5306c62e0414d837d0e0e11f45de80cb09ea2b7c05988710bd2448c0c681f902220bd43e388010ede13942204175804e0b1c5a98bcf085a05d42d78b81053625dc4bd8bd10bde18243408bc5088609d435285f70c3e1bdc35091428d4b16ec58f802716a62e0414d8bd106fa1c1c56f81fb15be171c0138b53179e0d8c5de86050166156c6ee8c490c9b04f47c34275858e009c5a9842d17020a6c0ba8bd10bde18243408bc50b5e0df433b827512ee25ec310844b0c3a1a0c29d81770c991a0e366848d098119361b68245048e0d3c10380bd1e5223ea221c02716a62e0414d8bcf17a22c7c2d7837d0e0e0a340f2865f15be07ec5de85e7088517be2d7802716a60a6c1be85ef0ce219d413a847d01972ef427a836d0b8e009c5a98363053625dc4bd8bb323fe032c5e2861f0dee1a3c38f88810f860b0407e84871bbe050a30fc6cd0dae39122f7cb1f004e2d4c2d7829b06fa1c1c14681e515be07ec13a866f0b8e2ef4221c36309ea02cc8a58dc51bba1ee423284e50faa2ecc22183a9084109d658f8adf03f6009c5a983630e0e187a0bac5af12ee25ec0138683051605d47748e6f0bde17e40d18c4c82eb1a0c3148683051616bc4bb897b0ce21a941b6828b070e3f147d2827502ea1932352c5af05161a9433840cb86fa1b0c08b84cd01951a9614585af0bd20834302855b0e011a0e7a08eff0b5e3dda30fc461177a13d42f38ee28be3163480f442d9e820c9c16385af12ee25ec013842d0516067c1c081f503de00fc2f882051cce05dc13d861f019e39022f8c5af064e0a2c0cf81f503de00fc0c5855f1ee510b61638f8f179e0c9c2d78bbd0d4a0db419385af12ee25ec21685f10bee453437f442d87060c9c2d786710cee1a0c8f98889085a1be2444c383229a05dc82788fa8d070d4c156824502ee450a216c38323e618842248683085a14ec1a98888885b0c9c34186ad08591a9658f8adf03f61a927c7c2c70b5e0c9c7bbcbcf051a2b7c58f81fb177a1a96352868f0e013dd623280ea9ee718a43384f6f83f60d843b74f6d864e412a77dc4290c012186430845a9dc702cc6e24edf817a050a163cf41058d3b3e3da876f056e0872714c4d90e391a5e7d485bb0d2d0b1e0138b53058e38a41438205179e2f345e8838706c6448c06d81110a9209ec5c0818d06fa0a6c17a87c71f023a845de4e29979e2d4c1b18bcd17a22c7c3098d9b17790b1e5e78bcd15be177430182c7177a3db409680b31c5204f46e34ec98c063d0a763c78117fe2bfc2ef8c148f031e042ed91c08f031e0457e42f785360dd485e8f7305ed1c961b7869f0e493b161b783589d7b0c9c18c46dd870a1b7431587429d5b1b543a146dd8a761b74318874282eb05d47ef4ea98d16123c1584ea581fa0af2157c2ad063109d6102827503460abc7224e67850e067c1c08fa490b70de442d468186fa1a0436181172081397e14d8f769c9f0e1c06d8f6e9c8744cc0f642af8e1e0abc1ac4e41864e390229bc53700460ac2720d14d061a3b0a717c29b157d382e5c98ba31d422e92701c287040a036c2a4468189f61a026f9c3c9083d37be1b18ea09bd71adc36d872f09f62cca6f3c6911065370e0ab815903dd23ee227814a84b70cfc14c825a8d2f147c31c4261822e23ea12ec37f0f7a3dfc60a8dc30c261a5c09180c104c2063412e4dc3982a35846054dbb86fe1cbc39684fb0c2630226dacc1710a230226d9c37506f22e9a3c2c7850729090603c815f048136c610b87cc989b07bc62681f49b5b06ac1424da38b0614ea6c1c4d31c71357e3a28f9a9aab3dfc71c4d538b8e3fe26a0c6a90e4934fe15a821a9a3f347c2a44d378d1e3e1a10ac215057d347e1a9904a9a2f1d247cd4273893a122c24482b0814b09cc0524c4d807e3b2212dc319031a096a55fc7c50f9a07e489180db022209ec0c682f491f70df4361904110a106262ac818891b70ab443cc6a11d55217e131819a8e6736e43038e868db3177474b469d807a17aa130c31d21b61adc60584fb0e650976130833904b91a667ba8f9c80b3013402c462d8d5a14ea287c3a70742126225ec69d0a1e1a62051cdbb1ab203746f7402781460dac013918e805f0d7410e402781461c2c7ca80a306d61b6409e80270652483c017838705c20d4c3858fa1054e010c42f862d097a0b8a316c0a306d6)) (q (ReplayFast.packedGroup 6 0x15c42a283e1224e167a011c09b0d2e0a1c7cd922f21f21b2c1c58283062e1c341b68fa11c6a161c161835923e6089411181f30b5642d47d680230249088e04d90f90d2e0a1c1c5831705861c3411b81451f3648bc14181b903d21e8485491f5001e023c11184130c3d0b0e18782c28d2f45fc04d46898d9642d47d6802102491a1e6c38dc701ba37da326cf8b1be1088e1118df08c3f3b9c7998f3f1c4a1fb479e460b979a2dd42f7c3750d3116c67ca868709dd110e22a844f083110d62fd86a70e450b0e07a81fd8d120ac20d9c161152d0616284885082c73e3443e409b81360db46a0802702c62de45e8835b0586305a04dc16301362adc0138b791602058414b81b306e2061474341b396f22adc5808161182e1b6460c4163804e06cc49c816308861c2c1b78e6f0b8e17cc2fd8b53072a1f743af81fd040a0e1c392843506b1110e01381b316ea2ddc5a9837906be45b41c94435870e448c06d8f9501ea14ec2f28dad056106ce0d9821302c50c561958efe8367026c0b18027062a110c0d98de906f20d6c1c987d91f0210d2221c387040a0db489185b1065633646b183590bd61a7407a803f1c4a1a1422145b1a2460e1c102836d0b6231141ac83011ac516c6891838706da1a74801814288873a6c15d8f46862b0c5404d8163004e0a54221838306563ae2221c2950886355c0d98de910ae0d6c3098d9b1a49110e1b685eb0d3a02f401f8e1f048e3a1c12182bb0b7e38ec79743158136058c5e68d1d182a092418a83950fb23e0412487db0f261f5c7bf835b13da27a41b6844302862ff405d84f50e361a3c8918f87061a36d45d14443870e27b44f480fd020a04bc7ef91a2862b347414a919f1aae0e0c2f5424986da02f489542239b82037c79c421386de35020b1c09b004e0c541bc829704262dd45438ac922521f743c1816316ee0dc477481851d0e009c77f86f31e4607041118b6482c70de40138ac922521f647c087d71efe0d74543893b126e177474b871d0e32058c2698e3d0e6219ec305860f2325084e18a809b1e82084a10bcab302c22bf2109c35b06f20e4c3ec8f81052e1c1c013824904262bfc7508aec842732fc1098ab502c23a1c74b87330f7e1d9410b8f2f1c3e0ae43b742139f0232fc2ee8e970e320aec7678e1f042604f46dc4315804e2d4c04d8027152e0a5c5e68adf02c23a5c2e385dd1cde2f3a0c2c7bf030a1c8a04dc1b9013507f65858b7524362d92065c35b058102ae0fe80ab0441026e7a080cb0136305c0138b7906b60b0e60c83950fb23e047508c00853f0e1c55f41538d6e1bda04dcf41013502be235843e8137032c04d815306f21c1c013829f072a330465f87d70fb23e041c380af06da08141ac829905862ddc5a4835f157d0b0e1c3835b157e382a057c2c306f20e543eb8f7f1dfe0e1c3ec8f81197e1c1c0138acb062a38bc0578ba48587009c5ba8ba306b642f43eb87d91efe3e046da802716ea30541ad824906da2ff427a871d0e36171c347864d1f3d0a7e065802702a60a1c565829f072a1f647c082c3062b45ac5bb42c382a6032c04d829f062a009c1438acb072a1f743c187d91f021f5c7bf824f06f21c1c3018e0b0536110c7a18eeb1a1607940ed81e705861f346c38ecb1ee200ac02a85450ca61e943d388310f32417c41d88210b3e07f41098471019a039a221c78124222bfa057c3871f020de43838ad10bba036c38e871909a6136476780af0e610c56143826b039e074c7a28f3f0c7a3b2214fc287049346fc60a409b9e82026a10ac35b06ba2b220cbc2ab1ed9026e0658153064e009c10a8eff072a0a1c3eb87d915963dfc7c0809b16ee2b242ee8e93032d026e1ca87d91f021f5c7bf8eff050e067c77382e906f2065c26984fb0136302c091c1232245026e04d871c832f0e040cf83791c7a1cc435b86091d86217c0a282848137093c7bf82c3032e1e9c82f8cd70e0e17542e485dd11f2036c1248df1053e016c066809b0f9908560cf8ee705d20de4383802716ea30541ad83910fae1f647bf82c3049e065c3d28f810f8227ac0a88cd71dfe0a1c57e821520161a4c3488ecf03fe092210ac5e30ba2085441942c38aee15ec396424982a243c40cb4215853e1a4410a87cc82a73d040a9417586be366a0a9c0cb058605d401383950fae1f647c084430b62009c065817505860e543eb87d91f02110c34b815316ee0d7c8b54153872a1f5c7bf8e3909a60de4309872d1ac21f743af87d91f021c1c1ad8e0b1b261b0435d815303f2080c18a836d1e560924054813d0bde187a34bc6131e5a2b2c34b8f2b0f021c1c5d28aff03f6364a221cf7f19820de45ba8b3b17460d6c14d8db509ca121c12686b717fa130482e844717d2119478b42c3819605d401383950fae1f647c0844301960e543ec8f81004e0b0c2d8cb0b167a0d6c7508b2c8587032c1ca87d71efe0de43ec8f8102ea009c3098e390e5a134c161893712762ddc5a4835f0e3a1c6c2ea85c90b610b0e06583950fae3dfc3098e3909a61f743af87d91f020d6c16183158b8e1c7490486468587032c1ad8379072a1f5c7bf86130e5a1adc71c84d30fba1d7c3ec8f810f820a4c1b681750e0e0c540ed81e71c16364c36086bb02a607e4101824b01521a945ff861f05851a9638d868f0ded187e3af878313e62ffc23585d701d6) (q (ReplayFast.packedGroup 6 0x191c3af88288e7b0e2439e47d38e0e07ec3e98e3894270dfc36046978d2e0fd41f48f0094230e1c8e549ed8652478a21ac36f086922ce01a8dda8f3b034c3ce48818c5e482a118c1bf0461028613e80a08fab0d8474747b989e63ef23d7c37d16191e7e36d84c08d4713e4459850288e30de41bb8375162d0b6e6b483ed1afd0b4e1b2871a85530d7c8ef42099cda28720bfc4ed08b505e62c8853a808f31f4260404388e219740bc83670c9e1c6430e865b0caa010c02386b104123f94691817f055240cc16d42a9874611442f842098d62197432782d30411011e32e83670c9e1c6432d8655059a108480484510f5e011c691817f22861c3c1549176808f19741b3864f0e321ebc37583b3008e450a34bcf0307ba3c1a238c04308e219b45084471808605e4238869714221ac4332810d0f3d1a5e021817908e21bc450882d30cca0826086869680df14ec104806e88e311f4508431789f23fea0d8cd4f1a8e0f6c6a4417988e2010c35186550cb618a432e81b11fca05e4819912082f339e4440814b03ea0d340bc41b18d46197431086290cb6195432786b108e20ca419286eb03620b4c3dc8513062e3c3c78a8f0d1a963c4c768857b0cf60ff43ea46a388e2010c50886a313da117a351c6b1021a46448a884a10d46375428f83d29423116c4f6c4e9224111c6021847d0d6216b421083b3021a224422d864f0cba27b4171815704ee11c40fa49ed88fa1ac42d6810d1122116c21083b320120ca48af86b106d24484172848902ba450a448c4e90939113e227889093d33fc4282447188fa107c804867321ae1ebc30e902b08e23822459ce07104522b627c8e3c911310ac22c4345869a0d1416f48819c12440c43f485789f20de41ae8ffa90a713e43f6c3791ff51f560a88a9f14f223442e947b99e16353478c8ed3037e0c5a3d9c507088b11141ca4107803a003c05f404785523aaa021c0470086193c32e83670e3204341248107093f0e9c1d086b1093d1e9e1bf8ff28e33055c38c44718d9e1bf2023c043014a034406b81490d6244841b4810d23220e9c27584a1008e11c23d0c3791fe51e7e6918dd709411c8e2768456861f13cc2788aae8087035c068872302921ac41b4867d23220d4c1aa80431f2a11c2083c107061d182e245860a8f03020409a473387ea3d42391c0d701a21ccc6a8872306ce035c068810d049247dc18781570de20b92399c47d0d620b4c8908369021a0b941d3918f0942011c8fb47239aa2052406b80d101b646a41b4918f021a448435886f509d6122c25086731f4200941da8f908e3f22cc23188ac8dff1bfc7aa83dd1ebd1c660ad82448e031bfc6b483db1ae51bfe1f483f51e951be61af8d848d0f30c40958c68862f1a1c18b8a108db30de41ff46c189f243f2352c36923ee0b8416f81570e711a861dd80110a75182e1538fd68c0b149c29a860485b7375c16d42d385a6182a24dc4f309e2298a16dc49b05b6126234ec55709311a667ad8f6507d235e234bc3671a4d0b3e167918a81f7051407d46898d121a5c0de81c11a711a5e69781bf1cc91a267488ee103763572343c46f08c6284a316c35d06be240a30fc4f32451182e6eb82d50941170e27984f1178114de2378bde88e33e848d98358889f201428243ff86be38c218bc469153d0c56274845e861f05146fa42ef9c9a35340938e1a848f0d741af8a228447133c040846f07fd03268f68394802b0054064420f8d4218b20cdc19b1d1103e607c814a836f156c300419b9aaa1eca0bbc327033e066c2a441758abe062a07cc2c306b1008e04d8023062e03e47cd831481f3008c04d8e3502ea42fc7298eff07161c347ca80f921f23c7437680c10d961c341b68fa105de04ac70f879f1aae04f401e81e1048e023c221855d0e7505d604d838b05063e6c07c836d062e08a401190f91c6a161c30486b70e1a1cac08882c323e60d6410281b71f2a088c34481770b5607bc0f886e70f4242a48fa800f011e3a1c7978e1f02ea0aec8b7830e81f3008c10780f9027e394c70f82ef82523c7207cc09b1f3638d410790bf014a43e41c5870d062e0d640fe80f908a613ba114c38b0e1a0dc47d082ee841f051401181b901360e2c7cd8283041e050409f8ded243a36e470f8d5701be1e848fa8f17001e023c2d9840d08263c8c78e8f09207a3c12107c09b04520e2c18b90f9058638d438683590b863eec1074229802a0074114402381360e2c71a90f90e1a008c14a8297040a09bc1b6835902960c5c161422987163e6c14181248047026c386838b0d2e0db47d082ef050e08440dc90f91c6a18247cd8283245e008c0ed81e703ca1b9c11490bf0a6e182c0ba844f08aa107c30f8471022e2f8a30fcd7d02563d9a305d18d174514de7308e5b1a5639747248e3f0a8200ac1fe87788453026c1c58f9b062e1c341b68fa105de43e471a86090d6e04440a282c306b208dc114822302ea0c3c34385db165a2ef45b2837706be1a620bacb81174a05d45c9422384462e8a187cb77167a2f3c1bb835b0d31088e5e68c1506be182a011c09b0d2e0a1c7cd922f062e0db4011822303e616ac04d90f90d961c341c58fa11f2a1cea111d0f90d963e6c386838b1f4205dc11283590a6e1cea011c09b004642fc34b82871f3648bc0dc8e3503ba07a422784551dce3cfc74d8f351e72) (ReplayFast.packedGroup 6 0x157c2b18ccf19a61b9433d883d107620cc7d988310b6e13f40cc8cd1198e093c32f8638897f0e8c0dc871109da1c3c3868e79097e16342f883d50dc214f42d582e9221e333238ac1dd18661c54635472d906a332238ac12b19911b962a183f50b3d08d6388870b04691a561f28c3a846b08d439b467987e633f2331c53f1fd916a61fe8ce88b4333f41f48c3a8aef1b0c66a43dd8aee30ec67483dd19bd15de2bb8c3507ce336a2bbc3d907e630da28cc51919be0fb4679454d99920f94662451987e20fdc66e43db87b60f841f68cda87b7339c1ed8cdc895f051462b41e1998a018c64641dd83c20774652447b996e190465543c78c8232a42c48cb6875f1c4438781570742159429d43ab8a86150467142c988ce176c3dc42c58ae2167a112c061095e0f1a0f4c571211506463098ff282cb0d942ee87b880cf019c8744099813205946bb4187807a403a0b2cf4f07e63d8204cc0991b020f747ab409987b20f9c6b7405d82ca1bb42c086e91e7a017404c81871ac642b479a83df1e72064477f418787aa0f9c79a8e790449026637486ed00ba02646b18415012a07a477f40998dd21bb479e822500ba1bb437480991e6a101c73c40998dd21bb40c380991dcd061e37686e918fa074c77f409980ba1bb437485811b4a02643fd8e8c8133015c3ba81451be23bfc1628f3901c202646e082331d36077c0c34233805641e205cc23304ed026607080290b4202640dc81bb1d3609dc84182111e8610dc05c42c59ba636a46e081b90b41017637686e91dfe1ba43768f3d058a358c02e82258256395a0c3c2330cc5017637486ed07563ce47998f3d0dca3d1c1628d63213a1fbc3b587e5202600b41d781650b0211ec20d85ad0b660e8c03a8c7d1dce015402e8f4508aa37c40708087037604b474d8e2502ae01240788187004a08cc1128ea680bb01547998f3d1e8e42743f588670fca20c42a686090aee017474d81570a320acc34d86790a7604b47128ea300920b6416491b5030e0d3c8f94519831212f602484a088f739e479a851903a612f21d5c6e90dda3ccc79e86e51e8e0b146b1909d0fde1d643b5802d075e05942c0866b075616d483e81b903a63a6c4598ee71c4a0154043812b1cae04f40a2864c87571ba43768f331e7a1b947a382c51ac642743f29013075e102c2d98f35075617b4773812b18fa395a1d5cd63213a1f9480985a880bb06ec02e8199042211ea162c3af0dd21b943768f3d1e663d1c0b285811dfe0b1479c8191882e0642162c1e90a9a1a5425183431e6a12ac72b8c7d1dce0b143f98fb3075641cc8368431007238947a18ea31d350b161a182c48d2b07a42a686951e6a1c541d587e5202617b47738c7d00d2395c86a81291c491c5621884331e8621cc6e04695881e447a2f6c57d205d16a62558e570a3331f425ece8d1dcd0ebe37686e91e663cf40b2858107aa0fcc1f58d631e723bfc0c8c1e91071021637486ed1e7a02142ab86ed0dd22f7c6b14165810a155c37686e914a63ccc79e83f31ac5021604285ab0aa616a437481651cde2a9a0b2c6e90dda156474d86e90dca1bb42ac8557010a06440b28161010a16ac2ab85530b5214f437686e50dd23d1c7998f431dfe42ec3f487eb109a219c34a85190bda10c479c8c5d086a296c04a9184832314f47a38f331d3600e425e87552175021604285570aa6156429e86ed0dd228f437486e50dda16a42ac85530aae02145af835f0a7a1adc1d781911e663d1c7a18e9b06f20e6434885db0b92053c1c78dc90fae1f947bf87510c1e1cb21d7cf331e863a6c2ed85dd075d06464cc80850dd2160437286ed0b5215642a985570b5614f477f8f331e8e3d0c74d83990d22176c2e4814f1b921f94809875116b63b9c0c88ab909461c525add19921be3ac46f88f3504d6409c7a24ab9837615f46b183431e69266604286e90dda16a42a986d513323d0c2ed8be093331adc37486e50dda14f42d485590aa6155c0428ab916be1b6c36a8b5b06be0de45c4899913360e3c7998f471e863a6c3eb86910bb617247bf8dc90e5a1f94307875097131ba437685a90aa602145af86b704b92d6e5b0825d16b52d7e7a185db175d2ae6159853d147b3ccc7a18e9b0bb6177401c8fe68e2b1c5436d86d517cd1c565c486d3171d09761bc84fb1d7e1be2048c06921d1021604286e50dda15648ae40858aae169c2d4808516be1ba437685530b563cf479983eb07b20fcc7a1809116cd021637486e50dda16a42ac85a70aa6155c2d58e6f010a28f45528bb51e8e3cf41b186b71e663d0c38a825d1d36059483987eb10322f9455c8b8d0daa2fc465fc37909f63b025f2c6b717ca1344227c4f9089e38f255cc37506c60e3c3eb87c5022e3e7251ec5570dd21bb42d485590b562ae479e8f3307b20fcc51e4ab98dd21b943768f46947b358c74d8f35057601ac8748e24812310e46b18f391e6a02446e04217842e2dd2042c5ab0aae169c2d486ed0dca2fbc55c8085147a02546ad4a3d899a28f46074c4d82c239ca12ec3eb04b92f965f886d317c92f76274849894b32f7452c846314c12f76237846917b9294e2d585a9012927a627c89e888db11b42398a52989321fc36d90de97bf0fcc7994b1786b617748984b0b9f9617f438890f4957f0a6c13047ed89f20d7c3f64aaf86be1774713912894f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e73787a88a530df47f941b18a5206c2299c73106f20dfc314890c8a5b29e42834525809a0912135c5db0c8d00de7ca8755106a1cdc3808609013214cc29686390f5214942fe846107460e841a58357009a1d346868ce519e2321c2a588390aca0914125826b027a327c01b8c66907326243d08a0c906b14cc29687370c720e8c1d280db08b11fbe1af8ea08fdb0d7c26b47eb89ee132c26b446d94b2119c23647e98a021f964018828893f043424f47b987160a0a3d4c4f309e227123d2cee90cce1ca23bac5f91f4d1d563aa87750e963d043ba479f826e1e4c3ed83908eeb27d44bd835f0eaa0e841d387750f3e0e343ec8f8122f612623cfc37706f2246488a89fc8eeb13d44dc4755917a008c39b87010e991cde3868f948e5b0dc40a1472186d60b8238ac35f21790b8e194817305c51c261bc86c08dff11a428246979c7a1adc34b45798c523fcc1bf890c8acb15944df85e7120115962ed85dd11e1026600983d50036023c04c42258af2089204cc3a10746159437f80990dde143a37fc6ff07ce0ff41f98f4c8e031aa4287456587460e8428785650e021c246bf456587460e84287856507b20fc46ba87098dde026234bc3a3074e13022b2c3a11ad20e8c6b283e51ad601746b684a9099e0e8c1d384c113a1157e1d183a70f3d1566332866d048914a600d8013011d142e41285068837106c20c85b3011913f626e85048923132c4ce43af8076469a005cde307da002a16ac51f0a521802028c05101c20fec04341db8a8a16720d8c697036107261b285dd09e61c7205cc4910cca1c84585404d8172013466381c903b601642b284eb05aa1c520e5c6d7098102e605c81c903b61ac402c40b98392076c05c85650abe0626275849c8173076c1d781c900b20acc0c48755082610442028c33199a33246698cc50a82015c05c8cd50b1e32340df84fd0e5902e633d909510ca1a6a026c1cb017230c4230850b03b6072402684ed1a12116205cc1db0392016405c9190839701e423081db075e1dd40e585590e12107c3aa41cb83b61cdc3ba83af199a072c384c57f0e111dd603c846103b60ebc2c987550796107a3aacdd703b51cde0ed8565009a07242758df88e2b157c24e470988c21c8a372d0b119d91b8631f90c28d2b13b4849467984d205fa285c1c9007e142a2f8c66d0b1916a68398f7b200d168e034808c8b4316b46c445918cbe158a2c6c70b0e1a1d322b1c7110e1a09ac0da455f8092372a290caa9154a184c53f43dd89522a8403f8a5483b7078c0e48c51059506260ed855f039201240c483551b56314429043d787ae30dc67383f919d10f5e1eb8c3907be30ea1ebc3e307ce33ca0edc3d703b607242b1805907b9158e27591188abf157c1eb81db187e33ac1f385a08abf076c1eb855f0d2a30da2afc3e90b510fd68108c3907d2339a1ebc3d50392025217ecceb19c20f5c67a41dd87ee0f7c67541db87aa076c0ee82fc83b7076c0e583d507ea375c6704559839632c21fac1db07aa0ff41fa44af8d9216dc75b886e87eb375c66f42fd83b630d41ea8dd683b7076c1f883f507aa30ec0eec1c920c106763d5819c83b707240e58679187e0f5483041cb82ae15642af41c982ae076c0ee856302f2072c0e441dd83b607742c883af03c713ac24c41dd8396076c0e4c1c9195105e6388870f074605e20e5c1db039207740e58c30839b13cc3f641cb8396076c0e481cd1961072e0ed81c9037215bc1f481cb0aca12fc83d85a30c761c4438585fd1965077e3208cb68397076c0e581b905fa330a0edc1df03b6078c64443c7907a3ecc25743ab98720fdc61d41e383ba077c0ed8c3103c616341d583e900aa41c21d5c58d106220ec3d490650f4a3ecc0f1857103be076c0dc85f107561b841d78709078d0eae2f8871507561b922f8c5f10e2a329c656909d19711c5637884af19c917c623087150dc217c238ac5710b2a375a384c54119710f1e65583fb078e1672372c6e507f60fd466e46e5994e15c42ce8055005a4224043846b195516360f181df03b616341fe8cac8be3150467c8dff19dd16360dc81df03b6078c2c68571194e150c2cf854321e516360f181df03b606e438884ed02ae0e842b2858d0dca17c465e90a719721bc466046e58b1a32a487b8cb90dc3125c630812d195916361d780551076404c2c68cb70b124414654458d8e12315441d90130aca0e842b8805522161c442768157028a31a48358117197a408c2f88ca88ad3438465441e383be078c0ed8cb08abf1c4438783a31b4512fe1f4805720ed12be2a183f5214508d6648812d18bd077e38a81dd186632340ef8cc3075e12fc66285830b1207d46668cd10abe0ebc2c48cd10b06333425783af0b06333411a83fb1bfe331a25fc1df19860ebc25f85a5199912fe0ef8cc3075e07746198c8d00aa06e42c983e903ea12fc83b8234805300a40718086846b416c66782350cce336227ec3e900aa41da25fc5690c7608d4667907720f5077e64684bf198a077c66681dd186601540dc907483bf077c65244bf8e221c3c0ab83a3097e33342ac8da2897f32340ab871503ba30cc02a84bf19aa15ec1d181b90b260fd40fa84fd0b12334425790990abf18ec31e8235199d12be41d88310e1212ba27ec5430af60774619802d073201540a881b90e221c3c38681570a76) (ReplayFast.packedGroup 6 0xc1c848819880a7014c6588cab05e6014c6558cb1009a31dc2a28c89037a15c430486f10dd6167c65c8cbd107a20ec3cc8831116641ac6308c69030e210c832883b106220f43cc8cb1009a31dc2a28c89037a3074381870b186207c40158653154e0144410816f03f60d9411840538cba1bc4375909100c209bc22a829507b20a4c0dc81450422014c0da823319fa0bf60958c6c8467013427684eb03d608cc41e883b0f32404c8828c7b04f300ac80841eb809a15142a08c82836b30dc6218c2d105a30a2030c4ed08b20134388870d0b1218e412780b500c206d46218c2b184a30b42b6854500b606f469841b5836a151401581c1046620ec0f588310ca6323a119c2c50b3e15b464e41eb9076210c41890650ca6014462941b5809a31c46418c85037e194c81290a680c3013463f8cf5192a341462c857b00b630fc0dd80e100c102d60da8cf519fa0fac1fc8ce1016a30fa0dac519016a06661d583fb07fa33ca05ac06b101901de042805f046601dc32e856280ef32c40cc8cad00ee0c7c05a81d5060a1a1a03bccab195a13b462a81b500ee11620dac3f7009a31dc0dc81d5186200ac1d880508333004c0268c7719561c3c388902b09da1c3431d8643036a32cc13c90b90aba116462a8cb9194e07ac1f68039033201dc61881b91fa20142119c08504660bf423d8cb08467021411982fd87461c8a119c723009a31dc0a78cb7196215ac2a2823302b21c2c0bc8077037207540ed8c31107a1e6417e802b02de329c2b0855d197232cc33985b717de268c6f342fd809a31dc1e381da80ef01dc43f84eb1f621da4262423384660bf41d18cb119560fb465343a3839e0e9a17ec3db05f908ce1d181cf074e08cc1ecc3f519ea30fc1f18cea874f19e46c743a399620c1e65582f387ee32b2119c04100d2425a0f5c04d06ae0d2c38590308333432403586948123429441e40858dea017a030c8090465017e1d183071a0e017c6788cd909d6018437680850982340404883e707b2311467281eb0082418a048cc6f1a2a0d441aa83e7074e311464f832103d60bcc5464061860e341c02f8cf119b20184042c6ed1a2a12a46804061860e341c02f8cf119b20fa40428d110aea01843fd87ab0122327c03181991982079c12784ed0e1a14843358456812313ac0eb84c280c317b41e28c9f00c2075c637408580260fa41838d0700be33c466c804d190e1c4438784eb0afe106c46786f30a76344c29e855719ca423c63390a50fe617b464f81d70122021426443e9860e341c66c841b15410c1e02f8cf1060e31141f4804d190e11342a284bf20a5113666c804d190e0704226405f8746017c6804307860e3362226cc45060f4244660405f889a339402f8d1519b20c1c683849107e6436462244918026017c68a844d060e341c2c187110e1e127c248853a893f13ac2aa8498860f01346438ce50ada0fc41839006889b017c22685830a1e31bc0948558889b017c68a804d190e13ac24f8d070a8a1134802883b1062157c63784c520d621fc64f455f80be127c287c50f188a04b42accc67092e1bda287c07521cd113602f8d15093e341c2b68cd909d60ff41fb8c4519f601ac2259051089a0f4c6888d0d18b6131433191111076327c418825700b6066224fc0130e221c3c2ab86a089233364467841b83ce330202fc05f00ba341a02fce7918de3364680804d190e124462290ab193e06f42b8805f08360fdc1f88cfb19ca112c828844d1a22343462d85b70c7a095c42a441b99b2124462290ab193e013464381bd00d61514162883d0f321b9c68988b30835124673c8c6f0256340220dd0dd18cd0e9e00981590e221c3c1f283d91a0e33942c285570a750e9641e82c48747336400981b9009a321c388870f09d6025462281c10376341c64f81590b0a14ec379869c874311cc7fd409986a60d2416e40378b0202142da401b82c2087a009c7550a1e127c380868f0e6e00dc2ac83a3074e132c0098941141a27741ad84f906f20e443eb8f7f1c7a1adc26040138e6e00dc279922910f622144438f7f100a1d8c38a801309f215e42af8962802700dc2ac80990746006c00983a10a0a11841d2841b09210e96230873701321a5c46489ab08e616841d240378ab2132c39b897313224544380850f09f224b44c4868f06c613cc38d8885100a00dc28243a58e6e281a01bc03707460e9441c45599f2a21bc43989810e02262442688251f0222f42ac8d00917b13cc47682d30d1e143a2accf9506ae013401b83a3074a0db42ac845690e71cdc380863b0e9a34047ca47b388e61eca437c445109921961bc84f909e61fb2426c03707460e94283883988c2115a41ac4730a0d1f4e1c884f121dd002e2a1800a8f5313e471c475b88e61c7e1bf81908dff13e437f465f9ec6140232bc4f305a514ce2998e728ca30dfc3e9457989f213dc4f2454b8eb61c72292c3570a4914ce76681bd1de900de3aa80370e021ea20d8c3710e96350201bc0370a9613e42998504806f00dc0d885a10e3e11a423789968a9700dc8b88991006e45c44e5854b08d223222a5c54b006e45c44e584f10acb1114282454b806e45c40d883a3074a0e9c27b89e508b2051426141b1806e45c41d183a10cae197c2a5847d036226aa299c0370c12208c7bf85328a9700dc32d86510a96118430487a10af1)) (q (ReplayFast.packedGroup 6 0x164c388870f0062157429d858f0df900c60038ccf000e00a42a2805300c2331404b9053107a1e6401881b480c301341aa834b000e0b7c0148545006e014c2c98a850dfa1adc030816b158e1e64292828d107a158c82986e480c31c340298b6116ba2d3427c837905d638f202dc007199101460038cc900a600dc014800700be01440cc8cc30a8a1c2c3868cc50ade016c0dc81c1194a30cc8598cd100c21664320816e80c315bc41e883b1f66404c3f1849518c6019c635405b8a8a02448294051800e066401b815902f2014c014800700be01dc028853d198630cc01c81c100b60184333866d0cba333c6638cd1086215ac42740618072016c29e870b17de158c668856b0b5242644278cd3107a156c3cc8ccf0bce40d202dc63b0ac633442b5863d0b52333c2ad8cd280a7001c0148cc90a9a01841f8806b21ce330a028c70b0e1a014402940378052001c02d803700c333241fe8c32806f00a42c98007009a016c0f9870d006e2aa43858aa706960d545518a9109e6018454282df0d1e1b62030c0290b26001c026805b03e61c3401b8aa90e162a9c1a8835500c22a2c18c86db0d6e097455040618052164c003804d00b607cc386803715520de43858aa706be018407e829b1a763324619838f0d1e1f5c37e87c50d6e04ac7ce40618052164c003804d00b607cc386803715521c2c553805f06960d441aa82dd150a025c34786e306322a2c1be8a9107fe13d454f405b810a017c02d80610cda19740bf4037809a00dc63c4061800e013401485931115016e2c6805e806f06f4646402980b601dc88f80071866001c0268c7900b601dc02f8007006e074c0dc80b5016e07446648583005619a4385870d19a6323402a80610ece01440148cc680c3004c2a787110e1e1c2c7d9879920e6404466182110aae018429d8ccf134217744d241d18be233246638cc5191a07846d28029825a00a463181b5827a313a05bc05b0dde017a05ac07700be001c664870b0e1a0fe40b740378cd200dc37780b508c206d41eb83f907de02dc66f41b589d633240da80b7093106d627584c119aa0f746624199809a31e205ac04d0e161c3405a8051009d02d63348037016a155c05b85b50b0a06d40cc81bb191906d6385870d00a20f5a0ccc35506a2161418c84eb09821c345548aa10aee2a2a0b7c051198d02d637781e2812f013463c8cd30576318a030c55300c10216032808f007a01041654077800e3292030c6610bfd016e0038ccc80a7074485983a680a319b43a64007800e0144042805f0be232c2028c007010a017c030805b191201448508c3080a31bac0298051038232f41ab835109d632b41fe90051076404c7dc8ca910fe13147e683051c11016e029814f00a20134386818d0ae206f402d8c3103e21bc43758cb9197a32b433d83fd11a22aa42cf883d107620cc41880970ca6185465b405b80a606f42b8805100ee167c41d805b012f112c2b4405b80a2014c0de857100ee167c41e8799196e016c65986650b19016e0de863d0062016c625809718a901de0de8571195a0f941f88ca9194e01ac2259051196e32cc331883d0f3200c48648c4a80c3017c2f8800680a701342f88c76800f017c05a800700a31bc40f54007836a017c03b808500a6018405a81df03ba001c026870300a20b1441e883b0f3220c4329837b0dd63214611802b02de208414d8f6f0f8e0be40958cfe80a302d402f8077010a014c03081b503be001c1d281db033202d402f8077010a014c03081b5000e15c40a8879900a220ca0edc01300be01dc042805300c202d40da81df03ba1adc38684eb13522254361899b0de2130426280751f0e05fc0688fc08333017c03b808500a6018405a81b503be077400382ed05e215c4381870b0e1a19ec35d859f17e620ec37888311842343c5dc865304a60d7c0c3d01b071d014602f8077010a014c03080b5036a077c0ee800705da0bc40c3804d0e061c2c386805117e62aa40f88bb906be0e3c3eb87d91f0206645748287051a2ca45f882030c1a307c3e6419983fe174471487cc80a315c402687030b3e20ec421883120ca194c30a820319ee320460f802b02de208402883610461001e0ef804d0e1631c46478c991912053c2a2802b0c8208cc2b581db000e20f43cc86eb1042327410881e9106616dc0cc41e98cf61bc464d41df809a06fc0e08c7083bb06d405a806100be021403b8053009a07746408c990a8a015488741dd836a02d4030805f009a07a402a81df03ba1bac64241e9816a15ac0da806100ee017c026870b18e2323c644802b0c82076c41e8799104208440f48c47006206660cc8c9683d301dc0f481b4846701346388de1188e07a609e823483bf15ac0268055221620c441d90a703ba1bc464141dd8a8a443a0dac187016a018402f808500ee014c0268c39185a310461586410a8a06f402d8c25009a30ac0de857103b620ec41886eb188641ac0a28c288333199c3014187816a018402f808500ee014c0c39091009a32246558c77196e31540ef8545037a016e12b805b03d1061e8488065009a32246558c770ae2077c0de81db011e20f4020803b1f66329c6f18c4a816b021465880b5212230fa05ac08500be01dc0298d03009a31fc67a8c95037601840158d9918b233f40a282fc80c302140308cb119ea33f405a81dc80c3) (ReplayFast.packedGroup 6 0x10c6239819088370dc42698ff90b8e106c4be84731b3a263220dc4f113760d161b88473068a134c27889c71aa636721a2c47304de0e0c1bb819112be0d1420d894309ba13dc1ad89e107261f6440083710d523fe424385c709321dc44e34345870e0564008801902ae1aac1a283290dea0a54046851311c10fa61c18387123624544908909113a0fa427c841b88e60fd6282882f07db1d8c7bc43e989e2243a1eec46908e626ea1edc6930d2214721ecc83723290efe2ee8375047d0eae35b905c83d71b4c0f543a78cd2358a1d1c35f22ea1c6a169c6ef0de2370a04dc01305d60e8c19188a31136229c04d868f074e230c38a87d91f020b4c27988b8874f0e8c35a809a8747004c44d809b05d6227c453868f064e228c45c8375085a1f647c086570d52230a186c11109650506279850281370bac1938013114e226c45188b906ea026c4618faf0bce22ba04dc8a706ea226c1ae8ee904de1d2c3a28387072222fc462889d0fae1c1c0fd86131b25004e175801312ee026c036c32912560c9c4a3829b12ee0564008801902ae050409f83a5131a13e41be8abf12de121c14184991fa6023c03681f08283251c00c802102ae3e1c4b78125022e132c6fe8e59057638da04dc32912560c9c4a3829b02b2004400c81570d1e1bc437386f321f207c44c6808f09f20df4354898509e634ec55f80fd12de1acc24384090505004e17581b902b2004400c81570026050437886e70de607c404786a90d1e43e404d830d1c3e3c747918f311e0a15b47e4430d8826181433b409b8a6a14bc29385ff1c9e026c79183951e5618e43ec8f2d1f0218f44ff865711f9050600982eb06520c9c1d38acb07560e940a083bf1f0e0e8c8b88da10c120c344ac88e512b6253c2ee8473099614b2186c5350a4e17fc0ab837505360e343eb830d11e6240c47e84731ff90e8e5658925127a24cc1ba84f30fd50c3618683a3057631d46398d971b6239fa1dfc9391f0e254c00c802102ae04944e681171bf638b415d8e508757004c1758329064e0f5c1d382eb06522b2c009832707560de41c88f870fae1f647bf8f81115a0efc36183b0803f004400f80be87af24e44a989f9053609847c389cc874f14d42938ee906e21d2c300872880270bac193813f074a004c472895312be13e41ca87d91f020e9c1df8ff91dd209bc2e3874b070e256448484731b390efe472895b1cda252a1d3c68f0d52195c4ad401385d60ca409f83a501fa05640ab80130d1e1aa437386f315960eac0f88079217a1f5c3ec87db1efe3e043c98851025e044483789d911e6195c4e6401385d60ca409f83a5074e2b2c1d590bd0fae1f643ed8f7f1f021e4c42880fd0a6a14bc29381590a72055c1d88487077e12640f885b300250efe2438159002200640ab8079011e04bc0888dcd1fa612621d8c9d9135e39b447943ab920a28243f089c6874f04fc29a85271ff23ba43a58600874b1c341c58fa0861b0c3479343a39c02364410c8e1c871f1cc431f850486a30d444ff85df13810d462f385dd13750c366db82191d050c1e7398d4503763b3217ec5fd04950bce2fe871885e323f473689ba85db0dd41bb890885d70564008801902ae390c6e142e78d863e2216ec32723110b2e29a85271a8239bc1b78600858b1aa47c34291870e247a141c4c109861adc0888e0c84fb221c3b1842c84df1c2c1b88fa0846b03a47b185048467009c52b420f850209f40504085809a0d5c29282430c9e02120ffca4517062e8c0ff8ba9172a1f842348ad3041e0de411a420f974613cc5c1835f1ffa3fec5ce84f917560e2c5c1820f050507fe13787d70fbe3dfc40281ff175608a63a2822883ff2e0c5d184f9115a1adc11981fe84df0e545c142698d6a46ec117401d8996140a00bc01d002e074a11fc35f1c5508d61bb8bab237a2c52119c4f1172907fe28184cb099e07fc5ce423186f210b2069c2050176034c753422d8ec203aa107c22d22a22d2c1078bab0da608c44438763085a0ddc8ca8637162908c624386d309822e8c27992290d1e3e1c24c86fd02163742116c48712b21bc43758f87041e2eac38684ef098a130403a842b00a5083e389872b0e9907fe5c681eb890e41720dbce6f1dd2076c0db41e98c6218ac01b41e3845a08fc1ac41e1804622e20efd03320b9077635a8f8683b70dbc39284351f6a17cc01b401380261a820e9c0130d4901be009806e83a3004c39c41c18026083a0dec013061906d600986dc8333004c32c417f802617920bcc0130b1505be0098e4682d7004c8a140b980261cea05bc013219d02d600989568143004c7ef409780260b9a048c0130b89021600980a080ef004c85a406780263912030c0130c45017e009914c80b7004c794405380263f02028c013207100de009853a804b004c01240318ada15042cd402989e613e42a54007806206e402880370052164c003805f00a61bf462481b909da016c18f84590b22329202dc1b909da117c7f482691949014e00981b902b20134388835709da1c3c1a5856102f240ac22f8457017243141258ca50cda0a42018c051000e00dc0ac803102f2158401485930dfa00dc018887f1cf21b6c8918e088063001c0cc801300521514003803700a61c3c388815900a200c42b0853b0b1e016c66a8cc509520efa018c0130052001c01b805102b2))) (q (q (ReplayFast.packedGroup 6 0x5340f081e70e1a0e240c441e7930a093c3168291046e282406d81e6846f05640ad84f906f20e4c3eb80db1efe39ac14241e782b2056c1c48c8a837706ec453897d03c2079c0dd8237029a0e1c10681e70376056400880190e9a23341378fa102a7143c0a98c9e84df0db414b4237829a0a1c474898d09f205920f3c1bb03c205344be88a703ce0a1c474816509ee36544b741e7829a46f414b41bb86be0784279814d041a05640088019070e079c3a68237050e0624046850f193e31140dd889911c209bc46e4237872a0d7c27987d91f020b1c11b85dd11362414137c47310a508de3ec8f8105e1079e0a6838703c208343868189072a1f647c084f3058e0d7c1a888fd1d4223ba0f0c1e10a5e08343a6870d0a4e14e40a68389117227c44bb85350312471c3f089b482a706ec1a9414d841a053411b85350a5e18e43a681e10596054c0f3891f1412148c4ff41e7883613cc1af83ff07261a3c3eb8f7f03ce22b435b86fa83cf106c1af83930fb23e041834153846e0534106874d03c20b2c14a81e7072a1f5c3ec8f7f1f0209bc1af861f0d1e054c183ca031d42271a0a9c15311590b2e0a68237131a0ec44be88a712160dfc279843084df247c50487a913fd08de165836d074905368b8814c83130db47d0414d859608340a6898d118a282420d89c709ea0ffc11f868f0b8e09bc09e8f8713c227e42348ffc829b0834165828d02b200440ad801902ae05344538985121623341bf836d12d213d44bb808d08d21bfc03f8ff310521e0c07580e90152095c8238d42829b083420d8307029a27c44e0815d89e2111437f414d88361be43ec8f810fae3dfc1af8307059618ec108814d02ba243c4da889709e622b430f8525047e15cc33d85470c2a2124861415d80220064146808d06da1be43ef880502ba055c27a86d9047e1a3c2e3826f027a0b9437f88d700fe06240ac8157074e1a220c4c28d02ba0cac1c18189046d0c1e165820d1186227480087d70fb21f7c7bf8f81100a22e427c84f30c3e1cc411f85050d1e18242e3846106da09bc09e849d09d604640a48fa085970b2c1d8830712150ec61068984860f0b2c18388a686a7311484b8cd8860f0b2c18388e885970ee4165835305260a3c106862d123e43ac20d8921072613e41d887d70c12381a1dcc2cb06a60a4c147820d0c5a0ddc1c987d71efe0ee448190eb120a13e473583b087730834316837707261f647c082cb06a60a4c14783b9079e39b487589c6879f43ac50443b986ee0e4c3eb8f7f09f21cc430483b10772230a1d8c4f3047e214c2e384610b5e19ba165c20d05950d4e1498749041a0d4c31683b1118628241dcc9c109e211a442943b1841a0a4c1a9862d0e92106c1c987d91f020ec444d8e6d115d0ec6279820d05260d4c316874908360e4c3ec8f81076211a4736885312090ec61498749083613cc1ff868f041a18b41c987d91f021f5c7bf86690cda004400c89c7115a219435b84cf09961bf44c983b1212e37ca1a9c8a7130a23a448583079d5e25a2165c5350a5e149c29c88b913e224548e38eaf136909de3f088d282cb11cc0b2426f82b6055c1b6824a841b004c13788a7071623141ca87d71efe0b2c0d888be83970e1c1f441a382b2055c183410f8382043a0d0c2770979065e24383cf0395048e24383c920ba16b420f8dcd0cea14643718f8681b3068406c827e821f014c7c340478c52121c1c3912301b63df43c48121023a011c145809b10e20a042fa802503460d4c10681c1021e1a3401b83b90931043e0e08e790d9a117c0cb8036808f448c08e81211efa048c06d83870c52121c023828506a6056c105820d004a043c73c86cd0dae117c01b81c1032f0ee45ee410f890e13041e781c10d1a00dc2d383b90dfa043c1954047a1be011a067c0d5019e00940de819683eb16bc145803f83ea00fc0f7431186220c2c1ac41818bce060229ec2891f3d003e1b88728801b003c00681248a770d948b2452589f2216a290c1bd22450bde1ad82f683330c940cc41e3809a078a28ec56b0cc5146601e8238802f003c00b4091869e02421a5c34b0a4914560268c768a1f013464344e586c23b3a0a8c1511a790cde1bd84e484b70cdc12d408b802a022a0ccc381033113161bb91f880df05ac03744bf86b617ba24fc35b1cbd12561b2914a89230d948f442cf809a0b3a048c357012111ee156868c88af1d146a0401f86de007a1f4c70b1d890f7631e823e8597004c1c3889d0f5222e2065c29b0195007e2fc871880271c2c009836f1f42115c00f82ca868b13e46ce401f86e60e1c1c18457003e0f741a283e91215115e3ba801287bb004c3ba801f122a004c1b783dd0045007e009836f0749004e00f80128087010c0134013802609bc1c382930d520dc43d2431786e23fe2009c0110032004c046801302b2055c1378373071605240b88461062e144c36f86f50de63ba218bc8d7119a232c46988e106ba13c418b41df8792077a226c08d0a29106e1bc837712410fd64a3837b12150f7629a852f049e18e4293815b0a72055c4bb91c312a627e401386130e0e24e41ad829b07261f5c3ec87dd1b261f043c1875f03f623dc1ee86470b8e1ca4125868f0de202a41608f3b025a03aa1eec46b13690d161378373083611341a28a0309f20f74137838307ea2562226c97d131a) (ReplayFast.packedGroup 6 0xde41678243133d0d461bc833d01fa27cc1af83910fb61e4c0998111069b00e46e6433d92f20bbe24382c51f0e27cc3478f9312aa097c1d141dd821a0772176c37509ad0ae606e82b905de0bb419a897085db0bb419a89da85db0bb445b83358da606f2176c2ed136e0cd419e917113a90cf641a8825105e3e043b181c9200223d48de8912866b1b4c87c87491d760cd43ef8805106a26f219ad00112210bb614882ed139e275423487490a0e20bc31387632002244a176c29105da3a7c4f542ed852211a42838825105e3e043b190011d3e24748de82ec85e71d2487c42ef85720e641ce8a0b13f613cc4e488c708d2263c14885070fc22814412882f120e20043b1836d087610f480085c7015214f4491416382c639b215cc2b91e821d144e442b983620dc41cc839d1e821d144fd8a0509e2119c7fc85c70876200428542b5804e10b449d425f89e613d44db4127873e0e74281825f10460cd4199878a81bb0374093811702220ad44b58111022e0ad415c84f3138606c445887b313790ae627b82b922c2253215cc26f12610ad627b84f1026e02a48c882b904de249c1c188a109e209bc054919101660ad447142b9815225244548383016623ac15ac24906da050c0828076826f13c409b88a9114a4584450826f86b6097e1cf839d09ae0cec19e8618826f0e641ce84f108d20bca093c0dd026e13dc1cd839f09661d7441381270a0504de06e84f707360e7c25991371029049e278896a81bb09bc4fd88bb069a1d241c5897905e224ec45d83950fb61e4c3eb87bd101e0d441c784e109be134c3ee87830fb220043e087b5073e0e6c4f5837311f204dc09384b7026a1adc8ca8ebb0c12245c1bb81fb1ede097c15a82b901ba1f52093c111024e42fc89180c1122e03941bb80a9155e1cb44f94137826e04cc03c811122460a4c177438f81fa042c1c7437384920dcc07e838f820a04cc088807686e70db41cc839d028626dc054846b08790d4e22990c100cd0d46386839f073612cc25881110d6e42fc8ca80c10c123aec229891709de0ddc245825f00ce07ec12488f8869b43ac011426f84de27cc27d839f07360bc44bc88bb12760de4115842d12aa1f5c3ee83831efe203c3c18e3d09661adc088814b2246030406880d7122e00941a681430152039403f812711b20c9c710434d868e0db419088f9031a3ad2187c74d004509be0d889eb09f60e7c1cd897906f20bc449d835b085a216c3eb8613101e09bc48b422b89f60df4361811704560a6c7084307864a0742179c7e908790bc601388ba85db280473688fe85d71b6c0de42d3810235e2167c0810f3d08de1cc839d06be13d411b42cb8d6e0b0608b84be85230d7c27a823c84ef0ed4359426f89ce12ca121c39907360f242158dcd1e960ed401a423d87320e7423582378bb6383c75042338792130c8d591b1091a123c32a8443011e0edc033422b873e0e6c36184ba82ef12b412e414f80fe04da077c19f064e0e040bb885f050900ae01587c3029e04b409582c101dd083611582ce83e3009c53841e98c1601da0c3c3790e0e07ec1ae818683cf08141a382ab048a14f4022801883b714dc5ff41d1854a1c820e0c4f50dfd00e60cb83c9007106f60cb84870982417401cc3d1000e0934214842b0021004e01c8012837713c437f41b78882108c22f41b5801a418a0d1c23316b906661a68fa283131f7c40287d71efe0de427c84f3071e3eba0a9c5db02a505fe2dd881c82f3156c0b7c5bd0041043e2a0869a8023004408740cf8022033a0b5c0110a41056e00881e882b300440ed4157802206da037c01100dd053600885b0825300440e841238022070205cc011037902de00881b4816b00440cc40a1802205fa04dc01102f1024e008816e811f00440b54085802202e203bc011016d019e00880b480c30044050405f802201da02dc01100cd014e0088060806f004402f40358022016a012c01100a5008600880368033004401240138ee6154411e40118042004c0dc803502ae05640a680110032023437a851280db171c8f74021829a056400981570a6601b40dc80110032068c7798e731d9a3bf40498415081e0f5477680210ee6018c843909480db05340ac801302ae14cc3748035802606e40a68159002200640ab844c80430534777401f8252392a009c14d0246026c1b682eb06520e940108013003e22e445788bf118a229c44f84f108ce0832010c14d0246026c1b6815b02ae090c09e821102b2004400c81e70b5e07c404783d50042387c7438edd1e4600d42a2877880430534091809b06da079c1d282eb064e1c642e3801100420b4c11b806d06e606ec0428188846f0534091809b06da056c0ab83a505d60c9c1948243027a0f5a036c123065201b44e088c31412261449e846909e208361ad885280db048c0a68faf00d9079e0a685350a4e0db417941e186fe223a0ddc2ed07e9048e44c88cd024623841d281e111be0db413b88ca8247078446688d7061e237c1af814d06f213e40dd88cb155e44a4432885311ba1f5c2308f7f0e622264304846f0996233c09188d483c3004c44c41bb829a08fc2e3836d0e31054e27a823e829b05340a9862902b2056c1c38d8a82a70534127820d03c206ec0f3828711be08dc3a68153052209ba0a9c159002200640a9426f8312079a11bc1bb041a)) (q (ReplayFast.packedGroup 6 0x8141b683870f360f040be80530502083c08191dd054e13ac07d402b83222f241858c0f0676304c01591bd0c6e448c8bc8af91b422fe4301808b0bbe02cc6df402b83222f241858c0f067611cc59b833d06da0e543ec87dd0fbe20043c18805106a09245fc819309e244bc26e84db09be13841a8802b16e1064e06080d701a2039c01291ac80570d6c6098377072a1f743af87d90f821f6c3eb870d13ae42fc0888331173e12fc14d849f0f9a063c0c9820104a2032412980dd0c8e19242e585d70ada1b1c33d802b057d0cc605c833106e710ac1134351821a1ac48c884a101520ea421e433d97922cdc0c8830b181e2be45fc85df0166131219dc473067613e42b2433b89e22fe2185cbc9061645c4609433389e2215a185c15d17f10bc68ee8d9f02490bbe5e58b1d0eb62f1a167c15f0acd0b16239846917ed0ade1b182c882ab03747bf837f03f61f34398872f0436055433f8617056e464a15cc6091f09016e02d81e68523017c8ca40858e7e1b2c0424191852208a4533829114d645c40c882b9145906465348a6b03220a4452484d3237a45e450f83bf14810ae6524829122e229a41bb8faf0bb62972148c19114da13e4533428386220a1213bc3790a1238e20c8ca6705060a4415c8a1f058a2924534837914ba13c423387a1032218245168387040a448c06d83e9050a0c2c07a827685730a0c15c82c5845229b215cca49052229a41bc91290fbe20148978a5c852306c4141c28314da29ac524835f22e229a41648a5c850729ac1418a490522097c534418983124002148c0dd14920de427988b50c761e2452e8a2d039a11842318a550b5a1b648008faf10ca151c3eb87dd0b8e10dc2e78f7f0f6238f439885730cf618244198673107a21b4146882b0d922854174818f1a6a07146d7812d027a3852141ca6b143e29241bc8a5d0bce3eba13bc0730249068634786fc8307060c3df81a084bf062437c42438f8a1ef41ba818f246508ae36b86cd004105de10580b8826f17ec39440dd826e22ec09b824313e6009c49d836304ee1c1406e839f073a25e414189cf099a267c4db825f052227ac2d6847d057244244fd84fb06f208ac13787e1085a255447c85c70fae0e0c1b682490ce61e2c0a1828d017605dc46c80b900fe17ac61342b98c1218944fd82b589f6216a141c13712f20bbc13bc13d026e25e409b824313e609dc1bc837713f6245c88a89eb136e0a4445d4277826e09dc4db427d806a052a13bc137048627cc27a810d127609dc2ed89eb0bce23e421687d91f0248a434787c106da171c1b1810b020a03f445d827d139e121c7c9895505360af40af824b069e081c01a807684fb10b43ed8793026e0374266899f22e227ec115825d02ee255435b812f05ba01fc46c4277826e090c4f984f5026e043449d824313e609be13e82c6848704dc1b881b108ae3fe44f5897913f6171c4db816f139e13ec12181050216043449d822b12aa019c1c1814b117602e409e846b0f3a43ec48b4243826e1aa41b88ff912f2115c4fd8379136e05bc4e782430b8e1284396849d076a02a4245826f056a22ea137c4fb06f20e643eb87d91efe2004398843f0c1211840338118848704dc06e84cd133d08f61ec90be846f15542a9800e83d70f442614137826e037411b823d1416133c26589a703d6276a11ec37108ae132c0b789e2846f04dc06e823d099606c427c816f13aa25c41218935232226c40548237116d090e1bc84f9085a1f7c402912f136105be1b88ff90e16121c0de8197049a3f2c366816e847b13e44c383790996276c24391511f2624fc4ae829b00720a0a11bc399073a13c4234843d0fca1412111c121006a009413b41e18bba14ea09bc0dd03c2132c2678137118e22ac0f588b6826f03740f084cb099e13cc09b89a913c6263c243835f1f2625841d1868f093227241d9823d0fc206f40cb8a05120e1b34037413781ba132c267822301ba078426784cb026e45c41218237066a26c209bc4cf099604dc4638469139104de09b91710487268c0f589d4844725940f5897083c3078406e84cb12e222dc0e684691361078606e84cf09f213cc382839f073a07842828823104a20bc3c58f810ec60cec199871b0d1e121c24e810d044613e4279850510463dfc1ce839f0e0a1e2c19d83ab0e5d088e497842d12c9078609b848708c2088c23488ab03c22302111c487137a26540f0c5ad07920b342618419008207760a28889006904de23384731161049e0fd81e081bb037415c8243024e1c1c279813709f20e7c1ce861906761b0435b81dd09e622a428188290ffa121c1cc839b044641744b241dd89e60e7c1ce870709f218641998503104a3e0438d882f0ec60cec360851b0a2e1444137871510d61a6a09bc4f309f204dc49a826f12e104de27c89b109e6140c4178763232202a409b871512e1049e06e812713b6090c15c89b106e213e41cc839d09e206c416789d4824f0ae412184f903ba261c4e184f1024d077615c8243058a0bc41bc80fd0e160cf424381dd126210b43eb87db1efe1e4c45681330d6e044412684c908560f44012433d89e213e409342f18572090c4b581b109e20dc427c8399073a25fc167c46709fe20944008d530875090e15c80dd0486273a0d3c1a70041090e4bc833d01fa0d44178893b11761c2c24384ef06b6) (q (ReplayFast.packedGroup 6 0x171c1a28bfb067a2e841c18325054a078e0f182de867b13c47bc87d90fbe2004402912f09ba0d42177c191005608a4177433b9aa6191a191c165058a30445b784f906b63fec2788bf685a30c8c0b982a505a239c2198cb7306622d8a19bcc11173a3de43ef880503762fda198c4f10e3d0bbe17784f117750b4604c82d10f92081c0818018861708a401542f78c1a172c32342cda1a222320b2c37902c90afe0e28226854f13cc28288131cd90a060b9918703e5056e0ad919484ab11cc90642518d36079643381e481bb03741ed415181ba0542125c0dd0ba5091606e8756844f03743e841f781ba20ca0f2c0dd0f9d073e06e8750838b03743a941c183f612520b8c0811ee902fe1d780bf208a426a047c45d08b618cc1e6842902460094448402b832200ac0478bc5181607043c4817083832f14605835f18120e543ec8f81236d023e0158c0b03222ccc0e08bc5011e05c657a87e117e9010e7c08705058e010c80b408f978a009c5b6835f06ee0e343ed87930fba1e0c3ec8f810f821f5c1b6824917ea13d41ff871d0d1e171c8b88c0d02e211842328be30b5a023c07e8105038a0d3c1c18b9b05360cdc15e86b702be1bf4122828d06550716124806700ee07141a091f50599023e250849d07661224245806f011e019c319417186da064c0e78079010201fc5f18ab108fa0a347858171027a04b470c41cf86da009c5b680eb0152050c07e812f0222052c1a7838304962e6c0af883e8383302c5e2835f06ee0e343ec8f81237103ee1af8377071a1f643828aaf0bba07ec58b804389b21392015c02b0322010c07d81c108c211a423781cf09e6036c314811908ba2f6422d83cd085607945fd86d90d1e009424e41e58e56089a0e7c19103ee45c406e8191042211bc234846109e62cac5fd89ad17b20ddc80084f90db23ebc3eb868f0b8e17442f18f7f0e621cbc2d686090c2e1adc33d86730f9e20cc37e828f10ce206c41e81cf03ca1a6c36487770536061c09c813b187a324c03e815083ef45c406e846909e62cac5fd89ad06ee400427c86d91f5e1f5c2a38f7f0e621cbc30b86150dc219ec42441c1832207dc0e042278c5244245fd41f789e6215c3f0917117f507060e0835f09e61e24429911515f507061af84f322e207044298afa83830db41af819109e61c144298b3917f60ddc80083ff1ff63ebc3eb87d90fba1f7c34784dd09c2151c2e788010f06201428384cf17ce09240c9847d0b5a0d445b98691038207a61c1814b038b0cc405c84ed06ae089a0e0c0dd16e60ddc4ef8ba105361f340e086b70d8e1bf42b6832b051a3c320e0c4bf05ee04ac12880c881f70644162802b008603ec0c881c10fc22fda0e0c4f303c103ee0218191005603ec0e081e906be13cc0e241e9a37a2baa0e0c35f09e607040fb835f22c63a820e0c35f237a45e457b8acf1f060dd41ee872681f70d7c27980fb038207160fb825f17f507065fb81c503222bac59584f306ee0ffc7d785d50b92037480087dd0f060db4386872b135a2d8c12481930d2242fc0888331172212fc0e0849e838b2fdc595819109e60ddc80083ff0fba1f7c3478783100a20d42678aeb06d20e2c5ec91210492458408681e9032613a407b848909420d041d9815b08bd03ee1af84f301f607140fbc8531821071627985db04be08fc0b2c377167103ee06e819109e61cac386816513a62cd457b80fb06ee40041b68b6f07fe3ebc3eb87dd0d261a442e787c50f0609240c990bf02220cc40ff84bf05360bd40e0c1950d8d05961af84f30bb63e1411f860906ee0dd48ca86d5162103ee1af84f3166a0ddc8008ffb0fb2137440083508087064401584f3008603ec3c48bbb15ba11a473685e70166220c4428803100a13f422040fb89e62f1c23980fb15ba05940e485dd09ba220c4018e95177503ee5e391bd1ed603ec5a8836305922eea07dd1bd17963dac06984732246036c1c38bbb09e614144128f81040a0db42ed82c90e2e0cb43478ff30c120a1403982f102520d5402682e4808700ac0c884f3163a010c5e382ef08e603ec5a8836303822b7414981c90bba220c7c287b70ebe1824248864b232a36840af81610b261b4436a81f71529070607d8b51032200ac279804305de2c741b68bbb06c62f1c2398ea10e4e21ec44186090f8a1e0c8ca81930d6e1b5485f8b7f022205f61bd8f8881f72c740218bc7005603ec0fd81c911061edc6f2884681f7064401584f300860bbc1c58b1d178e11cc56e8bbb0bb603ec26e8249232245840f480a916fe0444220837b0ffe201c40088030f8a1e1c42c888321c6191c75082571d3103ee0158043178e064423984f305de0e2c56e8bbb0bb61414412882910023e043af87170c8e1a3c3048da1002e464405480bb017a110400c806700ee108c03a845e808745c458e802b0322010c7578bba808703745e5837f1ed618ec4b684f30e0a2b741b68bbb038211a441188251052209c7f98f7f0f823e043c187b10f26185430b872f00862d441b1871d0e36178434883db0f9e20cc3ac881b107a1b2414d80fb015202c40a180fd057a404403f818f029e0714267882a81f7037407380eb0186031412a807d0f9a04e43ab404397960dfc56e8bbb038213cc2348ff30c1220a43c180fb00fe2a5414680790102010c16b8bb081f7379407540538512) (ReplayFast.packedGroup 6 0x3abc5e9415d82ba2942111c035023a2864515835d0fa507f60b1817903120d840c5871f149a2ed40e6c0b302e1062e0fd8bd5035a29420b1c16316b106265e1871f177d061e5c1871f170d05fe27c82a682f32b8438f8ae482c71c7c5aa415786ba21f20a4c35f02c504760a48e9f02ae00d40bc81b1023a170c0b44179836205720b4c16913d1055e0a481b102923a7c01a815709e205e40dd81cd10ae20bc1f68ad482f33a7c23884f102f20d743f080b322523fec5a18bad0fae1f643ee84dd09be13840fd87b510021e0c21e87cd043644d40b8829b002505e674f803503161f7c4028507099e2ba401cc039069a11f411181451111055e01a847102ae301c5798b9916621c14279835f0e2a07ec7fd87d709c21f3414d915116d5055e0e68af1172e2cbc42b84d9030e454414d8b68829300d400881890e160a4c78b847f1cde3ba41b883c905aa1aac34f815702f205fc2df852b029207f41ac4189806a00440c487b90526170c11e8f1702ba14a423f811d13d218241e486b7218e131c0a28860831300d400887b908e20a4c6608f1708fe0f2434181891cde3ba41b882d50d561a9c0bc81571eb2218427785bf02920c2a0c4c6031e560624278833703a21f8442b8c1a866f13c419b88530f420d7c581861315810cde58285db160d06260c491290fae1f647bf8f81066e05a44564337980a0724603418995de2bcc578818915790c565308a650c2628aa181cabb01662c6a11ecacd170a2df47578b0c84670c0c511418b9ef22b5a0aecbd7164a2b947578bc2808b062c02480450e5900ee01d823281332a4c54d8eaf14f900460b780390022057419a874c802300e411e80390132004432d845f062a10ac21484c3024201a2181c71514350a0627c82810e61004601c8011047b05146e640118072026422c845d206610ac214862109860484008409988fe1d34369833d028a08f2034c1970021016e102805a807b05cc89c803d03de01a40e980bb066d00f601e809906050cce388877a83530f248fd903306650226044802480b706a41ac82ad0356016a0fec145061607f4264433d88ba116486384290b0e40da19dc419083e01042f5433988e6300a19bc173238a3e62199c5c10c710c2e2758ea906b1029e00c80bd014d0bbe27984f1165d0b16239846915590b0e1fe83f11acd0afe1ba8377144d0ac62e3836722750a1e2398344839708140e541dd8792057623e85ad02ba0ed420c415d88fa0f240ee815c826f0dbc3538136850711cc2348bbe806b454401a42818f420472081c10300cd09de194828084ab0134772423b86f204761bf87ae806b09240de834d06da04740908147028a00d416180510176410a119c03d0e59078e0f1800e83db0c9c0f640bd817602f20dbc2ab07d1064e2b9835f0c3e0b1c1d0867b095d05a635b81bc82cf063c17a416580a20dca0aec47d046505660b08faa820f073c41d40f382720a740c3407b80f606c401540ed8f6a0d6c1bb81fb1a7e3dba05ec0bd0031039e2ec8169043d03360b38169057d02ae1d4843e812f02ac1c483710e1606bc3a28ee91cde1a7c35382d50136025c7f580f30562041c39640ab8e8a10d40ac872501361b4439e407b81da06440b28af5181205746068255178a06440138b6d06c20e543ee875f0f061f6440087b517ea02cc2ef843f226a05c407380eb098a02ac10f86470c96154403d80cd0c1e1df42cf415d832603b60db830b0322059401582c501da2bdc608833317ed03b616283710e1605741ae81d117f613e41bc827722522cac3eb87dd0fbe448c06d8d4122263fe41c38f7f0ebe20142e388ad0e6220d432586b70c12133c2c98bd90dfa08ec1e680ed0c8a0d64300820b0aba0094250423b862a05fc7e5860082bb2bac0ae8afa83a30d7423984f10166177c11d912f09ba110440387630f76074211dc35d104a20bc3da876303a306b419c9128836f0644015830b02ca2b747b58bc7179608ec0db8b510e160dc41b081d116fe2eec1c384730bbe06ec41288290f6a1d7c06d9123035a191c0fc8609050507465dd829b06fa0d84383847309e202cc2ef81bb1b8a208c0fc87c505dd06de01583710e161aac11785c7036e0c9473882a503a230bc1058128836f06442398b7f06fa217430480db22462b7401581911776022c27880b303761cb4412810310020d040db423b978e2f2c2398b1d068a171c7379113001d06b605985df044105960d68191004e00ac0b28c0904aa0cc411d41ad805605940c881ad06620b1411dc205070e0fa438580db224603d409291f50d0a0ac4039800f0d1609ec14284ef050e08ec224832b014506b61c3820506de1c2c11783c10bf617cc0108387040a036c89180a1035a0bc2198c0d3049205aa191c07f02690bbe1c3837d0a52182406d912310ea0a120f1c5fb0be600820b2c02b06de06440b28bc518122ccc0138b6d06ee10b43ee875f04aa078c60686130675078e0b281938322008c3a2802a82cb0c2c177819100560b141b78165066e0c8c1c18325054a1aac0f1822e82cb05940c8819316720574595419380560dbc0c8833d06620d6c1c987d70fb21f743ef8f7f10021e0c3af88050f5220d45fd84cf09e244bc5f384dd0d523fe40c985c70bf617cc323843b0c120ea45ee849908be12241e58020867b00ac1b786ab045e))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec16891230416047c094822a80a30134008800509e2001c03d84cb1ed6014423481bb104620947bf8f8110a204741528383064a0da405080b5013102863ad8188809b0044002800700f6132c7b5804d0e1602e423481bb104620944148f7f0f6a1e0c4288371017602cc89a80bd01422e0c5a28a89070e177c1b0852d044218240fc912306b228443f340a1800e01ec05c8469037620a43c191350166209440087b51046203c26584f10702033c0cf832701b6448c08883170b8e110421184e3096a12cc35b83bd01de0abc22c80a108fe1a9c16e40d58166177c325821f048203aa067c0b308d20a5c5418a9906c2177c0d6852d1ed207e474e40bd88d244d405984f101d6091c03c80bd019e0c9c069c1871619033e14984f1019e2c8458c85df0b66450410f40cf82c607f40fd83610b66450410d40bd94fa1d6c54c40bb86e206ec4118f7f10a2209c3c9880f08d21c2c27884cb15c22b340bc83831576036c8918111064629dc0488053833e0c9c07782af00a602842e386a7001d02e638584f1099628745268a3508ce177c6ce8abf09fe28a451d8823104a0e1c1b8880f0f6a1f0402e8a0f01b6448c088805301231adc36780f9096a12047fc82d51f960242029c05301dd013627884cb00a211a40dd82a7009a08f4412882917a62b8c55f836101321ed43c185df226a2e140d683870a5a2a6c0fc80db0c12067c1424051943a293412a8a4e802301449138010816b191461780b50f5a0b8416f822303a500460288011000e01ec00281bb10463dfc42888251f02458408e4051800e01ec00880051ed606c40dd88231efe21444148783104a3e0423484cb023a013402880a70172207c16c40b9899606ec4118f7f10a220947c0811d014e209c3c98a7700fe0c2a053c3270516067c0fa80cf0a9205dc68f405180a202662348303164605a455d4051899601440dd88231efe21444128f81023a20a43c187b508d218ec2788a130d721afc05380b3103e02641b081fb1306073419385af0442091c23e824b1e6d029e26584f106fe1a8c30a8a130d7e1ae435b81bb10463dfc42888251f02047441487fd0f0611a44738ae314ee0d8c014871b0bc21a3c16e81cf15b220ec0408031017101460dd88290f0611a4278913515760874571404d958a207c5ab4011800a001c03d8f6b09e2132c28188251f0206c4104400589e2001c03d84cb1ed60db4002801108d206ec4118f7f10a2029c0268b83030e2c34102838701b6448c1e080510c1202847f9832d059204dc5c24051840a0a147e2817b00e613b4178404d86da0c9415287c923e20e0c8f980371fc6369c039811b017a014473883e9009a0bf2053c00700f63dac26584f1000a00440dd88231efe21444128f8108d208d45c18b45030e37bc5868b85040a0e1c06d912301a60fa400680f500321a14039800f050a171c029c6090a5900462788a4d08ce13fc4118f7f10a202ea002c00700f6014c23481bb104620a47bf878310a2004400291910d6202a4075807f15120ca42d7828d00790016008836d064a0a943e491f1070647cc01b8005023e046c0288e7109da05140534011800e01ec02981bb10463dfc4288775099608d45c28b450f1206ec4128f8109e20d8c38d8691005217842e7894510521ff43c188231efe11a4586823b0502053c30b8a89039e16bc146883b0022147423e8b7b010202e6201843901d5014e27884cb01aa28d40298a2906fe1b0435b86c314760c9415283831b4e1f2408f811b0172019c0b240d5957e02ee11a8a3a80b70a24102838306da14f41a580bb00b60d6413d80d503cd08d612481e9028a035c0688067004a3812115c6ab060d05761c18325054a47c41b391f3006e369c088807f026203f40ae421d829e1e9a0dec1170645065e3618810829f140c4128f8106c61c6c036c4ff104e1e4c41487b100fe053c11a82bb04ae070a02ec36102c2006c10e80a9067e0afa01ac3250d5647c43d680370172369a008c823104a3dfc7c0873100da1c72003c16f006a004430181bd032e0ccc034805d0456048c0269173000d088e10582228617139c09a42ef832e048a173c19f03e50b6689a8a9a8413082452742d1870240b215fcea50e590a9e1538ae1056e2b12023c02502850046023801084ab119c40f425387521072123c4cf0cbe05c20c9c1b1180d05a6278816880230044090c00700d30d341268333024210ac0344011866a00442308039032605141a640a780a2029a119c36d05a1088e16c8254812f1d1c04b41df86fa077a107c03500f5077e08b82e683a30e1c10741a986ee0dd45874193a3f606a42c381de82ff094c3b7415d8d6238ca08ecb851cda2b32008c16f0946057401a823305de0744008811d05d205fc111837909f21e8422785051026064a111cb310fc22b0a0bfca19145605fc519411d823a0afc51984f9044507461778b2f14622b040e88857168245c45a1423385d6004412384f3006a05740b7811d04661f643ef8f81100a0b1c28284f9144a179c532423382ae08ca123c15d006a05bc008824705d60472123ca750936091c429401180221ee20aec16f0b86057458d8b23006a28a455d830302d30a9c73685e709ba1e5a0aec16f0b8600d419a815d06fe05a20e6cbc1149e2b8c0e68bb6847b2f5c38f8bd28313170c0bc8189149a) (ReplayFast.packedGroup 6 0x300c1bc87ec80530014036802909e6064a036c1b1000e001401484f317f2132c26a84d3178201b45b49161172e01de4288117032d01b61bc8007000a2fe4265823106b62afc3eb87db0fbe216c5cb8f7f0f26201430483830e5e141c53186b708c2076c2d68235071e02fc0a18347069201dc06d814500d901de753808e80db0e0c18d8321064e363c19d405b8f1e0c8a014c1b1000a001c014806d00b62fea036c029000a001c036807b09961c24361886522c22e5a036c379000a00c400e882f0ec608c47f08b688063001c03d4029800a2f0c0148005000e01ec00e88231efe21448b08b7c80530014003807b169e00744118f7f10a22df411a8adb1782132c1b180290ba200744128f810e36291c4b388231efe2144413879310521ec4018824f014e2a4c0b0807f0646070c0e381150ae2067406e403189960d8c01485d1003a20947c0871b0d22151c52389670706209c3c988290f621ed441184f90c762c6c1bf8a130d461adc35f81cf071e20ec03b80a90432050c1a3806d152600c42d783271d7a3a447ea8ef480db01fc03681c708de166203bc1fb0e0e086c0aa82bb18c9014609186f6800b13c400380050fbe201400e807a800b0e54002401d89ee007200bc6b105c500461bb842c800b00142788007013e11a4008807b09ee132c2808823104a209c3e2880f1f021e4c1149171002e093c06d863722463aec8bc81110d6e047425c81bd077a117423f83d51ffe0bea00bc6030526005c7368bd30bbe3c6a00bcae315c2176c78d4011800a08a4278809f041e132c23484f70a02209c3c988290ebe1e0c0029171237a08d49178011002e2e145e98117037a2a6c0b9832900a2182432486470b26171c0f9807901d604c405480fd22a501468ca8e350dc6014200bc005013e083c27b84cb09e211a42808823101e209c3c99171046a001c008882510020e2c00b86090c6218ac05581ff037a2a6403b8329010a1abc04940ab88d202aa03bc36d237a48bc1c581ff022e06f454c8173065201dc006922b00ce47d413b81f3027a16cc23f87f080ef23ec72a40178716465471a8da10d6e1ba437180170172176c05d806700ee04448fa8341096a1174271847f04a610ea05dc109054502e60ff8117096a1204890401186da46f4278820f099611a427b8501104e1e4c414875f104a3e0441187c5105e0e2c38680bb0d6e4654304824906a642fc088801113062c8c5c28bd3037a1b1435e82f70f021924323907b0a7e041a008c0b904d607fc5aa837b05361af41b182f5026a04cc1c7871b0e3a01f407f81430d26173c0088150817713c4265846909ee140441187c501762c8c5c280b516ad02ee27884cb08d213dc28088290ebe20947c088230f8a02e405d80bd04d62d5205cc0b9164102f627884cb08d213dc28088290ebe20947c08823101e1f1405d8929168a2d5408b85db0c220bdc25a87170c96120c2a081e5021d02ee27b82b7016a07fa05ccdef161102d608b817c8157176c296409f813e00140038191045213c427b84cb0a0620947c08208813f00142788007046a027c03d8a3b09ee132c08b85031046209441488270f8a3e043af879322e229342338229149e176c7508717065a0cbc347810d05c6283c09a82f5037e192a050c37b02cd027e11a800509e2001c0c884f70996140c41188250f8a3e0451d8a35013e0dec8de8a28813f045c7c486b7045243e452787491bde293204cc74504250016002800709e201ec02dc4f7099611142814035854a0e0c1f4820706ce47cc01a404d8d560284117403d82321272009c5e104a10016278800700f63dac265800514a211a4280882510521ed44008783007a2f5402d80990566013457280b3226a177c21f821f048e004a026c4f100f6132c7b58a5108d2140441387930d5601345c381bd153a0ca41344099800e01ec7b58005007a016c5ea84f1099629442348501104e1e4c414875f0f06209440087b516b2026411a8ae5016644d42ef836101ce091c220864b0a5a062c212856b0b3e21a430d409986e22e1c08b81331ff21aa407e85c70e5a128405480aa80b72f5427884cb14a211a428088270f2620947c08bd7103e37bc2ed8ae516b21c5c347804d170e06f454e805182e60ca48ae404d854a0c940ae8dd9153900f60d884f1000e01ec2658f6b000a29442348501104e1e4c4128f8117ae207c572804d007a01445c3403d822e06f454e83290b5e0a3489c803d00f21a3c098871701fa0ac2028c36d054a0c941c1815d23e647c454e823313da1c3c0d3404d9ed6132c2348bd7103e2b941b684f10a02209c3c988251f022d641b1871d0e36171c347804d040a0a241a5805b170e045c099838701fa09cc1ac404d89e2132c7b584690a0220947c083630e3a173c38d881f15ca0db4413879310461f14417898b164a08d45c3811705360dec17a81350266065402a807d01fa03fc06e8143048a004605484270402030c04f4005800e01ec2658f6b09e20014008804d05660144385836b013211a40dd8823104a20a47bf880f0f6a20043c1875f10a21aac00785c7016a02e45c18acd0c9602cc89a8441087e087c89184e30f460c3205cc6ab001e0dac38580a0816b034c050ce71064a16fc7e791c481330dac38580071ed601ec2788a1d149a119c2ef8d9d09fe28a44118f7f10a2)) (q (ReplayFast.packedGroup 6 0x6541bf81271aa6066a09cc2290312440c03d84fb0706052c108826b004e01141b8870b040e0d84111831106b203e413d8299032a19441bf8127027204ec65d8c730336031435c86bf0b9a0332021c37703f6010c0ab42d385a20f846bf42d1816e039c1fb83df1ae9039e1fd83f901cd02de05b869907fa0f9c7ae42cf8e861bac3a0423b86f23b020f8c21302f608ec55f81f08337184c42e80df004e066c1b08206859b00ec2d142c9830a05ec7578180858b0a941048abf02fd0b0e14081a70bb6097a048c6fd08f216ac048409f832a063c1224005800a027a049c00501250afe002830e834700140d14217800a085a011c00500450aee0028ec6856f00146d942b3800a3b5a158c0051f6d0abe0028950854f00144f742a5800a290a151c005145d0a260028b3c850f001423b4285800a27da141c00513cd0a060028a6e84ef001460a4273800a2ffa135c005149509a600289b284bf001452f4255800a1342129c005162509460028b48849f00145c94247800a2e2a122c005170109060028ba4847b00145d3423b800a2bd2119c00517c508c60028bc4845f0014604422b800a302a111c00512e908860028bce843f00145de421d800a2eca10cc00517990856002893684270014564420f800a2d92104c0051471081e0028b52840700145ba41fd800a2dda0fcc00516f107d60028a2083e3001456841ef800a2bfa0f3c00515d907960028ade83b7001457e41d3800a2a1a0e7c005150107360028a7a8393001454741c7800a2a5a0e2c005156906fe0028ab6837b001455541bb800a2aca0dbc005142d06ce0028aa28353001423a41a7800a29c20cec0051659065e0028b3a832b001458f4193800a2ff20c5c00517d506260028bd0830f001460b4185800a30020c0c005183105fe0028a7282fb001459f417b800a2c020bcc00517d105de0028bec82eb00145ed4173800a295a0b4c00516b9059e0028b2682cb001457340b981723e1a010c70f0e2200820b1c00515a21b0c57a40b986660bba055c00515be2f3c5de8eaf163d003605580b902c600341f78f5482c70fec399415d800a2b7c0d98b5282b7001410a41558d9e11ea02fc00515be2f34389830f177a180c0598ea108d63e0c0c088830b260ea43db8ebb1102055437182cf00bd055605985df043d053e00281f0804f00140134141800a2e4c7578ad0826f00140118a4a826701fc0b08d32816b1adc05a41318c5244fa094c6070eca050a050c6b71f11016e02d80a082071b0c081411d8912008208dc3850641043e4288397072904267d881d70839040e166885081a7055c82b80d281eb3b6489140e787c63d7a01fc1ef007e05d2069c35d1a41033e252878a817b1b3c46d404380861f62055c0b9015502ee1a39124817302e4161800c81730fac1fb83f91ad502de6bd869907ca35c2055c2db1af1027e543829b151d024e59f8ba7031e2ada014c029004102462d28020810b0304038402f83f6055c82b802e80ef3e5c216404586e23a2c022406d82c23a02029c379030901361c28eac806f05fc7664035884a18342e582030b7100c636a80b680530e040cf8327006e0aba00ec5a70bee19da00bc1c50d7e1ae4113400d9ea63d941f98d7a800f08141c081b6800b00a402681af00520014003802b099600345318bc10f6645c4601400d8052001c015800500a600d4279801d104a20bc7c087630e2a00348b88030801b00140148053009a001c01584cb006a13cc00e88270f2620bc3b18715148e06f4549832906d205cc0368283002e42fc00a800d245600648fa807303e616cc23f82d3175d005e54980170212040a036d115245e27b201ac4cb09ee2e5c01a8b7c809b00a4114800700f6132c27b8053005200140268b4716d22d3c279835f05d9013603d84cb09ee01b408b807706b60dd41ca84d70fae1f7c26a880f100a12d402680798d6e0bca03bc07b099613dc5e085c3148e0d8c00e8823104a209c4078f810f261c6c3c081330d1e2ebc07e84a1093a0ecc2408489096a1adc0ad406d972e2df451f84f306c61ecc26b8b95222a06a2029c029045200a400280070056345c026882f0ec60e5468b804d104a3e045e0823500610136265801d0a0e13cc19c849a80632efc0e48ada805300c4002800717f62f0c0148c0509961ecc5324035888a0502018c02900620014003807b099600d45ca8b7d0f6628fa01ac4cb09f20df4361807709aa1b02018c02900da1c2c1b88031006a0132018c02900da001401883830996014c03c80850f6628da042c4cb09f208c41ad87db0fbe1ecc42d8793100a0c5430490ff0d5211841c780db007901e61c184cb06e22d9c11887d70fb21f6c3ef8f7f0f6a1e4c40288ad21fe1aa47fc86b708da29842e38235071e0b741628aef0e5a02a400d405389960dc427c8005177e01e426a8ff9148e171c14182870a0e2c6c4118827101e1e4c8918e6900a501e60028a47177e00744118f7f0f522c6c14188270f26203c1c184cb06e21c2c27c80db224608d402981110121014e1c180db2246014c0888323152501b60028029000e01b42798c0317f2132c2e187b3093501b60028029000e00ac00e88231efe214403681ff172e097c5be406d800a0074417876300da0e545e0406d800a007426588251f0201b40e4825f046a2b6a036c4f9177e) (ReplayFast.packedGroup 6 0x49407b86f1093903ce0eb8305031a04c40118191022205fc08182a481bb075c182818d02220374079841f01fe0c1403981010626384a080c1d701e6107c06e8305031a0444194824702d2127c10e40ff8466091c081817681e70c140ea8ed881bb075c18283d5016e07540da40cd82260a7407f84850ed903161ba826a81730d7c1b281e481571c4c013826b054a0d7c1ba838d0fae3dfc8b8817f01372144034802a80c3087c1ad820e806f13ec01b403b807606c4003403b848208840a781fd00c200ea046c0b904e501860038abf03021d2416590f8807701a4115403780d20642003c281000e07fc01b803b00461d14030403b843200ec0ed82770fc2064a01dc03b032e00dc00381ff007208bc55f91bd030d00ee01b800703fe018410c803b0072084401b835b000e07fc1ba829b050608bc08b828100220b0424f87d90fb61f7c35e86c5031e1f043c9809904ee0db40c984f504de0e8c2a385cf01ba1d6404680fd01fe04040a181510152080421380c30e9d023615e8279025d01860c38abf007208ba01dc03b030e001c0ff8037157e016601c807a8077064c10c81db029208a413b4037824e080a003c0371abe086401d8197024e080c00887d70f7a1f641bb80370706001c13b804d0e0a1b54304825b046a076c1498ca11edd00ee1408023006e1d140554037830e1c1c1c181270406001c10c835b06f210b43eb87d91efe00ec0cb803900f613ec42d8e3d0d6e016418c8299006e08d41494037994200da02cc18704320de40938203050210b43eb8f7f0076065c01c807b09f638f435c835b10b6185c30a87bd057e001c141818d046a076c149804503f603cc739825901860314066403b807e001c093818704320a0415f820306b60de421687d71efe1f743d883710e16008c27d885b1c7a182435b802f031a06ac0cf81bb059a01fc0e18d45042e099c88982ad03c500be1c1831d063205140cc400780d2016414082bf00461bc400783710432061c19381bb064a080c03f835b0dd61c2c03d84fb10b61824896802f00760814124800700c20bfa01dc297042e21146968e2d007608e2017c281043201641938325057e008c378800f0b8e065c11a802f03b5016610c8281004e080c1ad8059004642fc06086d5064e1bd402681bb063e01fc1ca811b01761f643ee829905561f043c180e50152050c07e810b057a0184684815f026d00be10b802e80b30a04013830506020c240888023070a1d1419386f50de206ec03f83950fb621e43c98323025e03f47c384a10056016426682cf02f2047c1d983b5011a026c09bc26d0a25049e013828082433bbc2558e4a81f3086401481e5237a086401481e5049208641358027040e448c0a2802903ca062403481e90462039e55f8244816f02dc16880e705a635ca076c50d1cf9034e78f863f1e41006e06981a7003646f415f40d380d2088413b81b9034e006c14a807f057e009c1ca87dd04e61e0c05c846b018203ac85f80a9046a3b6419586de803707bc11081b90036069a05cc07f01720e543eb87dd0f060394034807b01a602cc0f740d38f120a2411a8241022e090a05cc27708d6032200dc01b04e502ae8bc82be807f01a403d403d80d201ec3a4802703fa0d6c0dc82a7030213ec55f885b047609042b986b9064e029c1448615007a19b43328ef51dee14fc083851c807b009c0fe8181157e0904053828906f20c9c01e85c70cce3bc411a802703fa0d6c1c887d70f7a07bc01f81fb098a063406f8258807b009c0fe835b03022afc12080a7051202ac14681ef007a09ca055c6730c121894052c2b5030100f61bb81fd085a1f743c180b302e2062c3ec87b51daa06e4034807b06b60a9c3a4818100da00f402984fb0c2e090411d83270d72092c6658dbd01da04f4711403d83020d7442d84fb03ba01ea00dc35d0166084401387e103fa07141ca816100fe1f643ee80d30f6a1f043c182890036086c3ea913501ca0aec19f868f08c2030415e80fd0c5200f200fcef3003e385a042c085032a0dfc0c4408586f20ddc0be406980d202e202fc36d1dbd00e602f803880d3121c0858105027a019c034827d085609d4753406982160414033813d090e0d3c0a38ea703d6009201cc06900720482034c26b02de069c8a88209090e01a47c9825f05861c3415b807189ea09ba036c7070e0a060202fc33502de0afa014c63b04d6009c1038029048a017c15f8189157e05bc03d405f84d6009c1038361042218ec09b82b100be04dc1358745042202aa01fc03f1ded00a6108863b04d600a415f9179015500a61358027040e084431d8045045206240148071010a0a4c0ca861300da071c1938ef8810b084409b912301b6082c0b5803b010a09fc14b832701de1ba4173408584c6067c1828c4d038d01c601483710e160e0c1ac80712246036c188819880e30dc41c1870b06b20a64014822903121c1c1358027040e0d84108863b052606540fd861306fe32d40428138805308a40c4870706e21c2c1c1826b004e081c1b082110c1200a406080db014a06541ac81fb06fe049c14c84e100e100a6135863b0422009c1b8870b070604ec14b829304ca0c9c317863501f200a411b86a70df904ee1148189220601ec27d860904d608440138045027204ec105827102d600ec0f681c702ba3eaa09dc60906e2))) (q (q (ReplayFast.packedGroup 6 0x1e4c01991710c7600ec1af85ad007e08f4127825d09ea014e35b81a10db100fe02981f90126127a002c32b006e001c002806900f600fc235820f043e093c08781170582061424f86b7031e3aec0ce403f865600dc002807f00d201ec01f847f00ae35142068ed902423bca02bc03700fe0a5c02b8295072a04ec89191bd0fb602a408882bf0f2603ca01fcef11ab203d414a4005800e071c0e981bd039200141ca835b06ea1f5c0a981c500c60a5c14a803f237a06fa01fc261007d018e7bf81c706ea00dc0038ca3194201a414f807b039e358406281be80af03e414a40558ce602ac0034041822e00ce07b8081026900b6298809d23e500660838594801b088404681c4801705840004009885a0e341af81fc800701641284001800234b40018e2d025639ea001ce730006003473b800b1cfa39ec25486ed1d09000e0068e77001639f40eb8e630afa000469680571cf6000c73a80090201003673d80011a5a000c73a8101001639f4205804f025a380409e8d970866038c0008d2d1cf6000c73a8101001639f4205804f005a04c40a6880a8007002c73e80011a5a39ec2ab800310ee0062001c003000234b40058e7d0822013c73d80e31b2e04f400c4003801639f42038e770822003473980dd1cc615f400180011a5a015c08d4003800234b402b87f50ff6417c3b58087000605140638dce801b002c73e80011a5a39ec00684071cee39cc3768e851f7212a4032400d800234b40418036801700046968e7b001639d40068033078e401a019c0011a5a39ec07385930372144c0848e72801b164c000800d1a5a39ec073841d0ad6051a005c0011a5a39ec0058497003304b4700400b9d061504739800b1cee01d40008d2d1cf6039c202859301ba398c28980550ae2165441d884110622064885812d05d238047ee84a30249002e0008d2d1cf6039c2c980570ade04b47008e730096002c0ab8594801703c40dc851300e60c1483383130032082c0e8400980ca047a000c0410002102473b84151cfa15bc00580631cf5000673a800b008239ec0198d97001239dc000806380c601963fb88190249018e005810d0081000602080631cea00cc6cb8009083239dc2be8e6303b2400c0a4884b00010026031804100120f24000400980ca01042078e7d029e0022032c06b2195002673d81b9001100ce73a800b00c6013c0208e7b006610cc0928817024d002e0058e2d00c6128c0a280008017010473d84ab1cee103c73e84091cea150c73988452156398c2b880630946013c000845501da019400581391b2e20ec86588310372045c3c640639ce6010420b8e7d082639d42068e77016a06e40ea8e6300c641d205ac041081a39dc05a84171cfa15bc2098e751cf601ec08687f31f661f8c70085191b9902d673d84a3095602d473d84a90956056474240b59db238b2020ce7b008239dc0778e7d1d0e1bd4739404181a6013c22385151cf6010473a80ff1cfa09341a1404180820eec28f80b481a739ec06980e11cea42b473e4159861238b20abc16d1075053e2b584551d0105367d98126829315d42be8e81063e398a0a3c44b1d0105060008d1a827708b41ca408787aa021a09cc3d50b3104de1ea859c82630f54143412787aa0eb2092c3d504a9047e1ea83c482370f541e1410d87aa4052081c3d5035100e6200803882030fcc01c40ff87e200e2041c083007103ee232803881ef133401c40ef87ca00e2073c3fd007103861fb803881ab11ac06a407786b601da010c0210299034e1f58038818b06c407b401b80360712011c023006d02060408038816f050412940ab9e22034c78886410c863c92051c0a3015606946c6400d801a108401c40b580d6111c12683d28157038406f8d18812f107c05b803880bb081c11880e7031101660138037806e45840348191054a031402c805d034e025c35b826b06be0e4487c87d90e923e0400387ef04bd025e01b86b1021a46441528117018a016402e81a706d209ac1af839107161f5c3e282f9053219f41728329041a1cd202cc17f00b2001c02e81a7015600da02cc2a50c76025c3eb8f7f10a2016204bc05d034e09ac38a82a480bb0a9402e817f007e21444498763072a09aa02ec1af006f00dc02e8069032208d4162405d806e0db4135820908ae069c02e82a300221f5c3ec87c51f02097c6f780071d3e1d2468b819121f202d4152405da37a00de135820906b6025c0bf837907221f647c087c10f6a01a40c884fb04761adc42d8609058a00dc0fa80fb04be39b40d383711ff2171c0a2805d01de06da07dd123006d025e01b80fb012e069a07dc0fb000e07d413581e109ea097a07dd115006f07d41358209054603fc00380fb034e09ac0ab87d71efe001c01b822902fd00de01b8e3881ff09ac15181b1034e052412f4039843a03fc0bb8039048e043c0348232807305cc01c81b1031608d40b287e102e900e60d18173004e03fc0bb8379085a1f5c7bf8007057e00e403d84fb1ac21cbc39881670d6e182419880db01de05940228297036602540ac40ff82021d2400380ff048e0dd43a2818b02a605d2080c0ff048e05cc0d180231d3e43e4165807a81ff345c0d18007072a1f647c080ff031637bc0ba40ff82e603de3a2802281e71dfc39640dd80d20c1406e8e0922d2037488383051c1221fc07980731fba) (ReplayFast.packedGroup 6 0x1c1ca87dd0f061f647c087d71efe003c034807b0016044408b80110fde005c39680a9002a4754871400b800e0e54034807b00061f6c3c987d71efe003c019800d0022002c16086b7232a18ac3188123094212741d9811c801b001400383950fb211ac034807b000603343ee875f0f061f5c0078019057e1cb4054878501d601f4009800d021e05f2009c00708d63dfc034807b1ac200d406180130479006600383950fb23e043f78003003208a41444019800e0e543ec800103723e043f7846b00d201ec3ed879300661f743af87d7006a08a412082a705821adc35e86c5232a182432386490bae0062009c2c1093e1af412b81510bae191a001c007004e0e543ec8f810fae3dfc034807b000a000c10787ef045207f2007c013001e42fc082810b00cd003e0098027000a000407e806900f60afc02e8713072a1f5c3ec87dd0fb63dfc3e0875f0f26000c00a810f022e0b0406586bd0d8a1a3c00785c7006606e4003801b0c9611ac0c2401b8a8240ec2ca4015800a001c11e8d6122460032009c0010372009c00280fd00d201ec0038111215203c41a08015057e01741b88ff9056e0e542e387d70fb21f743ed8f7f0f821d7c3c98033025e16cc03e841f083a1184323864b002615ac108800300360a6414d81cb047a094c27d90fa80370d6c03b82bd0a9e20847ec85948007000c42881f8802b08a40028069027e0e2c0138015005a03c41a090a90222000403d8007003600cc3c887931f021f6c1ca8207044237bc10f401b8e1a16cc20f841d209a0ecc2248290802b001403480150e1a009c012807301e20d048548111000201ec0038009072a1f6c3c980330b66107c20e8eb3209a07cc2248da0802f0014120401386e21c2c249904d1ff23f2c77d4011800a093a006c253000b001400080bd0daa013419380310c561ab4048400b833a35840c24005802202140058235000a06c41758013030207bc144822b04e60d7427d83930fae1f747bf878300021cc401b800d016613142e3803d0c1219bc230847d010203aa009c037001608d4013801304261f841074013801600440428001064e06e40028235001a0bac03d80b9036201b41c1842d0fba1f6c3c18793002605ec0f38cbf09ea1adc36c868f05ba03ec0408033234a03a2009c42d0fb61e4c3eb8f7f0fb218ec3f0819d030a09a402184fb197e1cc42f185d10d6e1afc35c81f7101620f428e8ef519963cfc3368f6f1e6e0a64081831b022200ca008c005014e0002006c5af0001002e11a81e5000a06c41108001006e029c0ca8eaf043d00160038001064e00dc02c82eb00f6002c07c8e03033e0e540ad87d70fb21f747bf87b50f061d7c002817b01aa0612005c007000200dc15f802322260164175807b0706021411a800902b60a4c02283930fb61e4c005814b022200cc2d9904f05b9002e0a28001064e08d406b80d10526009400f400980520792002c4fb06f232fc39886b70c1200ba000c05900d200dc004807f00f600141c18001040e083c005800708d604ec059821306da005a005c2150362345c0fe81f909ea0d7c1bc825d0d721afc15a86d9047e16dc0094001801200140068001046a0a5c0f381830015000601b8005070601ec004800d043e06c41398d17030a018427d885b0df21f743c187db0f2600443d8825d0d6e01fc11a81e702c2070c0c68001012a03dc0198133022202ec094400188fa060c027800101be0a3c06d81408023182410f807f0276039423080c10296116c088842b011e00ca006c00900f6001400881b100b6345c01b801b08c203ec024800d00a60304304803e809300dc0d8805b0036018c1ca87dd0f061f647c080fb0b5a118468b807f09ea1f8491492410e3a015c34780e50b8e1824060805500ca16b408c863303d20554037805f0092012c2b34065851e02fc3ce808e80c7088411a81e502ba0a8202dc35b06c6088200dc1b100360e543ed879300fe032406081b11a2e016c304838302960444019847d007f116c215808e8037088401f85e70035016e029803f0bce006c02bc2b5046a05ea029c0a5044100fe27a871d1106221c3c18763226a0e5400dc23503c90046004807b000a00dc003846b00220afc00d804d0bb613d41b182b8802300dc003846b07060dc400880230e8a0dc40038085002e06540c4861309f6354c42e4017806e01fc1ca80c902761f6c06080a90f26050c07e91a310c5004601b800708d601fc07c839502761f6c0548793028603f42738862801301ec0028383006e071c0e981bd06b600240038023072a1f5c3ec8f7f0f6a3e043f781c50e8a06fc6b084fb039e216c06d83310c12073414b85970359002600481b1038900260de81c7000a00dc3f08235039900160028009038e074c0e483950fae1f14034807b03be0b0403c81be801301a4002807b006e0cac00487892246036c02b8ed901161b7c336864c801300dc0298011065600fc004847d040e09140ca80f70536016a008c07f0c7600ec0888115022e044c891824504a20abc127825309ea00443ec87dd22e23e043c1823d058e03ac12e85e10b9e02b4058801680a718ec01d832b006e118402b803f022e091412784f501f645c411e85ad00a6097202bc7892246036c76c808b014500fe01b807f065634d4004809f1db634e2004c63b00761c4c15980090fb6)) (q (ReplayFast.packedGroup 4 0x11a007c00322e2001415b81b100d200ac31d803b1fc21f5c7bf800f10a20b240be400f800618ec00280b70075002e001863b000a00ec013800906be45c415b81b100d200ac2d7828d1fc21f5c7bf800b022e094411e82b50c1219c400685c700e1002e001863b00760adc7f087db0f261f5c7bf828d006611f400e800b001b093c42881848017000c7f087db0f2600cc23e85af09ea002c30e862102460144010842b08a2224404480968017000c33882d70b8e00cc15487908013000c0d880690056001412291710312081c14d81df0d021f2c30487950012079414682d70081002600181b100d200ac8b88189000a091410381df0f961e543e387b505361a04304863b0076045c01982d7043e0a2c0e08194800f000c8b880030c760ba401d820706be06c40fc90bd0fae3dfc04d4003804e01a400380030012001402e809900d201ec0018005048a045c013805d01f206541bd8207000e016c110821f1bde366c43d86090f8a02848ca4003872a1f647c0800300160034002800f000e005c6f7824e801f008c3a6806900f6473c160400d8016000c1ad8007072a1f64400800f004601a403d83710e5a00040548229001a043c8898ff9094206142e383a9015d00361c38005072a1f5c7bf806900f6005411e8145056a18247e2808a8017) (q (ReplayFast.packedGroup 3 0x1c013842d0fb61e4c3ec8f810fae1f147bf80030362016c3a4806d0b5e06e431d80690056003c087811700820a1424f8f8908fa15ec35e800d09ea39b413783a303e2151c2e7828d03ee20f409b8caf1e1a3c6421784a7019d003e034842d0fb61e4c3ee87fd0fb23e043eb8f7f0372000c31d82af047a0ad427d860904761afc35c800d09ea1f8413781630b8e16dc146805508c211f404080f70066003c2a3871a801f089c0fb87f9107a08942cd8038800f009c00280068017009c004800500061d24034805c800f001c1284009800a009c00180690012002c007862901b60e1c14591230bd203642fa808b0692) (ReplayFast.packedGroup 1 0x1b8001000600243a4800b000e001415b4007800618ec00380050075001e002800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32336 : (runProg 6 (evenMask 217) (s32336,get4 s32336 0) p32336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [12] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h64 h72 h76 h78 h79 h80 h96 h102 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1056 29),Z4715,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1843,(R (R Z5810 u102 102) u112 112),Z1843,Z1843⟩,⟨(R Z2783 u102 102),(R Z7203 u24 24),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u12 Z159 12),Z3876,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1198,(R Z5335 u112 112),Z1198,Z1198⟩,⟨Z2083,Z6388,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z7508 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z473 12),Z4356,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1389,(R Z5502 u112 112),Z1389,Z1389⟩,⟨(R Z2457 u16 16),(R (R Z6652 u64 64) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7643 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z929,(R Z4540 u96 96),Z929,Z929⟩,⟨(R u93 Z1590 93),(R (R Z5658 u96 96) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),(R (R Z4808 u72 72) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),Z5942,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2819 103),(R (R Z7241 u28 28) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3999 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z5376,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z6449 u24 24) u28 28),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7524 u108 108),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4418,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R Z5538 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2507 113),(R Z6752 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3195,(R Z7674 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z968,Z4574,Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5697,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2653 u60 60),(R Z6952 u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z4843 u72 72),Z1140,Z1140⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2846,(R Z7320 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z300,(R Z4035 u72 72),Z300,Z300⟩,⟨(R Z1330 u28 28),Z5429,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6492 u24 24) u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3017,(R Z7548 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4464,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1480 29),Z5582,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u111 111),(R Z7725 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z1005,(R Z4614 u102 102),Z1005,Z1005⟩,⟨(R Z1787 u39 39),(R (R Z5723 u96 96) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R (R Z4872 u72 72) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2030,(R Z6188 u24 24),Z2030,Z2030⟩,⟨Z2877,(R Z7396 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z360,Z4310,Z360,Z360⟩,⟨Z1356,(R Z5460 u96 96),Z1356,Z1356⟩,⟨(R u45 Z2305 45),Z6548,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7582 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z894,Z4511,Z894,Z894⟩,⟨(R u29 Z1505 29),Z5616,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R Z6837 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3337,(R (R Z7781 u64 64) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z1029,Z4690,Z1029,Z1029⟩,⟨Z1824,(R Z5760 u102 102),Z1824,Z1824⟩,⟨Z2751,Z7092,Z2751,Z2751⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5853 u112 112),Z1848,Z1848⟩,⟨Z2787,Z7207,Z2787,Z2787⟩⟩,⟨⟨Z177,Z3880,Z177,Z177⟩,⟨Z1231,(R Z5352 u96 96),Z1231,Z1231⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6404 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7512 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4374,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1396,(R Z5510 u96 96),Z1396,Z1396⟩,⟨(R (R Z2461 u16 16) u64 64),Z6684,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7659 u24 24) u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z933,(R Z4548 u96 96),Z933,Z933⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R Z4815 u72 72) u96 96),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5968,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2823 103),(R Z7286 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z247,(R (R Z4007 u72 72) u96 96),Z247,Z247⟩,⟨(R u93 Z1287 93),Z5381,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R Z6460 u24 24),Z2197,Z2197⟩,⟨(R u124 (R u106 Z2984 106) 124),Z7529,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4425 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u124 Z1454 124),Z5550,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3209 u110 110),(R Z7680 u24 24),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z979,Z4587,Z979,Z979⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨(R u124 Z2668 124),Z6957,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R (R Z4853 u72 72) u96 96),Z1145,Z1145⟩,⟨(R u103 Z2006 103),(R Z6053 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7331 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4048 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,(R Z5438 u112 112),Z1341,Z1341⟩,⟨(R Z2241 u111 111),(R (R Z6508 u28 28) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3023 u60 60),Z7559,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4471 u96 96),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1486 93),(R Z5593 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2528 49),(R Z6820 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3295 124),(R (R Z7732 u28 28) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1016,(R Z4619 u102 102),Z1016,Z1016⟩,⟨(R u103 Z1796 103),(R Z5741 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2736,Z7039,Z2736,Z2736⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R Z4890 u72 72),Z1180,Z1180⟩,⟨Z2045,(R Z6248 u24 24),Z2045,Z2045⟩,⟨Z2884,Z7492,Z2884,Z2884⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4326 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z6576 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3083 124),Z7625,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z901,(R (R Z4518 u96 96) u102 102),Z901,Z901⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5623 u102 102),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2575,(R Z6841 u108 108),Z2575,Z2575⟩,⟨Z3357,Z7810,Z3357,Z3357⟩⟩,⟨⟨Z1034,(R Z4694 u112 112),Z1034,Z1034⟩,⟨Z1828,(R Z5779 u112 112),Z1828,Z1828⟩,⟨Z2756,(R Z7110 u24 24),Z2756,Z2756⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z4789 u72 72),Z1095,Z1095⟩,⟨Z1856,Z5859,Z1856,Z1856⟩,⟨Z2794,(R Z7214 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R Z190 u72 72),Z3885,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1250 u72 72),(R Z5363 u96 96),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u106 Z2170 106),(R Z6424 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2953,(R Z7516 u28 28),Z2953,Z2953⟩⟩,⟨⟨Z512,(R Z4387 u102 102),Z512,Z512⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨(R u49 Z2493 49),(R Z6700 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7663 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z945,(R Z4552 u96 96),Z945,Z945⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5674 u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6905 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R Z4824 u72 72),Z1132,Z1132⟩,⟨Z1936,(R Z5984 u24 24),Z1936,Z1936⟩,⟨(R u103 Z2830 103),Z7310,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z260,(R (R Z4015 u72 72) u102 102),Z260,Z260⟩,⟨Z1304,(R Z5403 u112 112),Z1304,Z1304⟩,⟨Z2210,(R Z6472 u24 24),Z2210,Z2210⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7539 u108 108),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4435 u102 102),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1470 29),(R Z5558 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R (R Z7687 u24 24) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z984,(R Z4599 u102 102),Z984,Z984⟩,⟨(R Z1736 u42 42),(R Z5711 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,(R (R Z6971 u24 24) u28 28),Z2673,Z2673⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R (R Z4858 u72 72) u96 96),Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z6116,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2869,(R Z7340 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4275,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1345,(R Z5449 u112 112),Z1345,Z1345⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6520 u28 28),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3030 124),(R Z7570 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4493 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5602 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),(R Z6824 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z7741 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1021,(R Z4676 u112 112),Z1021,Z1021⟩,⟨(R u103 Z1809 103),(R (R Z5746 u96 96) u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2743,(R Z7084 u28 28),Z2743,Z2743⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R (R Z4896 u72 72) u112 112),Z1187,Z1187⟩,⟨Z2049,Z6352,Z2049,Z2049⟩,⟨Z2888,Z7496,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z434 65),(R Z4336 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1378,(R Z5479 u102 102),Z1378,Z1378⟩,⟨(R u45 Z2331 45),(R Z6600 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3091 124),(R (R Z7635 u24 24) u28 28),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z908,(R Z4531 u96 96),Z908,Z908⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5641,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1038,(R Z4702 u112 112),Z1038,Z1038⟩,⟨Z1832,Z5785,Z1832,Z1832⟩,⟨Z2764,(R (R Z7127 u28 28) u64 64),Z2764,Z2764⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z4799 u72 72),Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R Z5868 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2810 u39 39),(R Z7230 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3986 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z5369 u96 96),Z1254,Z1254⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6436,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z7520 u28 28),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4404 u112 112),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1408,(R Z5532 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2499 49),(R Z6720 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3180 u64 64),(R (R Z7667 u24 24) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z959,Z4565,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2649 u60 60),(R Z6948 u28 28),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,(R (R Z4833 u72 72) u112 112),Z1136,Z1136⟩,⟨Z1943,Z6000,Z1943,Z1943⟩,⟨Z2835,Z7314,Z2835,Z2835⟩⟩,⟨⟨Z270,(R (R Z4030 u72 72) u112 112),Z270,Z270⟩,⟨Z1317,Z5413,Z1317,Z1317⟩,⟨Z2214,(R Z6484 u24 24),Z2214,Z2214⟩,⟨Z3011,Z7544,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4450 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),Z5576,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2519 113),(R Z6807 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3246,(R (R Z7711 u28 28) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z989,(R (R Z4604 u102 102) u112 112),Z989,Z989⟩,⟨(R u106 Z1758 106),(R Z5716 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2705,(R (R Z6981 u24 24) u64 64),Z2705,Z2705⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),(R Z4864 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6148,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2873,(R Z7380 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u103 Z345 103),(R Z4295 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,(R Z5454 u96 96),Z1350,Z1350⟩,⟨(R u45 Z2301 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3034 124),(R Z7575 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5607 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2552 113),(R Z6831 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,Z7761,Z3328,Z3328⟩⟩,⟨⟨Z1025,Z4686,Z1025,Z1025⟩,⟨Z1820,(R Z5755 u102 102),Z1820,Z1820⟩,⟨Z2747,(R Z7088 u108 108),Z2747,Z2747⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1193,Z5317,Z1193,Z1193⟩,⟨(R Z2053 u39 39),(R Z6360 u28 28),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2893,(R Z7504 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z452 65),(R Z4351 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1383 u28 28),Z5497,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2385 45),Z6620,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3100 124),(R (R Z7639 u24 24) u28 28),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z923,(R (R Z4535 u96 96) u112 112),Z923,Z923⟩,⟨(R u29 Z1557 29),(R Z5646 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),(R Z6856 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3384⟩,⟨⟨Z1042,(R Z4706 u112 112),Z1042,Z1042⟩,⟨Z1836,(R Z5805 u102 102),Z1836,Z1836⟩,⟨Z2775,Z7174,Z2775,Z2775⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1057 29),Z4718,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1844,(R Z5812 u102 102),Z1844,Z1844⟩,⟨(R Z2784 u102 102),(R Z7204 u28 28),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z1199,(R Z5341 u96 96),Z1199,Z1199⟩,⟨(R u45 Z2095 45),Z6392,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),(R Z7509 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z491 78),Z4362,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1391,Z5504,Z1391,Z1391⟩,⟨(R (R Z2458 u16 16) u64 64),Z6660,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3105,(R Z7646 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z930,(R Z4545 u96 96),Z930,Z930⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5659 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2604 113),(R Z6873 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),(R Z4811 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,Z5946,Z1871,Z1871⟩,⟨Z2820,(R Z7242 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z227 65),(R Z4002 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R Z5377 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,(R (R Z6451 u24 24) u28 28),Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z7525,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4419,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1441,(R Z5540 u96 96),Z1441,Z1441⟩,⟨(R u113 Z2508 113),Z6766,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3206,(R (R Z7677 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z969,Z4575,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5698 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2654 u60 60),Z6953,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R (R Z4844 u72 72) u112 112),Z1142,Z1142⟩,⟨Z1949,Z6024,Z1949,Z1949⟩,⟨Z2852,(R Z7321 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z303,(R Z4042 u72 72),Z303,Z303⟩,⟨Z1335,Z5430,Z1335,Z1335⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6496 u28 28),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3018,(R Z7550 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4466,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1483 29),Z5586,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),(R Z6817 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3263 u111 111),(R (R Z7726 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4615 u102 102),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1788 u39 39),(R (R Z5724 u96 96) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7009 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,(R (R Z4874 u72 72) u102 102),Z1175,Z1175⟩,⟨Z2041,(R Z6192 u28 28),Z2041,Z2041⟩,⟨Z2879,(R Z7489 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z366,Z4319,Z366,Z366⟩,⟨Z1357,(R Z5462 u96 96),Z1357,Z1357⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),(R Z7583 u28 28),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z896,Z4512,Z896,Z896⟩,⟨(R u29 Z1507 29),(R Z5619 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,Z7789,Z3339,Z3339⟩⟩,⟨⟨Z1030,Z4691,Z1030,Z1030⟩,⟨Z1825,(R Z5774 u112 112),Z1825,Z1825⟩,⟨Z2752,Z7093,Z2752,Z2752⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R Z5855 u112 112),Z1850,Z1850⟩,⟨Z2789,(R Z7208 u108 108),Z2789,Z2789⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1234,Z5353,Z1234,Z1234⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6405 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2939 113),(R Z7513 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4378 u96 96),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1400,(R Z5516 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2490 49),(R Z6685 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7660 u24 24) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z934,(R Z4549 u96 96),Z934,Z934⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5667 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2614 113),(R Z6889 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z4817 u72 72) u102 102),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5976,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2827 103),Z7307,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z250,(R Z4011 u72 72),Z250,Z250⟩,⟨(R u93 Z1292 93),(R (R Z5385 u102 102) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6464 u24 24),Z2198,Z2198⟩,⟨(R u124 Z2985 124),Z7531,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4426 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5553 u102 102),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2512 113),(R Z6778 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R Z7681 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨(R Z1733 u42 42),Z5704,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u124 Z2669 124),(R Z6958 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1146,Z1146⟩,⟨(R u103 Z2009 103),(R Z6056 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7332 u24 24) u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4254,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R u12 Z2249 12),(R Z6509 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3026 124),(R Z7560 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4478 u102 102),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1488 93),Z5594,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z6821 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3301 124),(R Z7734 u108 108),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1017,(R Z4620 u102 102),Z1017,Z1017⟩,⟨(R u103 Z1797 103),(R Z5742 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2737,Z7054,Z2737,Z2737⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3850,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R Z4892 u72 72),Z1181,Z1181⟩,⟨Z2046,(R Z6252 u28 28),Z2046,Z2046⟩,⟨Z2885,Z7493,Z2885,Z2885⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4327 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1374,(R Z5475 u102 102),Z1374,Z1374⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3085 124),(R Z7626 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z905,(R (R Z4519 u96 96) u102 102),Z905,Z905⟩,⟨(R u93 Z1533 93),(R Z5624 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3359,(R Z7825 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z1035,(R Z4695 u112 112),Z1035,Z1035⟩,⟨Z1829,(R Z5781 u112 112),Z1829,Z1829⟩,⟨Z2757,(R Z7114 u24 24),Z2757,Z2757⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z4790 u72 72) u102 102),Z1101,Z1101⟩,⟨Z1857,Z5862,Z1857,Z1857⟩,⟨Z2796,(R Z7215 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R Z191 u76 76),Z3886,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z5364 u96 96) u102 102),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u106 Z2171 106),Z6425,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2964,(R Z7517 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z516 12),Z4399,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1404,(R Z5527 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2495 49),(R Z6708 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,(R Z7664 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z953,(R Z4554 u102 102),Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5675 u102 102) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2628,Z6918,Z2628,Z2628⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R Z4825 u72 72),Z1133,Z1133⟩,⟨Z1937,(R Z5988 u28 28),Z1937,Z1937⟩,⟨Z2831,Z7311,Z2831,Z2831⟩⟩,⟨⟨Z263,(R (R Z4016 u72 72) u102 102),Z263,Z263⟩,⟨Z1307,(R Z5408 u112 112),Z1307,Z1307⟩,⟨Z2211,(R Z6476 u24 24),Z2211,Z2211⟩,⟨Z2990,Z7540,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4446,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1471 29),(R Z5572 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),(R Z6799 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R (R Z7696 u28 28) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z985,(R (R Z4601 u102 102) u112 112),Z985,Z985⟩,⟨(R u106 Z1752 106),(R (R Z5712 u96 96) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2674 124),(R Z6974 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,(R (R Z4859 u72 72) u102 102),Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z6120,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2870,(R (R Z7342 u24 24) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u103 Z342 103),(R Z4278 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z5450,Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R Z6524 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3031 124),(R (R Z7571 u24 24) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4494 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),(R Z6826 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩,⟨⟨Z1022,Z4677,Z1022,Z1022⟩,⟨Z1815,(R Z5748 u96 96),Z1815,Z1815⟩,⟨Z2744,Z7085,Z2744,Z2744⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R (R Z4897 u72 72) u112 112),Z1190,Z1190⟩,⟨Z2050,(R Z6353 u24 24),Z2050,Z2050⟩,⟨Z2889,(R (R Z7501 u24 24) u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R Z5480 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R Z6604 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3093 124),(R (R (R Z7636 u24 24) u28 28) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z920,(R Z4532 u96 96),Z920,Z920⟩,⟨Z1553,Z5642,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R Z6849 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3375,Z7844,Z3375,Z3375⟩⟩,⟨⟨Z1039,(R Z4703 u112 112),Z1039,Z1039⟩,⟨Z1833,Z5788,Z1833,Z1833⟩,⟨Z2769,(R Z7145 u108 108),Z2769,Z2769⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),(R Z4801 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),Z5871,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2813 u39 39),(R (R Z7231 u24 24) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3990 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),(R Z5371 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6440,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7521 u28 28) u64 64),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4406,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R (R Z5533 u96 96) u102 102),Z1409,Z1409⟩,⟨(R u49 Z2502 49),Z6734,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3181 u64 64),(R (R Z7668 u24 24) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z960,Z4567,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5693 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2650 u60 60),Z6949,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R Z4838 u72 72) u96 96),Z1137,Z1137⟩,⟨Z1945,(R Z6004 u108 108),Z1945,Z1945⟩,⟨Z2840,Z7315,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4031 u72 72) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,(R Z5420 u96 96),Z1327,Z1327⟩,⟨Z2215,(R Z6485 u24 24),Z2215,Z2215⟩,⟨Z3012,(R Z7545 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4451 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1475 29),(R Z5577 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2521 113),Z6809,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3258 u111 111),(R (R Z7714 u28 28) u108 108),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z992,(R Z4606 u102 102),Z992,Z992⟩,⟨(R Z1761 u102 102),(R (R Z5719 u96 96) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2708 113),(R Z6984 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R Z4866 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6168 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2874,(R (R Z7382 u64 64) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4296 u112 112),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1353,(R (R Z5455 u96 96) u102 102),Z1353,Z1353⟩,⟨(R u45 Z2302 45),Z6536,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3035 124),(R Z7576 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5611,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),(R (R Z6832 u28 28) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3331,(R Z7769 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z1026,Z4687,Z1026,Z1026⟩,⟨Z1821,(R (R Z5756 u102 102) u112 112),Z1821,Z1821⟩,⟨Z2748,Z7089,Z2748,Z2748⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3873,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1195,(R Z5322 u112 112),Z1195,Z1195⟩,⟨(R Z2055 u39 39),Z6368,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7505 u24 24) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4352 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1384 u28 28),Z5498,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2394 45),(R Z6628 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7640 u24 24) u28 28),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z924,(R (R Z4536 u96 96) u112 112),Z924,Z924⟩,⟨(R u29 Z1564 29),(R Z5653 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),Z6857,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3385⟩,⟨⟨(R u29 Z1044 29),(R Z4707 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5806 u102 102),Z1837,Z1837⟩,⟨Z2778,(R Z7176 u24 24),Z2778,Z2778⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4719,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5813 u102 102),Z1845,Z1845⟩,⟨(R Z2785 u102 102),Z7205,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u12 Z161 12),Z3878,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1200,Z5342,Z1200,Z1200⟩,⟨(R u45 Z2096 45),Z6396,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2928 113),(R Z7510 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4366,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1394,Z5505,Z1394,Z1394⟩,⟨(R (R Z2459 u16 16) u64 64),Z6668,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7651 u24 24) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z931,(R Z4546 u96 96),Z931,Z931⟩,⟨(R u93 Z1592 93),(R Z5661 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),Z6876,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R Z4812 u72 72),Z1122,Z1122⟩,⟨(R u45 Z1879 45),Z5960,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2821 103),(R (R Z7247 u28 28) u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4003 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5378,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,(R (R Z6452 u24 24) u28 28),Z2192,Z2192⟩,⟨Z2979,Z7526,Z2979,Z2979⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1443 124),(R Z5541 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2509 113),(R Z6767 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u110 110),(R Z7678 u24 24),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z970,Z4582,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5700 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2663 124),Z6955,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R Z4845 u72 72),Z1143,Z1143⟩,⟨Z1950,(R Z6028 u64 64),Z1950,Z1950⟩,⟨(R (R Z2862 u24 24) u64 64),Z7323,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z306,(R Z4046 u72 72),Z306,Z306⟩,⟨Z1336,(R Z5432 u96 96),Z1336,Z1336⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6500 u28 28),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3019,(R (R Z7551 u64 64) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4469 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1484 93),(R Z5587 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),(R (R Z6818 u24 24) u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3291 124),(R (R Z7729 u28 28) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4616 u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1789,(R (R Z5738 u96 96) u112 112),Z1789,Z1789⟩,⟨Z2731,Z7029,Z2731,Z2731⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1178,(R (R Z4875 u72 72) u102 102),Z1178,Z1178⟩,⟨Z2043,(R Z6205 u108 108),Z2043,Z2043⟩,⟨Z2880,(R Z7490 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4322,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,(R Z5463 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2310 45),(R Z6568 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3080 124),(R Z7584 u28 28),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z897,(R Z4515 u96 96),Z897,Z897⟩,⟨(R u29 Z1509 29),(R (R Z5620 u102 102) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3351,(R Z7797 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z1032,Z4692,Z1032,Z1032⟩,⟨Z1826,Z5775,Z1826,Z1826⟩,⟨Z2753,(R Z7094 u64 64),Z2753,Z2753⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5856 u112 112),Z1851,Z1851⟩,⟨Z2791,Z7209,Z2791,Z2791⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3883,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1240,Z5357,Z1240,Z1240⟩,⟨(R u109 Z2121 109),(R Z6408 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R Z7514 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4380 u96 96),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1401,(R Z5521 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2491 49),(R Z6688 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7661 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R Z4550 u96 96),Z936,Z936⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5668,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2615 113),(R Z6890 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z4820 u72 72),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5980,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z7308 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z251,(R Z4012 u72 72),Z251,Z251⟩,⟨(R u93 Z1293 93),(R Z5386 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R (R Z6468 u24 24) u108 108),Z2199,Z2199⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7532 u108 108),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4428 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1468 29),(R (R Z5554 u102 102) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),(R Z6794 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3233 u64 64),(R (R Z7684 u24 24) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z981,(R Z4597 u102 102),Z981,Z981⟩,⟨(R Z1734 u42 42),Z5707,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2671 124),(R Z6959 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R (R Z4855 u72 72) u96 96),Z1147,Z1147⟩,⟨(R u103 Z2010 103),(R Z6057 u28 28),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2867,(R (R Z7336 u24 24) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4270 u96 96),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1343,(R Z5443 u96 96),Z1343,Z1343⟩,⟨(R u12 Z2251 12),(R Z6512 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3028 124),(R (R Z7567 u24 24) u28 28),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z830,(R Z4479 u102 102),Z830,Z830⟩,⟨(R u93 Z1489 93),(R Z5598 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7735,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1019,(R Z4674 u112 112),Z1019,Z1019⟩,⟨(R u103 Z1798 103),(R (R Z5743 u96 96) u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2738,Z7082,Z2738,Z2738⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3852,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,(R Z4893 u72 72),Z1183,Z1183⟩,⟨Z2047,Z6272,Z2047,Z2047⟩,⟨Z2886,(R Z7494 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),(R Z4328 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z5476 u102 102) u112 112),Z1375,Z1375⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3087 124),(R (R Z7633 u24 24) u28 28),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z906,(R Z4529 u96 96),Z906,Z906⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5638 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2577 49),Z6846,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3368,(R (R Z7826 u64 64) u108 108),Z3368,Z3368⟩⟩,⟨⟨Z1036,(R Z4696 u112 112),Z1036,Z1036⟩,⟨Z1830,(R Z5782 u112 112),Z1830,Z1830⟩,⟨Z2759,(R (R Z7117 u24 24) u64 64),Z2759,Z2759⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z4793 u72 72),Z1102,Z1102⟩,⟨Z1860,(R Z5864 u112 112),Z1860,Z1860⟩,⟨Z2802,Z7221,Z2802,Z2802⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3935,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5367 u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u106 Z2172 106),Z6428,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z7518 u28 28),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4402 u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1406,Z5528,Z1406,Z1406⟩,⟨(R u49 Z2496 49),(R Z6712 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3175,(R Z7665 u24 24),Z3175,Z3175⟩⟩,⟨⟨Z954,(R Z4555 u102 102),Z954,Z954⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5676 u102 102),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2635,Z6946,Z2635,Z2635⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R (R Z4827 u72 72) u96 96),Z1134,Z1134⟩,⟨Z1938,Z5992,Z1938,Z1938⟩,⟨(R u103 Z2832 103),Z7312,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4025 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1315,(R Z5410 u112 112),Z1315,Z1315⟩,⟨Z2212,(R Z6477 u24 24),Z2212,Z2212⟩,⟨(R u106 Z2991 106),Z7542,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4447,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1472 29),Z5573,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),(R Z6805 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,(R (R Z7704 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z986,(R (R Z4602 u102 102) u112 112),Z986,Z986⟩,⟨(R u106 Z1753 106),(R Z5713 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2677,(R Z6978 u24 24),Z2677,Z2677⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,(R Z4862 u72 72),Z1164,Z1164⟩,⟨(R u103 Z2022 103),(R Z6124 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2871,(R Z7345 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z4290,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1348,Z5452,Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R Z6528 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3032 124),(R Z7572 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4495 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5604 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R Z6827 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,(R Z7748 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z1023,Z4679,Z1023,Z1023⟩,⟨Z1818,(R Z5749 u96 96),Z1818,Z1818⟩,⟨Z2745,Z7086,Z2745,Z2745⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R Z4903 u72 72),Z1191,Z1191⟩,⟨(R Z2051 u39 39),(R Z6355 u24 24),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2891,(R Z7502 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u28 28),(R Z5494 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2337 45),Z6608,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3096 124),(R (R Z7637 u24 24) u28 28),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z921,(R (R Z4533 u96 96) u112 112),Z921,Z921⟩,⟨(R u29 Z1554 29),(R Z5643 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3380,Z7846,Z3380,Z3380⟩⟩,⟨⟨Z1040,(R Z4704 u112 112),Z1040,Z1040⟩,⟨Z1834,(R (R Z5802 u102 102) u112 112),Z1834,Z1834⟩,⟨Z2771,Z7165,Z2771,Z2771⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z4802 u72 72) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5906 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2816 103),(R Z7233 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3994 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1260 29),(R Z5372 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6444,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R (R Z2972 u42 42) u60 60),Z7522,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4407,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5536 u96 96),Z1410,Z1410⟩,⟨(R u49 Z2505 49),(R Z6736 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z962,Z4568,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,Z6950,Z2651,Z2651⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R Z4839 u72 72),Z1138,Z1138⟩,⟨Z1946,Z6005,Z1946,Z1946⟩,⟨Z2841,Z7316,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4032 u72 72) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1328 u28 28),(R Z5422 u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2230,(R Z6488 u24 24),Z2230,Z2230⟩,⟨Z3015,(R Z7546 u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4462,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1476 29),(R Z5579 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2522,Z6810,Z2522,Z2522⟩,⟨Z3259,(R (R (R Z7717 u28 28) u64 64) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z993,(R Z4607 u102 102),Z993,Z993⟩,⟨Z1765,(R (R (R Z5720 u96 96) u102 102) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z6986 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),(R (R Z4870 u72 72) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6180,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2875,(R Z7387 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z354,Z4298,Z354,Z354⟩,⟨Z1354,(R Z5458 u96 96),Z1354,Z1354⟩,⟨(R u45 Z2303 45),Z6540,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,(R (R Z7577 u24 24) u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4507,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5612 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R Z6833 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨Z1027,Z4688,Z1027,Z1027⟩,⟨Z1822,(R Z5757 u102 102),Z1822,Z1822⟩,⟨Z2749,Z7090,Z2749,Z2749⟩,Z3617⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3874,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1196,(R Z5329 u96 96),Z1196,Z1196⟩,⟨(R u103 Z2062 103),Z6372,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u49 Z2902 49),(R Z7506 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨(R Z1385 u28 28),(R Z5499 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2446,(R Z6632 u108 108),Z2446,Z2446⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7641 u24 24) u28 28),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z926,(R Z4538 u96 96),Z926,Z926⟩,⟨(R u29 Z1566 29),(R (R Z5654 u96 96) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),(R Z6862 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3390⟩,⟨⟨(R u29 Z1050 29),(R Z4708 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,(R (R Z5807 u102 102) u112 112),Z1838,Z1838⟩,⟨(R Z2781 u102 102),(R Z7181 u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4720,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5816 u102 102),Z1847,Z1847⟩,⟨(R Z2786 u102 102),Z7206,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z164,Z3879,Z164,Z164⟩,⟨Z1228,(R Z5347 u112 112),Z1228,Z1228⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6400 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4367,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7654 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z932,(R Z4547 u96 96),Z932,Z932⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5662 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2612 113),(R Z6877 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3399⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1124,(R Z4814 u72 72),Z1124,Z1124⟩,⟨(R u45 Z1880 45),Z5965,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2822,Z7285,Z2822,Z2822⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4006 u72 72) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),Z5380,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2195,(R Z6456 u24 24),Z2195,Z2195⟩,⟨(R u124 Z2983 124),Z7527,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4423,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u124 Z1448 124),(R Z5546 u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2510 113),Z6770,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u110 110),(R Z7679 u24 24),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z971,Z4583,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5701 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2665 124),Z6956,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1144,Z1144⟩,⟨(R u103 Z2004 103),Z6052,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7330,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4047 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1337,Z5433,Z1337,Z1337⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6504 u28 28),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3020 u60 60),Z7555,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4470 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1485 93),(R Z5589 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),(R Z6819 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3292,(R (R Z7731 u28 28) u64 64),Z3292,Z3292⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4618 u102 102),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1791 u39 39),(R Z5739 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R Z7030 u64 64),Z2734,Z2734⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1179,(R (R Z4889 u72 72) u112 112),Z1179,Z1179⟩,⟨Z2044,(R Z6232 u64 64),Z2044,Z2044⟩,⟨Z2881,Z7491,Z2881,Z2881⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4325 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,(R Z5468 u112 112),Z1359,Z1359⟩,⟨(R u45 Z2312 45),Z6572,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),(R (R Z7587 u28 28) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z900,(R (R Z4517 u96 96) u102 102),Z900,Z900⟩,⟨(R u93 Z1531 93),(R Z5621 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2574,Z6840,Z2574,Z2574⟩,⟨Z3352,(R (R Z7802 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1033,(R Z4693 u112 112),Z1033,Z1033⟩,⟨Z1827,Z5778,Z1827,Z1827⟩,⟨Z2754,(R (R Z7107 u24 24) u28 28),Z2754,Z2754⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z4788 u72 72) u96 96),Z1091,Z1091⟩,⟨Z1854,Z5858,Z1854,Z1854⟩,⟨Z2792,Z7210,Z2792,Z2792⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3884,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z5358 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7515 u28 28) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z505 106),(R Z4386 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,(R Z5523 u102 102),Z1402,Z1402⟩,⟨(R u49 Z2492 49),Z6692,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7662 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,(R Z4551 u96 96),Z941,Z941⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5671,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,(R (R Z4821 u72 72) u112 112),Z1131,Z1131⟩,⟨Z1927,(R Z5981 u24 24),Z1927,Z1927⟩,⟨(R u103 Z2829 103),(R Z7309 u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z259,(R (R Z4014 u72 72) u102 102),Z259,Z259⟩,⟨(R u93 Z1299 93),(R Z5388 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R Z6469 u24 24),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z7533,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4431,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1469 29),(R Z5557 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2514 113),(R Z6795 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),(R (R Z7686 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z983,(R Z4598 u102 102),Z983,Z983⟩,⟨Z1735,(R (R Z5708 u96 96) u102 102),Z1735,Z1735⟩,⟨(R u124 Z2672 124),Z6965,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3510⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨Z1148,(R (R Z4857 u72 72) u96 96),Z1148,Z1148⟩,⟨(R u103 Z2013 103),(R Z6060 u28 28),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2868,(R Z7338 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u79 Z340 79),Z4274,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,Z5448,Z1344,Z1344⟩,⟨(R u12 Z2260 12),(R Z6516 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3029 124),(R Z7568 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4490,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5599 u96 96) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R Z6823 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1020,(R Z4675 u112 112),Z1020,Z1020⟩,⟨(R u103 Z1808 103),(R (R Z5745 u96 96) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2742,(R Z7083 u24 24),Z2742,Z2742⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3853,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,(R (R Z4894 u72 72) u112 112),Z1184,Z1184⟩,⟨Z2048,(R Z6292 u64 64),Z2048,Z2048⟩,⟨Z2887,Z7495,Z2887,Z2887⟩⟩,⟨⟨Z429,(R Z4334 u102 102),Z429,Z429⟩,⟨Z1376,(R Z5477 u102 102),Z1376,Z1376⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z6592,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨(R u124 Z3089 124),(R (R Z7634 u24 24) u28 28),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z907,(R Z4530 u96 96),Z907,Z907⟩,⟨(R u93 Z1535 93),Z5639,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R Z6847 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3370,Z7835,Z3370,Z3370⟩⟩,⟨⟨Z1037,(R Z4701 u112 112),Z1037,Z1037⟩,⟨Z1831,Z5784,Z1831,Z1831⟩,⟨Z2762,(R Z7120 u28 28),Z2762,Z2762⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z4794 u72 72) u112 112),Z1105,Z1105⟩,⟨Z1863,(R Z5865 u112 112),Z1863,Z1863⟩,⟨Z2805,(R (R Z7227 u24 24) u28 28),Z2805,Z2805⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3939 u102 102),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5368 u96 96) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u106 Z2182 106),Z6432,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2968 u60 60),(R Z7519 u28 28),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4403 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,Z5531,Z1407,Z1407⟩,⟨(R u49 Z2497 49),(R Z6719 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3179 u64 64),(R (R Z7666 u24 24) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z958,(R Z4556 u102 102),Z958,Z958⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5678 u102 102),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2647,(R Z6947 u24 24),Z2647,Z2647⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,(R (R Z4829 u72 72) u102 102),Z1135,Z1135⟩,⟨Z1940,Z5996,Z1940,Z1940⟩,⟨(R u103 Z2833 103),(R Z7313 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4027 u72 72),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1316,(R Z5411 u112 112),Z1316,Z1316⟩,⟨Z2213,(R Z6480 u24 24),Z2213,Z2213⟩,⟨Z2999,Z7543,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4449 u112 112),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1473 29),Z5575,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),(R Z6806 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,(R Z7706 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z988,(R (R Z4603 u102 102) u112 112),Z988,Z988⟩,⟨Z1754,(R Z5715 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z6979 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z4863 u72 72) u112 112),Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6128 u28 28),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2872,(R (R Z7352 u28 28) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4294 u112 112),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1349,Z5453,Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R (R Z6529 u28 28) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3033 124),(R Z7573 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4496 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5606 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,(R (R Z7753 u64 64) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1024,Z4685,Z1024,Z1024⟩,⟨Z1819,(R Z5752 u96 96),Z1819,Z1819⟩,⟨Z2746,Z7087,Z2746,Z2746⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z5316 u96 96),Z1192,Z1192⟩,⟨(R Z2052 u39 39),(R Z6356 u24 24),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2892,(R Z7503 u24 24),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z447 65),(R Z4350 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1382 u28 28),Z5495,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2383 45),Z6616,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7638 u24 24) u28 28),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z922,(R (R Z4534 u96 96) u112 112),Z922,Z922⟩,⟨(R u29 Z1555 29),(R Z5645 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3382,(R Z7848 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1041,(R Z4705 u112 112),Z1041,Z1041⟩,⟨Z1835,(R Z5803 u102 102),Z1835,Z1835⟩,⟨Z2773,(R Z7166 u64 64),Z2773,Z2773⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R Z4807 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),Z5938,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2817,(R (R Z7237 u24 24) u64 64),Z2817,Z2817⟩⟩,⟨⟨Z218,(R Z3998 u72 72),Z218,Z218⟩,⟨(R u29 Z1261 29),(R Z5373 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6448 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z2973 124),Z7523,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4414,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,(R (R Z5537 u96 96) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2506 113),(R Z6737 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3183,(R Z7673 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z967,(R Z4571 u112 112),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5696,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2652 u60 60),Z6951,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R (R Z4840 u72 72) u102 102),Z1139,Z1139⟩,⟨Z1947,Z6008,Z1947,Z1947⟩,⟨Z2843,(R Z7319 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4034 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1329 u28 28),(R Z5426 u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2235,(R (R Z6489 u24 24) u64 64),Z2235,Z2235⟩,⟨Z3016,(R Z7547 u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4463,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1477 29),(R Z5580 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R Z6811 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u111 111),(R (R Z7722 u28 28) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z999,(R Z4608 u102 102),Z999,Z999⟩,⟨(R Z1786 u39 39),(R (R Z5721 u96 96) u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6987 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4871 u72 72) u102 102) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6184,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2876,Z7390,Z2876,Z2876⟩⟩,⟨⟨Z357,Z4306,Z357,Z357⟩,⟨Z1355,(R (R Z5459 u96 96) u112 112),Z1355,Z1355⟩,⟨(R u45 Z2304 45),(R Z6544 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3043,(R Z7580 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨(R u29 Z1504 29),Z5613,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),(R Z6834 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3335,(R Z7776 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z1028,Z4689,Z1028,Z1028⟩,⟨Z1823,(R Z5759 u102 102),Z1823,Z1823⟩,⟨Z2750,Z7091,Z2750,Z2750⟩,Z3618⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3875,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1197,Z5330,Z1197,Z1197⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6380,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2908 49),(R Z7507 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z462 12),Z4355,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1388,(R Z5501 u112 112),Z1388,Z1388⟩,⟨(R Z2456 u64 64),(R Z6648 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z927,(R Z4539 u96 96),Z927,Z927⟩,⟨(R u29 Z1568 29),(R Z5657 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R Z6863 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3393⟩,⟨⟨(R u29 Z1051 29),Z4714,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1840,(R (R Z5809 u102 102) u112 112),Z1840,Z1840⟩,⟨Z2782,Z7202,Z2782,Z2782⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32336 ok32336)
