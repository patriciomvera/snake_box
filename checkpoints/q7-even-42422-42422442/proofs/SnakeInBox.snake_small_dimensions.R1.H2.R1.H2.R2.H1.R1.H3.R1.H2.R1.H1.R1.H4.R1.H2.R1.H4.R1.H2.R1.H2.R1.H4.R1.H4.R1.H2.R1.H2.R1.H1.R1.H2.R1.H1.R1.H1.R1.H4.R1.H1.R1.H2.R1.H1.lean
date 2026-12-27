import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194189957278826520) (lf 57349) (lf 57349)) (node (lf 10846928735012546469894) (lf 1130494775062216712) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592313) (lf 7305550241306580729868) (lf 4362592313) (lf 4362592313)) (node (lf 15638257863) (lf 1071965570348023878) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 6346436652957855711262) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 747682760227078164) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 891790797451083790) (lf 114912724082829) (lf 114912724082829)) (lf 141303419363565)) (node (node (lf 86321931657363) (lf 8855256902879259574312) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 891802896575283236) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 101166076067876) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 7822284277342989189172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107974313) (lf 1130533262801600592) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 17181884534) (lf 794719) (lf 794719)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 8855392002071987912728) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1107970729612066824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295867589) (lf 135249326424076) (lf 14295867589) (lf 14295867589)) (node (lf 16175145129) (lf 1099005860212703320) (lf 16175145129) (lf 16175145129))) (node (node (lf 112711552835717) (lf 7084333437505344225310) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154436111) (lf 16845553686) (lf 3154436111) (lf 3154436111)) (node (lf 7449747471) (lf 107762072190996) (lf 7449747471) (lf 7449747471)) (lf 16443662547)) (node (node (lf 6641530511650192507012) (lf 123156577386536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 1130517866820010022) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 17181229094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522835)) (node (node (lf 221203) (lf 116560447045686) (lf 221203) (lf 221203)) (node (lf 499763) (lf 1130537662458789992) (lf 499763) (lf 499763)) (node (lf 141302345474257) (lf 8707908128071660404772) (lf 141302345474257) (lf 141302345474257)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 7822176177757792567324) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 1130537656284774412) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638077639) (lf 936825694213242892) (lf 15638077639) (lf 15638077639)) (lf 132507057823949)) (node (node (lf 96217938911367) (lf 8855301933377975222302) (lf 96217938911367) (lf 96217938911367)) (node (lf 385065) (lf 1130537656955863062) (lf 385065) (lf 385065)) (node (lf 132506252353741) (lf 140747421188116) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 100615582834835) (lf 7822284272944942678060) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 1130531062167699512) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 135253084520516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 116561923440716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 6789041405042750504968) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1153049059096592422) (lf 7315726437) (lf 7315726437)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 7822284264148849655836) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 891797947900542990) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 108861181181966) (lf 13758980235) (lf 13758980235)) (lf 1080995317913796782)) (node (node (lf 663561) (lf 8855211866882985787432) (lf 663561) (lf 663561)) (node (lf 16308953267) (lf 16846225512) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 7674674279463350894614) (lf 48933972254741) (lf 48933972254741)) (lf 7852597337)) (node (node (lf 7895918115861830975622) (lf 8855301942174068244526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 1130538759554515012) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 17181573200) (lf 1810525) (lf 1810525)) (lf 3473723)) (node (node (lf 10773348927599102173188) (lf 1966192) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12684992669) (lf 738665111585325064) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 1044936275599753272) (lf 15906676901) (lf 15906676901)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1204357) (lf 7822203197156533583896) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 891797947497889800) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115624304824) (lf 666609716570521612) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 9076897071433748742214) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 7084306415907579953182) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 1130511268542185492) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1153035863346249742) (lf 130306155323533) (lf 130306155323533)) (lf 141303419363537)) (node (node (lf 117108525670547) (lf 8855301938875533361192) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 1044925283906158628) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 127554355527716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 84122774184073) (lf 112162266251316) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 1130538760359821392) (lf 101717107875993) (lf 101717107875993)) (node (lf 778271) (lf 9002758795676143108132) (lf 778271) (lf 778271)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 1245208) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1130484879725854732) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295801989) (lf 7674593209172499939340) (lf 14295801989) (lf 14295801989)) (node (lf 15906726091) (lf 1108019656671527000) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 95668115193886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 1130494776001740822) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588385046542) (lf 134150351650836) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16309182643)) (node (node (lf 7822230220957683957892) (lf 7084333445201925619756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 1130531060959739942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 12348751928) (lf 53332287348761) (lf 53332287348761)) (lf 3522841)) (node (node (lf 1269899) (lf 1490998) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 1130537662727225452) (lf 1564861) (lf 1564861)) (node (lf 140752589668560) (lf 828753596807315494) (lf 140752589668560) (lf 140752589668560)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 7822194192156302082076) (lf 2617434119) (lf 2617434119)) (node (lf 7046766601) (lf 698140415144149006) (lf 7046766601) (lf 7046766601)) (node (lf 14027366537) (lf 1044912086343942156) (lf 14027366537) (lf 14027366537)) (lf 1080994218402152652)) (node (node (lf 95668115988618) (lf 112160789856286) (lf 95668115988618) (lf 95668115988618)) (node (lf 532525) (lf 11141341222) (lf 532525) (lf 532525)) (node (lf 7718215763) (lf 101165136543766) (lf 7718215763) (lf 7718215763)) (lf 135805189939383)) (node (node (lf 118208171548823) (lf 8855355984270085161004) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 1130538758749208632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 127556637229126) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 131955086458956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 7674521149379438624776) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 8707746009480191049784) (lf 7852630117) (lf 7852630117)) (lf 3162479))) (node (node (node (lf 9740061028098481635332) (lf 7822338307344378200092) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962452104) (lf 85221681332238) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 129751902421006) (lf 59928551710789) (lf 59928551710789)) (lf 131407344877742)) (node (node (lf 82814444134824463330082835) (lf 8855220874082240544808) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 16375832692) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 7674737329858134196246) (lf 117112149942421) (lf 117112149942421)) (lf 1693418338862694456)) (node (node (lf 7896026205551422750854) (lf 112161863598126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 138001997561926) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 16375513176) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 125905692598437) (lf 1130480481410842632) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 9002758780282980319240) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 140749837107256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85772107743256)))) (node (node (node (node (lf 80273610948740) (lf 7084360455804573614104) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875314855) (lf 85221278679048) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922744) (lf 90169349013516) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266164902) (lf 1107999865461997648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167620109) (lf 92369580261406) (lf 5167620109) (lf 5167620109)) (node (lf 130303739076749) (lf 137998642118676) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1107963581578280974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419314385)) (node (node (lf 117108525703317) (lf 8855355982071061905448) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 1130538757407031332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 17181212708) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 131953475846196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 138004279394392) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 7822131141761518780444) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 1130511268005314572) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 828739303156154380) (lf 1630279) (lf 1630279)) (lf 9224444023324234301610)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 1130512368188047382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965261) (lf 7674674278363839266836) (lf 7583965261) (lf 7583965261)) (lf 134706483601589)) (node (node (lf 47830836387863) (lf 7527082324569524437036) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 1130537658029604902) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 135252279214136) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 10478164998020038606868) (lf 116561118134336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 1108019656671526939) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 7305793449980110340134) (lf 1892581) (lf 1892581)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 7822203199355556839452) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 738675560569667598) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362498449544) (lf 82472901722126) (lf 114362498449544) (lf 114362498449544)) (lf 1067481769849749676)) (node (node (lf 122893) (lf 131951999451166) (lf 122893) (lf 122893)) (node (lf 925737) (lf 13154607172) (lf 925737) (lf 925737)) (node (lf 14295916691) (lf 10067050518) (lf 14295916691) (lf 14295916691)) (lf 135805122822326)) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 936856485035114564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 135253218738246) (lf 2056415) (lf 2056415)) (lf 3178801)) (node (node (lf 855771350710796430) (lf 123159530176596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 114358336749576) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 8781541992974418231352) (lf 7852564517) (lf 7852564517)) (lf 3424633))) (node (node (node (lf 92919001325701) (lf 8855392004271011168284) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 1071941932995690510) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 17181032462) (lf 59928820162573) (lf 59928820162573)) (lf 7584211053)) (node (node (lf 12013723795) (lf 7084360464600666636328) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 16509788278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 936831191771381782) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056427)) (node (node (lf 48929945346069) (lf 117659421818926) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 1071965573368102982) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305037) (lf 134155988795496) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 125906229502117) (lf 1130484879457419272) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 936823495189987336) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 9003074058645175894072) (lf 7047274535) (lf 7047274535)) (lf 86871619387416)))) (node (node (node (node (lf 4630585349) (lf 7822284261949826400280) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 1130533257969762312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1459221260487196741) (lf 114358605185036) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 16175145191) (lf 9003056057440805912656) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093899) (lf 7822194193255813709854) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 1130534358286712852) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 1153052356020912142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153054011597586640)) (node (node (lf 99516339626117) (lf 116559507521576) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 1130511269750145062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 127554489745446) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375377)) (node (node (lf 101165338624136) (lf 8855301946572114755638) (lf 101165338624136) (lf 101165338624136)) (node (lf 833265998702641304) (lf 138005219033176) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457348688) (lf 8560181053094384680996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 6641584557038233780252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825541157) (lf 137998105247756) (lf 3825541157) (lf 3825541157)) (node (lf 126458200121478) (lf 9076626823570268815372) (lf 126458200121478) (lf 126458200121478)) (lf 110016382146554406048989228)) (node (node (lf 3154239499) (lf 8855256897381701435422) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 1130531059885998102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 936830092259754004) (lf 6510223437) (lf 6510223437)) (lf 134706416484532)) (node (node (lf 47832447049751) (lf 7084369473998944649260) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1130512370469748792) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 13154058308) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 846763051944411276) (lf 131954281152576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 140754334695542) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 9002947947960004640806) (lf 1990887) (lf 1990887)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 828747553117241358) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557309071496) (lf 9076473702282449567758) (lf 127557309071496) (lf 127557309071496)) (lf 13503521126143666995246)) (node (node (lf 663567) (lf 6641602578033813061672) (lf 663567) (lf 663567)) (node (lf 12282405043) (lf 13959913552) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771796639890) (lf 134150485868566) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913337)) (node (node (lf 118208171532423) (lf 1409068) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 1130531062973005892) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 129756331606096) (lf 1728667) (lf 1728667)) (lf 3522869)) (node (node (lf 8191210140077751713934) (lf 123159664394326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 130851011411976) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 8560226100085774745656) (lf 15638241477) (lf 15638241477)) (lf 3219847))) (node (node (node (lf 756688309476966532) (lf 117658213859356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1053937981860438154) (lf 140747018821646) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344237589254090412032012) (lf 8560117990604973473806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7584194665)) (node (node (lf 29139004497941) (lf 7084369471799921393704) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 747687708499165220) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1098960780235833366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248813248)) (node (node (lf 31337759285257) (lf 1425454) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 140754334302278) (lf 4362543145) (lf 4362543145)) (node (lf 14832738461) (lf 135255903092846) (lf 14832738461) (lf 14832738461)) (lf 3293509)) (node (node (lf 1026915284316102788) (lf 16845438984) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819292319) (lf 1153049057083326472) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 9076734941847163109446) (lf 7986798631) (lf 7986798631)) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 1161938600137375748) (lf 94568200896536) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109426215) (lf 1130504670667014152) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1441187619047702584) (lf 7674485122781442850828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1098987168514900038) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 6420223629252828135454) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 1130494775867523092) (lf 7315234853) (lf 7315234853)) (node (lf 112713566560397) (lf 9076689875064563744782) (lf 112713566560397) (lf 112713566560397)) (lf 132507192107217)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859493557) (lf 1130512369127571492) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 108862657576996) (lf 65426915254295) (lf 65426915254295)) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 105565196386356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 1071971070926241872) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 6789149506826970382372) (lf 6510338079) (lf 6510338079)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 1130538755527983112) (lf 1384489) (lf 1384489)) (node (lf 15369609413) (lf 17181016076) (lf 15369609413) (lf 15369609413)) (node (lf 1080992019110461608) (lf 1108013059601662040) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552966797) (lf 7822203200455068467230) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 738675561106538518) (lf 7449468967) (lf 7449468967)) (node (lf 7449698375) (lf 9932832788) (lf 7449698375) (lf 7449698375)) (lf 16443662515)) (node (node (lf 7822122132367603810436) (lf 131952670539816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 91269867700262) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 107764488110136) (lf 5973401685) (lf 5973401685)) (lf 3162391)) (node (node (lf 1286299) (lf 116560447045686) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 1130538761970434152) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 9003056033251550101540) (lf 123709958095056) (lf 123709958095056)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 8855193845887406506012) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 1130538755796418572) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027382921) (lf 8707800028486463782924) (lf 14027382921) (lf 14027382921)) (lf 132507057823917)) (node (node (lf 783713206178758790) (lf 105563719991326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532527) (lf 1130538756467507222) (lf 532527) (lf 532527)) (node (lf 16175079633) (lf 1153055654958497812) (lf 16175079633) (lf 16175079633)) (lf 7986896983)) (node (node (lf 118207768879251) (lf 8855301941074556616748) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 1130533261190987832) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 17181474884) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 81372987424776) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1153052357631524902) (lf 7852597349) (lf 7852597349)) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 8855301932278463594524) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 1130512367651176462) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 114358739402766) (lf 15772246155) (lf 15772246155)) (lf 1080995317913796782)) (node (node (lf 1225023080049508360) (lf 94569274638376) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1089971177462849682) (lf 15838961772) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610133) (lf 828744800714293270) (lf 64327403610133) (lf 64327403610133)) (lf 7852597305)) (node (node (lf 7896026205551489900690) (lf 105564793733166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 140754334285892) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 15570108504) (lf 6510321749) (lf 6510321749)) (lf 3506491)) (node (node (lf 10773348927599370608644) (lf 85221681618958) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564735) (lf 9002749773083725561864) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1062950674377670712) (lf 16443547845) (lf 16443547845)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1138823) (lf 95667712540696) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 1130512367248523272) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 8707529812508821061644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1153056757825585222) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 7822176178857304195102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 1130512368053829652) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1044913185855569934) (lf 130306960629957) (lf 130306960629957)) (lf 141303419347177)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 1130533259848810532) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 129753378816036) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 101715094462613) (lf 116560312827956) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 140751448268880) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 1153012775078117412) (lf 15101321431) (lf 15101321431)) (lf 3539277))) (node (node (node (lf 13221568645) (lf 6346391615862070296604) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 10403020812) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 747674509863337996) (lf 15369543813) (lf 15369543813)) (node (lf 15906726059) (lf 140753998102616) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707914) (lf 6715425577628246376478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384938639) (lf 1130504671606538262) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 135249863294996) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9224480056519836713138)) (node (node (lf 7822230220957885309060) (lf 8855220876281263800364) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 1130533259983028262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 127555697705016) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 1286173) (lf 7822338327135587500096) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 140754334613612) (lf 1548467) (lf 1548467)) (node (lf 140752589652176) (lf 8560118003799113007142) (lf 140752589652176) (lf 140752589652176)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 8855211860285916020764) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 1130485979371716622) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637979273) (lf 1062926485121859596) (lf 15637979273) (lf 15637979273)) (lf 1080994218402152620)) (node (node (lf 95668115988614) (lf 116558836432926) (lf 95668115988614) (lf 95668115988614)) (node (lf 7583834157) (lf 16845684774) (lf 7583834157) (lf 7583834157)) (node (lf 5704933395) (lf 107762206408726) (lf 5704933395) (lf 5704933395)) (lf 135805928259798)) (node (node (lf 100615582834823) (lf 112161729380396) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 140754334187576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 129755660517446) (lf 1810587) (lf 1810587)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 1671244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 1153003977105915912) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 891813887195267128) (lf 7315693637) (lf 7315693637)) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 8855355975473992138780) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 137998239465486) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 130851414065166) (lf 42336231399437) (lf 42336231399437)) (lf 1974385)) (node (node (lf 10134659219) (lf 95668786282536) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 16846323828) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 891795195497594902) (lf 134704470319253) (lf 134704470319253)) (lf 1693417238545760312)) (node (node (lf 1253401) (lf 112161863598126) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 1044943975603830854) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 16509747288) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 99517145063557) (lf 698136016694919176) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 1153012773199069192) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 9003056044246666379320) (lf 1892455) (lf 1892455)) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 137997836812296) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 101164465455116) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 140751447720016) (lf 1908841) (lf 1908841))) (node (node (lf 5167751181) (lf 6420241643651337650206) (lf 5167751181) (lf 5167751181)) (node (lf 846771849111306380) (lf 1044920335634071572) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 140747018534926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1085498367919587536)) (node (node (lf 99516071190661) (lf 112161460944936) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 140748495478820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 108862791794726) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 84122707067016) (lf 131953475846196) (lf 84122707067016) (lf 84122707067016)) (node (lf 7084382990303170461848) (lf 138004547862616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332555800657) (lf 1153022670682914852) (lf 53332555800657) (lf 53332555800657)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 1130512367516958732) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468229559387742214) (lf 8560117989505461846028) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1941613)) (node (node (lf 3154370575) (lf 98966650126366) (lf 3154370575) (lf 3154370575)) (node (lf 1071952929991475342) (lf 1130517865746268182) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 663629) (lf 9002839851673342902292) (lf 663629) (lf 663629)) (lf 134705544077493)) (node (node (lf 47832447000599) (lf 7822230229749414133804) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1130538757541249062) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 17181376568) (lf 6510288921) (lf 6510288921)) (lf 3522845)) (node (node (lf 10478164998020038606860) (lf 116561118134336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1108019657007087732) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 891803991590617126) (lf 1925349) (lf 1925349)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 1130493675953225742) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476048404616) (lf 7305586271203111387150) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1080994217999302828)) (node (node (lf 5435940877) (lf 131951999451166) (lf 5435940877) (lf 5435940877)) (node (lf 925761) (lf 16845930564) (lf 925761) (lf 925761)) (node (lf 16309215443) (lf 127553416003606) (lf 16309215443) (lf 16309215443)) (lf 1112522164304265398)) (node (node (lf 118208171532435) (lf 123156845821996) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1130517868833275972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 17181491270) (lf 1826971) (lf 1826971)) (lf 3326257)) (node (node (lf 999886538786652302) (lf 131955623329876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 9127526408) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 9002902921859335503928) (lf 6778560549) (lf 6778560549)) (lf 3449251))) (node (node (node (lf 10268778629) (lf 116558702215196) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 1071934784895041550) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 1153012773601722382) (lf 59929625468997) (lf 59929625468997)) (lf 7584211049)) (node (node (lf 14161207443) (lf 7822230227550390878248) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 16846340214) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 8560226081394077073430) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303419248833)) (node (node (lf 31337759301641) (lf 123156980039726) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 1130534361642156102) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 135255500439656) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 125905692565637) (lf 698140414741495816) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 1044909887320686600) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 9076897063737167347768) (lf 7449927751) (lf 7449927751)) (lf 6641584554839210524696)))) (node (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531660455) (lf 1071941932593037320) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1459212463857246212) (lf 9395961868) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15638257833) (lf 9076843033735778336848) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 94568603549726) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1130537656821645332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 82473304375316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1990771)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 891803996086911014) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 130853024677926) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408145)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 17181925464) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457315920) (lf 9002902910864219226148) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211609))) (node (node (node (lf 1105927) (lf 6715371533333206204444) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 1130531059214909452) (lf 2751766537) (lf 2751766537)) (node (lf 14027382981) (lf 882782498684698636) (lf 14027382981) (lf 14027382981)) (lf 132507057873101)) (node (node (lf 2080497671) (lf 100066161770526) (lf 2080497671) (lf 2080497671)) (node (lf 4362461229) (lf 1130533258909286422) (lf 4362461229) (lf 4362461229)) (node (lf 7584096337) (lf 8560226080294565445652) (lf 7584096337) (lf 7584096337)) (lf 1103514964915290292)) (node (node (lf 84023517546404981246148614) (lf 7822239236948668891180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 936849887965347896) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 127556503011396) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 76974940848136) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1044926379995103270) (lf 1990891) (lf 1990891)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 7084369465202851627036) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 1130504671069667342) (lf 128105521160357) (lf 128105521160357)) (node (lf 630859) (lf 90169483231246) (lf 630859) (lf 630859)) (lf 132507192090799)) (node (node (lf 106505) (lf 7084324435803647606824) (lf 106505) (lf 106505)) (node (lf 12148170899) (lf 16846028880) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 135249997512726) (lf 1744981) (lf 1744981)) (lf 7986815065)) (node (node (lf 118209782210711) (lf 98967723868206) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 1130533261996294212) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 130855843250256) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 134149546344456) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 8707800052675719594040) (lf 15638241445) (lf 15638241445)) (lf 3416479))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 10403086356) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9002839848374808018958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194641)) (node (node (lf 46731190542357) (lf 7527091329569755938856) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 1130494776941264932) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 140747555405846) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141303352131776)) (node (node (lf 48929945329673) (lf 7084369478396991160372) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 114359611883600) (lf 4362543129) (lf 4362543129)) (node (lf 1008927826794610844) (lf 17181818990) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342661)) (node (node (lf 1026919682362613892) (lf 738675560167014408) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819226783) (lf 5534662810227242549260) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1153035867104346182) (lf 6912794663) (lf 6912794663)) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 882790748243132424) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 141300197744825) (lf 639588118806249484) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 140750776631366) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 6641584558137745408030) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 1130504671472320532) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 936826793724870670) (lf 130306155323589) (lf 130306155323589)) (lf 141303419363561)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 90170356072484) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 114360215797796) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 10330573028832560988168) (lf 105565196386356) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719529) (lf 1130534362313244752) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 747687704002871332) (lf 778327) (lf 778327)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 140747891343368) (lf 2751782949) (lf 2751782949)) (node (lf 13758931077) (lf 6789140486433576091660) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 1099008059235991640) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 8855220868584682405918) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468943) (lf 1130493676490096662) (lf 7449468943) (lf 7449468943)) (node (lf 7449862215) (lf 127553281785876) (lf 7449862215) (lf 7449862215)) (lf 16577880275)) (node (node (lf 7822230220957885309074) (lf 131952670539816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 137999850078246) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 108863999754296) (lf 48934106603545) (lf 48934106603545)) (lf 3375385)) (node (node (lf 1302683) (lf 123157516910646) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 140754334580840) (lf 1007679) (lf 1007679)) (node (lf 140752589668572) (lf 7305739406784581795878) (lf 140752589668572) (lf 140752589668572)) (lf 3473755))) (node (node (node (lf 1543626759) (lf 92369446043676) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 140754333827084) (lf 3825541129) (lf 3825541129)) (node (lf 15637995657) (lf 8781587004781436207116) (lf 15637995657) (lf 15637995657)) (lf 132507057627309)) (node (node (lf 86871016292486) (lf 105563719991326) (lf 86871016292486) (lf 86871016292486)) (node (lf 925743) (lf 11007123492) (lf 925743) (lf 925743)) (node (lf 131956429430988) (lf 90170020102166) (lf 131956429430988) (lf 131956429430988)) (lf 7986667575)) (node (node (lf 87421443301511) (lf 105564659515436) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322663) (lf 1130534360702631992) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 114362497499206) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 117661435084876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 1153002877594271752) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 7305793459875714990136) (lf 7047258181) (lf 7047258181)) (lf 3244397))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 936833944174329870) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128656552321162) (lf 9530179598) (lf 128656552321162) (lf 128656552321162)) (lf 131957436268718)) (node (node (lf 1204243) (lf 94569274638376) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 16846258284) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9076626829067826954262) (lf 64327135043605) (lf 64327135043605)) (lf 7852466233)) (node (node (lf 7896026202252887867526) (lf 105564793733166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 936857584546742342) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 15838576728) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 99517413531813) (lf 137999849668635) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 1153011673687425032) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 1098979471933505592) (lf 16443547813) (lf 16443547813)) (lf 7084252369413516525592)))) (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 936833943771676680) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 82472767504396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1044949469739286608) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 8264898036627138740254) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 936833944576983060) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1071934784022446094) (lf 121509793800333) (lf 121509793800333)) (lf 132507057856721)) (node (node (lf 86321931657349) (lf 105564391079976) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 1071946881670430756) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 134151425392676) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 101715094462601) (lf 116560312827956) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 140754334384208) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 7305739405685070168100) (lf 15101321375) (lf 15101321375)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 6641539521041959993372) (lf 10000375941) (lf 10000375941)) (node (lf 3825541159) (lf 1130493675819008012) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289221) (lf 7231952416195958210572) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 8781713156148537688168) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980775231620) (lf 7527082316872943042590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 1130511268676403222) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 17181081620) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1071947981182058534) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 129754720993336) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 10478020865789331144716) (lf 112163071557696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 1130537662861443182) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 9076626837863919976486) (lf 843877) (lf 843877)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 10403037198) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077577) (lf 1098955282677694476) (lf 15638077577) (lf 15638077577)) (lf 8855504637150434525356)) (node (node (lf 783713206178758790) (lf 116558836432926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 925741) (lf 12349300792) (lf 925741) (lf 925741)) (node (lf 14430150867) (lf 108861718052886) (lf 14430150867) (lf 14430150867)) (lf 135805928259766)) (node (node (lf 118207768879239) (lf 116559775957036) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 891820488761327684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 130855172161606) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 8855401042256591503444) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 91268592222216) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 8560181064089500958776) (lf 7315693605) (lf 7315693605)) (lf 3482023))) (node (node (node (lf 10268778631) (lf 112160655638556) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 1044920335231418382) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 134149948997646) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 95668786282536) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 16509747227) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 9002902903167637831702) (lf 121510330671253) (lf 121510330671253)) (lf 2056315)) (node (node (lf 13745439023113) (lf 8855392014166615818286) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 1130531063107223622) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 2097240) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 125906229469349) (lf 1130481580922486792) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 7674674271766769500168) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 9076843020541638803512) (lf 7449944167) (lf 7449944167)) (lf 6641539518842936737816)))) (node (node (node (node (lf 1409359877) (lf 7084369463003828371480) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1044920334828765192) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 8707908152260916215888) (lf 7584161833) (lf 7584161833))) (node (node (lf 42334217805837) (lf 7084324430306089467934) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 1130531059751780372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 9003056021156922195982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153054011731837136)) (node (node (lf 117108257235077) (lf 112161460944936) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1130504672680280102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 114360350015526) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 101165338640532) (lf 1474612) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495992488) (lf 138004682096728) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600517712) (lf 7305793448880598712356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 1130517865075179532) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 8707691942095406694412) (lf 15503909063) (lf 15503909063)) (lf 62129722466349)) (node (node (lf 253967) (lf 7084369466302363254814) (lf 253967) (lf 253967)) (node (lf 1071961176664260750) (lf 137998776336406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794705) (lf 1153022669609173012) (lf 794705) (lf 794705)) (lf 134706416615636)) (node (node (lf 47832446984211) (lf 98967589650476) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 140754334040102) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565912) (lf 108864805060676) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3359007)) (node (node (lf 103914386137229) (lf 117660629778496) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 1130538762775740532) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 8560181054193896308774) (lf 1990885) (lf 1990885)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 7527082315773431414812) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 747682759824424974) (lf 128105521160359) (lf 128105521160359)) (node (lf 127556637982856) (lf 7674521152677973508110) (lf 127556637982856) (lf 127556637982856)) (lf 1957999)) (node (node (lf 122889) (lf 1294366) (lf 122889) (lf 122889)) (node (lf 11216124835161132335144) (lf 13288824902) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14430134419) (lf 129752439291926) (lf 14430134419) (lf 14430134419)) (lf 7986913385)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 138001863344196) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 13959364688) (lf 1728715) (lf 1728715)) (lf 3391797)) (node (node (lf 999903581552459926) (lf 131955623329876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 127552476479496) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 9076689898154307928120) (lf 15906709733) (lf 15906709733)) (lf 3539321))) (node (node (node (lf 11342520453) (lf 116558702215196) (lf 11342520453) (lf 11342520453)) (node (lf 15772016811) (lf 1130534357884059662) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 7674674275065304383502) (lf 51132458639373) (lf 51132458639373)) (lf 7584211025)) (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 2097307) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 9076734915458884042774) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248944352)) (node (node (lf 48929945346057) (lf 131953073193006) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639449) (lf 1130537660177088582) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 17181769832) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 810742502202318980) (lf 1130485978969063432) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953575583) (lf 1098953083654438920) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 9002902928456405270596) (lf 7449927719) (lf 7449927719)) (lf 6715371531134182948888)))) (node (node (node (node (lf 4630618117) (lf 112160387203096) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 1130534357481406472) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459221259950268420) (lf 129751768203276) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16175145189) (lf 8781713142954398154832) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 94568603549726) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 1130538756333289492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747527) (lf 1153003977911222292) (lf 7449747527) (lf 7449747527)) (lf 7986913395)) (node (node (lf 117110136348821) (lf 8855401018067335692328) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 1130512369261789222) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 134151559610406) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457297)) (node (node (lf 237595) (lf 105565330604086) (lf 237595) (lf 237595)) (node (lf 864792845361676440) (lf 1130533264412213352) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401323098192) (lf 1044925280483475492) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277145))) (node (node (node (lf 1006706695) (lf 7084306414808068325404) (lf 1006706695) (lf 1006706695)) (node (lf 7046766629) (lf 1130533258238197772) (lf 7046766629) (lf 7046766629)) (node (lf 15637995717) (lf 7674737324360576057356) (lf 15637995717) (lf 15637995717)) (lf 132507057873069)) (node (node (lf 3154370575) (lf 7527136360068471586846) (lf 3154370575) (lf 3154370575)) (node (lf 385069) (lf 1071941933532561430) (lf 385069) (lf 385069)) (node (lf 15101206733) (lf 9002947938064399990804) (lf 15101206733) (lf 15101206733)) (lf 1103514964915290292)) (node (node (lf 84023517546408279781031942) (lf 8855256905078282829868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1130517868027969592) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 129755526299716) (lf 778323) (lf 778323)) (lf 3522847)) (node (node (lf 990895282651873428) (lf 1572928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 9076428662987640897544) (lf 1466523) (lf 1466523)) (node (lf 133056612319460) (lf 1107976775717814310) (lf 133056612319460) (lf 133056612319460)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 882790748645785614) (lf 128104447385737) (lf 128104447385737)) (node (lf 614411) (lf 91268994875406) (lf 614411) (lf 614411)) (lf 132507192058031)) (node (node (lf 5435924489) (lf 7527046293573482151976) (lf 5435924489) (lf 5435924489)) (node (lf 16308936883) (lf 2056280) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 17181098006) (lf 64327135158341) (lf 64327135158341)) (lf 7986815033)) (node (node (lf 118209782145159) (lf 8855256906177794457646) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 1130534361507938372) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 134154378182736) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 29140078370853) (lf 1753174) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 135249057988616) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 9002947957855609290808) (lf 16443613413) (lf 16443613413)) (lf 3383707))) (node (node (node (lf 80396297311661228071944203) (lf 131951865233436) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020251173) (lf 16845537300) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 9076626824669780443150) (lf 114912724082885) (lf 114912724082885)) (lf 7584161873)) (node (node (lf 46732801155093) (lf 7822239234749645635624) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 828752501791981604) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 9076897045045469675542) (lf 1761367) (lf 1761367)) (lf 141303352131776)) (node (node (lf 48932092846101) (lf 7527091336166825705524) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825541145) (lf 138002668650576) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 135256305746036) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 1026919682631049348) (lf 1130493675550572552) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 864796144030826654) (lf 78074720927756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040927463) (lf 1044943972181147718) (lf 16040927463) (lf 16040927463)) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 1138821) (lf 6641611576436974796824) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 1130511267736879112) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 141300197728441) (lf 1152999579327774732) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 9003056051943247773766) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 6715371534432717832222) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 882790749048438804) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9076734911060837531662) (lf 114912724033677) (lf 114912724033677)) (lf 132507192074449)) (node (node (lf 99516339626131) (lf 7527136365566029725736) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 137999715860516) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 11006574628) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 7822338320538517733428) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 1130537660848177232) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 8560036937906308562980) (lf 6376054815) (lf 6376054815)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 140754333794312) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674949) (lf 738667310608580620) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 140753326932056) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 95668115193886) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 96218744414351) (lf 747682760361295894) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 129752305074196) (lf 7449665551) (lf 7449665551)) (lf 16577880243)) (node (node (lf 7822230218758660702340) (lf 1376296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 1044926383417786406) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 114361557975096) (lf 6510288983) (lf 6510288983)) (lf 3424537)) (node (node (lf 1269907) (lf 131953610063926) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 1130534364192292972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1153045214564942032) (lf 7674674288259443916838) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490139))) (node (node (node (lf 2617368583) (lf 92369446043676) (lf 2617368583) (lf 2617368583)) (node (lf 7046897705) (lf 698139315632504846) (lf 7046897705) (lf 7046897705)) (node (lf 15638077637) (lf 1153035863212032012) (lf 15638077637) (lf 15638077637)) (lf 130307497500845)) (node (node (lf 95667109314694) (lf 112160789856286) (lf 95667109314694) (lf 95667109314694)) (node (lf 368681) (lf 16845668388) (lf 368681) (lf 368681)) (node (lf 5839167571) (lf 91269531746326) (lf 5839167571) (lf 5839167571)) (lf 135805995245751)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 1130537659237564472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 13288276038) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 131955086458956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 82472499068936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 7674728341350577111096) (lf 7047258149) (lf 7047258149)) (lf 3309933))) (node (node (node (lf 2751668233) (lf 105563585773596) (lf 2751668233) (lf 2751668233)) (node (lf 1044936279962468488) (lf 1130517865209397262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 127552879132686) (lf 1679437) (lf 1679437)) (lf 131957436235950)) (node (node (lf 1543675923) (lf 7084333443002902364200) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 15973179502) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1153022669743390742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7047159865)) (node (node (lf 7896026205551489900678) (lf 8855355985369596788782) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 1130517868967493702) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 15972810840) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 95119098552453) (lf 138001057775643) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 747672310840082440) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 1107986671322464312) (lf 15369543845) (lf 15369543845)) (lf 7526974227183351070744)))) (node (node (node (node (lf 1204363) (lf 6715425574329711493144) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 1130517864806744072) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 7674521151578461880332) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 1098992666073038928) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 8855193846986918133790) (lf 3020136461) (lf 3020136461)) (node (lf 130304812884133) (lf 1130517865612050452) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1098956382189322254) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347153)) (node (node (lf 99516339658901) (lf 7822338313941447966760) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 1098968479434702884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 135250937036836) (lf 135804116164759) (lf 135804116164759)) (lf 3178761)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973658265) (lf 127553751547992) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038111) (lf 8560118002699601379364) (lf 14967038111) (lf 14967038111)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 7526983236581629083676) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 1130504670935449612) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276964839556) (lf 7674674273965792755724) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772246187) (lf 9076897090125446414440) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828892453707908) (lf 7822230222052832739358) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 855780147877691534) (lf 891797948437413910) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 7305739396888977145876) (lf 6510223437) (lf 6510223437)) (lf 7852433461)) (node (node (lf 30238650343447) (lf 95669054717996) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 1130534359494672422) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 134152767569976) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 112163071557696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 1130538762373087342) (lf 1548443) (lf 1548443)) (node (lf 1594336947366314084) (lf 1153022670817132582) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 16845488142) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557309087940) (lf 9003056020057410568204) (lf 127557309087940) (lf 127557309087940)) (lf 1080994218401956012)) (node (node (lf 1006739465) (lf 117658348077086) (lf 1006739465) (lf 1006739465)) (node (lf 532521) (lf 16845832248) (lf 532521) (lf 532521)) (node (lf 16309199059) (lf 114359276273686) (lf 16309199059) (lf 16309199059)) (lf 135805928128694)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1130512371275055172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 134153707094086) (lf 1827019) (lf 1827019)) (lf 3326247)) (node (node (lf 105014031999119) (lf 117661971955796) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 101164197019656) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 8707755016679445807160) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 11342520455) (lf 112160655638556) (lf 11342520455) (lf 11342520455)) (node (lf 11611234443) (lf 1130531059349127182) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 135249460641806) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257)) (node (node (lf 14161191059) (lf 6715425583125804515368) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 16510050422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1153030366324899862) (lf 134704470204565) (lf 134704470204565)) (lf 2056435)) (node (node (lf 31337759301653) (lf 116559910174766) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 1130533262130511942) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 129757942218856) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 99517413499013) (lf 698139315229851656) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 1153022668803866632) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1153049060304551992) (lf 7047274567) (lf 7047274567)) (lf 7822131139562495524888)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 1130531058946473992) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 108861046964236) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040680) (lf 8781695128555888640080) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293049483) (lf 7527046288075924013086) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 1130533258775068692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 9076842997451894620174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153054011731804368)) (node (node (lf 117110136316053) (lf 8855392010868080934952) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 882796796832153638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 11140792358) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457291)) (node (node (lf 101165338640520) (lf 7822284278442500816950) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992472) (lf 138005084799064) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348696) (lf 891802892078989348) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 6346436651858344083484) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 85221547114508) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 9002839847275296391180) (lf 14430036103) (lf 14430036103)) (lf 59930162339885)) (node (node (lf 385039) (lf 7822239229252087496734) (lf 385039) (lf 385039)) (node (lf 1071961176664227982) (lf 1044920335768289302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 925777) (lf 8560181044298291658772) (lf 925777) (lf 925777)) (lf 134706416615604)) (node (node (lf 47830836371463) (lf 98967589650476) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505339063) (lf 1130511270958104632) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 114362363281476) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 140754334679156) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 8560226090190170095654) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 1130494775464869902) (lf 128104447402121) (lf 128104447402121)) (node (lf 127557309087880) (lf 675618015336906766) (lf 127557309087880) (lf 127557309087880)) (lf 7584210991)) (node (node (lf 5435940873) (lf 6420241649148895789096) (lf 5435940873) (lf 5435940873)) (node (lf 3691421747) (lf 16845946950) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 130851950936086) (lf 16309182611) (lf 16309182611)) (lf 7986913369)) (node (node (lf 100615985488007) (lf 131952938975276) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1044942876092203076) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 127557308317776) (lf 2056403) (lf 2056403)) (lf 3424565)) (node (node (lf 999903581552459918) (lf 1736788) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 129751499767816) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 936849883469054008) (lf 16443580645) (lf 16443580645)) (lf 3187075))) (node (node (node (lf 11342651529) (lf 117658213859356) (lf 11342651529) (lf 11342651529)) (node (lf 15771984011) (lf 1130538755930636302) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 828740402667782158) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695761)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 2097403) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098995421161226388) (lf 1153035863883120662) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248944320)) (node (node (lf 48932092846103) (lf 131953073193006) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953443865) (lf 1130538759688732742) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 135255768875116) (lf 14832803997) (lf 14832803997)) (lf 3260741)) (node (node (lf 1026919682631073957) (lf 10402988040) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819292335) (lf 140746615881736) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 936857580050448454) (lf 7986798663) (lf 7986798663)) (lf 7084306412609045069848)))) (node (node (node (node (lf 2483200005) (lf 7896161310237346398232) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999046) (lf 1130537656016338952) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459221260487139332) (lf 134149814779916) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638241449) (lf 1062977062656868440) (lf 15638241449) (lf 15638241449))) (node (node (lf 112710479093893) (lf 6715398556030482104350) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 10403102742) (lf 1433647) (lf 1433647)) (node (lf 5436399631) (lf 101165002326036) (lf 5436399631) (lf 5436399631)) (lf 16577896691)) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 936839992360697894) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 135251071254566) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522833)) (node (node (lf 253979) (lf 112162400469046) (lf 253979) (lf 253979)) (node (lf 516157) (lf 1130534363923857512) (lf 516157) (lf 516157)) (node (lf 141302345490641) (lf 1062939679261392932) (lf 141302345490641) (lf 141302345490641)) (lf 3359067))) (node (node (node (lf 1543577607) (lf 7527028272577902870556) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 1130534357749841932) (lf 31338833158153) (lf 31338833158153)) (node (lf 13356277897) (lf 891789697939456012) (lf 13356277897) (lf 13356277897)) (lf 130307900154029)) (node (node (lf 96217938911371) (lf 7822284265248361283614) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583686701) (lf 1130534358420930582) (lf 7583686701) (lf 7583686701)) (node (lf 16174948557) (lf 1098959680724205588) (lf 16174948557) (lf 16174948557)) (lf 134705476960436)) (node (node (lf 87421443301523) (lf 100067101294636) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 138001058037816) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 134153572876356) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 990895282651873420) (lf 8855392030659290234956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 78074452492296) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 9003056034351061729318) (lf 1876069) (lf 1876069)) (lf 3178857))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1130511268139532302) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (lf 131957436268774)) (node (node (lf 663565) (lf 7822194198753371848744) (lf 663565) (lf 663565)) (node (lf 12282388627) (lf 15570526312) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 7305739397988488773654) (lf 64327403610181) (lf 64327403610181)) (lf 7986683961)) (node (node (lf 6715326495144419672198) (lf 100067235512366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 1130537660042870852) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 135253889826896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522871)) (node (node (lf 10773348923201055662084) (lf 1835104) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12685058205) (lf 17180983304) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 9076734934150581715000) (lf 15906676933) (lf 15906676933)) (lf 5829873772398985314328))) (node (node (node (lf 9597722763) (lf 1277980) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 738675560972320788) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323595) (lf 7674737325460087685134) (lf 130306155323595) (lf 130306155323595)) (lf 132507192107241)) (node (node (lf 46732801187861) (lf 8264961092519480180776) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 882795697320525860) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 91270471270436) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 48932092846089) (lf 100067638165556) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719541) (lf 1130531063778312272) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 17181868148) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 1368103) (lf 747682759421771784) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 6789041407241773760524) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1062958370959065158) (lf 16577798375) (lf 16577798375)) (lf 7527046284777389129752))))))
set_option maxRecDepth 524288 in
private def p27898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107a7b3c32706313d962fb850708651c4e03483518f561c4a1a7c34f07660d427b1c0250da13d8635a82dd0ca53d7e004800502bd3d7600281609eb708cc1028f0500d10c662f88049040d0c5618c83ab06293d662b78f578b16168a74ec0611d393d560a4858f0a353d4e25e86b882cf059c64f817b1a51059e0bc817f1945058e0b3800d02c53d4601781f486b30dc41ac836b10293d3e7a78ca31a5205bc6684f4f9e9e327c0bb8c9a9e9f05f40b88cc88d7f03ac09046b98ade168a329c6bf0b6a1ae2327c6530b66193a7a6c4bd0ae2126a7a5c6af13613d260dd80eb1cb13d1e37b85a89e8b179c0fe4f43868e0cf41314e1989d2157a64ac6270cc1323e03f80a499171a7c35b4c7b8d3e178c35b4c79866e0cc41e34c7787f20fec1104c4f87ee0d22626cc4f18ed30de0758160986731346188c37186531de63b8c790dc231ea627cc4f0dce1b8c6474c4f99161b9464a4c4d989e31343718c48989f1b9c3728c4e986f1b8461b4e0f9c1e386470686e51bb13d0600d828703bd383e7a08e0f0dc6375a7a0c6e70dc2377279fc69f1cfd3cf607581269e7701fc0634f3980fe030a368c07f01511b3e36785b90da139960d28e650abd3cbe0848f2e9e6f18341104ead87e63ab279ac3b5052916ae2b78571085d16a62d585430b511d763e9875c9e671b1440b4f318bc610bc2bb84ef1c693cbe2bb8e349e5b0a5414e826f014d3cae36686cb068e1462794c33d0a3106fe0d181be9e4f16342d14f2580fe029a791c1a90346029a790c4cf0d553c7e03f80c49e3b0bd40904f1b84de004278cc5fd0cbd3c5e19082069e2b0fcc2044df39be63c4e37186e11bcd37ce6f986e71c513c46303865e9e1f01342194f0d85b20f1a785c6d90dae3782784c03502453c1e30485bc8e0b1d34382878108653c16332870e977b037c0708bbc8e831d043ecc7d90e213c0e30b82051e0319943df47518fae1d4277fc00d001e031277ec6d517113bee13682ae8f271f4c3c94ef98b7a1bbc352855e9a1317f431147d1879e100a384c7090fa11df63eb877c99ff33fc68c82251a1133fe11e823119fd1a8637786a09deb1a042ee864b0c921bdc37a83d90ae23bd42d1828b0aa2154c0658e831ca239f435b82f7078d3bde2e2841c9deb1bdc1ec80cb1d06394473e826d0d6e0c1c14946a18d42157a779c26d010a030a778cef101be03446314ef197fa036460c4eef81d6048a057c45b0aca11e2055c0ab000e02ba3ddc3f90f753bb62ba842109253bae0cf83ed025e072205ec19f07de02f40e54ee98f6a1edc3b541d5834a0752773c587033e04c40e387038a1204ae3cc8738824b0494004812a882700a42f2830704b207ea208c41307521042380c00f001a163c062400380061c0c3804ee58c5a1192771c083090202a276fc05f1dbd3b863d887278fa61c9a76fc5151d513b7619c8255043d3b6e2e381de9db3180c10f4ed78bae188a6d6c2e1078d36a66d486db1b5936f637386dd1b793b5616c834a9da73b4c6eb8dd90db6377a769ced31c1a1b7c70d4ed38dce1b747084ed181d6059264bced1192e32443738c7c9da33b4464586dd18ed3b4636f86db18f13b3e01b80109d9b13342af448b8bbe122c2174ecb84da0a4a3e4c7d70f9129c653a8a710abd3b2676387c08ef31eac3bc4ec78fb21d02762c3570fe51f2e07683c68e8f00cc18681268e0f1c1c3a3408b8352022a3cec7cb0f393b0e04380c48d7b181c30782b085f70bec2f286a30d793ad60f380108e1b1cf42cc870d0f711cd675a87349d83189c32f4ebf8c1a087a75ec0f102bd3aee075815e9d7312f42d14e398ae638e275bc3e103793ad63ee87ac9d67046c08480109d63041408a80109d5f16ec35b4ead84da0ad20dec57703793aae2ba84f29d53182c21c4ea78c1e10e274dc1a31d353a9630782209d3315c425e84928f9f068c74c478d8fba1e323e2c7cf0f893a8e34f86b49d4315c424947598e1a1d6274fc7d90ee53a76307821e8f2f1f743cb478f8e5a1eba385c70b0f1d1e6638487989d3715e474cc3db037d3a5e3bc87ab0e893a561ec8e748f371dcc3ec879a9c7715e471d4e938eae1f4c3974e918292065a747c7730fb21f02746c1a503520312745c26d05613a262d886cc9d0f3a1c37086e31a513a1e69586e51ac53a166978d690dce35c2741c5b90b76197a740c5b10b66197a73fc6050d9939f61ec84089cf70e442044e79871a38fa73bc35307760ae273ac26d053139ce36c86d71a5139c6230855e9cdf1b5c36a8d629cdb015c0624e6b8ed21cb63ed872c9cd30f7413681e51cce122414a4e6783ca0f7414941d78182075a732c0f303a91d563ed87549cc70b5c1774e61898e142272fc2d91cbb09b41ee83c69cb70f7c0878e349cb306fc0dd83df024d395e16b832a9cab0e240cb4e53822e06623ddc1a5028e0752333c73f0ccb1f5c3a440cb8cca16dc33340c98192002c065476d8e1a1db237fc6ff0f7616ba728c3f30ded393e07580109c9b06940eb4e4b899a13d2724c04f0189391e3b38e458fba1cd2721c3ab069539061c58e3f87ae102271ec3dd052938ee0d180a31c730f840df4c45988619c46224e378b0216620dec1a3022206f271ac1a3037938ce0ce8567079e06c2718c19f0b060fa40e4459d80ee06622cdc45f092114de2ce85370b35) (q (ReplayFast.packedGroup 6 0x77c233827b0da1422e20f841d0ad2131c844c47b0f121d8282bc25120ad3dc62fa8f70a10f096c2ed9085860a07ea841c5d30839420622f8630a0ff0b641a6507d80ae3e7283dc4e120b141e6307821ca0ef014c03c50758cfa185a839c04f00fe3e7200dc01b0502077a838c02105ce0782837c049063e081a836c5e503f541ae2a1851aa0d30f7473a506784ba00a40299056a0cb176c0fc50639d8e1f0430b50618a9a168a82fc0230ba63da4173905d8ef61c1c0f042bf8046171c82d841f0ee23a7c33287c1040a0afc30b505b847a41662e981df1d2f3a5c20f50578c06176c82ac21f043a07ec72f81f8a0a7179c0fd505187b21024827c3b5053141362f381f8a09701440c68078a09300a40fa50479d8e0782822c10f20870f7c2bc8e34a083008c2e386170f823a7c763841d03be119c13d8f629fcb008c20f81e109b63f92780c5f11e0140fe2f882370409126e02082371f89125624a8547093540363328f9d1f06003c8064f9d8bf601343328f9d040940f63228692a0770aac30482209b7b0aac6de4fab9f563c7281cc04b1f8540ae1c384088c570a2c315902aa06f0fc4205503585b20c3a819c60d043940c613a85bca05f13bc217502d8b6e1922815c08104f140868108c5aa0530fd420750278ade1ae42a684f2a04b13c409350239d023422810c0d91a09407e2fe85d50cfe188a80ec46d1ded406e2ea8622a0331cb47195017865e059280ac30909e1404e3038438a02315bc2794f019ef619f4780500f8ae21242806c31b02c9402e08580f49e3b007478e50098d3e3f622e7c5cf083d401e0998432a00b17143e6500387520d4a681c3db1c6933166628d02a0030b6c07a4fff89c23e6a6c7c5ff1f09361e16f80f49b07361c6c782311b053df67be84329fbf15d47ebc4f30aaa124a683c54f0b4533166838501198936366cc8d970dce36327d8c461011539de1fb8e769f5b0eec1a94fab9d1e3d6a780cf011eb53e6e7ad85c500421f0474f841e9ef7011c15085f104093d6e2e286169e933dec7c14f2b8e92080278ec46f1ded3c2e7418fd89deb1bcc2084e8787f23a162c68e4c9cb317f476041bb8ae606ea6c3c247045a361a6dec6090439039e0b880e69b53183479547dd80823d6a3edc1a31e911f4e0d18e588f9b17c47eb47bd8b823f7a382c04d0e091ede3138ef48f6b36f46d447ab9d0e3a123d4c6711f611e960208fac8f4701347cd47a1809a3eaa3b7c0ed1e3906c636a8f0a815f12bc057419d833a06c20e2c19f0389072e0cf81ca836706740d941ad833a06b20d7c19d035d07360cf81cc8393067c0e441c7833e071a0ebc3fb03ad03a63b780e88ebf1dbc3af473d8ede1cf2399c76f0e651ca63b787288e3f1dbc38f47658f6e1ed23a9c7650ea51c563b287148f031eac3c0407d8f9a01f23c4c7cd0f111c763e6871c8eaf1f4c3ab47178fb61c5a3c3c7db0f0d1c863ee87208eb71f743ad45af8f7a16ba2a0c7a90a811e7e3d185408ec31e942a047218f3e150238bc7a10a810e9e3b083a681d31c84074407d8e2e01f27b7c5dd1edd3ff62dd864a9f4f068c7d34ffb8ae63c9a7c1c04d1f053c863778f209e8317347a04ff98b1202f273ec3f31cf938e60d18e3881eb069c07a46ab8dde1aaa0dcc1a3037106ee0d181ba8383068c0e046318de218c20e9c1a503a507660d281d883a306940e84fd380ba3f4a76ec05d1db93a960308ea49fef0eec1da834a9feb133428b4ff3827e00427f8c66b0cbd3fbe1298fbe853b0bf41e34297852e0eb414e47a780aa10e23b1c541074e1d8c3d34fed80421a827f5c1211fd3003c0524fd784623f5a7f3c6270c91397e1fb8e5e8ec71edc3b14fe585ca049a7f1c05304a63e523a7c7650e9d3f863df8fcc9fbf091c7d94fdd865a0f1a7edc6051ee639fa7ecc6050d953f5e15186731e053f5603c8007018d3f4e1a38ebe9fa30cec7e7c60d04353f3633686168d4317147b444d98d42157c07984d89d4f01847534e1981de157a276c4ed1c313f2e3028c949f9301741a38f369f8f17747514fc5802a05ec0344fc38a0210ca7e0c33b1d393efe19c8e9c9f7b020c2af4fbb80b610e27dcc5c50bda19cc30b4f958c1a3e527dbc60d0d953ed6314855e9f6719e430b45118ee601a2285c5110a153ec614285cb08ee3e827d7c273055d3eb61178f808e0b140411985fb0e0a3eae18f8f829f531a7c36644fb804e01e227bc4f70a8a13ea7d1c04d1f453e9e2bb81ba8ea317fc31147498ea21d223ebc3ad055d04ee1f8834907561022073c02109c2039c20f813b0e471dc43eb87229f4b0c0417a83c69f4717dc7bd8f169f43189431c4f9f865e0f1a7cec29f018d3e6e1938f651f063dee7bd878089071234241855e8a17142c2af4f99829e065a7cbc0430bed0d061a08345078d3c5e2fc8f168c9b189c3264f958676087a7c9c019083d3b460c58ed09f2319fc2fe86629f1f19fc7604f8d9eda19227c5c72d0e6d1f6613a83c68ee71f643b94f89836a04a27c3c0190a3d3e1634f86ca9f0717ec1034edd8c063b727c0c2a1040917de2fb84ff08653dfe27e86ce9efb3a7c3bf4f7b8f561d327bcc54f09213dde3028e7f0b7619827bac6050da63dce2dd86689ee30a8c1024f6f8c963db62dd86b48a3f173c26f841e8a3b14742a6851e9ed7133428d4f6989c2) (ReplayFast.packedGroup 6 0x171c8a6419b8bde010c0468a6d0336069400c8fb90b8a1f043df8e9f0efa10742198467094a128c791908b000a3c7c4f14b0194da2b8c0d18b7116ca1224557919f0156004c0178b4d04f62c047dc8ec91db52c4e244848f16a12c362338ef68f4b17ec3d24b098c4e1a043304aa794a2129c58646638c4e181c341866294db2b8c1118b13154e2c2455b9191164e01645364b09849208ec5844aa796262a9c1118a2b142a2adc11e89fa94db2c4c12480d514d92c4e589822314562ade0178ab696272a9c1118af90c062c4c58b8a2496272a9c57c82230476180c5898b178baa461a587c6e1161d2b360a78194957b062403c4ab78bc20a440fc4aa7956e2b240298aa72312461255bcaa7045a2b32557c4891e452a9e5578aa700e6455a557c06d154f088c58b8b6b009e014c02a8051154e29245578231156e407c2538abc96d7088c8c88b57804a01e258bcb17164700140129190962f2d5c5918b6b171e013c0298055202a2c5c1129020971f088c03c4b6b96ae460c029915296af088c2f081f9052228aa591c449025a088c2a9854b0ab201e4226844300a6146480a84f3162e08c45ab8a9316d646845c74b178ab2152c2798553025a14645918b1b162e2a048d0c50109c205c440f47738ee63f128cfc031090e3c8a8cec3c1075e068c0d480a7015600bc14a519b834e06a40308010a333170411b8616a32f391c201507980c241e28cacf950a35464e56f823115912c9e1178249164d293634380ca9457464451580d101b6293402789f6a32328ac0688e8d1499463e237918d803a0a042e9915ba2b6077a831c01b0b8e418a8c5c09111b946260149156a30f1a2c3115185958a08e45664ae795920a8c5734f918c4e3e428c1c1a7035200ac008515987820edc8ac51818bfa3e3a8bfc6030c4545661589158a2f7180c8bd517d875e0edc2044eaf9d5e192a8bdc2550c4545e625384411411444e0199112a2ef1a0c64a4e598d0639628bac03d14d119362ef864ca2e70ce4134401b847a006a8b8c6071d811936242864ca2df010c219516d8c4e3c1a80ac1a70346152c2ac8123202a04828b5c33b0d9945a6119817f00d1459e3008450a2b7456c3a248d985ce23628b2ce8d148d2bf60d481a5019b0aac0664aa3834e06940b5817902da2bf4551833902bd458e2c1911ca2c311dc20e515f8c0608728aec74904091ea63d487c722b71de420e4b2da2b60a941508b2ca2b715742a9854b0ab229541518a70a2b306a40d280cca2af069c0d48010a2ab0fa42015153a2a6112c57ccaf9044a08ec4ff4af995f208bc4fd5153a2a608f41188af8a2a72c241128b26a2a310fc21e8264a29f08f48a6d0631db5452e02687cca29304c40e3509b8c1e018484d5147860e07da04ac09503651906105838904cd18ee31d86410b7945162ef85dd09e1450e378862d0abd45062bb808700fe157c1d881bea27f159c866513d82a60564008513b899a13ca889c30d222544e613982b4a26f159423d513587f2163c0ad81d4a26711642288601087144c62b39118a25f163c0a481d2a25b163c0a481d4a257159c88c878f0b2d44a625a8581224f159c88c91258f1e1662891c0b5096a072c39a85368e3f1c7c3dc51218c3210d4227511f8aaa153c28d511d8396446e39a8596a2330f5404781b28c9b1a0c326511784160aca314c62908c94456263852509cd3d867b0830ea22717940fe42b7841a0982159c2b7076a0aca7d3c1111f4d440e1ef9102a223082c1a7510f822213ca886c14d032d442e2ed81fca21315cc72d51078dee1692882c4d501e91d661f98e7a85e31d6437541dd87a207741b982f0a207043c0dc51018bc207e287fc3f31cf143f635390aaa1f715bc85e50f984160ac287bc52d09cd11ee22d847a8eb31d643ea50f58426313a879c6430c7a16f2815c3f1205543c61c28408a1df079418750ed85b20c4a875c70b095543a62b98e391c6a00b404b810100211d763ae87388437182410d50e78ae638d23cac7330f29439614990e38bc207ea870c39100d6065a86fc1e5062143761ec90c4a1b7133428c50d988b612aa86bcd07092d435602c8010a16316d485850d38612194a868c05f1d751eee2c687baa19f149c29b50cd81f20672865c62f08c9432626684f09e6b3cd420450c7823a38d2862c3f3081d430e2b98d02a18304cc19550bf8a9a13c285ec58b0b4942ee2b785a4a1730e4420850b78f121cc285ac4650abd42ce2ee86b7216316ec32450af87e238fe1bf8e3e83eb00cc0fa47cf84160aba26cc5db03ed11762b987ce874f15cc0df432587e20e1c2064323831230da13fc5db04fb00a40fc41b78a8a13ac26c4135805a04a40d181b70abd01f6388870f1d8e19943be81df1f0610cc13f827d064a0c8c09a83a70006117403e4e4f80ae393a856c5fb040942ae07682e2a077016481d50a98556031a853c5f10b8e41d2852c01902fe144428f46a1802a3f143b986a08b9f13942e750a38cd6032a3b0c70b0ec136f602c8dbca1430f6c204509f802a3da2843c033210d3f962e98fe4a13b163c72646a38d460b8a7c4c02d1f11426e2f3803720a9426601985e5061a07ea84bc5130871006e2e3801aa12b179c01b842ea1270fc473c4ee581063b92848c01900d13efe1268fbea1171714845508f8ba63da2846c5d3083a))) (q (q (ReplayFast.packedGroup 6 0x3d960d191409e8b16048914f23808245a272cc56321ed37ce11e90a69bcb008c82d4c958bde41d2508c061142131de266910e971f12bc89b4b8b8b0e45225c1c3d321992dee1ee90de96e3008c82c4b6b80423da21eac0f1202d06860238f8081d30684074409587aa02525b2c02321052c263028b0896a301348564b4d8bca451a2e7c0210b9d2cee3039096864701441914b2d8aee431a591c2311ef52c7e0258f6496370fd47424b139be61b5436e86db1bc9075e0d281d6961f0f6c0de4a258bc22892502c5e314092c1601b904c84ff097413f4b01806e3d1257fc3f5225902562b6809495fb159c1e985330b2e1e3c89f4ae39c6a06fc03f8eb28237046c0e04ac58416313a557c56b2231291e2b68a46954f0f848744aa3953e16f437782dd1cb92a7e107865d1d152a362bf85670b2d28de51c8a370abd1c0e38181c8950f0ed41d4829494ff0f7c0de4a6d8b0e04c40e447cf87ee1f3a2a0c45b0ad2150252ec3bb0756079414a4a5585620ad403f90d494a313fc62b4a47812206ca512c02f052207f250dc0190b8a17bc50d80690e221c3c74f877d083e148c8b74a1b8bde00642e285310a563df420f46598c4a1962508c60f0872163c63b81d4941b010481f4a099d3e3b1c7f24a05806a40ba4f9c0230ba6107a4f5c1a7035203323a7c5dd1f19066e2428648815b02b40cd89f3141a1d3c06c89ea93f700c422c49f38e9e02b40cd8a11145629b457183c103460edc2448a1b055e27cc504919b0876004c016802f140a27bc4fd80ab09c209ec82c49f3833628944f98a2b0862291c8ab4a2595c61d3c1e083b714360ad4341862714561224510c5d50c91286e3a780ad03362b8c5108a250d1a180c64a89eb22f2286a512ca21015a066c3a789eb142228ac5368a15144a286c33985ed094e28248cd843b005a28147ff89ee948f00c422a4a2594422b8c3049176944327cc056819b0e9e27ac5088a6d15c627fc1508047144a2824856874d0f02129c2fb8a1b14421a0c7e54a2593fe10ec5438a05143640142208a1493e728ac5718005155d1d3e5158ae31d1a001455780ad03363a3402d8a091422015c4f9805913fe17ec01d8a6d15c6283424e8fc30f46286c3c18a210e9e1814856829f161228920cdca472322069478f8a4723222c8c571819b1e46123c0d481a3014a09ec2338aaf14da29545328a50948f2c8c5718055009e28ac5238f230336123c81081a90346029413d8f2308ce29b452e8a658ba62992530c5d300462982534c12f153d29765a68b51093e2972532c02322b529862e782eb20b929565a880d914b9294668280d914a1292601185d303bd066e0d181a905220292056c19b15c628ac55780ad1456295452481a514b3016478f4a5587820edc0d282b1019229260708a64815b02b42fe8a54948f2abc515419b800a46440178031002602b453683c1076e066c524860314d2278c15a821d04aa29840218a59148e2b143898aa6948f00148c8802d148d296606a8a588e2729c40bc87130e89298606a8a6094d302b4524860314ab3e3c5714a4994922b8c0569181000a456406a8a549493066c00280ad14da2b8c0ff8041149239648ac8b2d14d21c3c3328f71040a17ec5b84a69800a4644016801300d20354523817b14d1292600291910062066c0328450833700148c880ad033611040168031149229fc0708a8c94ff0104017801314da29fc3888e9f01c234148478b7a94ff3f140708b7a949303845a8419b815a11040cd80ad0c0200148c8802f005a00c45368ae301c2292412a8b17171529c62e9907094932d445468d051676417c5bd419b815a11040708b1e819b00bc00840ad95be28ac0328ae3034606a406680e11492004c00c8017002a466c589819b015a10ec1488d04949303840668a2b149229c453f8aa314e2466c57e8031158929fe51580cd01c229245388a7f233600c457f4a7f945603340708a4914e2069c0d48aff1d9e10ec6828b83163e171c53f4aff9d1a2b1606a8a5c94e32b8c58980051e45292607080cd14562b8c524800500b62abc5324a49949203840668a7115472a8c7468a6495472b8c543c3c1076e198c74682ae94e329242e28e8d01aa29545388a7f80821f32524c0e1019a28ac030919b005a03548b28a87233600bc03085c514da03545388a7f0bda19cc3e087c31f363b1c1a884e1149201a47469174950f466c017802d00c22bf45238a8714cb03545324a8794da2b8c0d18489015609ec06a8a5120f629a2523c0d5148d29fe7dc8a718aba154c2a585591d1a29c2524caa301fa07820cdcaff150e178455b829103fa0c1413340cd945601940cd80cd0026006400b8015149212b422b4a4995c6068c0d48b13015a0a4457f8a7f0bbe10bc2778b0f160903365368ae3034606a406680e1014e2abc0528a4904f60a443bd8b011a0929262338ef7162503365718a6d000a00b45248b6508ce033474f8ef701c22c4a524c02f005a0014536827b019a3b1c76d8ac4819b03340d381a50e221dfc03480d502d62b542f7843309fa3a340b08a4702da2922066c1a9034a010c020803d163603345304b65834602aa580c7071db5066e5158ae30aba154c2a5855901aa0384580819b14e22e0c55789e3800a3a320cdc5ef14da2b8c0d1867303362c4c79180ab002600c4017827b15fe) (ReplayFast.packedGroup 6 0x15dc63b471380321c4a3a0c0690e82077a963c577037d4b161c2838b05c54b0e02b8160a5832c040fe85e10921030e0619216a363079c8d852bf813a04340dc52bd867a0e5a95ac3432569489e0279227018948a60039228a577001c00280c4a57349748e152b7805201e2061c00f001a030a95ac0f125671a9c171432b85ae0fb4195511987c24462058c12f0161046e2bb83e1013a046a77cc60b1df14ac61ed9028a02f191480b4f738b723dca957c007001e049a956ce811fcd3e2e7c59070a55707a414b52a98526189c953c5e10c91497e1e9925f24d11ba636285230dd14a96007800d018d45662d986b693a31abc4e84e938a5645625c1ce9317050bb61e980f905da2e0a951c02d02411aa635484d505c54a86170834aa53f082c94ec3f71d154a6e60980df1a4d4a662708de4a52f31c406a8bdea52b003c00480a6a527003c05350f187e243c2255c45b096612aa92fc0ff24bd4a4601280a69cf70fd473d528f85be0d32946c3f525170f642075289875a2962943c4bf0c421a62942c0b5171506b607c81aca5070fcc87852818ada11ea93fc3f1070a102a7f4c6010b793e2632b84aa865300b47f48f88838b49fc3e740b187da1d6c7228329038a07fc05882aea4ff0eec562521fa43e1cba93ec36f08053fae0168feaa4f700b46474eaf8bba3aba93cc29324db1784936527784260aba19fc33f055d49d61368e7524e70a54938c02f24df176c0fd526d805207ea935c5d70c4616e435b5165897e4592934c3d30ad603fc0ce526787ca100a932c027024140161f69004a4c716c435b475d9e4a0a4a3abc03720a50bb6397875705d90cae09c858706561d740e452618bae1ada92fce9305dd4976004800d00f1496e14c829524b300bc83652578886146292ac02f005a0c3a4ecc6c513b1494e78f805b009e114a928c0050245296615a8a590561493e0058005015149368bf82b0a49710b408f8eaaa49300ac24a5247a47600a418752458bae1ad42dc8622a4873aec71a4f1587ae3c5211ac23517d5490621a8456a47f0ac415982731c9148f626687d588423aaa3afc75f0fa948ee187921d03f148e60278f1e8c97178432547d98de21f6291bc2a7189d48d62668575084213c2919c5b70c95055e0ab8151002148c6916805d055d48be1f69070a14f1bbc853522d856a0abc915c609043d3b362ba8ecca45300140635227800e01e2912cb57004a002c05252238d3e3a2435a50c18d8a4302910c739243f1c9c0c1521d861e1794189501585b240528f4c5870a4a47a290dc26304d2014c110427984f20f1a90cc0270245485e02b815ea42b0df40338186a427013c03c521187ea3932907c575092148361be8184a417182c36652098d8a131c29181390a11481e30686cca40b0fd473c52038a8613ca900c5570a9213ca8ffc4d50a3139ae7358402a3fb1b1426387038b0e1c0a8fcc56b23f146d65ab8025236947ee30c8692a3f303ec0ce51f7809e014c15750f5829643d28fac0fb222947ce217909500620a4a8f8c3dd03de46c28e0c3dd03de47028f7c3f50819471e2ff91c70d9947b604881aea3d7153c04b808a9d7f014c75f51e3a3c61ce28f4c4c70e05479e5f5823117f1479616c8348a3c71c9c0c251e18d0e11428efc1d500ae393208cc3dd023202740dc51dd80f22d5c01381b8a3b70a8c6bc51d99406091c50b51d780a2057a8eacef31e720a628e9c3bb0525474603b82609fcb15dc7f251cd809e473403c51cf8bfe1b328e6c0070185472e7af805100f147266b28d670cda358a8e3c5b50c453f560278fd4a38b36bc5f5823f1b15470e0288164a383009414951bf80ae3bca8dec053206546ee15a82af0c1246e6029821ea36f0fcc72051b58016029a8d9c3fb1cb93e063218f80a36302741494e618a4a398282cc57720b146be7e78ea50432017428e51a981ee46a28d6c6f91a6546ae37c8af6a35302340d651a7829206528d2c1e5052d468e1c18acc9f173e2c52351a1879e291a8cfc5450a3146660278057032546261f49070a30f053421b851c893315142aa8498a30b158472d4ff38de209c41e34145828a3fca88cc0a32231460e0d382db1cb94536060914ca04302cc1f79020a07b12fc81e518183de3c928bcce4d00fe423a8bbc4bf1dd945d635a8312a2d3041c08c80109f1f18847c7504d8c4241328b2c4210929456e72381caa2b304cc0c1515387760eb4188514d817e00428a4c1030021451e0ea8e6502c945066998d750dce35b289bc2dd0d55448e16d8010a23315e40e0445f8562435415a427988be118413c50f784e60ae2874ce35219a06fa86fc02f191d435602c821ea19b00b405450c7837e38d401686d0a15b079413250a785ba0f1a84bc3c704e216f282dc3dd20b5423e0ea8e4d2117015c0635083806210ba840c00f02c91e9e22c87a7089d41ee2108490a0e302d42c481caa0bb108427b505b852a0bce17983c6a0b304740e04ae38aee2b8a826c20b207f01dc133447b896611ea817c271210140862c381caa02f0f840518298a02b0fe41e34a5d83ca29741874b2d87be2cb2802c1390b0e07227ffc3dd03ca297418b4fe587ba047405181c09f972c140fc802908b13f0e1ef8e349f1f01dc7c6c1e504d13e061ee81f11efb09b414a4f7b8cb619742de41b78aaa06da7b4c5f12331)) (q (ReplayFast.packedGroup 6 0x88c806536f849e2b2a812c24f04b22c541118b090f823a7c9b9936e83db093c01486f10dde15242ab85c90b7a2c642f281ed1662173c541818901d640929b9c6f10ab60f142a885490c163be42e48b25088617842f28b1916422cac20c8b308f6b1ed476f9372a7034de45b95373849e4e023dac24f04b21ed49b9936f009a1b745bb538195ae013456553739672013458a47b5849e09649c093730f694e161dc825904ba1bc437783b10aa21524303865f0b7a110c2f086990812168c37c5373a6e64e0e9bf8b48a6e70c849b95381849e088c9be86652702080c5655381849e1bc414f938116660a8c5d786070cd14e0612c937f8dba1b6c59f537d84ba093c11182590f7e2c24570537b8b621b2a9bcc6050cd1172637886ef0bce16f220cc5c909be11b420c5363853e19a2584c6f10ab60f142a885491612428c2f38ef926d9428e37890a3162a2cdc2f88fb91eb62d143358f10a1471bc42ad86ef078a15442a490a31df216f4303936326e31b745b053639f721b745d752d5974e3ee45ad50a38bc2179485185f10dc62cc2851c7bd1fe31b8c5d44b098de24d8c9b8937716120a7c85192d516324dbc7ad86051fe14b569b286ef25aa1d343c08f0f09fa4de436e8fd916c14de67ad86e70dba19ac7858b98a1474ddc3788b39166e17147ad8c950cd619e47408b3d16962d0c37a84bd0c912c269bb8b09166e428c7ad53778bde17c458e4b098de21ef49ba86050cc219ac7ad8b5b16122d8a9bac6dd26e71b9c5cc53718de21bbc2f385bd0c0a4db29b7c6dd16654db69b4936b8dce1b6c5a45369967e1b745cc5363a6c64d9e59c93658dce2da29b1d363168a1b9c5ca53639f724d8459b86e716a94d8624e93630dce4d829b1c44916794d862248b7ca6bf19945918b2f094e2c729aecb25164629aa9adc5c50b862d7a9acc4bd2129199e2fd82250342199c52453578462013478153558506077a9a9c04704620a8478153518506309a9a7c3db037142ae2fe860904c90be617c90aa9e0717c4781433f87760cfa933cee924cd487e07d921f23f14d3605a84b525b14d2e1b19266a69316341fa81d4a68f04bc775835b24414d161ce834ca68700642e5841ea683093c5ab4741850608ec3a05259860e49621dec3bd076e0d22660ccc117ee05f45e24cc182fe05e466051c5a38a08cc1138be4a67f138c47947498e920b5299ec31b0cca3e0a787c5fb1e1d1ea623b801d0f5137766828ddd05d70bac65841e38046078a99dd0db099a150c27853398b16436a10ec053043949460069250a66f18d44715335835e1e3c2ca53338a6614da8a2c12f07da456a0e0c5730381392e2b78e4a9f6b451432486f11f694cc61ec902aa4fb0f2c93e532f8afe149c2cb532d87a60672995c05922bd48262c39208a3db15b48f6510f8aee443a826c3892099286e0218a1a9e0308c478041cd87da07328bdc5d722f544fe1e9913e9677017c59d5329878202b431983af053101f6026807c857f17c415f500d80ae4032846c02321194c8e1e79322a64f0f9c1f2895ea64b160c44853239cd606ca990c5e3085d4b4e05992d2a63f0fa4536531d80ba30da3e8c3e90fa14c6e005800501494bbe977859897fb183c2de41cb8b061cac3968e450f5e072c06c859881bb03745df80db17f93d862478f60a6333f4c28b52f3a5e62efc0708c6284ef09dc3185317857a251a98ac2c3059224ba989c3b307520c42988c00f001202a2987cad901c227da986c477183103be0778122a3030f7414a918105314c2e04283c6a6130eec16c845ea60f002416d810b247541661ef9058a01713448054f2185ba3c8280ac1a5202947668ec824504922d028b4d1691c6926ae1e781b2912b15942b189aa910322541678880a60b178432853039eb63a3c77b5301829e4792621c2830502310a97fca3901b6284a7b6c5dd1eda194297ec5d70bb60c4297dc56313614be64338091135d4bde43a852f0fd536161f883f31d492f9e6c28be7044a2f826c2c23b045e36127e4cfc90a2d4bd61c781170b3920ae048882a838f160c38681c6a0170b6c805511b8b06446c0e352f381aa03645e852f18ace15944364f218d623c82968c117023e01e284bc3dd212d45262b3856310e5420e01691489ec3177c8414bbb87ba3d82443d2d106f20d8c44340dd81aa03445dd40d3879e0f3442640cf81ba034c0678c1885ff14cc17f40cf819e2f42069c0d301ae2eea977c735039103766318bfd01ba2efa976cea504c9456e2c1911b039120be049808f105d207e1f4915a85ff149c296881e85e70bfc17952eb83260c140cb52e98fea0d8c3fb52e7a5ca306406d8bd0a5cb037c0708bbaa5c70b6c08180f4a5c3052428c52cf80ae01648f2488185922202494d2cf12514b7e89183c69a370a941508d1a925324a416082bd11b524a649482c711cd4b762dc85b10d694b6e299852d0fdd228645082c3059e220a450c8a10582222296cc58307d24b5e2cc87350395225644482c711294b561188b50a5a70fbc8b152d191120d9c45a521d8aca158c4e0511d8b060fa488e5175a43a45d2967c2c905860b3c46b508180164202966c00d000a04a20e6c58702720732965c3f1081d497e357925e9ea33d440fa81b8a5932e2c29591e38262478a782ca0d1e0a126a4e8c5e50d6d263e4e8898e98ef) (ReplayFast.packedGroup 6 0x3a7c9a1841b173a119c32844dd8c2209441268b410b9218345598ba283d718440f585c90c1a4dd430881eb0b921834126938283d717bc308824d044613743948b37168e1e040f581e50f7a2b0c7ad47bd80321f0474f8ef708ce036c06a8a2f0da2296a394c4dd04461ca450d8b970086088c37785e50f020c343de90910e223a7c35a84db1f251ef650d8f748f031bbc4e847298e5205fc5aa472989ba2d7c2f7804304461e04394916e8f031e0c3c087150f8601a406d87bd002a28c45ad8a8913cf0c34512472989fa18443948aad26e21b4e377860d068e1b4a394c4fd0dde2c7c7db8b6089bb184412684dd0dc62cda26ec2230c22093455f80430032286c7c98ef70b9e137458487bf0f860d4484885ef0efa45bc2c284fd20ea1b8c37689e71692150458f8729030541d63778fb6961317bc7ad86e3158719ac5844abf8bde1bbc3b8877d22de1b5437184fd1f6e2d2255dcb250de2156c1e285510a921b6c5998ef90bca1b8459846118c222b2a51bc6ef241518460248abb0c224dcc768864d943e1b84509461195763b449b98abf0cca1efc111861126fa036c2f886f126b6185c335864d0daa290451b8ba88c9b4dcc55f86650f7e088c56185f10c2e19ac0208abb0c221f349be874d01b61e0478784fd0c9a41d4367860507024b545128a3ea0eb1bc46bb8a43146f0a44325464d8de2197c9af8bae8c232aec9b98abf0e9a19943df8ac31da21e0478784fd01b64df430886e1148241f483a46118ab615442a485570c222e4c5128a368c23172421893731576096c111838103ca41f436785c30daa184464a8d770c9a2e2283aca2517512b0e55f86650f7e1d341a8874b1d3e4dcc2f88abb04461bbc97f93791586179c378855b078a15442a490750b862dd45cb8ef90db62ed297fd2ff26f33b449ad80410be24ddc00c841f21223d6c7dc937d0a6219ac5ca8b6922e22e4a9bbcb5f0dc22d527c9c5c51f254bfe3778ac3087642b65ba86e116d141d683a86f10ab60f142a8854916ce2e1c77c8efc9eff2dd436a8b76957f2aec3778ac315d62aec9b98abf00824bfc3e08e9f26b628341118f710be2081c18d86d5215a3e4c35782c31efd4bfe9ad82230be2185c1628a0ca15b1bbc5b08e7f16b93dfe4de838b13293b463778ac2957f01041118f71157e3b440708b849ecf1c3c3be8f7f1e1d3b4655f93730b922aec377860501b63d9c768937d0daa41f48568a2513a22902856c6ef13a22ea283ec5e70de20c1c0f28ba91482123c3284ed1a6e6088c55d85f10082081c55f85c90c0a3b447b387bf0efa4dda7ced17925cd3d9e0708b889da3172430286070dde2ddc36a8b7515870c1c4e84abf844601047b8937316461724506829f0be242b43df80db157e181c3028ac314c62ddc5198f6700fe422c5584ac38b92088c9b985f1164601047b890ad0f7e1f0c1a880db157e18143be820706362aec0248ac316462e6497f8a6b1ece01fc83e8ab495873c3c27e85f12072126c7cb8ac3153a29dc02b8ed0957f1df453a8a3f087601fc5ca8b731f3a40e402b8abea15b088c0208f710b92179c9b98abb04b6012437886ef26fa4de43028ba7090a2e5432886e1215a27445d653798b924e043039378a703172421d8610a6fb19e47b453798b92283414f8611019619ac34486831ed22eaa9bbc6c51e1d4dce55d825b15c13cee5948041173e3dc43a687810bea10ec5c88b6d20723cec55c536f8de20f0c1dc82af14de19a424f860716d93cee1e183b905622e7c2538a6f00ae036c79d8a3aa6bf1bbc36586cd09fa0c6c7a4cf491e1d473e3488a269fd31bc43778fe8a0df1bc42ad83c50aa215245b08ef9169d14462888f92a04b1b9c3718b96a01b1bbc35a4fa382fe3dd60bc8a909e2f1b8c50f4b4b8dba288a584c96d16952aee02482670bb6186c5254ab38dbe2e42555c6f11e212aa62ed8a4b8de21bbc2de496d87621ed61dc841988121bda101c6ef239d080628c86ce83db2e2436e8b3c809309740f6804904022db2024c1ed04ba088c9be866504b22d041278b2900922ae43be804d0bf62d447c18f0f1ee2068414f831b1e2e13f47ba8b9e84030974127825903da10fc111937d0cca2d0459486f10786156c1e28551077215249c282b1173e110c2fa82a3040608041908ef9174508065cf8b59172215242ab85e10bca2e745d084f109be19c4349896c80931bc4024906f063e3dc42f5820126c62e7a0f6d37d0cca096412782230de20ee41df8b090f823a7c0f683490f6a17c45918aa90dde15442ab8aab14962ad40278fa3158610645588519009a1b4c7b88605157d1066378855b078a15442a4860b1df217242f085e5155a2aec560841908862aca7d1cab50aa2155c36083211f46146c1018ab10546404c55f4aa9809241bc7b382051ee22d145a4829f26f11ed612783bf077209640f6834926fa1df41e186ef0aa22aa48129377163a012c58f8433166613f4369860505624d7c52b81d5019107b6111824f04b22c243e08e9f0f6a17ac2f881ec8f6b088c9be86650dde1ed49b78b23040e0c6c78b900d0c161454369500d8efa088c3328f71040e0c6c102829f0d9e1bc427e843327013c5e111937d0cca3dc43be82591e2e2d245a29385167217dc59f4f1784464df43328f711e2e29dc5d7938516ee01dc3be8f0f09fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c5bf88eb170e09241238231141e2cf45908fe31df923ae1248247141e104c59e46c3841228bc24985db17fa176c51788eb0eea082424980490de21bbc5c08b53170a17cc31285bd0bfe180c5c48b210d8628d4938822f141e2ee42538a668d87172c56087710efa1bfc3618f0e96a728bc1048b530d0a2e325a9c6f11e3128be37886ef16a63ca42ed8a2e9eeb1bc41e183b90cbe032c30482ae9e530824218844e9d1f29bc1188a5696a7012424e8b53174e2adc06f8a3e96a712745a980e114392d4e3198b53093a08242498693005201241e183b104fe49bc24f8a7505322ee60278029009215247928e5b256d2d4e24e820911d6124c5a18ba708da19ec4e44b438de24a9a547c0df147523ae1048b5311d612745ae48eb91d62d642ed8a458dde1bc4517c5fd0b7923ae3ba8049048e09241188b37140e2c640298f9511d51dd63ba8ad291d728945b047758412124c0248a45145e1dd42ed88eb01ee08240248a8f24024032547c0f70a92155c27c8bb88eeb2914475802101ee082424980490a92155c3ba85e509f22d0c5478bb9970e139448c4a8fa03a3a3c5474b4396fe2e8423684e5121d1dd65228209092601243ba8a2f16fd1dd63ba8a450412124c0248b4308da19dc4884b438bde291447582090dde19e47944775948a172c475802104121bbc33587750bde185c7cd87c109b6139474f901d17711dd63358a450b9618cc4758021041210c402486f107861bbc1d88b7f08da107422987710eea00a43e281f904f63e845cf8f0705324dbc8398b28948b23ac10484930de21bbc5a18b810bc219243358a4516fe17bc794cf9b09b613945dcc6b5170d2d0e54a820908622d0c309844e968723ac07b92010412124c2188bb9089e2d0c02486f10dde2adc2f08a3b0b7a18643244bb9809211bc48784e517523ca480f8ba0951f17bc33b8f5a945f11b448a48eb80922a3c84c85570a9213c45178bb911d52ff63788a450c9123ae02482090de20f0c37783b917fa176c2de86030bfa2c841588b85054623aa5fec43108a52ee65178a8f006601245dc8209009242645c38b3d0dca2df2560c01d22c129163458b8c945f0124547820909261bc4560846d08de28bc2ed8b43156e19243458a449687176c37886ef0b7a17f424e8ba6945f11bc236804921322ff4517804921322adc5a18ff1173928be5178a410dc628ea5fec049041210c45fe84529e5312745d64ac1809208242498914951f08245478ac10926012448a4ac1809211b42378a97156e28a220dc6e11f2d082620d8431041211524e7c2491431082654a8209083615242ab84f115822d645d089cf0dca2d024e7c4df086215442ab8f290a322ae428089ce9e5300a4024904a958308242ab854909e200a402485ef26b63ca45af8f7520722b048258f291f2e08227bac77f1d3e2dac54d8f751f2f1b9c5a34f7580922ff2794c6e104113c5e27f8b32841308245a58f170dc62cfa78bc41b15c12d56021801502f201a2556c6ef0c1a45aa104caad083610c402486ef0aa215242ab8b9116aa2e642f78ed109e22e5c78b820915222c7c2d886cb1e521b32104c4310dde155c2a88da9164a01342e784e50ee219943be8f0f09fa3c2c3678b950636082432b89d49e2f19ac5aa8b91009215242ab845508263f8c2788b97164a2ff454884e504623e6a5fec02917730c140c7925d024d2ab620d843117722e4455684549773106c9bf8b9096972e5c54ac5e5152924862618920955b104c5564b1f80664212584c6d5152a2e5a55ac4bd0de92ab636a8b9688372ab42ed80490a92155c5848a9509e2106c5aa8b97156a2a4484386d9167d2ad627285cf0ee21df458f8ab51772246a20dcb090dae2ab458486c10bb62a5436f8f970efe3a7c5af8b470836421c2708a9a883700649a1841b1696119c5444bb9845e09145928edd167d2c2655685db00922ee45848bfd1aee2adc06d8a4297fb1bc43778bfc977310c437785510aae2d842ff8da917722c62584c5db0de21bbc5848bfd8bfe16f25dcc22f26bd2c2631985570a92176c54a84f1155a01245cc8bb509be2ee42fe8bfd0ce22c225dcc6230d222ee25fec6190c06245c1178b3296972ea45c986d71aed2c260248b5d172a2e9c5d780190b963e5c3bf8e9f0a3e2dac561cbad21322a6255fca9721322ea2559cb6317363e1c5db4aad889a176c02491cf155a287c31185ff14261b5c5114aad8bb62a5602486ef2132480435a4a898de21a3432444938092156c2a48493156e124252dc2a311d1289636e86d5166e3b445af4a1b8daa2eb231cc6250cda18e24f8c6d5143d18462ed8fe8809318440248ad68c23184412682510e5217944e8c7bd15c125b674f8f8717211ef68128781968e1b8459f47298de21bbc5fe41eb8de2192c324829108ce27a400e8ef6809307ac0248729140e18441288a170bde093450182230dde1e043718a1f144e274435a830d12da136c4f8866b1f351e063088251009207ac50b824d1406179478b47298c22094402481eb142e093450185c90c1a2d2a26ec689174907ae3088251049a07ac5a084dd0bca19465d086e5172113763088251049a07ac5a0804308621bbc2a8855709ba2d643288ba10db236a45d1465180321844128824d1682088c37886ef13a21ad40f2830d09b62a540bc80690e22) (ReplayFast.packedGroup 6 0x3c7c03c8ecf028a420c07a41f3800203842e486110bfa112c0f541ed893e127453a41eb941604f624e8a1c81cb2c7c27a401d959e2bcc36e8ae08027015c78f4001800203840094001802612b4249820900920f0c1d880010bb61844505802904fe49bc00e8299148a2dcc5dc80e4803b08243088013095a124c5a1868b16f10006000801c81cb128453140018002039400984ad09261bbc54a813d0dc21b6c5d48bb516861dd430590f2827b1bc42ad83c50aa215245c98b970bc21b5477c8b9881cb00040098049173a2adc547400181ca04f4570800116ba1bbc37886070a3e16f2000c00103d61ca42f28aea83d7000439485e50aae1524278801308da12b4249805503d6137c56e41eb8092183c487843903d61b841238b3e83d701242a885571f7e4652000c01308da19dc31984ad0926012437886ef03d6181c2de85e500022cc43708b24800308c42f886070cee170437886170f823a7c80e800126c63c0a0f5cb2f0d2608c4488413d81ca1bc43778a17143a181c2de85e50c99039600980e5140e11b450b866f0caa18cc256849300920f0c1dc84730d26259c48881f30562476402d8f951da227c451140e5802619bc32a8633095a124c02483b10a9200a402a80e50b821a4c0f5846d0f5207cc0f6813d147217943708a4083e7244432a83c307720ad483c8967054a3a3a0f5c5c100aa19bc32a83c307620ee42a481eb03da0ad452f907926a62c620f6c07f1e4a01e400881011c6907ae31983c307620a645188471050a252209ec20903e600a402481f904f615442a486f10ab60f1477c85c1002611b431c87c70ef23c7452186db16110396009866f0c662d642368b590caa004c25684930a92155c3498b9101ca17945d084f109be26fa072c013095a124c32a804907721ca47e58b291d160a8c4b34013841207b40f5801301ca192c5b640e58c221134505401383d607b40098209009203945a78b6d0b96176c09e90871da22a2c5ba85cf0ee211a45bc86910c4511a62f585fd0bfe2dcc5bb86250d3a1bfa09ec20916722da455485ff0dbe2dda072c61103d613245cf8b59003207b400985cb00920f0c1dc87a9147600bc23484dd20f2183c74e80610e520ad452a84390636179478f80e509fa05545d081c315722e4401f813d0e463e1a26ecb41173e2ca42fa82a30fba05fc5c8446983d6137430884c9173e2d64768846917422ca40208f7112da1d2a26ec61100ca47641178469165113260f5861103da1bc430384dd0cbd07ae0f6820903d613245a78b5d15561a245b144c983d607b426486c28ddb014455e46c384121b0c9b386f10dd91b0e37886c30ddb110c50e86070cbe1a2451346c39da2082485644c9899201943098454899307ac0f680130b82132476886c3175a1b845ca4659846e1962361c6f10c0e19a432f829f0cd611a41248abb0cb3010478144c983d607b437886ef099217ac2de85e508362cfc3718b4a8993184c03291d9002617042648e9f0f823eca264c61300ca476400985c10de21bbc33c86170f860d442648b950c0e16f432f85e50d122aca264c0191f0e3fb42648f2315d601242f290990d8513260248b37167e2d1c7f69099150907ae0f6801d088607b400e85ed002619b42e081eb140e092430b87bf0cca132458c87290a3f17949bb44c985462832234c0490aa2155c3078e9d00c23efc19d851b087107ae0f6801d0026170402487a908d213244f49259143e147c74f87c11f7207ac36a8aad1445147e0248a130a3e1b540008a230f9a3f0450044c98b821ea4319804904923ee43e08e9f0992496457586e115b9132602483c307620a645a68a410b9e28a418281f488d311a430991d91f721efc3e487c11d3e07b400e85ed002619b40249343099111a630991d91f721efc3e481ed003a17b4009866d009211a4264c65908e70a7c1519079140111a67dc87bf0f921f0474f81ed003a17b4009866d0c4a170410480490dda006477b846908e6035449286590dfe248414f82a30b0212a4264907913ca1d82361c729150500761048ad6802708240098b4f16de1b0c5b688eb14160074123823116722c747f184131efd00760248ab7146600743618b6d139e2dcc7dc87c11d3e3bdc2338b430d1e2de24e7c683168612f437a8b7891d7012455b80db14651b0e0248ab71466113406d8a0a802701243088013173a2adc51d80db0c97110c50b40138de21bbc00986070b7a197c2f086891755004e00981eb0e52178422189ce83d708c412484431401004e47581eb0de2004c5d3864b097e1dd2009cfb90f823a7c361804922021dd40098b0c91d708245ad85e103e7289483741eb8de2156c1e285510a9207ac96a8fb90bc21ca477c90a3175e3b4450d41eb8f823a7c02481eb174e2adc51f801d172a3fb428f8ac283d71f0474f85c503e6110c36185e1168607ac233801908391b0e0248b931fda1b8455f41f38de2156c37783c50aa215240f9860b1df243cc2f28ba90dc22e4a0f9c7bf0cca1b0c02483c30dde0ec42a883b90aae41e43078e9d00c21ca487981f308720a6452a81550a351b0e361868f1656110c1518a0d14311b0e59a82a3141a110c51341ed84122d9c3088b7f0d8608245b3861116fe1bc42ad83c50aa215242f28ef91da207b23bac6f126091b0e5c386e116f9082651782090eea)) (q (ReplayFast.packedGroup 6 0x2a2c5ea822f1a312a2e124823117992a1608790ee9507141c6a34a77879e4d2a53ac3f9028e0e0c83f4a6787d23d1251acd5b146a3512532d0190f5d1c4e11f871294870fc45214a6386fe3b5252dc5330f8d295e1f98e8a948b1cb43d7933294870dfc83f4a419ace351c2538c64947f360c11c823d044a36aa51dc527225528e60c6851c946b129c6314a338a66165a518c3db205528be1538332940f0f0c5034a2980020a4a513c3871cf928961eb89108f8f1f1c89f47a38a5e1e8a50fc3d91cf528761418a64943711bc2368c1c943307f41324a0f815a19e456f4a0b9a6e4c346ac4a0780020a52501c52d0a6d27ee00083c307620a524facd451aaa140466749f18a4e35b24f6d31f1c8e45524f4c131199d279616c923a939f1e243d949cd9dd2100a4dfc4af0b3125b607e934692cf15d427c494981f2060a490c00120a9139e934879509cd24760fc8ca2922f0e2c208491186fe40da487c6c519c923ce6c4822f17c523ae1c684109073141c67c47dd8b1e4b823e4c2d906fe0fc41a447c78f1e14da3d4c4ab0f1a1caa3d1c0fb26691e0612e81fa8eeb162c28b474b816a31c23a0c20919a11ca62c585188e470fd484e46ff87e63bea36ac58d0d8715cc2d245cd8b9a4d5234ec283149119be2a18e348ca30a04625464d8b060fb4977464ba4ce14da308c0fb194517de1c1930088e311c469e45f5804a27ea2f0c5cd0e810cce1998fdc8b9f03f407c88408b9323cc41c80fb0fe5138e01f84e2840f19943be9007040d147e2e3861689c7005c0b9823f00d1137e8f08d0889bb133490190da899306348e1449b97e608f45f0449387b64312239cbd301aa3192234c5dd191510662e58ac08413082466685031aa1082628084ff19b507e60fc8ca109be32a20fcc4e309c234fa072c5cd01c907ce62f86e718cd04f611e8ae081cb0a0c11c81de809300dc000919b21350006072813d16fa00042e480490eae07e459e8307170e1b8436b81f283f31b7c37381f3971217fc5bf413d800207cc0fc80490eae0c1c84c85c90892111c21d813d0002111c224841903f201243ab81f3060e172410486df0dce1bd43448ba3142e47643068f3a88330124000875703e6426418381f9098610ec22384490b920ec41dc813d0832082209eca851682280c59c936b0c1a2c5424d8237027908263738ba483f307e425e81f9009207cc84c8a9100021d5c1838b3f0b9217ac22484470876130c5098b9116d22d0c7d180150496010c5c980690b820d443e1936d0c2e18143368b9483f301240008b0503f201240f99099152200043ab8307167e17242f58449088e10ec5098b9116d23e8c00a824b008601a41a887c3098a19ac30b85c117261a3c5cd41f987860ec42438485053107ce02480010bce15242ab81f3163e13d49ac9095097e07e437a8b9a83f3012400081f30bce2c7c2a4855709ea4d642248447212a121c25f81f90dc21bd45db41f9942e036c51d41f38002111c0f98781168107ce00084470ca21b8c20d8b9683db288c50984ff141503d60bf8adc81cb00042e480f50c0a182c07281f303da07e459c849d168907e6373936526c22e5207ac1f301ca4dac0f9936901cb03d40f680010bce01242a485570826039207ac1f30c2607b40248001160a17242f386f10dde15442ab843f212a03d4783860d0cfa40f428b8209122e24740fc849d0a462da2104c5510002179c0f6843f0aae172407a860d0a2e012458281f30c26425437886ef1e0e40f433e8037041227342348b95048e2d142098b1f175a138c54c4469800207b421f85c901ea18340f9849d16d21b6c5bb4209848e07e424e8b3916d22ddc281904b156107e65b98baf09fe2e5207ac001212a07cc3098049160a03d433e903d124a00040f980f503da10fc1188b1d093a2cba07ac001212a07cc07a8049160a07e45c98b250c8a19f4118892483f3154400085e703da10fc2ab85c90c0a145c84a81f301ea012458281f908d2082484c8b1f083507e62a880010bce07b421f85570b92181428b909503e603d40248b050dde1ad40fc44698aa200042f381ed087e155c28b909503e603d40248b050dde138c35a846884132a2c54b8a9d04122a0a234cb7517522ed459882098c8a19f427f8231123907e63708ba90c8a19f448b89cd04623c5c58e41f383da00042258ae083db038407a804914322adc06f89e883d7164437a413d8e1e4cf47b340f5895a00042e485e7009218cc07081f301ea285c33b81eb027a282a0f5ca1707860ee4394860714021a4c50e82b10462296a09ec04900022c1431983c307620a642f385c901c207cc07a8a170cee17040f6807f086204f450081eb04624d5c302829f14461e8c84589f4827b038407a80010bce1bc43778f07027907b650b86f10dde27b49a98a010c1e3c1c0f68a0a81eb07cc0248001160a18cc1e183b10532172410481f90c1203d47ba866b08d2298c5b68b1d0b824d4a234c1f900920004582863307860ec414c80f51eea19ac2e486050c1207cc2f5849f14ae29dc5378e8f009a170430b87bf0cca1df42fb935c83f301240008b050c660f0c1d8829903f207b407ac04900021d5c01b83bf0aae03d20fcc20903f22dca104c43f000107e6319804900022c141e183b10532000421f80490eae00dc1df85570942298c07ac04f00fe) (ReplayFast.packedGroup 6 0x76e5ee804d1a3e35cc11e801f03b619e42e687451d8e0d443e0851f157e17b466d8d791b7a45cc81d4a4d9ae6293476387c100fb08f42e384491abe325403e4a4d847a006c76d85cd184209ec6bb848f1ec528366bc85ed0ce6147a4f9c0d517ba10fc6a8849f0892357a3d2cf031ad51cfe39f8771888e357a39fc44b1df501f621f8d50809b01f45ee804d1aa21cfc21f8d408e7f1dc439f8d5e8ee31dc4637807d17ba01346a88225088a463c6b98c210be219f4820477180fa2f740268d510e7e357c78084451ae51cfe03e8bdd009a110c6a8407d80fa35cc02686639aa21104235407d8e7e35042e98041009a35442f88aa900fa1f340708d77053e35e43318d5e8e7f01346a88475887611ae0708d5e840f10f46a8407d844a17c450686651e75013603e804d17ba3c740efc44d1abd01360708d5f002e01f411284471a82174c026873f0ee217340ef8b651aee09ec2338f16809b17ec02686651ee208146bc829f149901f66b9820717ba038406d807d1abd081e6b985c7229617ec1128aed15e23c746af820700362cdc39f87450cca1df43bc8b231e1e11242c28d41231a27cc23a846b0962131c3b042079ae601f661085c70bf601341128aed15e23ca45ee80171e7619943d28a0d18de0a7c03f80c700ae336c103807d00d13cee00b85c70e7e1efc0ef82cd0c2d3ca62e385fb044a3ca439f87710f7e185c33586791aee11246a08023149227cc0f0827b09b61abc7b78d7c9e5319948398b2318dd3c762fd8225093e31bc78e8d730b8e325478c87bf20e6308278ec225093e31bc7948c21004a41cc39f8771211a3c72794c225231e3c762258d409e3319f459b4f178d1a193a781c6e71a613bf60bd817519562c2c66d4efb81c22f72776c54f0a9a3bb48d487d49df312f49074ee9870e1b3a768c30720d9144600c85109d9f00240028164966f08f48314329a27e1e3c59b419d879e1d9c3b48e450e5a38c40b8819c836b06d41944bcd8aea2f325b7c3ed16dd2a5e1e58a96958300045604ec9834a46ca31cc5c10c710cfe1d9833e9d6b014c9a041b78a9a06da74cc00120ad2c560208b148ddb009c3764a6387e2298a749c56f21912a262ea8a8883c7174c0f14e8f8bae322a73dc00120cd1e062ed87809cd718fc8174afb80022bea581c001160527f600089fc960f00045834b1180022c42529c00114a501f6112807c9caf477c8a34aa39f022a8a15fc231057d391e1ef91689c4b0ecc9844df386d243026f8c3691d2506de2ac81b685e700041794dc385c21aaa6dfc111223136ae2998f449b4713442794c9984da405a4e6c9cd0b2d2f8616f8141189d0a865f08c990542370a62ecd1b18ba36461518c6a9b130f4c5234d8386120e5a6acc3f706a5351634182b29a6f120c0534b8787022e1a67cc58d03a933362618f269943089411e8dbe98231ae42b790be97372e6c60e828505063042646c2811bc931ce2c18eea96df04e45b74bfd8b16146a57ec52d15f92fce2958b2a97d3114412f844e97c7160c05e4be1854a0a8c6394bcd897e41ea5d6c44909ed23ce5d688f29773368c1188d88976f36441408c34975f308c06f8d60975b08ec1128be8975715c486b4ba989fe354a177c6ad05dd2cae2c3813116552e9625e85a8973f0fc48504b9d82ee2f4a5cdc2850502342a5c9c3a906910cae1ab832a896312c486c4b8d80e2079c1304b898c023eea5c3c20b1da92e160498091109d2e065c08de30dae37c25c0c6d90dbe38925bfc2b522da0aba5bed14d05692de600083c3140e0a4c3408a5496eb002c00280a696e704e41ae86c507da395a5b7c52323f92db68cb81c896d315bc2108e990aaa13ca5b3c24f23712d8e2b6809126452d766988d290db634aa5adc3fb1d091ea63d48a4696b304c4294915a96a703ac71a4b4f87f62cba5a6c45b09661c743c4870b01c611e42548065082a2d2e2188454968f175c7514b4587b615cc1d38b1d1c692d0e72691df15c52cf604680e2966f14a45464b1da6922c2c58d4a6da22a2c745364b358a620dec90f4b318b1a075a563ce451c6104f60008a07158e288409e4b2f8b1a3a1472781d496570fa4594d22103912c961e7837b1cd647e2273c56b01fe139a590c13123d12c763c98738963301cc0368010962b08bc7b84b0d80b242a2585c07f005a393a584ce4d075206fa582c01f0c2e3e6c3e080fd208d2afe0b68abe81af357c63780d717b92bf62b1859695af162c7fa4ab58d022ad2561cac3191a127c7004ac3893a12846404ac18066415a3c0c0290f011dce3b9909e843340cc1a68218957f005c01f8068954b000456346d3800213f427f850116221b4c5524abd8dde15442ab8da926d928260758189004e282255dc02d211908062a88557146e08022f1c6ef0a92155c35b86530bc613ca55cc65318f613ca55bc989126a18d44c84a218de22882559c60304ae46e2558c58115f92ab600d8ec91be52aae2f7851e945b00045558a2d16152aae141828114792aa633c85cb00460a0c8a74a2d850a28b2500c2250476280254ec6ef0bfe1b2a47dc46d11f52a6625a8e3683970fa41e78567039606ca54bc36d13d92a5614c829500fe3ad2548c3f704da0b6472f918303524ca492a8011259e49da2e7c037160a41a482945c98b9e17224f5c9eb23212a3e0048f5c9517))) (q (q (ReplayFast.packedGroup 6 0x45c46bb404d803e2f7400d8d41000635cc6b5804100f61efc3e1866506a22c8c84880db18de3bf46104045803e000c00d8b4a803f000c6b980451a3e013400f8d0e808b01ec0018d7300363504577805300d217ac2f78d510886357c6b5804500fa35dc2368a1d1a1e093c49085e5090901f60018d7300d217bc6a884431ad617b46bc80031ae61b840ed4069800635cc034866b0ce619e433e8d791aee357c6c086271ad61b846be85dd156a1922034c01b1a8201ec0018d7300d2171430b807d1abe3eac61087c11d3e35ac3708d7d01ca343c82080d918dd01f600d8d41000635cc2e287c11d3e107c26d87bf0efa01ec2218d6b1aa21b845b590391afa32ac66d8189141203ac3a38d0e80d3000c6b9801b1a8200840118cab1a1e093c84c8d7d00d23c4a03dc0031ae6092411e824717ba343c6988069882635f4001851f1ae501160018d73003635040128027005230846558d0f09c23232001c0451a3e1edc0018bdd03be01a42fe8d7900062f74222849d1aa101a60018bdd089a357c03484451aa2176c3118d810d0a12746bc406980062f74022807d1a3d000e0228d1f045e000c698801b1a82011468f8d6b018632ac06b8d0f04b601a402087730b9601ea06bc0410ba608a43b940c3800634c40228d1f210e1eda03dd01f1aed01a60228d1f045e35e46b580031a62011468f804100d2343c8438cab1f8a1c3c3328b148007011468f801b1a820064001874d06a2030a001c0451a3e006c6a080190006035c3bd400380d2343c0228d1f0466010400d8d410032000c6a88d6b08823e1c6af8d7d01ca16b42e5820500f635da072c01b1a8210745b5846d08de32ac6bb89e71841000e0228d1f0036350400c80030f06035e38a80c39e4635aa05cc057039e030a001c0451a3e08cc7c1831d16a20a7c3d080691a1e3c3c0018d771f222c546bc40038b0a010400d8d4100322bb457885cb26861074263856908b6000c3cf87110f323c8c284407b853e011468f8f9123b5000e22d858519b6006c6a08aed15e2131c20b85690f3e1e642848b6b1956035c019800300f602e47278c6e81af132c074854080d3123c022c069195601141288d0f04ae2f7412a8d3101b6308407287111d8e035c07340e581aa138c3d240d78036350402282511a1e095c5ee80db1842006412a8d31044603945248d7704f6122478b406980363504022825717ba095469882511a1e088c122874506a22d546a8844101cd011623a8d0f040e035c0228bdd003635040348cab004208ec2208d51008617843898a611aee34c46be868d22f511d60228bdd15de036c06a8c2118de00bc02c8e98848b08fc5384207808a039e77d8d5e81af01145ee8069195605e40b68d311dba336a022c0451842037c0ef4045803635045778e7b1a1e174c029915f0c0646e41fb831b00d232ac01280451b7a0a9c52a844500f235440a08d6b19b6012c073404598de035c02284451aa1011666d8045003635045778e7b1a1e174c30191b9063601a465584311ad6039e10480e681af2bbc73d8d0f00d232ac76e8d31003635046b5823920bd01a606b806917ba11146b586ed041101a623580d70c06006c6a08aef089a2f7400c84411ad6354410480431dba01746988ac1048a05fc68790a500d235f438885d71d8e173431140d781ae421c687820708ea11345ee4475803635040118edd19b600fc23a877b0e2a35ac0ba823b00d1173600d8d410d1a35dc11d869c88eb11d43488d8088eb006c6a0917b1ad63e1c6be420781ae11ac5ee8053004e063c03c40d781ae2f7433180d717ba010c698801b1a822bbc122820700b236f45608d791a1e17cc21980db0efe308474f8ec71575081e63780d701aa2f7206bc6ed00a6457c30191b907ee2bbc73d8d0f004e34c400d8d41069a0b7c008844d1abe0364637807f184208e48c7401b80361cfc6b9407d84ba1eda00dc4751a1e035c5ee84491abe35ac1038d510bde006c03e87bf0efa40e424f8cdb18de2c2c78c8c2080fb11d468780d700fa2f7223ac0d717ba006c28f8d7d09de2814889830d213238ec03b8124840f035c21f8bdc81af006c4f98d73040e035c66d4207803627cc6b98d6b040e343c8438d3102fe0194096819708ea354428e82090e0a347c12882450ff5081e4f98d73040e08ec4f98d731ad6010c00b804d1a3e283466d817500d21c443878ec70efa40e42f98d790b9a31bc24f87708b9b0aac7c885cd1aed283600d89f31ae6035e03284471abe035c5858bbc93e7006c4f98a050a3e35f24f9c46b090e036c61047b7809a343a3d2ccdb161631ba2e0c24d163d147e3708d6a891f013468f41cf818e073c985401f9ad6147c781401b8e7e35cc00f8d6b0036343c247851f88261212247c7a51ae512163708d7c803f2f74235873f1ae6007c68f8041049232ac00d8d0f13e631bc2478d79090a35dc33c8f690a3e1f0a242c5e7090a1a0c7f3448f808200dc3e680db0b8230846bb848f05221b4228fc3511f8a35aa0edcd810f6e35f200fc73f1ae6006c68780371ad61b843738d7d1a620934768401b93e631bc39f8d731956007c11e8a4d03b635dc28f87c11d8e006c76d8c2104f600c424786d08a3f2f740268d1f1ae608f428f8d511556036c3398c211af201fc586451f809a347c6b9823d141a183c15586270cd1) (ReplayFast.packedGroup 6 0x18fe323863f0b792df6937875708a908d611a841c96d703640688c4696cb0b3c1608964961309b45844b438b1e02fc5a1914c8d57134c3554b51801e2d0e26a90b496130f848d84627812e282215bc26d1cce0adc8f88626856f0e3c0f2806b056d28260a68b089027025c5044119823226f440983e91c764d342b28dab1039205e29685331045204e71d83e1037a487408c934d1379192e917899c8c4f025c00845f38aca272a1abc3e10a8a13541238e35013a049a08cc8d5137a0d5c08c8b5086af17cc08d89bd226a38ec1ab9135072e16441bd91ac86af20744118817102612e429683570796192a08dd1350b1e38ec1f081a3099a15dc5968f2f0236189c5a18f651c6a094472783b900b6157c2908b5588ca16ec2db86cc96a32c8c5a7496f858625ba5a7c2c312f12d2e161880c966f0ed48ef8f1a9647163c1fd8e4d03aa054c8a64b158a5a22fa2f9c8d5029244bc58a8b230be60134161895a964744bc0a485f313092c5671d83e1037a2c543dc876d225a0f8c93e89bc962b160454c8afd0aca270a586c14d21c12c260a1801095e73c6c1e34af180222c648864aef886e1462576c1d502a61c8c1fa91df07c2031c8bc800704a24d3a560c0970116151c12346278236189a324c05b002117ce2f9810f0c92440a542c3e1150908161028d8a957f0fc49454abb86661ea47bd82b0956b00340028126955705b465a4aa984e63aca551cee106e1298662080d119090bfe17f8d54949b3dec34a4a49842a356250ec4bd1437108422846eb8d5e1baa508c3a324bd283617f8d6c941739ac2de4a09813a0042258c65709611fee1c88ef4828b0fdc87c413f8ff61312026c3fb04da0f84452804d0bd645340a291eb1c99013609f8101009927ce1e981b28a8314b42a049e78b6a3ff20b4c05102d127665ba8f1e939f42cc92d4921837a3e9c1d49178914b0f8495f47fb84da1a24347845f052a16c40fd473595321cd49174235849608d2386c5830e1a2f8a3e1c10d013a4d3a3e0c36919c91ede26186b88f531bbc6d645ad8ae616b23a3c3e10e8d1e9e1f983d904da3e7c73e40e781ce282a3d2c589016a1ea23d0c3fb034a19141ee826d1f0241a485389fb01423dec8c18b7c8f3f111c278479582ea33723c7c0df180d1e0e227860b0f4d1df632280a322c91dce13683e107f606947c090a723e23dec15a8b7d018202fc8c185491c8d1dc61ee8aa303ca18f47be437393b2000a178c38b1f19072e0e580d101be4b620eec61503ba0dcc178464180ee19023a6c3fb16b6075409f914c8e8f15cc1d38e35005a0fe420b807f1d09106687984188e7f0fc41c290a08e7b3dec52c44938de6124a38ac42522651c4e36f80028e23187434c470f86fe3c52382c4d3226d1aee07c83751cc5185e1fa858f0c2e1c8a242c05b09091a862c7913d03b11a761e5934a813f026404f80108d1b273c057466f837a0ea4896466380623cc2088c4bf0221192603f81932332009400846278b1e13342bb81a303a63934584913d07723ef230bcb0b03a917ce26a8153020e4002254c581095117ae1fd914d03a1175e1ed83f51685081e1fa82071a0513062b884c10b4517362c58f6a8b833ac4008842d09e516b61f08e39012e38d404e8b4e8a831abc6b444e78d5e139a28fc6cf01e114263ca91f889c71bcc94544cb89863d5a252c5711d71128e1e78f8a891f0c7c6d944898e7a41c2242c58f21b50dc60338371030d11d61eb8f0c88e302dc05a88a488d7174c288441d9bde2fe41198dc0883309b41d582df052a033473a423d8f1e3622088c4210aea0444887823d1fae1344267863b01322c6430c845881d30d8c1b4835d1021039e07380e8824700b49498122882f16340ab81d486a314b4466431d8c8a3a52153c50309fe337a12bc31504fe0662128c0110242049c04b92c6848f0f840df424599be339427f8ce2847b2f342aa87d4840f150c0ea420584762faa0f4c22f17c9077e26185a883b7188413241cf8ae63d5a078c6c5000503a650d8c1481cf282c50d847081cb47146d78d9304522fba06bc6571af5030e0f48f7c80fb05dc0b98bd280f7272c523887e80a73a7498c40458d2e189c34c403f83de448a01ec05300521794490401f861a1aea00dc6d70005006602f84388007007c5ee846b008a347c03d801f17ba006c6a08019007a03546378059000635cc3e08e9f1dee119c7638aef15e600fc20c869d1842343c03f8f1f005e031c1fd914d1e4a02a415383e1078e03c4076804d8cde075201fc4ad008a347c00f8bdd0036350400c803d01aa31bc02c80031ae61f0474f8ef71f261efc3be85c515da2bc46bb804d0d0635e42f6803f1aa235ac5b58cab01b6308478f8b0b142101360228d1f003e2f7400d8d41003200f406a8c6f00b2000c6b987c11d3e3bdc23385c51ad62dac65580db098a308403f8f1f005a2d3c063403f8ad245bc25284a3098e036c844403d9ad601ec0018d73003635047dc8d79008a347c00f8bdd009a35dc3738d3100fa00f401f8c6f19b60ce481d407d800635cc3708d7d0dce34c40228d1f003e2f7403d801b1a821a84655807d1a1e17942e0407d80320a0c2f080698a623792026c0030036007c22c84550d0645c2022c01b1a82007c5ee807b000635cc2e285f100821f346bc80451aa201347ad937d0cd6)) (q (ReplayFast.packedGroup 6 0x6cc501826503ce0a2405383c7001e1dbc95986a3177a13d2023c1af099a04640f5811b080a0e2c1c2839107b218842d780c91de217d40238645207a48d43ea8bcd1e7e1afc88f4047a5e6096412986210c4a1a0425a8c631aae34546828d5b008e171c3e641af823207ac08d840507160e141c883d922920724256868f0d2212fc312876b1d4a10dc13281e7035e0324952858f0bc106be39181ae8c4b01d412c8f2c8bf34a942c791df0bc32cdc54a41c982320e2c329866b0c4216bc68741b39ebe2dd45fb41af88e6037496d808d0b061c342cc87ad0f5e391439687ed036606bc1cf83d3039205c440345af87b2163c2d745c38a3a134c73f45af8e4607540a98f9d00ea096459b913d00fe0a4a08dc119080a0e2c1c2839104460f641ff827b034638ec0f5866b0c4222bc2bb8f2f023638d40df8813019200ec21b806f08aa4bcc23986630d1e1a244fd85f9049a017428e92070d362bb42f080d5054a2f545ed8bd705aa170c2f686250ea616ba2f0cbbf18b631a46288175002e1782576cc6b01aa2f622fcc22304f6099414483c721fa000c2fc86db1a3117e62fc8aed22ba0b52576cd1b1b2122be08c81eb080a0e2c1c283911a8212b43448aed0192205c6b388af054a31926a0c11907160e440f586530c4219ac2028aed1a1f03249798253096a35746ab8d1518c6170c9a94aed8b1e2bb2671c8af0e1a2352457c8af1019330674a8ce3052932d605a80b711511a860078009254a1a82655d273053132266b182311a2d2fde949815e96ff4a3408c4b4b96d6322231fc6ef0c7e27ea502c199140a115220ec44f08ae08de0159320846b107411a8bef046e36ba5a1cd05168609041138db6968737641158da6935b33045f789ad1bd12bd602c804f04cd2b0613683d921ca3a520b3c16717862f3c0be8bd288e30b442384aa38b6240b248ec5590d51139648e8d6909ca34e253bca5d1c2a19cc70e4a5d8ce219e470b47cb834e1f2a501cea51e6e14724d6c17b196926ae3f8870d1019206e2b2881a808b1a5c0228668915f14dc3d68e45114e160c457497d97ee03546494357899a0d5a354c5570d520f1a4b4c0111026022a464c56512d122be775895e915b09bc56048ab87a62192451c0fd0a5e2a8c2ca4119823226f244fc52d1365222e5b2890c910b113c015845690a7045c91e476b88ae11543479095052e00c4796436f87ba29720e5c60b0bfe115a08cc36f07ba222c08c8645039609b414a81e503a70b3c49341cb8396222c08c84bf03a6164406486f90a7b358406c8c70890b042c3ea442d899a145c02f8f6a83a716441b791ab0c8a15d426683dd034a163c3d0855f08c2423c1da81d309020a620e9c58f085a44f480581d3090a004208cc36f0396222c33584db023209ec2c8853d235612d43b5829f0df22bd46b08e5f059e35b44298bdf088611242268d531a8635d42e28b7126ae344436d8d2103ca3afc001485381aa036c63889d918451dae29e811910a514f61b781cb111613341ee8119034a163c29e826d1f020fec8538f7b056a0ac48c090f30c1a183c28b453d86de072c44585910df244d4266876b022e3d5429e87dc8ed7164437c8d6d0a662d2a29ec60b0d9a3ea42dd84f70cd210f421d869683df0b4c16182cf11d1072e1b78d5f0ace14f40e581ef0c8a41a404689ab0ecb1cb43d78a9883df07bc44f8d5e839716440f791ab0a7a357c2b381cb079e0dbc37d8af51cbe35043b282d3269622e23b2c76b0eca221244fc5670396227c3d7872d1955227e2b38a988f270f9445d453d83de357c2b381cb079e0dbc1ee88ab0586228c9a582cf113e220c16c838103ca2dec18786ad01ee38cc397872d0f261ebc72c853d15f922ae6af85670ed61d9454c41ef9abe159c1b783dd023216440d28a990f5e1cb44d5808d169e09b41fd90a711161e847c08e751d9618f45bf857b000207bc5a1488b896a2d3c1b785910df635842628e6905a60b3c491488593c212ec501485185a61fbe16189768fdb14b44188be310a10dbe68787ed06de357c2b38a990f5e1cb46c4932d01ee48f44d647ed930a0dbe08c897d06de159c0e587ed0fde2a643d7872d234238cc07b923d11911fbe2b381cb15321ebc3dc872d0eda38cc934913f0d3a03dc3f788b7059e2b341c4888a8fdb159c0e583cf15321ebc3dc872d0eda46847198a77115a03dc455923d115e47e43f68acd07120b3c442436f90ae0f2c1b78d6b0ece39148c488349ad7455441a497d9abe159c54c87af0f721cb43b691a11c6603dc687923d12fa44fc34e927d059e20744cf83e705a624544b5904d139125f653b913512f9343e6af856715321ebc39681191a1d357e08c887e9ab3159c0e54d518ace21926a0c2d313a9222e9a6888a885b10b405084949a6326cc4c2926910cd347e16782c311d9343e4ca89d724d221fa671c02f1e49214e978885303960b0c45448538586214a66dc3cf10fd32ae8d088c6992b10a422a4c8d805600d40c94c6f871e3e3a623c3e924f9308602b8eba982b0f8471a4bf98b064b5a5f5c62d02bb021c23240e982ba03a45f5415d81d22fe20aac15d02aa0042603c1e51c792fe61bd836f101d2fae40a837512f5260e7a5898297cb0da447c4bdd87c2068c1e38ff304da19a2123c813048d2ef62a2906a8c8f16c42ff842f08a9) (ReplayFast.packedGroup 6 0x3882174c02b085d097e2e385e100f109269598af283433a947e4411987b243c2022c6c7254100ee08c803b21ba01120acc249045e370209fc60308a501160d0803b02320f6412f928d008a013c8e6815923aa23ac9364045823200ec02281a104be4a341748645097e1a6434a813f088a112c050809b15da2afc1758a0923fe2c62175d1cb1fb61472174c119007606849468c7105ab11c4493425f84be032401d929685572aac67341a18076011408c82a507fe09ec12f80c90822032c63881a11af50a96322928684bf00ec5bf4045823200ec1ec840f07ea01146bd80c918e2036406a8d6117be110c2538d528343088c15280d517be097c1298d751a4219cc2f6874903410a2e63d913a84371dac28e41af97aa188a022c1190076011494680c882b33bcc79c8292808b00ec08c83d902b201142fe8f910cd209c414c829508220e443e64045823200ec0ac81af08220f6419280cb1fb6011451c41af823200ec0ac83d9064a42e40d74159807604641ec81591f2217f410d8a2524fe19a41388caa843705642fe8f9109ba00ec08c83d901961a1c7ed866904e20a5414c821b24e20a2c1fa92f32396111428e428b93f60f6482d840a843704641ec829500760aaa0acc03b02320f64965803b02b2032c7ed821b008a0a2c8da8ef10d060a5c28e8051256d0a2e01d81192562472c28e421b82b206be10d8a8b124d056601d811907b20bac2088159019618943418fdb008a0b5408c83d900761044312891709ba163c1fa813f05161aa428b4159823200ec20884dd1ee60ba41ec858f07ea1a840ec92c502b206bc00081e715e50bae01d811925620b52022c4430c0e011216ac4b505aa14cc29b87ad1c8a16bc64942e9896a0b54299897c85ab206c4d542ab84b6104209fcb6b0f1e2d2a023c2e905d500ee08c804704da0fcc01d8aff027e07ac18e8a59007604fc08c804703d60c741ec826d0c8a0a542c882d521fe2bfc1f982ab0d121a1478f91f7064e0cb61c8826685ab0fcc13683d91d5a1bfc304863f0dea0c74322868901360a5416a828984260a244f583c685ab18245b392f2827f011c09f8119144e00ea09fc119008e137401d90ff15fe0fcc13683d90b221d6409f92bb1dfe2b0452c880905c616d474181d783f61a0414a413f87b21d6487f826d07e63ab437f922d0c1246e4002813f25e500ee08c804707e609b41ec859103ae1a4474a8295007639f489a90af070a296493a87570dea1a2492982d48077075c08c80470b221a4474a80a104da0f6414a83f31cfa2c8c52c86f50d120b5478f91f700764c3c179403b896a2b6401d42d58dfe3ad497941d78232011c1f9826d07b2164426e81d71cfa44d4857838503d60b5495d8eff16f22b0455d8a590c861a243428295064f1d5c92942d59d5a1bfc196880883af046402384dd07e609b41ec85911cfa075c25a86f500760bcc8538f810e7a3b2a01dc66b1cfa0fcc136829f07b20ffc13d8399044615ec95d8eff16f20f1c40392b3000618f41268a570d021a2454a8ccf1a2a00ec16a83271e5518f61368ecb1efa1a0452c457b84da0f6475686ff0d02093414a41d7808e046473e84dd07e609b41ec8723164607ac0eb877305e6460485391c11f023b2c340863d0d161a3c2de803114ae183c22941d78b1e0fcc0ea81530e4602fc59181d71cfa09b41ec85910d520e645848a9503ce2a7c31e90f31d96119437786170062157c1e3857b0d4613da453c26d07b23302404c8090cba1bd2404c3f304da0f643ec83c70cbe1a044fd480780ae3af2348c6450de913760568a2b083318cc8ce428985c2085420c41f38d5e232a023c11907b2011c520828915fe03240f58691205646bc4938cff1516322422188a7196a07ca144ca41008e04641ec81eb0d1e27ec14480c9254a48a40d2858f07ea22bc59b905b08110a2652081eb097e1a4408c804707b21c8c26e83f1215e102414490791fa20ce428e4289895a249c5458cff19121124221802920da412c14488c92676202226ec047235e011c52084ad023207ac25f8723124e1a443478a8b19fe112422191cb00524adc28e880703e2322414488c9101213745968b1f16ea4142603c2f305252026299852d25b61c3440447a38ace1e8a520c04702322904064858f07ea2bfc7ea8f9c97ef05cc6784bd5886a17fc28e4a41823212d45204aed8a863de2520cc630e4632d2501cc7501a230ba314c0870c5122be1fa8aff226a0e6420448a780520e3451c880783f61fb62da8e888f9b0e34938466398ea03545f6404782320f640238409076a0fd41f880c903d618843e684ad0d1e1a2425f8299180e0a540f3866300ee01bc22484431482205c3f881b325221fb400782508fe33cbc409466382320f6420482671b0a198c50287aa8cc704641ec84091b0a0fd41f884550cc606cc5ba8a028cc7198c3d547cd82320f6420483f5019212d43e647ed89ba452440b8ce28f9b32d4631471f8a6e1c7c071476b89a61b322d7c5af016a229a3a9c9cb1b12265234dc60b1f5117e6137808a8bc300ac01384f28b8f014402a90da8b5f2f8c46a4289839217cc38641c98a661fc20d7c2652156088208dcc6d01aa2f6a023c119080a0f6408d81eb035e011c3478691097e18940e480c9245217e20e4c9fb099a0e2c1c2839107b21c8c06e919d16ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaae155817902e632720b7cbcb17de05bc5e242f187160c4a152c4bf0e21035e1528b4f240a164417886fb1376032c06b42f1a62e0b04637890c854b0a945a782f08c2f158c59689b085e326f417888288ab7185c04a42f181e2156c48b803b0c8a38ec4ee8529096a02dc1608847234a023438f80650c420bc248bc2bd12b1185e2bc8d030c2e06fa2adc5910dea4ac4162887c84f3156c13c47a38d8a26a2152cb4f135620a44b8856715321ec439384b5057a16042c889590cd6191429482a50df228a44eb80fb0f46485448b4a2987ea19145e691650a9e45e248bc08d234a249a152c91716ca0a944864917922e2736160892692e30b144f0495f8d9e000c4af86c512e124fe4a886c5127d27164e286c5133d26fe0a8900a935703c441449a58cae27824c3c52713b926060128c8e8ebf21fc89889588dd32dcc3af86e88b8315d42e0414182824a3a4bec6771a5525d61d5900292db35945eb817b194d25ae6518c9b02ea2f0a4b4c05f02c125260758f08843308641a449358c0a16f2496c005024109be137855e88bf16c4740845e922318b4783490587562e4a475c37f05b24bf4311917f0bfe298a375c5310dd50dce367837313491fce1bd8bf2839b0fdc3f9412ba41204ac0e6480f871e16723fac7370399040e081811300210dae379928c86bf0dac1af8ec486d71fd41b5880e89eb15bc27a48cb875a09cc87448c99d5a296495d8ac08fc71f8c611451f8a3e2772457c0031cde35a436d8d7091573c1469047e58fca206407f88109147459c22c47e3812602443f1487b902638e2434c7970a724512415d311249e058240dc81b10aa03f4434481b81f203ec4c3479787da1b14381472b8f2e1caa078c0f113951e5e3cb8e60902f04cc09888b490170e048f24809870243b2403c37f20691ffe033920c8eb70e7c5234753849a438a1b8c27306e11aee16989e08d1f0f741368a291d91175e1dd83ad062503c604a80f113ba14a42cac5910df235b21b7c7cb024d03c604a836f13ba02542b280f0840f1b1448240f1840e1b3c07889a8840f14a42bf85970f621c9c10383a18e7e249a103c06706fa081c0c2813111a90dbe1b784b910fe291435d436f86de15943358529097215fc2ca87af0e5a1eb43ad83d90b221bd43a9891712220e8449382d110f90dbe2b2866b0a5212e42bf85950f621c9c3d7872d0f5a1d6c04a87530ffe1b3c1d0885f02661b146f8836901ee0dbc2eb892686df245c1c58ddf0d1e0dba1d0ca47073e0e846f989a88fff19ac2b28529097215fc2ca87af0e5a1d4c1ec837f0e1e0b644bc82c1124e079418780f723da21fa3a9c75310fd081e0c3818501ee04b410347f98a3e22ea3f8c6cf0fcf03c44ce47cd8d8a22ea3b5c133026222ea39ec3ef16b106761e785670b060fa40ce8597139a1cf48ad45d780ce0d940c244538ffe449c3f340959396025441441c98c6a26e20d0c2d312ad025604a803b03070b244ac4095896a02540e481a10076163c4ac89bd07f6175c85081d5102e0d5409685370f621c9c0c189d7058e03f449391b71329025601d85810aca16643d7872d12b2025443f427197d61fe423241c99052072413888d486e30fdc78642718b2209c437c85331ad909c625a82710f5a39142c18eeb007626a41b885650e7e42bc2298471858e249a1b8c5770a661ec4393873f215e340c4ca80f706e2249a138c27103931fc42c184b9039109c601d87af0e5a1dac3dc876d0f5e1cb43d68e45007611c471882710d2f0b2442744718d2e1ebc396803b08e11a5e25c85830f5e00ec34b90af0f99186632e8618895f15942578e36842f085c15941c9839214da402c7cb04a11fe613a82b08fe7082c7d687ce85130004144419d879e1fcc0ce91550e5605dc56347f39c660f3c0ce817d22a911c623888668a5f160c29746978f5a1ebc722872d1dd61a5a3f8c5651465172661f8c09184e30ac6248c3b0bf608ac2e447e18c6a21ea35dc09512b114be297896c88a724d440188e3114625320d0c1a112d6068401d82bd1295068625c81a108a61aec049880b12ea18d499987af0f0e2e3a35dc453007624b2229c2bd00762562205c5330a5a20020d0c1a112f10a8e049882a8343102c22981a10546163c2eb88168547160435d87ad1c8a3fe40e441a187b600ec3f083f50b1e48440ea9135218e0a8c2a281a08fc314dc3d68e451ff22352229c03b0156114c5c28c1a88a714cc22942a39aaa35b468b868905451f36396887f012a296c49b462f8c5e11923c9c63511350a8e1518d668f1f1f843fc80ff0fe51a5e42f8095127d186630c86968ee70dd44a4476b913a025441a4749857a0b144ab462f8c5e0f1a39ec16f14c91bfe78d8968833b159c0ce46bb8aca26fa354c67b14b91a8e1f087f08d430f4c35d4475871e2a1220bc3f108e90fe61fc8416807b093c01e469588423be2343c3cb115519ce1f487928cd700ec4ee463f809e2d5a31ec26d0f9d18961fb8b86836f155c0db45ed9cfa09b41f9932907b2301a2e4c5c5160916be1f48b6c8af705ac2e444a787ba2a42138c3cf1c6605bc8aa426f84de09c42324471812a251a229c2bd1009106607d8980881700ec98a840a84ef118c13b440ba62e25921ffc0db179d0a26136828883af09b40eb845e864f02b420c9328863b3a9422b42eb9626) (ReplayFast.packedGroup 6 0x4a40d38e1886a31264755424b8aea157c23085c0847b0f3429689dd049612d433783510b0208f442743cd8a5a277489a824b0a5a0f344ee452d92b214b41258b0f059226f211ec567017a252c49b823d0b3114b64ac857f147621fa238c60b1f75103667a8e110a0237e21e6c58f0292133428c8f550d3648d2125c18304960f3448b8978879b26f44ac83db0eb211c2125c3cd049644a44a743cd849621d215dc5631531092e43f8563017a1d949348aaf126d061e362885e827340c431840d3822601cc0cc40bd85ca034c06b88d505ca034c05e8527012a092c53f81870272034c4bc82bb1aa104e617280d3017a149c172809504962c3c06980bd09fa061c2b390930271092e17280d301ae23541728095079a034c05e824b030d0f368c29148849713f44c3418781a64b4c4bc413990ba04e443b40d381a6061c97a8094830f02540c3810f101e034a0e8c2d91589067603b8196830f092c0c39149012a07441a88527033a27741f983cd0ac10d46894887e830f061c1a8824b849625642c1912b10fd0f3610585f6833b06746ac852d1091034e0e88b2d03a2034c1e685950c56103404a8117130e468c6a887228c57061c4194595812a074408b80d3079a165420680951aa2149c4ee91a30e3d16560c3889a83a310340e845618e6a14b449d41d181a60f3444f40d381a62cb42ca40d3879a034c04a85610b2a18ac20681d1121518ae08783df05b20e0c9234595879a15842c18595081b0fcc04a838d07ae1644315840c8b2b219489589448ac3061c04a90ff11010f3616782a38592238a125c18711a90396151882f112d034e04a80e507060e341aa81870b2a034c0878e5b165a064c2b0812d0c760f3412584b50c990f362c185af079a2132069c09501ca0e0c1c683550c96160c3818117032604b40698d510e3e1c8e39a912910b51c7e39a893881a7034c2d747038c96165404a80e507060e348a487030e6a092a381d1492699192e04a818701ca0e34440463b962a0b244b84595812a03941c685948c3712d405a8bf8849714b44cb41d183a2160c2cb87ad1c8a0b3c32541d194ce4bea072c5910c56186c04a81990226065c6b68bdf1a66039431d824b03a11ac674e821f0c06115a30dc187012a06640878e530b2218ac6b684b50c3518ee0a789868c573c5437c461ba64a14b447291271081166e74e859b043d186616c90f506e2040a0e8c1d11ae90dc60d483708c2f458c88e83ed133517f641d83631079061e0c383fb012a44b44ee85910df227c214ec30b053906762968940830f0fec73c8095935620a429980950bfa0674596904301ee26c42c1837b0b2e44743d8872701aa061a0cec5fd012a067443f45fd937a0254857853313520fb47a24095812a2352242c4d1090917ae74e91b90b37183428e44f98b36197a25fceff2585114e7098cf70a0237ea155c6bd1f750a9631f924884f30b24470415982b2479a0f5c2b3055e17f4818416f855605ba0e8c05d1db102560f580950afe13f40d282e504f207445068af7165a0a9407884bf1cbe12d405587e308a512fe27e86cf1e66000a152c4bf137e10842ba83fb054a1ac42678f2109f2047c2f5914d02ae0d1c7d744bf89fa1b3c79082a5897e186431d82a5149907460e889aa84eb09d415a42ff99e2141c6fb42178cba085a11ac24f062107462c881d1215e1be20e8c5910df208d459681eb05ca09e43d0809509fa46dc0e880c1097e1084899922525a23f7a0e8c09505ca09e40f587a107f639340e8854f09fa42047678b2d014a45da11ac09509fa07ac25f84b505fd039611a906501c907ae0f589f10129181e30d861f0b7914e675386070565102e61180db17bd0b2e06d8c1a812b277404a82cb05ca09e431580bf018214e2165c4b5059600ec30b83d70ab6102c6aa46178c2e12fc04a46178c2e277433582cb05ca09e431580bf018214e4172827907ae156c25a8703236e1c7a381c2d1058e255229cd23d0a721c0a38fc40b0a6e1ebc39688452262238a381c10b002118ae39182ca8437086c28c4617812a2092303c2af1d063a0430390308b2709cc7d842cb93ba164c165440b881644a497b45938b22025437c84b5097e3582165c59305ca09e44ee8591012a2c8c01d86fd1ada14b429c82cb1031164e29985948a731334925427984f220a209cd005027239143d690cf265e14e42c9879684f302f430b897901ae03c4294859111aa1cf42b3862b07e21c0c38f8a250dea21fc7f282788e3f158c2b385611a0621d2315c8d50c562cb439e85670e3e217a315c73d0ac61c7c4d1427986fe0b641f883d70346416408e8279206a000420b862b1799185e41480bd12f2035c16188c30e7a185c6a842cb90420b2c400470381ee0fbc2bf84fd0e7a04c429c8b290e060d54360907f263a3b52412c0f1104902f64ee80bd12f2035c51488d48ebf188422b40bd817a25e451c89cb10a641148a48a5a817b28e44bc8a5d012a00ec2c180bd0e6e1cb4519875e94bb25e44d88a5b8b0602f472287ad1531291632b88d294832c2c0cb48339066226a51cc0d711a920ce89488329467047491e4a298aca1c3625c870c9363158c4eb484d8a5a253215dc567057621324b8c52d113121a625d870c8e3f04c4299886881af035c4bc47118b72498a37dc091011e24c206bc0d71329)) (q (ReplayFast.packedGroup 6 0x31b2080c03b07c206f4329898f0df235fa078d1090129013601d804d2212277a026c04d132902f64c982cd126d02ce2c6874c809b02f4587804d012a2d14059811111a902ce86180f707b61d645878493144e278449389d70166256206bc6cf000502f64de80bd1d6e060a05ec65313ae1abc2918d6881770b4c4de40b38d5e148c0ee409f859200ec4a9404d809a027c884895b013e01340598b0f168a442451888b320421ce43cc80bb131902ce04f804d058644244c2409f807625cc161809e809b25e402680950b1a12940268095016602f41f383cb0f7613f4367858d12b226a44e586c504d60b5c2c2845b12420b9432989d7098e1abc2b48bb117661d8a05ec7bb1d6e0b9432984fd0d9e26a44eb86c50a461abc71440b3812a01343dd84fd0d9e2d143f340af858a26ea04fc07b007613f45188372809b25e4161803b009a15e44de83db161e3a6c71d8d0301ee040404f895913be23544bc89d7016602bc3798325025626a2057c9e111aa25e405989d70a461abc09581dd1352249c0a590e0812b00ec4ef404d8076161406489bd07b62c3c02689df11aa272c4eb8cb50de6067c22d8569098e29e419287170fea26a2026cb0f0192161446a8979139627844eb8cb50196067c4d2804c80f700ec4db404d898e15a422d84b114e61d8201fc26d07ba1a3c01f82928077013405780f101ae02f40a387a1012a4bc431d857f0076336c03d41c785a621f20a3c6bb007702bc05e809501ae43fc136803b01e20fec0a387f10c75051e1ee9015028e0e0c53a907523c903c61e880af012a035c87f88d51ab226f2057c0af132901ee02689cb095e01ea057c0af01e2071c29985270cd6192a0e3c04d0a661fa2078c0af0a4e18ea057c0f1038e0f442b3863b151a1ebc39689f3011a0f4c057804d01ae16441778e9500f61a4486e42ef87a218ec54687b90eda26f434e89a881e303c40e3c3d1105212d43e340f181e20f440e383290cd6277417791351ab22352194c3291051071e0e383d10c762a343d7872d0ace0134343835100f5071e1e881c70c76139c4eb41c787a2071c2c083a487a3013443f43a58cd618ec2b385970f5e1cb489f9269225620020e3c329038d0bbe0268867128e160489541c789ce208a078c0d7144e02ba026c0f1009a15d44ca40f185de013407880d7038e32640c143a185a60e82177c2ef13c10e86164895685df0b4c0e3428985a624920e3c1c7137a12d417789a9051223541f7851e85df035c02680f11932256416383a0838f071c4de428985ae01341ad80f10af231cc29787371c8a275c3aa87ad0a6e14a4210866b13ba44ec4ac923501ee0f4417741c787b6035c2c88510809b20a40e380d7015e013446a41c78c9a17cc9a681c6842b09b41fb87a91ef609b41fb87a91d16085414490f30529071e0cf863b0c3612d405a8a99074a0fb40e387ad0952116c4d78a31133d12a63c6857f0e42141425440d781ae25e21f7caff0ab5035e25d83ef01ae158c558887e8b070e14423456381e238ec48b44bb90520b0c05783ef137a287c4e643ef91aa25e425d83ef10fe159c30d44bb92f2245c52e8583161e297425d877d0ac5160e71d8a29058626ba2b1c0f1103a28a440644bb91aa12ec4bc453b859a24ba25dc3ef0cde12ec52d85670ac621f44ea868d1b56209a25dcbe30e761c2c059858310d212ec29d8f888d1b36fc057466f92f228a44e546519312468442b464d9c7602ba325c0af2252200a323c26d119118ee33580ae830f061c43c4637858a0b3416888d68c63321c64284ff18fd18ae02881608b830f4c7c544e7898e149c27344198fca170420c46198d8a26722e0c0f901fa21821f5c96507d62672253c383094d092e12585c08c2f0e0c30c459986ea1baa2cac3d711d5163e2b591f48ab70f6c2ad457582d60252078c16b01e115960d38b508933182c323413d876204f21a8c421265a27cc07b808d093241742ee8350815f02bc4ac4499a0ba1f5426786b6815f44a424c80af161e21fa2a0cc431a0914b65c08d768a231bd486244b99146188c22c44af8972449224cc9d7017a194c2a0899488f72914454435d86ba0a149a8435d8ca2367a0fac1f52092066215dca41033108f602c86b083931abc4eb411193ae0d744d440bba41225fa057c2bb128e12640e480af017614b42b285830a4e277463b8415012612e43468598817702bc24c81c90576044411e88bd0126149c4ee8c77082a1a3425740af893207242968093097214dc3d78787017631dc20a80ae817714b42ba81c909b605ac4ee84b90a6e1ecc38e87af0f0e024c2b280b5017611ec05780e30c6e0b1c2884575847a0aec46141c98576227c15d8111112a08f405e85910a5a194c4c181c911861c344b182c7121601dc8268bf501aa185a296c111057626ba230c5dd0d6d072632786fd0392389a1aec6af06ba1ba215dc4610aca4d3415d446185760fa41648111017a24c493e87671c8a41c215dc2c908c106860a78e54822326f424c82bb059204440d042bb859215d411e82bb0a5a04de09b87668a5b160c62380bd0a590aee15d88988aeb0b2411e87ad026e22722b0c3a9251114b657e8932893312644339129128d126611e86970ace12649a6889c893344a434b41379c8a462205dc0bb026e446a125c1a90495118611e889c879b) (ReplayFast.packedGroup 6 0x5b40bd8cd082e32f4c0b88bc6881710f402f91328783195c4b2426f878209ba201c5471a0d0ffe5de8f5687f3264c07e887087df133426a812687cf18644da43d18a1e2d542af43a5879e2cd2193c525064d0d5e0a1810522090c9e1b680fd165507461c081d084b7185c81a4231993e2f3c92e926482fb302c61a817d1895088e34a854f1ea508562d8923283e33b0427c416f970a023c437415792b2278431a89ca81871e4c46340ad90961f844354015802a28aa050c131026622e200ac3a50142278c0d381a30352004498d80ad0c660f041d7829503ca04845ba8059009e016c056863307820ebc14a82231cfa096c00a8487261d00562338a7b13ee2b245688ad5141e2b7c00a85fb260502861d783f3081202b431983a50782069c1d783f302ae0c9c9948295014218fc92c89eb14aa015c02c805b02de1c3c0f89259015a18cc10a848704620d5c34c86f31516030a1abca0f15162492118c5530ab234247bd85190d9e44da10ac4df015a08c4319855d0a96124425e80c282df4ca405080ad0c660f041d78295034e068c2ac829f24ea1d5c0fd812106ae259c2df816f0af61e3a0b7c0ad15022a4c10a89ee82af06a40d280c503464c6c51540c3834a05bc0ab8a6901850d5e57c8357000a27aa1e5c6f321890e961d783f3081202b431981a703520f041d781a313c6004402d83a5052a323c51543a587220e340d381a916322df21abcaf924de08c65938a15046227fa1a8c3bf00020c3a192cb4501290be6310826685c31aa453b86750cfa38b2147c3ab23a509ae129907683cf3fb43cd803a83b7358c2808d48835b2d14095403b807614d20b7c03b0ff9055e01d888c818700ec47f4045906a21e498f87ea80274a7c0098045018605bc0ab929f0416004c02282f907b20eac11181ad04b21bdc14f8d75195a35b44558bde835b0fdc18d8c4f06963b7c37b8f0b09fa354c7a48d2082df4a7c0d6820b002601140b782f907c20f641d5826d1cce0fdc142844d052e096c627834b0dee076a0abd29f0416004c022816f05f20f841d5826d1cce0fdc0f38285052e096c627834b02ae1afa0f3c63d253e004c02282f9041605bc0d681e707c209b473386411dfe048210ac6790cb1079e05f83f9098905be0f3807502dd06b6009929f008a06b417c41db82ae20a435f89ac835b0f6437b8bae82df0c9414b41579d06053c7ec40c3a55a0a5a022c3f700264ca4136929f01863dec3d48045051e19fc3418681041634446ba8c231a422ab46b0404587ee004c994826d253e030c7bd87a907b22a7c52582e117ba399c31e820b052e079c0ab800b001e02fc310804507120964414812102de25d40b081ad0d56130c7ac8652835b1be40ed416fa57a1b1c0b78fbb08ad05be344816e808b18f494f801301863dec1fb82e102ae002c00780bf04160114627904d02c1055e009829703ce4a7c0618f7b05c218f410581ad02ae313a0d6c013052e4a7c12c92e70d12102a0b7ccad19ba05b45ef415782ae39b2061c6432555004e31e807f035a068c1f0801306a2030c10a4013835a2c2431e807f02de055c009416f84160fdc40581ad0e7e05bc4ee826b105202542d68995137a2a5c194c2d311a5097637b90c30de905be1fb820b035a2c2431e807f02aa202c1f0826b253e0d5c94191350dee05bc12e92ad1ef9097601d81ad161218f403f815507c209b40d180011e3e016c57a8c790a42162c4ef416f807606b41f083f704162c2431e807f02aa202c135882904da068c94f828513f60a541e3825d04b60b7c0b7812721f6277a146cbdf0f2a35b20edcbdf195a05ec6b641ad8c7a4a7c19483d907ba0a34105837304ca09840ed83a5071220a41aa8613079202340e3822304f606b4398872f0e5a1e24384876908060e8c16989c7132215b42cc82ed08b612cc5b88478874b2194792802d00620e2474086f7074a10644c1865319850e9627b8e830d6d0dce03f929083b70ca4146863d00fe082c94881da835b06b432843298c7a01fc136832906a20a5401780a686a318cc32180ad04290ca694f863d041609b403f8b75252a3c949488a9503ce0c967f385d504c90be613692a91ce90bbe66884bf18c90bae2c584a4856f161c0988525164229b436c8b28850b17547f34093850a20dc049883e850b023c8c5428387fe304a0c8c3a9209d043e0648ef080d7018c026838f08ea043c4ee82db2206229404b8813141201ac0c8426b80c611d416d82b684132edc1418285184907ce6948bcf1992065c0ba882883bb15cc7e141d780b6404a0dec2091506000a0d8c1f31161051e5ed8d711ad23c1468e407b80f604ae02689dd0b1615cc095409f813e051a0a6c71316b9051e1758b131bd61b7c717409f8d5a06c45898e230dca37b203dc063013e01ea080c66301b203845e0406382021f0c02689dd15fe0f840d1806304da0fcc3ac8a3121ba2b0404b8a090c8e06f40a686811cfe27ec14a814705f20f1a0dec3f3123a3a0c37a8e7f17f905362da85b903ad018e08087c3009a277457f8095154e053487080628373246435788f480c701344ee814d001a002c8c3843700da2bc40648062833f0f8478d88130525051e45283e11c6a06e43138bbc80c73f44031412b8b4a132c37b4101820215cc02689dd099604042b9804d13ba162c8834111816a))) (q (q (ReplayFast.packedGroup 6 0xffc1e383e7030e0f8c1434643831e026c30a809503b6071c26184af202219041c184cb08df1b3c2378003059e0f9a320c65303f223320e3c09503b6130c25780730c2a026c0c6818f087e17ec4ee81bd0a221b3c2d58383157213d40e3462d813618544504413906222fc20988b68c2b076c04a818d031e16343dd81d507f633343db854509ca3d542fd922303f225bc4d944e58d9e257c00182c307cd11a65de90bc83f307e427241db83b602540c686f70c5d104e1f2828796c6231a0edc095031a27740ed81bd08863d1a0edc09503b61eec36741db8c5a076c36742538352069c58c41db93ba026c04a818d07060a1c0ed825321761852129c337031a3f8c04d818f0a9a094a143c3371fc6026c04a818d031e112425782538be62c6478586430192021415841db866e0e0c0c6825313ba076c7f1806d013602540c7844f0b423c2c3208bad1b46104c2348b19198a190c78f8647050e140468b91c90456223a143ccd7181a331c665828719a9191e69a8c171a26352c1438d4c8c8743dc45046418706277404d818d0c2b06c4329813684a702540c68445089a12bc39489dd037a14443a841c7836204de6b4825319b1026e2da8095031a063c0328137098612bc2f98b1903a6130c433890d0c760b1c4d78947013619145d541378b6a04dc43385b5038e04de30a8355026d185630a89ba8c5b110c21f84450f05185631689dd031a243432081bd0006111430a8d630a06334a320c90d0c5a01cc7f186cf0a220e0c0fd875119fd18b62da862d012918ee04880b50966038c38c871b1c8a1cb431cc75b20e118be2c585a90b4a110c8cf4137826e1f42316c2eb06aa18b44de83e916c6272a316c867059e2112313c56f227617ee2c58449087e17ea30dcc3d1882140460745fb895e14622f9d2e31b0e0e522e7c50109fe33f22dac12b0129165e2da8597058a239a2dac5971211076e0ed8cd28b3332845dc457f8d7a15fa137c3c304dd096e1c1825a897709b446544758b1612ea187c3d7061d0a1633f828487d74c9c1f5435187620d421bbc0050e2909c6043827086db292c84b436186ee0db41b088ee86bf0d7c23a87f689af12bc3ea44b5801a24b20bbc17709691236693897d1a59120e14088d8849713342168f6b0286092a0dec1bd0e8112067048e0319da147428189dc849b09b41ec83f3078d075e25e837282f318bc2af40b7816a02dc441416f89023b32061c0c311a1028e3278157183a01f65c2816e80d705fc2d140498b563d5a01bc43b087e4b9c03e8049006e466c30780610bce00040bc807f002201ac05190df03ae120c380843883af135426b81d71415028e01b804900fa05e4035848d00c201fc0518e47160101ae41486d100d63c920bfc60f00c2162c21c4179887e10ec979407d88760124126843f0b3201f40bf8179020105fe03e843b0092093421f84b501c216d20bccb0b02cd01f62cc843b087e173c0bb92f300fa2c2c0bf81791971173e21d843f25e6038403ec07d0b3310ec21f92e680fb0124126843f02ce01f42cc45b58092093421f8bce8b332c2c5e3416f82de252a215c6fb0855165e16782d1058225822c9cc5d12bd1646367809e8b0b01448e18e8702c116060cc8167105110960c98424830b14ac1bd818482ef05dc0bf8bf6827f183c09f417797e205dc5e4457f9d4e3eec15745798a561dca2bac6852026115a2b4d01323f610e22b3c3e7059224fa254cc3901be377a1bec5cf052d0de6254837d06f20d9c40a44a989524ba22b1ca0301b2037c5ff4419883230b42368c2e8ab7021c32445138e5647e224fc49f1a9911de048928088cb4a54951437186e24aba215cb8510a90a1e23b8286884b05b4414436586ca25ea211cc0117f6140460242538a02353a0a9c25302a6050c2ad8edd00ba108c23280108847156c973807f25e5054e2ad82531dba0ce402e8563044211640a98a4b0bbe108c21589fb1646057c77f9311019d054e19c8edd0ab6115c2b482530a1a144c22c805d0ac608842b38425090615d40a9913d229a164a2bac33900ba057c77f80ce8ad306947af919a8acf156c19c805d0ad215d47af815f001e159a2bac55b1dba094c2b1833900ba15d411045699dba156c1298459067201742b1821f044215a42bacb2308cb17d4973427588ca18b413a4569849a0ce402e815f1dfe033c98883e10d463d847be4567814e4b9a2b1c55b04a63b74920455b831a3fbc76e888504d5132632988ae84a73a9c76e845706720634129925d09910a1e1158f41050e1d0c3e286388a6f0f6493a901f0baa14da2acc3d7100d151e37981de89f313e44c9408981120f1a29ccb830d4111e61dd923688b7116c2598478811709cc89c808b055e3a0474189108a6f45fc52b42ab855614e229ac76b1e6514ce05089da8a5f112c04f426383fa098a294c7cd119d149e35788728a2316d49bd45058e223e1227cc6af13a5081657d822f13f907a6102822503d1139e04a86f313c1131e4919337122505be13d816e898b3a4c01a8e4a87f3264c07c83f8861f0e2c18744bb95ae4ad486d41e789c2079a25acce117da05d46eb43c1878226ea258cd6717b205d466b44af8a8a4182254c37b17c911d61af835910210a9e1538dd488df1b3c0018467840e247a20ccdc91bb611bc61a417182fe33420b6c96b02e2) (ReplayFast.packedGroup 6 0x36e05a80cd8b6a2302059c0b5111d01c604a807101660024066839101b603760ce800281b70e448be84110d9e162c5868f3701b6080c03b859d032e4744075850f019200cc00892f301ba16847de40db87221b3c5868f37207d033605980cd00061fb491192f51915033604a80b30ff601c436080db019a0e44082865325ba486c0f291130b39041656b8ea5207d036e4ee895f058a0752066c391161a033456b84411eb1033632992dd044201dc2ce830d04c102ce03880db000602cc0668105022a49140ce410580120e3404d8653090e0432066c07101660af404a8eb70ade0f6406d84e50b1617342668143020a10241da83b70772157c12580cc820b025406d80b309ca3d6456b84cd0b9a15bc0c5843b09e502ce04a80db000601c40048ef50de60e3404d80c908e6041487d80b313b9041632986d70235036e04a854700e23f3c04a82bd0fda3ddc8e3810501b63a8c0b787ab071a10142438d7e82df0af41ec80091cf21024243809b021b032408d40db8d9e162c2b78f59099a036c4fd84bd1f6904165739193141e23a206dc6cf099a3d6487d8eb70ade162c2af80db07660ed42028357019a05bc23f8190819b0f647da9051052a020c5ba80cc81b71b3c2c587ed07b239e42048c8b1c9613140c5810521b610dc1244071812a0fcc73c80db1dea10241d683af076201c42b7810d09ca162c266855f035a1fb48e38c8b0f5506b6266858b15ae092c28d8e9d04e248c2086c071012a036c086856f0f56067400186cf1eae111c749419d9ce634bc36f8d68821b01c404a80db1cfa3bd408683f31cf21c447578fa90006088c03b80ab05061b7c160411580062d7436f86dd1ac501c606d81150b3a0fcc73c84091cfa00240da819d00e206b20cec3f31cf2043409480eb0339051e77f8128822b02541f98e790ca6036c20483ad1cfa3bd408681f509ca121c6978d0d047204540da8c1f05d6024a08acd2f03ea343411c8195033248c44c08ca90906307a06dc10d012a0fcc73c829f0722026c06d83d904da138c29b84e50b16247408a865303be064c0298a8b0372051c65441df87b209b41f9891d0722062c966851b245a43f410080150499045606d83d904da02541f98e790722138c272891d013604347ac81df031614ec08a41df84da064c80892310eae077c14940db872202541f98e7904f2036c1b587111f520f2c7ac84cd15ae10ec80843cb812a0e442a384e486d715bc72584f509ca153437985a481b709e41c8809b07e639e4329836b00122f6c08d80db23323c7c60f42798722026c08683f31cf2062c29d81150ca62f6c08d80db24f6307a08ac18b0722026c04a83f31cf2041408a83cb09ca162c2e687ed0402322c5748279023514ee1c8809507e61ab41b583cb09ca162c7ac8e930876436a272c9dd0d9e000c0ea82d1040d0f2e1f986f3079643ec1d689dd0d9e15fc0de436b8722025473c81b905a2151c27c410d812a0fcc73c8b0f07b6430c22e804d0926043485080630ca61d642c5809b06d6121e0dc845f85a213e21b5c11b094a1b42026c04d13b90b2e06480dc83bf00c42438f24835b4aec06e40af84e609b40524009815e02542a381ad00ee002468f8009111506b604a858d035a00240d2836b03be0e3c165912d029244bc1dc819324524a9413c81288597077c04a80af0ff60b2a0efc36b015e02543dd858d035a002426081df0de624a41ca84e507ba44b40a4912f076a4bac914875c83bf02540ef80ae86d702540578ef51d220b2e3dd800909c90b061658bd284f315bc26690db0ab6157a057c00904f22144057896483df07bc2cb4279801209e43a4853b12ed0af631b82bd12560b1c47442bd857a0b0447042798012287c13c88ed05a225da13cc2c1058a2492059c95f00060b041034009812a0fec89680b30012287c3dd836b04f10aae27c82d3130509e64ee86cf00060f9c16981d58d8a269a059c0b300122d6c2c681ad06d607541c88071094a0aec05141d587f644b43dd8566807300e416782d1058e250a01cc039059a0b4c46d403984f22422004c3fb225a1eec23783fb1cf202cc0048b5b017e16340ea912d16621eec0d6836b094a2c6415580ab25ce00e432084390e2218b201cce7909b2111c01c818b08120eb422f90232499190664a86530c5b1b3c45742ab84da0f6429b82ab08be115464a91f286d70fec04a87bb225a18b43208ef506d63ba44ee8003040e0b1c49f46418c5a02541fd912d0f7611ba316c09507f6163489687bb034a1fec36785670ee21edc3298621115d159e36785670005189e16682d111c916d616888888b3301dc04d42a78192031c02b9348848b09141538dcb0a0e379a153c501054d12065e78d2902ea3322209d22723750c0e2098480835f14ac3ff418d8d3e24d204dc0950136151c0368073071a063c0c68387060616d4313859b09f2194c30a87ed124a06bc0fd85988c2b147422183fe8b6b063404a809b031e0c0c77485b5050e17ce0de89dc8b9f16a485d84490a9a40422dac547071a06344ee84f90ca6104c2408445115d104e2e788391c510c0e1688926850f110c21f902683f31ab472581b8838f0ed493c8190813718540ed809b0b6a02540c6818f06aa094c26184af0be62c640e3862d04e6404432083830c8615242b8841303f2488c17b83030006)) (q (ReplayFast.packedGroup 6 0x3d5c2c584cb07de08f4138811b037213c421d90db067a2b5a138c07f018a2c2c577426fa186117419284bd01324bcc0628ab500b6286a125c9dd00ce0e14448813100ca14ac6688b0b0a5611ca0b9c52b13b903d607a8ace82e30194240817302e1092602683871f3108f60168653216613ac11e8ee3098e2b942af423d84de273a11cc3990d9e06f4221844125d908c62ef82e8845f13543944159829e02fc0ac834f0d2608b67e387aa82b3053c1a786c9077a1eec0ac86690b663a8c0648cb5189905662c584cd0ade450c33441118222056411286f7029e065c30a8077237a04ea112c3870ded056637a8111812a16a404a814f0222110439485452179044606580950f7603242c5814f217618bc234819703420cec1c181590542194c0dc81111105088e0d881f50c76272a110cdcd0896371210dccef0a06382a031d10900c505e60448178842f0f5c1c58e4103ca4c4c3a78f34820b32d408242098ae60ee41d88b2f1c6905865ba929502c1081e8a98416840b128424e8c6083eb149c42b41f38b163a740298728811302242af41d583aa276a056c0ad109e18d443641df81f603f441641d990e606b607c819d931603ec42b4177903e1f42087c7270af103ce500820481c309b41fb8e5f06dd03361f9826d07b23ab452b8a59002a4aec73a829305e61d4a060c3a90fad02fe2618094816703cc8eb4079924e0b3c4de404f948e42dc23b403f8ade0a2c7254039809e025426181ef007209b401f80790b1a076203cc0af0736013c04a80af098600fc059837918bd00fe057839b009e025426181ef007202bc25e882900f2038406680c1017e00fc31f810f1e49038603c804f012a130c0f7803904da02bc41485ad23e23bfc90b9213090202bc1bc4079815e080c03c92bb1dfe485c90981f2819b013c066809480f302bc101804f012a130c01c827b03de16b406080bf097a20a40708d2902ee01942268449256e08c469580791a4505de141810f805a059a070d213014e0a0a03cd2991a01013e04a80af01c201e40278b57021d013e057839b009d04360868c8482df041406c812b881a0bfc28184ff19d1041611781050a06141c640410594a2314a027c0e1009e01e44ee80af06f204aa03cc0e1015e162c0bb80791faa0de42b18b5700a2171c02a851d020a086c9118bd51c1d01e60b781770b1603840578379035a01e45ab92b709f6067401583ad04da44840e091b9020a371c6828dd71b4e32c4617822509c2024c1408b6911bd06b60278051042e015410d419d82de03840578079005644848dc819d05660ac41fd92ba833b02bc0708b5702ee0de40ce82ad0ac50676070816f015e01e40159121237205dc95b819d088a28fc5ab83792376104c7fd81ad036b1a042d441ad80560a9410482970126106446e419d805644848dc858b110a086c8e583fb05621a142d4416f8b160384057803903de09b40ce816f00f22d5c95b888505262acc81183a9056105be01c81ef04da013c0ec80b302dd06761368e9d086e10d45ab92b705260a5c1d48ec11d1505de057839a81c302bc0ce839b25e603840bb816716164b9a0cec0af105105be057839b06f2041463a412b8d9e081c63e80d91bbd043e05783790736277436782070951041605783790736088407040af821e02bc08280950d9e162c095816e83230b9c65e416f801208e2095c6cf009e015c02d81cb0435043e057809502560024066c4bd13b20642057c105012a04ac004810f011a02bc25e84c302de033405982cf05a2218c4cc82230b1248bc2b6873b238e2d32057c0af012a0024450810502560fac36782eb036a222a057c105012a1b3c175810525e601b404a86cf035a0acc039810f025602bc91683e3001206740ef890a835b3f4c2cd419da5e6041404d819d00da18149158fa9035a349c1168db8820b025423781f5098604120fac09505d6162c0fa92f3095e026c28b81ad088a3b4a0fac1f50012015c11ccf1f021d08be6418c910a0231620fac09503ea130c11783ff13b908be27e846e840f081c167861881c34b9407084ad05764bca070c0e106f22f3a110c0d9044208bc256929a8443043c06c8c5f00da002478f41ad844220a425681ad0472025409580d918be0dcc94d4239a5e60aec94d41ad844220a40d682cf06ce26720d6c009012a04ac44385fd121610040d6422182d60de4110816b095a4a6c06c822f8c7e317a111c9c905a2241a110c0e1179d07661fd923103b1080e1af836106be080c47c835b11e1080e1ac8364819b033416982cf111d07d60fa82cf05a201c44dd41f580e2036a0cec19d01b20024087806d1e3e026c63286e518bd067604d8d550dca349a087c009012a01c40958191033a080c06d810f03ea0a8c485420380e20b3c16889b9058e0b3c0ce8009012a01c40958191021e251c0fac64506fa3d32087c009021d0676004809500e204ac0ce82cf0ce6077e44881b5859e211c0d6c2cf094624520cec00900e22314485809500e204ac4338095001201c40958191135e024405a84b30c7601941178c03047a30a20c8c4bd098600e40f7816f059e0b444608863133227241f6922f1f161cdc1e487871cea18cc23b416f921a0b4c4e489011086223c1f284a2821b31fc2808c54820b036c16782d11375036e144890c8167036c16982cf0165) (ReplayFast.packedGroup 6 0x169405f86f7097a00740358065008228144e8406b812a00742a885490b4a02fc37b84bd008201ac22480a31722028c5a086ef0aa20ee41df85570dca1b7c5d08ba31b520282051c3b9077e1ef49b68abd014302841a4814f03120d4428240a1a4461fb49008117191501ae5028a130836285a020c22500e1007604a85510a92169405f8443087600741128041146e284c50b86db144500760cb8edf0039010604a86f702d615442ab8225071a0e4451b8e9d01e6010427e851b0316178c0fc8a9b16be2e5c0f38ba08083119c02e8b6117462c4459984db00820afa02ad2610f3d005e05f8017012a15442a487b50b49005e04a85510aae15242d280170892113402a84bd017e00041df806b24ba028418b92010dee1d3c96e855915ca281c26391b919fd028618484f1243101ae1c586f6802f0154414806b14fa0b9456e89f9154a03d40ba830915422bac00b824304522b8476e8aca802f2a942e8801703c21d143bc8f8715a6111c3708ae080ab02541e285570aa2152425e8829017e00041e1805500d629f423281251f6a0a6c051406b95ba05ec4fc4061812a12f437883c30dde181c5448caa80ab025425e8829017e00041e1844308920184900806b140e0a4c04a85570aa212f405f92ad089a110c414800107860ee494a81d7004a46d452a8e85014227742c28055119a11ec2928b948143145c28c8f43036501ae3278ae5156e02b407c8a7c80c3025441485510a9200041e183c50772155c232812524ca009c7da800f01d608bc14d8b2f13ba015407280c31479017632981b908ce2ed202ac1311541006e04a857307c238d404a806b00c20f84136801b07ee1f2c43d401b812a0154031801b073a16b402e806107c24774009826d043e080c04a85b100c60f842b98e3b037e1a8c41491f3014202fc09f406b812a0154031801b073a16b402e8061186e004c1df83b920ea0d341018ace80c30254031801b00aa004c10982030726018402e85ad02e1017604a83e10ae638d404a801300c601ac002806100ba0fbc394406b812a21ec04a80550026006c031800d24ba135407680eb00d6087c1fb9345067603a2035c0950b161834307852080ab0254009820d041616b4031805500d602c490381b51d76134c1078fa916121ca40e0819f024e00dc74941c1812a004c105805500d602c490386ef0b76162c64c85730ac906d604a86ef0b76162c64c83e10ae607042b28812816302540358013041a082c584806307c216b42b98e35012a162c75d828080d7025400980550b5a082c031816310522c2400d857300d60e5c058406b812a082c13584c300d6092a074c09500c602c44144055812a004c106820b1612006c03183e104da16b40d180e9072e01540da82450aaa155c1e382a90dfe13540504245812a004c1f0820b0b5a006c10681b5048a1b3c2c580630ae60974921851884bb0254009820b0d9e006c0da8063072e03a428a8f4708861202122c09500c60e5c07483e10ae6490c04a8bfd0141015604a80630026083458483e104da0ecc1df88050489004e04a806310520154009801b0071015604a80630026006c1cb805504ce1884144825d13590a2604a80630026006c1cb805504ce187c58480e90b5a0a242208481088e058c79e858b07de145c6458e9285130254031801300360e5c02a82670c423d1a141d0e701290a061f7851a84a306c43f98982836b02540318828830334a466485011a49015604a81810b5a0f842b981bf24720acc12880551c76004c00d8063036a3df412c824a836b02549568d450369015604a83e10302004c00d80630b5a0e4c8ee80550495094602a9012849703a40b84181812a004c0c080630ae6162c122802707de14642218f56848b02541f090e68303025403183e10b5a15cc5a991d68143277436781630302339440b82d3014106061f382d303a905c64ee81630d9e0912009c09507c215cc0098e34816305c4125409d9c720252009c013012a02c404e8e38825f287404a40b1812a018c00d839d012a0f842b981bf012e068c13683f70f52018c15882af1c9e0d3c1a483bf05be0384128805b08ea3f6200dc09507c209b486184931cfa38ec00d873f01624a747408fe7163e0a52058c09509260f8471d826d00361cfc4e7845d012e39f486181a304260ccc7598aeb027a06e200dc0950b5a235404a801b1cfa018c1aa83f3218603dc414826d132a26a409782d7030202c4392427987e2390c8154271863a0992137c57701821f3c5548e3484972f1c5ce84808493032c32780c308f62e9a11ec18924ad085e2958cd0802738ec009411b84c2099c019910a81ab025400dc01b105201941248070803715cc12582eb0996162c11e806702d61174861802d00ca0c940d180d5003605c46108ebb1e7a11cc92782170a62246a06ac16b00ca13341388fb508e605d406a8ebb001610b492789fb07a1006e12585730b16169420282eb099608f40b5845d218600b403283db064a068c100830905ea09bc00d87d9097629641e38f110aae145a00dc065019211cc00d811a84df1fb424c8a4b0d9a1a940bc42019e7a049c1f780ed0a3608040bc424b847a0c944ee845d02d6058c36780030a6a035403f80c500b606f206ac0d518a108f65cf837f070a15cc033816b08ba430c016806507b60c940d1826f0496)))) (q (q (q (ReplayFast.packedGroup 6 0x42640eb8dcb039637320ebc1d7046e37f20ffc44d0886026c6c68049044208f42d884430a3a02fc029809b04ae07fc6e58da504561b846e98fc71b9e3ea46d285f119be16fc18d83191d0219947f08dd0847b110c04a8b19054e155c15f851d0136065405f80b70452113412980530bd646f41398341046217a43278a270ded08c6185865283ff110c0ff82310dce36ca118c443012a2c6415385570a3a026c0ca804904a6014c2f591bd068a09cc11e81d683ff09042df84430a3a02fc024805303fe17c411886e7063633ac18c8e8103ae19947008fc70f7e3f346ff4257888611346a4423d853a194a110c443054e134c024844d00a6026c1108dfd1b9a1ad411bc6e51c0d08c615384d30a3a39fc12086e71c0208c448086e30cda380c7e38dfe8463123c675422188860a9c269804900a6026c35a81d70396372a0ebc6e70461014e05b80f9099a08f415240498092112407c40498056014c2f381d70091014e05b843f0896014c6cc8d97045208dc3708d9a80a702dc21f84150136014c6e58221045208dc0e5c6e11ba5014e1338257089602dc21f809b089208a415d825d046e06240a78053062a381c65b81cb1b69099e3738257816e10fc2258dfd045208dc118c6e31c05072e1738227267d044e33e867b1c3d040e05280ab01060a4a062c17b0226111421b80810206064c0a480c525e5020603586850c3a02dc1148113088a180405381cf04ee16f40e580850326145438283070101072e08986010c3a029c035868504ee16f422280b70452073c0cc81970a2a1c14186808081cf0a5c0738b9b1295044e089844b045a00c49734113816e097428b81cb0fda03e405b825d0a2e2d1c2ff81130396029c36686a70462114404d831506260f7413e4231871e3ffc12b4113816e044c12e851903121144116c5d90091072e0a7825d054d068625b89c8831f01040d48e70831711dc3c2878b1c8a1ccc31c4143899a0a9201bc267006e09a2053c06b0396062c03581bf0082063c18b80f903960bfc34584510baa12e40d0874f0c9e0a142a4825d0496073c0cb80a7028639f40bd414388a2065c0a18e910342092c75280c90bf22e3457840a7828602dc585802d026a0a4405391d1262644e4752418f837e03e40e582ff08b2063c0c4822d0501072e11885dd0602072c2cc81bf008203e41758bbb1ed90bae118806b01f20c040e58599159a06fc0208f6d0e9e079405080ae8463072c2cc8195037e010407c823100d60c5c1754301839606fc020806b06020c5e3458aa300ee406a180c1bf01f2194c0e58599032a010411882eb889e145404f41cb839603e47b092e68397066403581bf008211643458aa305d5062e0df80f90b32062c14081cb05fe0bac22c42ff806a122a175cb170d160e440bd4085870609741c7818b016e146421b8103060a044c180818f0502072c11486cd0fda012422c8b170109020697380ab010238f2042c1bf0a96073c0428a8701564b9a042d0a7010a020406742d7856602dc2c942c78e9e1642117c0e712950256117809482b3056404a41f383e6025215fc62f01290aee2fd8094850f0a1c04a42b58b9e0252157d33901290ab630a80948553151c04a42a78e520252152d01101290a8e1538094807f00fc04a42a18e8e02520bfc17f01290a7e26b809485370bac04a42959d420252149d00f01290a2e27a80948513131404a41cf839e0252140c3ff01290126024809484bb12bc04a424b88060252124d0bb0129091667c809483bb077404a42438f6e025211fc4cb012908ee260809484731b0c04a42338b9a0252114c4a50129089634a8094843f2eac04a421398220252107cad70129083658e809484132e9404a42038daa0252100ce93012907e6725809483db430c04a41e1a69202520ebd3590129070658d8094837f3d5c04a41bb874e02520dac45d012906ce7428094833f43ec04a417b9e8e02520b8c7bb012904fe77a8094827b06ec04a40f99eb2025207acf53012903ce2d5809481db3d3404a40e99e4e0252066c6b9012902de2c58094816315bc04a40a38b1a0252050c6f30129025e25e809480d716a404a40698b4e0252031c5a5012901862d1809480bb168404a40558b3e0252021c573012901062b88094803b1dd404a4017812a15241dc84bd017e005c00e90c71d0a010412480b5149d01061dc80bf0de20f0c37782af056a3a04783401d812a01042a480171c6a06fc01680bf097a025c1048043003a27ec95680cc808702542a485510b4a02fc37b80950a9215441e28557002e38d40df802d012e082405f8063008212f400083c307720a545108fb51ec2010c1c5873f1e7a080411c89dc808702540648063105209ec09e80b714d6294c52f806914dd01061dc80172142007604a85510a92169405f86f6802f02542a885570a92169405f84bd00021bc41e186ef002e05ac37b801d089a181c2238a89088201040cb819901d6010c2ca814f24c201544ee8a9d0a5a04a40f6805d005a018414d84c6808715442ab91c70a2e27740f6805d00c2119c5cc8b1116ee2d84291804308d5018611f823316062c1c3698afa80bb2cfc59c84ff1691010604a85510aae110425e8a890dde1bc4303844d017e1bdc2a48225071a01848e380550156145c51689dd127e01740f6823b1621007604a85510a92) (ReplayFast.packedGroup 6 0x1c400c8029070e065c208803500aa115c76f8ea704f100d606f8387033228c48578035032e03ac09484e90296004481583d9076245f40b883f10042063c27680ab1d86022c16540df803211540148ea701be0e1c09d8edf04f1037e014801908aa3a9c19680d70042119c16881d481bb16ec8ac40398e22027a00cc117003200a40cb8199036e00e406e40198052008400c803900e20fc40b88387028206640cb804d029640ac857841122fa0ec41ec80df01564b9c02e80550abe0b2c761808b04e9037e04b812f06ee04a201cc0290d9e17fc0148021070e40ac0cc819707b20d1c06f85110c45006601c801881bf42bc08d40398052013200cc601005200e400c819680731104014840b087a008422083910072084c300838d0052037c9668438805303a401080710222053c014409b8722026a074c0e9022f0e1c03840e9832e053c03840d3a15e01c2057c11725ea037c057838d1ca6034c0748449027e050c0a393310269051e1c683d713ca04d6902816881d302bc1c680d31ca60f5c08b80df25ea02c407481bf026a27949838168826b02bc073d33100e1037e212859903290366551836d0c9d02be97a80af022e00841c186f7056a394a068c003175235b2025c097053d007e06f80d1090205ac7a78531003e13f40c0844301b1007e66480e7089a11242218d2b1a4634942e2804b0bde10cc3bf8e9f083e008c5ae87ab1a021a7c2f2801e81cf27740df804302464a6a06cccc90302140c222843f01b1037e24080df0886060415789dc81bf03e40b940d98f06000a068c29b02e5005e1d88016818b008441440a782fe10e402f8352810b033c21f80850c360364211408581a2037c08640818ba63a5c0f14021804200de15489bc8043002401080bf03a601dc310808108b200dc1c4838f11aa1e8c4d4832b1329008601089dc810302fc03b875e804302fc07c829b010a00840cc8197009214540408459006a4c8404f4081817e00840428199032e03ac12e8149037e152412580f9039e02dc15480c5026a051a024c45708a200d41164021817e09740428149053603e405381cf016e01dc039802108620a9c28b814f1fa6282491187ed0092020417481fb01ce01941b980ab04f6088c69f8c6d1a1a199c68e41499d221f742188020810b0a6c05f80f90b320524140808502e2072c3f68459191a10ba042c0bf01f216640a4819300d6021412e80b7037e152414d824b039e051c94a8134828f033c95d814682930a6c05f80f90b32053c0e5845908ae14540a485f5264222ba0a4c599017e0a6c07c814f0396116422b8515029222bc99092bb019d072e05f82a90c4203141ca41c78d9e181436586a706910686021823e827b12cc0d040a9982a02a409e419d83be23320c8c0fb1059062607b8282808f011c6ee4159833a0b9407e81d8827f02c40858da2807349ac76b838d0071039e24a80e682730f3c2d740a1814201aa084cc150c9d01b660a8109048d014e1d481c680771bdc10140399ca64b72014c07700520aa401c8073004210c405b825d0a32053c02440298892014c2cc825300e601b40108431016e0afc04a82a7032a017458c85550aae09cc014859b082e28c41e640298b320654224805300e600a4518803a8053008421883f315fe00a491f4049816e018412e844f01e61fb428b403980ee008421880b7089a097428c8517029e471a014c5c3054d008603b8049039600840148613089e10d403980b700c2152412580a70526073c029809b0272349c2468d2d08da00e209cc1390dce355209cc613089e10d403980b700c2152412580a70526073c02986e71aca11b433b80399392026c08a87ab0a2a3a8c3298fa9032a1794185803902b100a601080490136348c3738d388043012401080291a7500e604d81950bd6185c8de40298396097405b81390052111401c85168273111405b81cb04ba0124029809b0a2e14646e28d951fa62d1c0c48db11bea0c5411381b8804302dc0e5824b0092029c149825d039e014c04d806500e6008422285170fba14645a3818900720c541118d4e807349bc2ed80c505521d42010c0210272026c01c90990f5500e604d813f159a00e209cc021089e01cc05b80610a9615240358053013604e48d381950a2a064404f85e520da0bec13e8e511cb9064606482d518cd04e6010909901361eaa010c073016e01842a58549014e073c029809b027200840b88acd022205ec51381030322081c1858616832304a477f8ef080770fdc5f085f7025100860538139089e092c149825d00a6026c0f980210a2a00ec6ec8b431b6e33cc18f89028077075c0d0402184ba07cc05381e7016e018404d84fd02d62ef40c48191007632942708020807737846ce8dbb1c46387c113832111f50086010841f0eee1dec3ce8707007637846ce8dbb044e29c20f3c5d30b9636820c8cdd91c1a2d0c6db8e1b19760c8427088fc8273355c04d844f086a01cc05b80610a92092c053829304ba073c029819103120ab40f386c702b246f409c85e90462096c32941398b7a3dec09c4159920a056412d8be10251079e04d805324461eaa0c8c09b159a07cc0c881d788da35ba0c8ca3f1225011e02381908397110c22681cb1a9205ac27e809b009206240eb86e71a8d075e6e28dcb1b9a079c65741cb889a110c04d819503fe)) (q (ReplayFast.packedGroup 6 0x3df41fe8ff30c0e09c2002c0030146150c0648eff25761f4c78f807f0da20164054801307c20c147be4003816e27742a785430a9a000c2f0826b000a00340a4862100de096401c8bcd0ad21a4c029801100da2cb41cb805f1ec62e6c4fa84b31295017e05b80a304de016e7b98fd90209014e0068005000605243108039016e01bc2b4844f0d26153c5e685430a9a17844ee80a300a606f4367900907020a2c09084651dfe0212029c0b7014612fc0b08ef08073000c0068005016e028c2a68039097e0c8c152843f00d61a040a04039800600340a4806f000a150c2a685e104d602dc4ee80a300d61a0401c81bd02821b3c19b923f019100e605b85430a9a10fc143843909e216e41848460801b05ec002c003016e028c02a8443056a0c8c05b8052800701c4002803900be02dc051845708b205fc2108429084e109400184ef011225d400680c900b63eec5248ae30edd003600180b713ba028c0068cb518ca140c628408986aa02dc0518397138a0f9c596867316c6061a006c17f0a9a39dc6e18f7b02f5001601c805f016e154c2a8854f0a861534367851106760cdc198807108ae116407f860b08e2003400284211f0a20a414580a702920e0409081490aa202245ee8a18811312c404484a118a231940ba8bbe814f20a409e80899aaa333c0ba8bd080e3015402f828d105100e602f80b70a86153403884410072363c3cf403980aa02dc01c89dc80e302dc0388b8908a2017c07480b713ba108409e86f708a501c602f80b713ba028c2a1854d00e21b3c6c7833b09e203a421e8f0b0566108409e8cb5021901c602f8071014e10f404440a78a8615342788d8309e5022605b85f280e320a405b89dd00be03a42a1854d0112180421e84f11dae0734038813d019e14ac642408982561144210813c80bf02dc0518163097e0cd41978339067a017c04480a7015e015422885d901a203a6310814881a3022405b89dd027a18c406781290565033e0518cb4815f02dc051805f02c60cd4197833d011202dc06889dc814f028c05b8163066a0cbc19e805f025e022605b8601014d017e02f8421015d017e05180b7097e2a3c2a1808900aa115c02f8969186e003c0548161019d022604480af816e028c2a1854d09e603a422a4089814602dc0b1833d13ba034421d806a8073337401c850101fa38aa043c0b7014620aa008c0b70146150c54783230c56003c054400b816202bc05b84cd01f2005c044811f0302063c2af829b0022002c1e8842c802303ac75d8011010e07020c7c29b09b90606044811f01f202fc05b819f099a050c0fc86b3030206a40d3855d002210b47d485b70336089426e4181802e0f5c058855f08fa160420282f702f1047e08f84290285022607c8017099a02dc1eb80b106fe0fc416c808902aa047c2c04089835202220b8c0f9002e08cc157860b099a02dc80583d7016210dc14d843b084a080408f8fa905fa00441f881a902f105be27884f709a205a601a9264829f0f5c178414b85560c0a069c0d3032105261548078828f49743154141946a081424f8c6a827f3b0c2af413b8162133412f40fb80ea01bc00840ed8b0e04c429580fb0ad60adc1cf80ed243e1b64289413587ee10e4754857f07762922094c0cb1d060fdc0f5411b945e4caa08bcea702fe146a08ad0af0d9d0446221806a8207006441440ff8a163aa207ec50709fe33ea070c02d06e2038486640f3a3c62e2a076c5090b1d03a602f8c3681cf04c409988b505a614ca06fc4d10549034e07e80ff0fbd00be04b80ed005e040a04dc587016a4a14773873b0a7e43aa049c45f11e5005600a826d07b2093419992c521a901f600e89dd0c5605ba03bc0bf13aa01ce166894c80e3025c0bd4035806a008400c86f680a72774023cd6d1aa6140466e40398436381201ac07700d6006401081db089a4502014c13d00820182012d0b121662a8c0294019806a08a407380190136104402a80a3008e03247788029009a4c6c01c86cf07e240ac1d5802500ee0862012c0190136104401480390d9e0d1c01a804701a6015405180c91de20094020854f258200848e882bc8073006404d841100aa028c02380c91de20094014804d014a003c069807102d209e401c8077043900e6301803880e3006404d841100aa028c02380c91de20094014804d014a003c98d80d313ba06540de8129087e10e4388821280a71b2c04f404780520fcc01a80190136102473e8f15082201540518041009a008402389810ac2030478586091d023a0c0f886b70a5d011e01480350032026c73e8f15082201542a78021052a087c75789e7042a1b2c29740358052006404d84110042011c01a80a300aa04f477880c91e2a39f4327805308961e042a0822e80a73b4c2828e0e808f00a402680e7015500d600c8073006a00a400c804d0136008403b8047015e0334226807100a6024c5c282d11391014e1ec8053081101c602380af0052006404d8c330a0a0452023c01900ee011c03e80710032026c01090af0ca630cc3a8917f04f101f6014801901361044026802100fa0f64828902b062e0b1a023c0710052006404d851100ee013401083f1205642bc0a083d90ca604a4824864f0bd204f4740844d1a0a011c4c9842b188900d60148019013600ac225803500c2033407993210a22027a01ac4490033) (ReplayFast.packedGroup 6 0x11600180f48063000c0188d368073095408d403789be1152011c023010100d601a9218804305244924019803226ba00fc01715b5004e078801900f5004601b80030486031405f8021037e02fc00980110ca6010c02081f510da12cc6ae4011829200441c08021017e0dec01c80411a5203a40a6801f0f56145420e4039817e06fc010c9dd06f6004c43f802111aa27b43f983c903110086008801310fe0a840c1401380060044062837b048606ac0a48021002627742958d29070204940d68ca28027000c11d8011018a0dec12181ab226a004c29888cd07d22d8c4e14013800608ec05f8243018a05240108d551a520e040928ca30966206a008c9a9017e028418d851f0342000c4de836307ca08ec4e58b6310fd003600180b101ba13ac85a4005800a0b940ac8653003204943578ca8800b0b940ac8653003204944e089d310e60dd42b682d11232072429c8cb3070a2682001c0b713ba004400280030206028c0064011802202840014011800a000c08180a3017e00364698131016a14ac0018019016e028c1774005809a0b44001803907b2004405a8013000a000c05b80d707e2011c00680d50b05001605b80030022004c168803907b2001406b40398022004c25b80b70006040c06b8039075a2774295809b0caa195c1668627028a24ba01cc003016e004c06b83f1001a0e14313401385a2000c008803907b2011402687a3000b000c08183f1000a00341c2801311ed013605b89dc808f000c08183f1001a0d549644045800600e41ec8011016a12dc05b810313ba4a1439d871d05a201140da80d51679011600180b7030e211c1f88385001900e601c82d1059a000c05b884f127e1cfc4724039802202dc0018103059a254449f8013000a24da009d2850262043c39c401181462352006c409000500168578003801a001400180210146234a006c2d301462314002c0050006008400687ef000a0b4c006c0a3196a000c01080cb0192014a002c0030042278400283e9016a000c01086f7014602dc001804d00d631c495d809725f23c946114005816e000c4ee8551001a0b4c1668947000a129c3f84005816e000c02690710e6e1cb44c28d3107a6170400289ae801b02dc001804d05a6219a002c0971dd9000e00180b7014601140a48047001a032425f800507ee004c10581c6801b02dc4ee8829008a14ac00880e9016a02fc0988003001a315c64b8c851dbe2b0a006c00d008a004405b80b500063dcc7ec80e9192d00360228829002202dc4ee800d250a1ce43cc873b0e1602d402381490262000c051857d00720014009820b038a03041ba86550cb62cec3608511031a0d0c4c284ab1cc20c4c4d789b3064604ba006c047008a05240088829016e27740988003263e1ce4393837b030a0034032820b05f1011e0088829016e2774098800301460152022c011105202dc4ee81310006028c023804500ab058c367805506f6332202ac99d0c321f02023c8290006028c06480cb196a011c029c3c118d5011e1bd800c808b0114414837b008a20a42a9855113760dd44c28e5f00a9011605b8053008e0114785929f074226ec02ac2cd128d014e41480b702e5011e1fb8003016e028c022820b222218947fb834b151e12fc15c82df0c7a3a0431581fd04c1011605b89dd002220a406d8067016a03ca008c003016e277405188c510520dec0068011065200e61fb80b7014602fc0a48005041619740098511038e3e1454784bf0c7a0304080832301d243b413140138292082c1fb80b7014644441a584bf067d004641480a3016e058c36788bb0266243a006c0a3019232d462f4005829202dc0519117028a12fc23c400381462354051800500060d5405b89dd105204c4006887510ce01141938b6f0e72216442f8727070206bc423400d816e2774098857d01da04e44d940058006001400680bf029218840088013115a02747b0829117d2052431080bf016e150c0bf826500de1e0c72384c88027000c0068005017e0524310801100261a040a48621017e02dc0a0817f05ae0e04264878316024542009c00d017e000c00281490c4214f4008c0a30a863bfc95d87d31ec2494a006c17b000a025c00683e10c9d00362a18005012e042402a8011037600b400180b713ba434c8588aa30d9600341c08f3d156a10e40a540118006154c2a8839d073607741ef81bb02f6025c07081ee801b02dc4ee80a302c633740738828800b001405180b702c60ce425f800d00220e040ee8305028e07a43a588908023000c002800d0a8602dc0518a8f0fb63cf460a8209010d00360018005016e028c0b1833d00aa05ec0a4862107021322002c54f0a86001404b8491092e026400686f71052052400180b713ba028c2a1854d002210fc03780fb1c8e0e5c3298d8701ee094409b4011829202dc4ee80110262085a008c16d21a6028c466852519a235a43b58381036100361048005905202dc4ee800500aa0a340888046800b00140a4813d0dee3582002c005000602dc4ee80a30a9a00341c0817b0c421a4c00883ad0f9e3dcc7ec8975022e0412008c0b70146154c2a885431c6a06ec55a80e10ad2016a006c005105202dc4ee80a30a9a1b3c1cb81dd07be0c2417a8107060a06ec89b876b001a02dc36780a30a9a337437b86210d2615a403e8574801b028c2a9806f249e))) (q (q (ReplayFast.packedGroup 6 0x7600e8052804b0b6411a87c8803b004c22680030022006401184490402011c1c2809f13ba14ac04b8119022a009406188b106ea378a008c02b05a2004c0118890801f004c00c81ed00462334298800302d606c40698cbe800700640b5801d006200f4007800300221bb401390770f92488a008c16b0062003c001801d007a006475185e50ab2488a007c013007a00c400e869f004600640b5838b00a21acc02f8011001e042c16d8485252203cc03e804e80231334058806f00ea455c07d80610b7a292c0084061886a1b240af82ae80bf04740f640518026007475180231f8e2d1c2d992dd0102233429891c9005500f600c8031003a194c0b580030d3e1c44366873f002605ac018801d0ca6000c388869f099a01d463d82a51d1e0374040846100461afc07082e100d900c600e8505002600f400c801d0d9e0fc434f802302d60b64359837f1f6e1f2431581470646003c0d384d101be12140f680f306a20364018804f81ca030c0be403d80320074367869f0ca600f47db87c8807b006400e865307ae1b3c34f802306860c8c19e9174803b008c00c816b003a011c1f8804f00a218ac0a38323034e0b7c1c2834b042200f42ac865280a3013c00c8023003a011c5218652809f00740278053088617ca027c02302d618ac191805f01bd007600e820f0886014a00ec04f0ca60ab4009801907ae008c466853102d63d7c8eb805101663af475d91cb001e00740f6838b01e639240528443088a00ac8ba8a610182044a027c01907e238fc329404781ae004c294403f80261cfc3fc89dc8057004c0368023809a013c00c81e1064a008c172816b005601d435f81c1000a014c01f8449089a2eb44ee804701be0284388852b229a01fc8e4404f80320784192802305ca05ac01580750d7e0dd40e0804d06e600140308053007e11244ee80df0a56470c08c8385170a30c2015c02305ca00640f083250dda013c01580450ca6033c0688ca880570064192802302d6070431f92130056013c7ea83f501524adc0f086ed06ea0b940d2800500c2014c143803f240211344ee92b90a561e9c5c285c9067230c2027c16b00320704909802b24ba0784376802305ca0c940268005009e014c01f84f7013211344ee80a10a564722011c04d00320fd401180651c8200641fa80a903c205ac00186ed256e156495c4065804600640f081c1034a05ac032800300a64ae400b8fd50f4e02f2032c02300320704192837303c205ac029807508921afc27b814301be02848e18119070a02bc215817c8047008c00c83f51c822652031c019064a01f4057842b1839008e00c81c1064a0dcc0b581e10dda484c1fa80a9256e00ac0318023003f006419280ad003e01cc042402380fa01946b28d3d1a163074298808f0045019600c807d064a213c43a853106b9018e0038019038226542f682a280bf1124029404f816205bc0b486b7099e0a92023c6bf01ba13da01fc143007e10fc107404181ba0572014c4cd016200a41198335065e036a014c3370662036a00cc019008e015200cc013003200a401dc2d300d900a60148019803200ec4398531008e35b2014c013118900860098063019612c200fc5310c21006605d808900320dec010806b003e0212010c019010a0e9459282cf025a0f945a7807b03a2008200fca1116490066044837b079e136c0d5804500c20b0c5b1856d012246841f183a307ca0b243988789059e00640d9801f00ca01c4027845b04da18cc8c08b7105da01aa00fc08906f601140308b6307c6468400c8245025a01e4397872702b6277429585791a520e04035401980da004e0098029003e0222009c019002602d42c4837b02ed00a6014801f09cd00a600981ab038600a404b874b13b2007c0308091184500a605a804118c600a407440418052070c00f8013035603a403089d901223062014c04100bd007e25b801902d602d40e1801f012e0a6c63189dd097e27a200fc01f1395006600c82d30206011c009801907d20f3c7c5820900c1006600c81030111006608180471052007c1048018803f004c0c58671002602d42c487a509560e7c2448790802721fc01480130176021a009c013016a070c06a81b5003e023407187191c8a3fe4026801b12f103ce0f2830e81e31374034401188c601a2002c0110009000e001813a8127004404940d980220362012c011004903b600890b081d3004409e40e780224ab2070c00324ad036e00181788117004404540d1802213e2067c01107f102b600880ac8187004406140cd80060f4205ec0110179032e008847a819300440ab40c580222a8a060c01113cd02fe0018b36816f000c11c40af80222ada054c00323bd029e0018e568147000c8bc40a1802242ca04ec0031cc9026e001851a813300447404089802226ea043c01113c1021600889d48103004432f407f8022198203ec0110c9d01ee00889a680e300444ae406d8022234a035c011132501a6001855e80cb004449e40638022032a030c0111391017e001806880b7000c03140598006018201bc0031d1a04fa014c011000612b4014401b8022000c02184bb034607b40da83db07e6102452c802d0f960f1c7d28e831d023b94093801b0d6e4b1417184ed249e08048ee8037065e04d202ac0030491014e00180cc8077004401d404d800608a2023c0110ded) (ReplayFast.packedGroup 5 0x5b419780b100b2005c1ec83f109ba0f1c8df84730a5600a44ee400d8002001c001804b00fa03244b64001800e000c0b38001003200340078653226a277429583f10152078400381ed00060e1419c801100061d5c0fb84d90b6210e422a4001801e0064006913513ba14ac1f880a903c205440e081a502d60f6408c840906720f5400d8001003b0f1c3d39229017d006e3298019000e07b40018011812615ec0dc8cbe801f42bc00c400d803242bc00988cd001a14c40038ca2801b004c00c800703da077a003c013001e0034003800302d6004414d801b119a048c29882c08037000c00c800b02e1004600c8007001a42bc023400f8026003400380190006035408e88cd0a62284c0098007001a04744668531000611cc0078019000e06d4001816b1616006c010400f800e003400c90af0536011a006c16b001a006400781b5005a0fbc0d18043000e000c14d81bf002e01a400d8083004205540668f3d21a2083a007c16b024a003402280f9002e133405880f1001a05ac09280f9002e133405884b5000e0064001804508ca00dc16583f3011609d2006c01313ba14ac00c8007008e000c00681191122019c5e9400d93ba14ac001816b001a3fac160400d80260064003804707e227742958003034603541ed803f1ea210244488be70936284c01c8472800f0064001816b034a0c940f0820d001e049435f8053008a001c00b800d0512277429582c0801f00640f0816b01d6070402b801100320f5c0f081c100ae08341fa8325034a003c001816b226a002c14d8eef1292001c01980c70bda46dc00e8ed90046012403e8003173601dc2988be711c5008e001844125cd007614d845508b21454286805d002e036c17a82fd013d00468578164801f003c0b5801100aa0492008c003003203545ef400f816e015400c83d702d64944007801123de289475d401182d6494400c83d706fe40a475d400f851a000e001800f004e0074008807502d63cf409283ef008603840df4003802600640078027004600744668531002201bc1c58003036a041c14d873f1026030c03e88bb06d2378a001c01900220e2c1eb800f004e007403a800302d600d477780ef05b6025401280e101362dec1888435087e111470780e90d9a0304017400f8026008c00e80110032000c007802b07ae053c404838b062a175c1d982dd03ca09fc127809f059a0b1473f82b11125009e0098023003a004400c8003004e00c40d88ca90026006401180030022009c018803f003a0672018c3d71012011a013c0190046004401f801d000605ac1918027024a0f5c0128046804f00740088023003205ac1c5803f0249)) (q (ReplayFast.packedGroup 3 0x59c000816b00fa03b406280e70c52027400880b907760a3c17982e28023005452b400f801a005c00c83f503820694001800702ce00040f680ab01464a5412688a701da031407382e3258a3892006c01907ea0704001800702da059c0f692e702a602ac0518e8b01ce229a005c01903820694001800702da059c058805300b6005c203800b001a0a2c0208068801b02c400c83f5000205ac2aa84cd014d002e00b80b100320fd405481a50002000c0b5800b1d9e029c84090cb25bd0006003800300320fc400080b1001a0f6402c816702da005c197800f034a07040a8801c801f00040228003000e0004006801902ce) (ReplayFast.packedGroup 2 0x80090006004c46280130075000600088288007040c000c01311aa013400c800703da002c002800107ae0f6405580628003003400b80070016000c0b6800f0022000400f896c800300640e081a50002001c0f6816b0532229c1dd80b880230064007800d07ea103c02e801703820694001800702da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27898 : (runProg 6 (evenMask 217) (s27898,get4 s27898 0) p27898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h63 h64 h80 h88 h100 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u39 := (R (R (R (R (R Z5837 u62 62) u63 63) u103 103) u126 126) u127 127)
  have good : Claims4 f s27898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4959,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u17 17),Z5980,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u24 Z1611 24),Z6892,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2604 113),(R Z7778 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z5193,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1107 24),Z6182,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1954,(R Z7138 u108 108),Z1954,Z1954⟩,Z2868⟩,⟨⟨Z486,Z5359,Z486,Z486⟩,⟨Z1345,Z6366,Z1345,Z1345⟩,⟨Z2198,(R (R Z7400 u16 16) u80 80),Z2198,Z2198⟩,Z3319⟩,⟨⟨(R Z586 u16 16),Z5601,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1441,Z6612,Z1441,Z1441⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),Z6022,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1749 100),(R (R Z6944 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2673 100),(R Z7820 u108 108),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z292,Z5224,Z292,Z292⟩,⟨(R u24 Z1154 24),(R (R Z6236 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1987 39),(R (R Z7192 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z506,(R (R Z5411 u63 63) u127 127),Z506,Z506⟩,⟨Z1369,Z6420,Z1369,Z1369⟩,⟨Z2241,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3410⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5691 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z6664,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2475,Z7552,Z2475,Z2475⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5081,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,Z6092,Z1004,Z1004⟩,⟨(R u100 Z1850 100),(R Z7009 u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2772⟩,⟨⟨Z343,Z5264,Z343,Z343⟩,⟨(R u24 (R u8 Z1207 8) 24),Z6284,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2070,(R (R Z7277 u64 64) u108 108),Z2070,Z2070⟩,Z2999⟩,⟨⟨Z541,Z5457,Z541,Z541⟩,⟨Z1401,Z6512,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3489⟩,⟨⟨Z722,(R (R Z5800 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1496 93),Z6737,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R Z7622 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5141,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z6134,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z7073 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5323,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1293 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z7345,Z2151,Z2151⟩,(R u60 Z3066 60)⟩,⟨⟨Z560,Z5538,Z560,Z560⟩,⟨Z1419,Z6564,Z1419,Z1419⟩,⟨Z2329,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3594⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1534 93),(R Z6799 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z7712 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4972,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u17 17),Z5994,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6910 u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z7794,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z5197,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z6196,Z1127,Z1127⟩,⟨Z1966,(R Z7151 u64 64),Z1966,Z1966⟩,Z2874⟩,⟨⟨Z492,Z5369,Z492,Z492⟩,⟨Z1349,Z6378,Z1349,Z1349⟩,⟨Z2212,(R (R Z7405 u16 16) u80 80),Z2212,Z2212⟩,Z3333⟩,⟨⟨Z593,(R (R Z5623 u62 62) u126 126),Z593,Z593⟩,⟨Z1447,Z6624,Z1447,Z1447⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7498,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z6036,Z992,Z992⟩,⟨(R u100 Z1753 100),Z6963,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2713 113),(R Z7830 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5234 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1191,Z6244,Z1191,Z1191⟩,⟨(R u39 Z1999 39),(R (R Z7199 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z510,Z5420,Z510,Z510⟩,⟨Z1381,Z6428,Z1381,Z1381⟩,⟨Z2249,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2249,Z2249⟩,Z3439⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z6680,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7581 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5095,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1008 24),Z6106,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1857 100),(R Z7016 u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2781 u126 126)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5284 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z6298 u16 16) u80 80),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2089 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3045⟩,⟨⟨Z545,Z5477,Z545,Z545⟩,⟨Z1407,Z6528,Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R (R Z5813 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z6771,Z1500,Z1500⟩,⟨(R u49 Z2527 49),Z7692,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3818⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5158,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1041 u88 88),(R Z6142 u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1930,(R (R Z7077 u16 16) u80 80),Z1930,Z1930⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z429,Z5336,Z429,Z429⟩,⟨Z1322,(R (R Z6338 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2171,Z7362,Z2171,Z2171⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z564,(R (R Z5557 u62 62) u126 126),Z564,Z564⟩,⟨(R u60 Z1423 60),(R Z6576 u108 108),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩,⟨⟨Z922,Z5956,Z922,Z922⟩,⟨(R u29 Z1556 29),Z6815,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2574,(R (R Z7717 u64 64) u108 108),Z2574,Z2574⟩,(R (R Z4919 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4980,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z971,(R Z6002 u108 108),Z971,Z971⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6932 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2626,(R Z7801 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5207 u63 63) u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1140,(R Z6208 u108 108),Z1140,Z1140⟩,⟨Z1971,(R Z7156 u108 108),Z1971,Z1971⟩,Z2883⟩,⟨⟨Z498,Z5386,Z498,Z498⟩,⟨Z1355,Z6396,Z1355,Z1355⟩,⟨Z2232,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2232,Z2232⟩,Z3352⟩,⟨⟨(R Z612 u80 80),(R (R Z5648 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,(R Z6632 u108 108),Z1456,Z1456⟩,⟨Z2435,Z7517,Z2435,Z2435⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z996 24),Z6064,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,(R Z6985 u108 108),Z1765,Z1765⟩,Z2731⟩,⟨⟨Z300,(R (R Z5245 u62 62) u126 126),Z300,Z300⟩,⟨(R Z1196 u88 88),Z6260,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2033 39),Z7240,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2982⟩,⟨⟨Z519,Z5434,Z519,Z519⟩,⟨Z1390,Z6440,Z1390,Z1390⟩,⟨(R u60 Z2258 60),(R (R Z7442 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3455⟩,⟨⟨(R Z694 u16 16),(R (R Z5736 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),Z6701,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z7588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,Z6114,Z1019,Z1019⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7053 u16 16) u80 80),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5308 u62 62) u126 126),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z6310 u16 16) u80 80),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z550,(R (R Z5498 u63 63) u127 127),Z550,Z550⟩,⟨Z1411,Z6538,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3545⟩,⟨⟨(R Z771 u80 80),(R (R Z5845 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z7701,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3860⟩⟩,⟨⟨⟨Z181,Z5174,Z181,Z181⟩,⟨(R u93 Z1077 93),Z6154,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1940,Z1940⟩,(R u24 Z2844 24)⟩,⟨⟨(R u65 Z446 65),Z5341,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,(R (R Z6343 u16 16) u80 80),Z1333,Z1333⟩,⟨(R Z2183 u108 108),(R Z7370 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z569,(R (R Z5576 u63 63) u127 127),Z569,Z569⟩,⟨Z1427,Z6586,Z1427,Z1427⟩,⟨(R u109 Z2357 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨Z927,Z5964,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z6856 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z7724,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5005,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u81 81),Z6012,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1733 u33 33) u36 36),(R (R Z6938 u16 16) u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u100 Z2660 100),Z7805,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z282,Z5215,Z282,Z282⟩,⟨(R Z1145 u88 88),Z6220,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,(R Z7169 u64 64),Z1975,Z1975⟩,(R Z2892 u88 88)⟩,⟨⟨Z502,(R (R Z5401 u62 62) u126 126),Z502,Z502⟩,⟨Z1359,Z6412,Z1359,Z1359⟩,⟨(R Z2237 u108 108),(R (R Z7417 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3392⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5659,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1463 u124 124),(R Z6648 u108 108),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7533,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨Z87,Z5075,Z87,Z87⟩,⟨(R u24 Z1000 24),(R Z6076 u108 108),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6990,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2757⟩,⟨⟨(R u39 Z316 39),Z5254,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1200,Z6272,Z1200,Z1200⟩,⟨(R u8 Z2045 8),(R Z7265 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z531,Z5443,Z531,Z531⟩,⟨Z1394,Z6500,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨(R Z718 u80 80),(R (R Z5748 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),(R Z6712 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z7609,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5126 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z6126,Z1029,Z1029⟩,⟨(R (R u100 Z1870 100) u108 108),Z7066,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R Z2809 u63 63)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5314,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1281 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u97 97),(R (R Z7304 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z3056 60)⟩,⟨⟨Z556,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z556,Z556⟩,⟨Z1415,Z6548,Z1415,Z1415⟩,⟨(R u109 Z2324 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3570⟩,⟨⟨Z776,(R (R Z5856 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z7706,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5182 u63 63) u127 127),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1091 u81 81),(R Z6167 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1946,Z7122,Z1946,Z1946⟩,(R u24 Z2853 24)⟩,⟨⟨Z471,Z5352,Z471,Z471⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨Z2187,(R Z7380 u108 108),Z2187,Z2187⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z579,(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),Z579,Z579⟩,⟨(R u60 Z1431 60),(R Z6600 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2364 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3639⟩,⟨⟨(R Z932 u81 81),(R (R Z5972 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1591 93),(R Z6873 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z7774,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4964 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z958 u17 17),Z5988,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6893,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7779 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z5194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1108 24),Z6184,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1957,Z7143,Z1957,Z1957⟩,Z2869⟩,⟨⟨Z488,(R (R Z5361 u62 62) u126 126),Z488,Z488⟩,⟨Z1346,Z6368,Z1346,Z1346⟩,⟨Z2199,(R (R Z7402 u16 16) u80 80),Z2199,Z2199⟩,Z3320⟩,⟨⟨(R Z588 u16 16),(R (R Z5606 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1442,Z6614,Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z7490,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5041 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z6024,Z989,Z989⟩,⟨(R u100 Z1750 100),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2676 u124 124),(R Z7821 u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z293,Z5228,Z293,Z293⟩,⟨(R u24 Z1155 24),Z6238,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1989 39),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z507,(R (R Z5413 u62 62) u126 126),Z507,Z507⟩,⟨Z1374,(R Z6422 u108 108),Z1374,Z1374⟩,⟨(R u60 Z2245 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5692 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z6668,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7554,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,Z6096,Z1005,Z1005⟩,⟨(R u100 Z1851 100),Z7011,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2773⟩,⟨⟨(R Z347 u72 72),(R (R Z5266 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z6288,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u100 Z2073 100),(R Z7291 u64 64),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u60 Z3002 60)⟩,⟨⟨Z542,Z5460,Z542,Z542⟩,⟨Z1402,Z6516,Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩,⟨⟨Z724,(R (R Z5801 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z7629 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3799⟩⟩,⟨⟨⟨Z139,Z5144,Z139,Z139⟩,⟨(R Z1037 u88 88),Z6136,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z7074 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5325 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1304 u81 81),(R (R Z6330 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2152,(R Z7346 u108 108),Z2152,Z2152⟩,(R u60 Z3067 60)⟩,⟨⟨Z561,(R (R Z5540 u62 62) u126 126),Z561,Z561⟩,⟨(R u60 Z1420 60),(R Z6568 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩,⟨⟨(R Z908 u17 17),Z5883,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1553,Z6803,Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z7713 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4977 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5996,Z967,Z967⟩,⟨(R Z1654 u88 88),Z6912,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),(R Z7796 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z5201,Z244,Z244⟩,⟨Z1131,Z6200,Z1131,Z1131⟩,⟨Z1967,(R Z7152 u108 108),Z1967,Z1967⟩,Z2877⟩,⟨⟨Z495,(R (R Z5371 u62 62) u126 126),Z495,Z495⟩,⟨Z1352,Z6384,Z1352,Z1352⟩,⟨Z2229,(R (R Z7406 u16 16) u80 80),Z2229,Z2229⟩,Z3335⟩,⟨⟨Z594,(R (R Z5636 u62 62) u126 126),Z594,Z594⟩,⟨Z1450,(R Z6626 u64 64),Z1450,Z1450⟩,⟨(R u109 Z2409 109),(R Z7500 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5058,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R Z6042 u16 16) u80 80),Z993,Z993⟩,⟨(R u100 Z1754 100),(R Z6964 u108 108),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2714 113),(R (R Z7832 u64 64) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u72 72),Z5235,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1193,Z6252,Z1193,Z1193⟩,⟨(R u39 Z2001 39),(R (R Z7200 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2942⟩,⟨⟨Z511,Z5427,Z511,Z511⟩,⟨Z1383,Z6432,Z1383,Z1383⟩,⟨(R u60 Z2252 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3451⟩,⟨⟨Z671,Z5718,Z671,Z671⟩,⟨(R u93 Z1485 93),(R Z6688 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7582,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5098,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,Z6108,Z1009,Z1009⟩,⟨(R u100 Z1860 100),(R Z7017 u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2782 u126 126)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5296 u62 62) u126 126),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 Z1216 24),(R (R Z6300 u16 16) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2090 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z546,(R (R Z5480 u63 63) u127 127),Z546,Z546⟩,⟨Z1408,(R Z6532 u64 64),Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R Z6778 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R Z7698 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z5161,Z175,Z175⟩,⟨(R u29 Z1044 29),(R Z6144 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R Z7078 u16 16) u80 80),Z1931,Z1931⟩,Z2840⟩,⟨⟨(R u65 Z434 65),(R (R Z5338 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z6340 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2172,(R Z7363 u108 108),Z2172,Z2172⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z565,(R (R Z5558 u63 63) u127 127),Z565,Z565⟩,⟨Z1424,Z6578,Z1424,Z1424⟩,⟨(R u45 Z2336 45),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3618⟩,⟨⟨Z923,Z5958,Z923,Z923⟩,⟨(R u29 Z1564 29),(R Z6817 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7720,Z2575,Z2575⟩,(R (R Z4920 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4990 u63 63) u127 127),Z35,Z35⟩,⟨Z979,(R Z6004 u108 108),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6935 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,(R (R Z7802 u64 64) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z263 8),Z5208,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1142 u88 88),Z6210,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,(R (R Z7157 u64 64) u108 108),Z1972,Z1972⟩,(R Z2889 u88 88)⟩,⟨⟨Z499,(R (R Z5388 u62 62) u126 126),Z499,Z499⟩,⟨Z1356,(R Z6398 u64 64),Z1356,Z1356⟩,⟨Z2233,(R (R Z7414 u16 16) u80 80),Z2233,Z2233⟩,Z3357⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5649 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1460,(R Z6636 u108 108),Z1460,Z1460⟩,⟨Z2446,(R Z7521 u64 64),Z2446,Z2446⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5071 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z6068,Z997,Z997⟩,⟨(R (R Z1789 u33 33) u36 36),Z6986,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2734⟩,⟨⟨(R u8 Z308 8),(R (R Z5246 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1197 u88 88),Z6264,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z7245,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2992⟩,⟨⟨Z522,Z5436,Z522,Z522⟩,⟨Z1391,Z6444,Z1391,Z1391⟩,⟨(R u60 Z2261 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3458⟩,⟨⟨(R Z695 u16 16),(R (R Z5737 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z6703,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z7598 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5114 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z6116,Z1023,Z1023⟩,⟨(R u100 Z1867 100),Z7059,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u8 Z357 8),(R (R Z5309 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z6312 u16 16) u80 80),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 Z2121 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z551,(R (R Z5502 u63 63) u127 127),Z551,Z551⟩,⟨Z1412,Z6540,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3551⟩,⟨⟨(R Z772 u80 80),(R (R Z5848 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z7702,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5176 u62 62) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u93 Z1082 93),Z6155,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1941,(R Z7106 u64 64),Z1941,Z1941⟩,(R u24 Z2847 24)⟩,⟨⟨(R u65 Z447 65),Z5345,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z6344 u16 16) u80 80),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z7371,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3310⟩,⟨⟨Z573,(R (R Z5580 u63 63) u127 127),Z573,Z573⟩,⟨(R u60 Z1428 60),Z6588,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2359 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩,⟨⟨Z928,Z5966,Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z6863 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z7730,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5027 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z984 u81 81),Z6014,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u100 Z2664 100),Z7806,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z283,(R (R Z5220 u62 62) u126 126),Z283,Z283⟩,⟨Z1146,Z6224,Z1146,Z1146⟩,⟨Z1976,(R (R Z7173 u16 16) u80 80),Z1976,Z1976⟩,Z2893⟩,⟨⟨Z503,(R (R Z5402 u63 63) u127 127),Z503,Z503⟩,⟨Z1360,Z6414,Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R (R Z7419 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3393⟩,⟨⟨Z618,(R (R Z5661 u62 62) u126 126),Z618,Z618⟩,⟨(R Z1464 u124 124),(R (R Z6652 u64 64) u108 108),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7536,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3726⟩⟩,⟨⟨⟨Z88,Z5076,Z88,Z88⟩,⟨(R u24 Z1001 24),Z6080,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1845 100),(R Z6994 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2763⟩,⟨⟨(R u39 Z318 39),(R (R Z5257 u63 63) u127 127),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u24 Z1203 24),Z6276,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2050 8),Z7266,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R Z2996 u124 124)⟩,⟨⟨Z536,Z5447,Z536,Z536⟩,⟨Z1395,Z6502,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨(R Z719 u80 80),(R (R Z5749 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z7612 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5127,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z6128,Z1030,Z1030⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7068 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2817⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5316,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1286 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z7305 u16 16) u80 80),Z2136,Z2136⟩,(R u60 Z3060 60)⟩,⟨⟨Z557,(R (R Z5520 u63 63) u127 127),Z557,Z557⟩,⟨Z1416,Z6552,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨Z883,(R (R Z5859 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),Z7707,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩⟩,⟨⟨⟨Z194,(R (R Z5188 u62 62) u126 126),Z194,Z194⟩,⟨Z1095,(R (R Z6174 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1948,Z7125,Z1948,Z1948⟩,(R u24 Z2856 24)⟩,⟨⟨Z472,Z5354,Z472,Z472⟩,⟨Z1342,Z6352,Z1342,Z1342⟩,⟨(R Z2188 u108 108),(R (R Z7382 u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z580,Z5587,Z580,Z580⟩,⟨(R u60 Z1432 60),(R Z6602 u108 108),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2381 u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3641⟩,⟨⟨(R Z933 u81 81),Z5974,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1593 93),Z6885,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z7775 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4965 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u17 17),Z5990,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1639,(R Z6894 u108 108),Z1639,Z1639⟩,⟨(R u113 Z2612 113),(R (R Z7781 u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z5195,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1111 24),Z6192,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,(R Z7145 u108 108),Z1962,Z1962⟩,Z2871⟩,⟨⟨Z489,(R (R Z5362 u63 63) u127 127),Z489,Z489⟩,⟨Z1347,(R Z6374 u108 108),Z1347,Z1347⟩,⟨Z2204,(R (R Z7403 u16 16) u80 80),Z2204,Z2204⟩,Z3326⟩,⟨⟨(R Z590 u16 16),(R (R Z5607 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1444,Z6616,Z1444,Z1444⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7494 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5046 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z990 24),(R Z6026 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1751 100),Z6948,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2682 49),(R Z7824 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),Z5231,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1158 24),Z6240,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1994 39),(R (R Z7196 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z508,(R (R Z5414 u63 63) u127 127),Z508,Z508⟩,⟨Z1377,(R Z6424 u108 108),Z1377,Z1377⟩,⟨Z2246,(R (R Z7435 u16 16) u80 80),Z2246,Z2246⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5701 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R Z6672 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7579,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5086 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),(R Z6100 u64 64),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u100 Z1854 100),Z7012,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2776⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5267 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z6294 u16 16) u80 80),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7293 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z543,(R (R Z5462 u62 62) u126 126),Z543,Z543⟩,⟨Z1404,Z6520,Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨(R Z745 u16 16),(R (R Z5806 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R Z6763 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z7688,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z5146 u62 62) u126 126),Z141,Z141⟩,⟨(R Z1038 u88 88),Z6138,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z406,(R (R Z5326 u63 63) u127 127),Z406,Z406⟩,⟨Z1307,(R (R Z6332 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2156,Z7351,Z2156,Z2156⟩,(R u60 Z3068 60)⟩,⟨⟨Z562,(R (R Z5541 u63 63) u127 127),Z562,Z562⟩,⟨Z1421,Z6570,Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨Z920,Z5902,Z920,Z920⟩,⟨(R u29 Z1554 29),(R Z6805 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R Z7715 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4978 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5998,Z968,Z968⟩,⟨(R Z1655 u80 80),(R (R Z6917 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R Z7797 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z5203,Z247,Z247⟩,⟨Z1138,Z6202,Z1138,Z1138⟩,⟨Z1968,(R Z7154 u108 108),Z1968,Z1968⟩,Z2878⟩,⟨⟨Z496,(R (R Z5372 u63 63) u127 127),Z496,Z496⟩,⟨Z1353,Z6386,Z1353,Z1353⟩,⟨Z2230,(R (R Z7408 u16 16) u80 80),Z2230,Z2230⟩,Z3339⟩,⟨⟨Z599,(R (R Z5637 u63 63) u127 127),Z599,Z599⟩,⟨Z1451,(R Z6628 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2412 109),Z7513,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z994 24),Z6048,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1756,Z6982,Z1756,Z1756⟩,⟨(R u113 Z2719 113),Z7833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z298,Z5238,Z298,Z298⟩,⟨Z1194,Z6256,Z1194,Z1194⟩,⟨Z2030,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2030,Z2030⟩,Z2946⟩,⟨⟨Z512,(R (R Z5429 u62 62) u126 126),Z512,Z512⟩,⟨Z1388,Z6434,Z1388,Z1388⟩,⟨(R u60 Z2254 60),(R (R Z7439 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3452⟩,⟨⟨(R Z692 u16 16),(R (R Z5723 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),Z6692,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z7586,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5100 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,(R (R Z6110 u16 16) u80 80),Z1017,Z1017⟩,⟨(R u100 Z1863 100),(R Z7019 u108 108),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2783⟩,⟨⟨(R Z352 u103 103),(R (R Z5297 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z6306 u16 16) u80 80),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 Z2110 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z5492 u62 62) u126 126),Z547,Z547⟩,⟨Z1409,Z6534,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩,⟨⟨Z750,Z5839,Z750,Z750⟩,⟨(R u29 Z1502 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z7699,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5163 u62 62) u126 126),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1070 93),Z6146,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R (R Z7079 u16 16) u80 80),Z1936,Z1936⟩,Z2841⟩,⟨⟨(R u65 Z440 65),(R (R Z5339 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z6341 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2180,Z7367,Z2180,Z2180⟩,Z3105⟩,⟨⟨Z567,Z5568,Z567,Z567⟩,⟨Z1425,Z6580,Z1425,Z1425⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3619⟩,⟨⟨Z924,Z5960,Z924,Z924⟩,⟨(R u29 Z1565 29),Z6831,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z7721,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4991,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z6006,Z980,Z980⟩,⟨Z1712,(R (R Z6936 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u60 Z2646 60),Z7803,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z267,Z5211,Z267,Z267⟩,⟨(R Z1143 u88 88),Z6212,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,Z7160,Z1973,Z1973⟩,(R Z2890 u88 88)⟩,⟨⟨Z500,(R (R Z5389 u63 63) u127 127),Z500,Z500⟩,⟨Z1357,Z6408,Z1357,Z1357⟩,⟨Z2235,(R (R Z7415 u16 16) u80 80),Z2235,Z2235⟩,Z3359⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),(R Z6640 u108 108),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2457 u16 16),Z7522,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5072 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z6072,Z998,Z998⟩,⟨(R u100 Z1799 100),Z6987,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2750⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z5247,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R Z1198 u88 88),(R Z6268 u108 108),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z7247 u64 64),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z528,(R (R Z5441 u62 62) u126 126),Z528,Z528⟩,⟨Z1392,(R Z6448 u64 64),Z1392,Z1392⟩,⟨(R Z2264 u36 36),(R (R Z7444 u16 16) u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3460⟩,⟨⟨Z714,(R (R Z5742 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1490 93),Z6704,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z7599,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5118,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z6118,Z1024,Z1024⟩,⟨(R (R u100 Z1868 100) u108 108),Z7060,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2787⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1223 24),(R (R Z6314 u16 16) u80 80),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2122 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z554,(R (R Z5504 u62 62) u126 126),Z554,Z554⟩,⟨Z1413,(R Z6544 u108 108),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3564⟩,⟨⟨(R Z773 u80 80),(R (R Z5849 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z7703,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5177 u63 63) u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u93 Z1083 93),Z6156,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1942,Z7120,Z1942,Z1942⟩,(R u24 Z2850 24)⟩,⟨⟨Z455,(R (R Z5350 u62 62) u126 126),Z455,Z455⟩,⟨Z1336,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z7375,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z574,(R (R Z5582 u62 62) u126 126),Z574,Z574⟩,⟨(R u60 Z1429 60),Z6592,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2360 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3635⟩,⟨⟨(R Z930 u81 81),Z5968,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1582 93),(R Z6866 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z7738,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5028 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z985 u81 81),Z6016,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R Z6941 u16 16) u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u100 Z2666 100),Z7808,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z290,(R (R Z5221 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1147 u88 88),Z6228,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1983 39),(R Z7187 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z504,Z5404,Z504,Z504⟩,⟨Z1362,Z6416,Z1362,Z1362⟩,⟨(R Z2239 u108 108),(R (R Z7420 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5662 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),Z6656,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7546 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5077,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1002 24),Z6084,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1847 100),Z7001,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2764⟩,⟨⟨(R u39 Z320 39),Z5259,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z6278,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u100 Z2067 100),Z7269,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2997 u126 126)⟩,⟨⟨Z538,Z5450,Z538,Z538⟩,⟨Z1396,Z6504,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z6729,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7616 u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5136 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z6130,Z1031,Z1031⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2820⟩,⟨⟨(R u8 Z366 8),Z5318,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2144,Z2144⟩,(R u60 Z3061 60)⟩,⟨⟨Z558,Z5528,Z558,Z558⟩,⟨(R u60 Z1417 60),Z6556,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨Z894,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z894,Z894⟩,⟨(R u93 Z1531 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z7709,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3881⟩⟩,⟨⟨⟨Z218,(R (R Z5189 u63 63) u127 127),Z218,Z218⟩,⟨(R u24 Z1096 24),(R (R Z6176 u16 16) u80 80),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1951,Z7126,Z1951,Z1951⟩,(R u24 Z2859 24)⟩,⟨⟨Z475,Z5356,Z475,Z475⟩,⟨Z1343,Z6358,Z1343,Z1343⟩,⟨Z2189,Z7395,Z2189,Z2189⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z581,Z5589,Z581,Z581⟩,⟨(R u60 Z1433 60),(R Z6604 u108 108),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2382,(R (R Z7486 u16 16) u80 80),Z2382,Z2382⟩,Z3642⟩,⟨⟨(R Z934 u81 81),Z5976,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1604 u127 127),(R (R Z6886 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2602 113),(R Z7776 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4966,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u17 17),Z5992,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1645,(R Z6900 u64 64),Z1645,Z1645⟩,⟨(R u113 Z2613 113),Z7784,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z5196,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z6194,Z1114,Z1114⟩,⟨Z1963,Z7150,Z1963,Z1963⟩,Z2872⟩,⟨⟨Z491,Z5364,Z491,Z491⟩,⟨Z1348,(R Z6376 u108 108),Z1348,Z1348⟩,⟨Z2209,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2209,Z2209⟩,Z3328⟩,⟨⟨(R Z591 u16 16),Z5618,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,Z6620,Z1445,Z1445⟩,⟨(R u45 Z2395 45),Z7495,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5053 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R Z6028 u64 64),Z991,Z991⟩,⟨(R u100 Z1752 100),(R Z6952 u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2708 113),(R (R Z7826 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5233 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1186,Z6242,Z1186,Z1186⟩,⟨(R u39 Z1996 39),(R (R Z7197 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z509,(R (R (R (R Z5417 u62 62) u63 63) u126 126) u127 127),Z509,Z509⟩,⟨Z1380,Z6426,Z1380,Z1380⟩,⟨(R u60 Z2248 60),(R (R Z7436 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5704 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z6676,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2485 u80 80),Z7580,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5087 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1007 24),Z6102,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u100 Z1856 100),(R Z7015 u64 64),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2779⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5283 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z6296 u16 16) u80 80),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2084 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3041⟩,⟨⟨Z544,(R (R Z5463 u63 63) u127 127),Z544,Z544⟩,⟨Z1406,Z6524,Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R (R Z5812 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z7689,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5147 u63 63) u127 127),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1040 u88 88),Z6140,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,(R (R Z7076 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u1 Z408 1),Z5329,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z6334 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2159,(R Z7352 u64 64),Z2159,Z2159⟩,(R u60 Z3072 60)⟩,⟨⟨Z563,Z5555,Z563,Z563⟩,⟨(R u60 Z1422 60),Z6572,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩,⟨⟨Z921,Z5910,Z921,Z921⟩,⟨(R u29 Z1555 29),(R Z6811 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R Z7716 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4979,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z6000,Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),Z6924,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z7800 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z261 8),Z5204,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1139,Z6204,Z1139,Z1139⟩,⟨Z1969,(R Z7155 u108 108),Z1969,Z1969⟩,Z2880⟩,⟨⟨Z497,Z5383,Z497,Z497⟩,⟨Z1354,Z6390,Z1354,Z1354⟩,⟨Z2231,(R (R Z7409 u16 16) u80 80),Z2231,Z2231⟩,Z3351⟩,⟨⟨Z605,(R (R Z5645 u62 62) u126 126),Z605,Z605⟩,⟨Z1453,(R Z6630 u108 108),Z1453,Z1453⟩,⟨(R u109 Z2421 109),Z7516,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z995 24),Z6060,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u97 97),Z6984,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2726 113),Z7840,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z299 u72 72),Z5240,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1195 u88 88),Z6258,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2032 39),Z7239,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 Z2962 60)⟩,⟨⟨Z518,(R (R Z5430 u63 63) u127 127),Z518,Z518⟩,⟨Z1389,Z6436,Z1389,Z1389⟩,⟨Z2255,(R (R Z7441 u16 16) u80 80),Z2255,Z2255⟩,Z3454⟩,⟨⟨(R Z693 u16 16),(R (R Z5724 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z6696,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7587 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5101 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R (R Z6112 u16 16) u80 80),Z1018,Z1018⟩,⟨(R (R u100 Z1865 100) u108 108),Z7024,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u8 Z354 8),(R (R Z5302 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z6308 u16 16) u80 80),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 Z2115 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z548,(R (R Z5493 u63 63) u127 127),Z548,Z548⟩,⟨Z1410,Z6536,Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩,⟨⟨Z767,(R (R Z5841 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1503 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),Z7700,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5164 u63 63) u127 127),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1076 93),Z6148,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R (R Z7080 u16 16) u80 80),Z1937,Z1937⟩,Z2843⟩,⟨⟨(R u65 Z441 65),Z5340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z6342 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2182,(R Z7369 u64 64),Z2182,Z2182⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z568,(R (R Z5571 u63 63) u127 127),Z568,Z568⟩,⟨(R u60 Z1426 60),Z6584,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨Z926,Z5962,Z926,Z926⟩,⟨(R u29 Z1567 29),(R Z6838 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),(R Z7722 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5001 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,Z6008,Z981,Z981⟩,⟨Z1729,(R (R Z6937 u16 16) u80 80),Z1729,Z1729⟩,⟨(R Z2651 u36 36),Z7804,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z281,Z5213,Z281,Z281⟩,⟨(R Z1144 u88 88),Z6216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,Z7161,Z1974,Z1974⟩,(R Z2891 u88 88)⟩,⟨⟨Z501,Z5399,Z501,Z501⟩,⟨Z1358,Z6410,Z1358,Z1358⟩,⟨(R Z2236 u108 108),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3366⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5656,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),(R Z6644 u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7532 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5073,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R Z6074 u108 108),Z999,Z999⟩,⟨(R u100 Z1800 100),Z6989,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2753⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5251,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1199 u88 88),Z6270,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z7259,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z530,(R (R Z5442 u63 63) u127 127),Z530,Z530⟩,⟨Z1393,Z6496,Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z715,(R (R Z5746 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1491 93),(R Z6708 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z7606,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5125 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z6120,Z1025,Z1025⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z7061 u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u39 Z2797 39)⟩,⟨⟨(R u8 Z360 8),Z5313,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1255 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z555,(R (R Z5505 u63 63) u127 127),Z555,Z555⟩,⟨Z1414,Z6546,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3566⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R Z7705 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5181 u62 62) u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1088 93),Z6164,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,(R Z7121 u108 108),Z1943,Z1943⟩,Z2852⟩,⟨⟨Z459,(R (R Z5351 u63 63) u127 127),Z459,Z459⟩,⟨Z1337,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1337,Z1337⟩,⟨(R Z2186 u108 108),(R Z7376 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z575,(R (R Z5583 u63 63) u127 127),Z575,Z575⟩,⟨Z1430,Z6596,Z1430,Z1430⟩,⟨(R u109 Z2362 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3637⟩,⟨⟨(R Z931 u81 81),(R (R Z5970 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1590 93),(R (R Z6868 u64 64) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z7769 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u81 81),Z6020,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6943 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u100 Z2670 100),(R Z7818 u108 108),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z291,Z5223,Z291,Z291⟩,⟨Z1148,(R (R Z6234 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u39 Z1984 39),(R (R Z7191 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z505,(R (R Z5407 u63 63) u127 127),Z505,Z505⟩,⟨Z1368,Z6418,Z1368,Z1368⟩,⟨(R Z2240 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5679 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z6660,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2469,(R Z7547 u108 108),Z2469,Z2469⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5079,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1003,Z6088,Z1003,Z1003⟩,⟨(R u100 Z1848 100),(R Z7002 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2770⟩,⟨⟨Z340,Z5261,Z340,Z340⟩,⟨(R u24 Z1205 24),Z6280,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u100 Z2068 100),(R Z7275 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z539,(R (R Z5453 u63 63) u127 127),Z539,Z539⟩,⟨Z1400,(R Z6508 u108 108),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R Z721 u80 80),Z5798,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z7620,Z2522,Z2522⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5137 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z6132,Z1035,Z1035⟩,⟨(R u109 Z1905 109),(R (R Z7071 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5320,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1292 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z7344,Z2150,Z2150⟩,(R u60 Z3062 60)⟩,⟨⟨Z559,(R (R Z5531 u63 63) u127 127),Z559,Z559⟩,⟨Z1418,Z6560,Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3579⟩,⟨⟨(R Z906 u17 17),(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1532 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z7710,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1106 24),Z6178,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1953,Z7137,Z1953,Z1953⟩,Z2867⟩,⟨⟨Z478,Z5358,Z478,Z478⟩,⟨Z1344,Z6362,Z1344,Z1344⟩,⟨Z2197,(R (R Z7398 u16 16) u80 80),Z2197,Z2197⟩,Z3318⟩,⟨⟨Z585,(R (R Z5597 u63 63) u127 127),Z585,Z585⟩,⟨Z1440,Z6608,Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨Z936,Z5978,Z936,Z936⟩,⟨Z1606,Z6890,Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R Z7777 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27898 ok27898)
