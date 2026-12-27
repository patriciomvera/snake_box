import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158187999296) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1044912086343483404) (lf 130303739125925) (lf 130303739125925)) (lf 15101206733) (lf 3326217)) (node (node (lf 2885804043) (lf 7896161325630509187124) (lf 2885804043) (lf 2885804043)) (node (lf 134702859493557) (lf 1153049061915164752) (lf 134702859493557) (lf 134702859493557)) (lf 8389369885) (lf 3195205)) (node (node (lf 10134659219) (lf 1071941932593037320) (lf 10134659219) (lf 10134659219)) (lf 4362575901) (lf 7986815079) (lf 3441021)) (node (node (lf 85837127663781805736280076) (lf 1107976778201088038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1646665) (lf 139104664576181) (lf 109961766567966))) (node (node (node (lf 2483134469) (lf 7527082324569524437036) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 140749299908640) (lf 61026184060943) (lf 61026184060943)) (lf 1761367) (lf 3490077)) (node (node (lf 10537246859) (lf 9298122883533751631926) (lf 10537246859) (lf 10537246859)) (lf 30239992635415) (lf 778271) (lf 3539279)) (node (node (lf 12147925139) (lf 1107970729880502284) (lf 12147925139) (lf 12147925139)) (lf 16980091053) (lf 16577781927) (lf 109961632350236)) (node (node (lf 35736342749213) (lf 1044943975603830854) (lf 35736342749213) (lf 35736342749213)) (lf 14027399305) (lf 16577650871) (lf 7084360459103108497438))) (node (node (node (lf 4764803079) (lf 7896161321232462676012) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 7674674287159932289060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1745097) (lf 3309863)) (node (node (lf 1171471) (lf 138551887888456) (lf 1171471) (lf 1171471)) (lf 9076626847213796245654) (lf 15101305041) (lf 3440993)) (node (node (lf 10256777044238822162438) (lf 1071941933398343700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12819226783) (lf 1941613) (lf 95667980976156)) (node (node (lf 125355869642884) (lf 1099008061853302892) (lf 125355869642884) (lf 125355869642884)) (lf 6241755149) (lf 141304224719085) (lf 7822338308443889827870))) (node (node (node (lf 13356032135) (lf 9298113871936450363438) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 7674737348549831868472) (lf 12148170899) (lf 12148170899)) (lf 1827019) (lf 3424567)) (node (node (lf 14026924169) (lf 129752774959212) (lf 14026924169) (lf 14026924169)) (lf 516147) (lf 860261) (lf 3244397)) (node (node (lf 1237129) (lf 747687708499165220) (lf 1237129) (lf 1237129)) (lf 1153027620231119024) (lf 16040943791) (lf 109961632350236)) (node (node (lf 7181033515) (lf 7305739390291907379208) (lf 7181033515) (lf 7181033515)) (lf 7449698375) (lf 141304224555201) (lf 109962840309806)))) (node (node (node (node (lf 1161938600137375748) (lf 1638472) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 9076861011850404134926) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 3178765)) (node (node (lf 13624254603) (lf 138550545711156) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 9076861061328427384936) (lf 134702859460773) (lf 134702859460773)) (lf 15101304989) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 698136016963354636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107765) (lf 7449927719) (lf 3383707)) (node (node (lf 990895282651873428) (lf 936845489918836784) (lf 990895282651873428) (lf 990895282651873428)) (lf 57729796874311) (lf 1135041812513980596) (lf 1294366))) (node (node (node (lf 303109) (lf 9297969755648862617644) (lf 303109) (lf 303109)) (node (lf 61026049777679) (lf 1062958370958917664) (lf 61026049777679) (lf 61026049777679)) (lf 12618104422856248672278) (lf 3440927)) (node (node (lf 112710479093899) (lf 7896125303430559924288) (lf 112710479093899) (lf 112710479093899)) (lf 93696104703966975552176150) (lf 14967038111) (lf 3359063)) (node (node (lf 12147990677) (lf 792718756098211854) (lf 12147990677) (lf 12147990677)) (lf 4362592303) (lf 15638249700) (lf 1277980)) (node (node (lf 1297071879269629980) (lf 1107994370387132486) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 630859) (lf 7986815033) (lf 9297969747952281223198))) (node (node (node (lf 2617434119) (lf 9298122878036193493036) (lf 2617434119) (lf 2617434119)) (node (lf 1369129474381430828) (lf 8781587017975575740452) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 761939) (lf 3359023)) (node (node (lf 3154370575) (lf 117661435084876) (lf 3154370575) (lf 3154370575)) (lf 35737953558581) (lf 843877) (lf 3162467)) (node (node (lf 14429642899) (lf 828747553654112278) (lf 14429642899) (lf 14429642899)) (lf 35738221944865) (lf 139104127639725) (lf 7896017197248293535772)) (node (node (lf 1324087980348203014) (lf 140753327317100) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 130306155323533) (lf 1153060608667254972) (lf 116558836432926))) (node (node (node (lf 1188989884648439812) (lf 7822239241346715402292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1089971177462849682) (lf 9002947957855609290808) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1663131) (lf 3359035)) (node (node (lf 14027202701) (lf 698136016694919176) (lf 14027202701) (lf 14027202701)) (lf 1548459) (lf 7315693605) (lf 3359091)) (node (node (lf 1515657) (lf 936838892849070116) (lf 1515657) (lf 1515657)) (lf 1459221259950292996) (lf 111830139851395719213236274) (lf 9298077833243826683932)) (node (node (lf 11745452171) (lf 8560181037701221892104) (lf 11745452171) (lf 11745452171)) (lf 7449665551) (lf 3195139) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 8560226080294565445652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1744981) (lf 3244303)) (node (node (lf 1155085) (lf 7822338321638029361206) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1153055660864077932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353229) (lf 3293511)) (node (node (lf 46732801122323) (lf 747682759690207244) (lf 46732801122323) (lf 46732801122323)) (lf 12953559221) (lf 16040927463) (lf 7084261378811794538524)) (node (node (lf 34636831121423) (lf 1098975076504469552) (lf 34636831121423) (lf 34636831121423)) (lf 5436416009) (lf 2023543) (lf 7527046288075924013086))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 140751447654432) (lf 97318524477583) (lf 97318524477583)) (lf 14430036119) (lf 3195173)) (node (node (lf 11611119757) (lf 116561118134336) (lf 11611119757) (lf 11611119757)) (lf 105015777091751) (lf 53332555735073) (lf 3490135)) (node (node (lf 14295670933) (lf 1062934733740933134) (lf 14295670933) (lf 14295670933)) (lf 4228243487) (lf 15638233288) (lf 7527046286976412385308)) (node (node (lf 1315106069726666756) (lf 1071971070926241872) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 13758980235) (lf 206715971502136) (lf 9297978755151535980574))) (node (node (node (lf 10134560903) (lf 7822239238048180518958) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 9076861023945032040484) (lf 106114751783085) (lf 106114751783085)) (lf 680011) (lf 3244337)) (node (node (lf 10671480967) (lf 117661971955796) (lf 10671480967) (lf 10671480967)) (lf 1405158271937331252) (lf 1990885) (lf 3211625)) (node (node (lf 12282159239) (lf 1071941933532561430) (lf 12282159239) (lf 12282159239)) (lf 11806208975238779568160) (lf 1135037413930598604) (lf 7822239228152575868956)) (node (node (lf 127005875364007) (lf 7674512142180183867400) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898132620) (lf 140753999085790) (lf 123155906297886))) (node (node (node (lf 145140366778372) (lf 7896071253637961613364) (lf 145140366778372) (lf 145140366778372)) (node (lf 64325255864357) (lf 9002947965552190685254) (lf 64325255864357) (lf 64325255864357)) (lf 6510321741) (lf 3350935)) (node (node (lf 936845489046913160) (lf 738675560167014408) (lf 936845489046913160) (lf 936845489046913160)) (lf 1564827) (lf 15906709733) (lf 3424633)) (node (node (lf 253979) (lf 1107975678689460260) (lf 253979) (lf 253979)) (lf 5839069255) (lf 16577880243) (lf 117658213859356)) (node (node (lf 26941055082509) (lf 8560226073697495678984) (lf 26941055082509) (lf 26941055082509)) (lf 12322920488879407054862) (lf 3449251) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 2064508) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 8560181045397803286550) (lf 26941189349415) (lf 26941189349415)) (lf 12544308438262509879316) (lf 3277079)) (node (node (lf 42334217805837) (lf 7896161326730020814902) (lf 42334217805837) (lf 42334217805837)) (lf 1499191) (lf 794719) (lf 3490125)) (node (node (lf 10182836931262867980292) (lf 1044920335097200652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685058221) (lf 16577847527) (lf 9297870667660967264284)) (node (node (lf 855771350710796430) (lf 1044936279022436408) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107132035271) (lf 16577880279) (lf 9297933719155262193694))) (node (node (node (lf 1105927) (lf 7822338316140471222316) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 140753326932000) (lf 131403384938639) (lf 131403384938639)) (lf 1761493) (lf 3162407)) (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (lf 135801968320663) (lf 1585320401457250336) (lf 3539291)) (node (node (lf 30238650327047) (lf 792718756500865044) (lf 30238650327047) (lf 30238650327047)) (lf 1581247) (lf 15906726059) (lf 6715398554930970476572)) (node (node (lf 125905692565637) (lf 1108013062084804712) (lf 125905692565637) (lf 125905692565637)) (lf 5167996941) (lf 2072701) (lf 105563719991326))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 7674737344151785357360) (lf 105564995961004) (lf 105564995961004)) (lf 1810643) (lf 3424565)) (node (node (lf 9597722761) (lf 138552827412566) (lf 9597722761) (lf 9597722761)) (lf 12953526453) (lf 133056612319460) (lf 3342697)) (node (node (lf 100615985488007) (lf 108862053597216) (lf 100615985488007) (lf 100615985488007)) (lf 106115557171377) (lf 1135037413527748780) (lf 7822284264148849655836)) (node (node (lf 126456052375686) (lf 1044909887320227848) (lf 126456052375686) (lf 126456052375686)) (lf 6376005703) (lf 135255903944894) (lf 112161729380396))) (node (node (node (lf 1122437) (lf 7822338320538517733428) (lf 1122437) (lf 1122437)) (node (lf 93091568025198314593337364) (lf 1153049061244076102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369941) (lf 3473729)) (node (node (lf 1204243) (lf 891797947497889800) (lf 1204243) (lf 1204243)) (lf 855787295240175770) (lf 15906676901) (lf 3219847)) (node (node (lf 1269899) (lf 1044926383417786406) (lf 1269899) (lf 1269899)) (lf 117661167575174) (lf 8389566549) (lf 94568603549726)) (node (node (lf 90673421238059478307651620) (lf 9076861008551869251592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6510223437) (lf 3178761) (lf 138550679928886))))) (node (node (node (node (node (lf 155653) (lf 1572928) (lf 155653) (lf 155653)) (node (lf 130303739125901) (lf 9076861010750892507148) (lf 130303739125901) (lf 130303739125901)) (lf 15101206729) (lf 3391755)) (node (node (lf 80396297311661228071944203) (lf 116560312827956) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973625493) (lf 9076861048134287851600) (lf 101716973625493) (lf 101716973625493)) (lf 15101305045) (lf 3227973)) (node (node (lf 12013707411) (lf 1098963530357309448) (lf 12013707411) (lf 12013707411)) (lf 8389140541) (lf 7047274567) (lf 3473789)) (node (node (lf 85837127663780156267462668) (lf 140748629696550) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 5436416071) (lf 139104664461493) (lf 112160789856286))) (node (node (node (lf 106501) (lf 7822230229749414133804) (lf 106501) (lf 106501)) (node (lf 25841409253391) (lf 140749836845088) (lf 25841409253391) (lf 25841409253391)) (lf 47834326425623) (lf 3522845)) (node (node (lf 11610988683) (lf 138550679928886) (lf 11610988683) (lf 11610988683)) (lf 65424633159703) (lf 1843423) (lf 3391829)) (node (node (lf 14295408787) (lf 140747891376140) (lf 14295408787) (lf 14295408787)) (lf 16980091037) (lf 15503777959) (lf 112160655638556)) (node (node (lf 53328528793629) (lf 1062958374113345606) (lf 53328528793629) (lf 53328528793629)) (lf 15638012041) (lf 1112522164304265398) (lf 7527082316872943042590))) (node (node (node (lf 1543626759) (lf 116559775957036) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 7674737337554715590692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1843401) (lf 3326247)) (node (node (lf 25840603750411) (lf 7896161338824648720460) (lf 25840603750411) (lf 25840603750411)) (lf 9076653869361651826838) (lf 17248821469) (lf 3490145)) (node (node (lf 10256777044239291965446) (lf 738675561106538518) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1564847) (lf 68726792233005) (lf 6715425576528734748700)) (node (node (lf 125356406513796) (lf 1108015258624950299) (lf 125356406513796) (lf 125356406513796)) (lf 7315496973) (lf 141304224719037) (lf 7896125284738862252062))) (node (node (node (lf 7305658333200028598407) (lf 117659421818926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 8560181064089500958776) (lf 16308936883) (lf 16308936883)) (lf 1826971) (lf 3506487)) (node (node (lf 14027202703) (lf 130852286586990) (lf 14027202703) (lf 14027202703)) (lf 94905178124558540946620442) (lf 7047258149) (lf 3285391)) (node (node (lf 1515671) (lf 792723704772952100) (lf 1515671) (lf 1515671)) (lf 1153027620096901296) (lf 16040911023) (lf 9298059818845317169180)) (node (node (lf 11745468587) (lf 8560117987306438590472) (lf 11745468587) (lf 11745468587)) (lf 5033746447) (lf 141304157438144) (lf 1425454)))) (node (node (node (node (lf 1106053) (lf 1671244) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 7674584206371291693076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309215443) (lf 3195149)) (node (node (lf 11476787339) (lf 7527136373262611120182) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1153055660595642472) (lf 134702322458773) (lf 134702322458773)) (lf 14832804045) (lf 3162439)) (node (node (lf 1220629) (lf 698139315498287116) (lf 1220629) (lf 1220629)) (lf 4094009373) (lf 7986798663) (lf 86871887822876)) (node (node (lf 990895282651873420) (lf 1044931880975925296) (lf 990895282651873420) (lf 990895282651873420)) (lf 44535120453641) (lf 1135041812513849524) (lf 138549069316126))) (node (node (node (lf 9463472261) (lf 7084369473998944649260) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 140750776483872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12618104419007622332438) (lf 3473695)) (node (node (lf 10537246853) (lf 112163071557696) (lf 10537246853) (lf 10537246853)) (lf 93696104730989123407757334) (lf 1826975) (lf 3408215)) (node (node (lf 14295474325) (lf 891797947900542990) (lf 14295474325) (lf 14295474325)) (lf 4362592287) (lf 128108541542600) (lf 138548935098396)) (node (node (lf 1297089471455674396) (lf 140750777180230) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 876619) (lf 7852597305) (lf 7527091324072197799966))) (node (node (node (lf 4764917767) (lf 123156845821996) (lf 4764917767) (lf 4764917767)) (node (lf 167129056133164) (lf 9002947946860493013028) (lf 167129056133164) (lf 167129056133164)) (lf 1007709) (lf 3457327)) (node (node (lf 9961448981879698046982) (lf 9298122895628379537484) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 3825655861) (lf 1594336947366314084) (lf 3195235)) (node (node (lf 10671546503) (lf 891797948437413910) (lf 10671546503) (lf 10671546503)) (lf 35737953509409) (lf 139104127590605) (lf 98966515908636)) (node (node (lf 1324114368627269638) (lf 1099009161364930670) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1062970472298815690) (lf 1139544861982818492) (lf 9298113863140357341214))) (node (node (node (lf 1188989884648439812) (lf 100067638165556) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482805) (lf 9076861034940148318264) (lf 1482805) (lf 1482805)) (lf 999920077649821850) (lf 3391803)) (node (node (lf 14027202697) (lf 698139315229851656) (lf 14027202697) (lf 14027202697)) (lf 1548443) (lf 958565) (lf 3252619)) (node (node (lf 101165137297544) (lf 1044925283906158628) (lf 101165137297544) (lf 101165137297544)) (lf 1459221260487163908) (lf 16577896691) (lf 7896161312436369653788)) (node (node (lf 15772016811) (lf 9002902895471056437256) (lf 15772016811) (lf 15772016811)) (lf 12322920488879407054918) (lf 3219847) (lf 112162266251316)))) (node (node (node (node (lf 80273610948740) (lf 1753174) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709974640019669132) (lf 9076861015148939018260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5704933397) (lf 3195157)) (node (node (lf 24740957888523) (lf 7896125297933001785398) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002839869819446395028) (lf 1153056760375722092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832738461) (lf 3342663)) (node (node (lf 29139004465157) (lf 792718755963994124) (lf 29139004465157) (lf 29139004465157)) (lf 12953559213) (lf 16577798375) (lf 7526983236581629083676)) (node (node (lf 86441664369572614550798358) (lf 1107982275759226928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7047028745) (lf 7986896951) (lf 7822194193255813709854))) (node (node (node (lf 11074117765) (lf 9297978762848117375020) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 1062977062656868384) (lf 131403519221927) (lf 131403519221927)) (lf 16577650839) (lf 3227941)) (node (node (lf 13758603405) (lf 9298113881832055013440) (lf 13758603405) (lf 13758603405)) (lf 135802505339063) (lf 1585320401457348688) (lf 3359067)) (node (node (lf 1237015) (lf 1071941932995690510) (lf 1237015) (lf 1237015)) (lf 12953575607) (lf 7449976939) (lf 7822194192156302082076)) (node (node (lf 1315106070263537668) (lf 1062977065811017832) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 128656552321162) (lf 1024123) (lf 7527136360068471586846))) (node (node (node (lf 11208302727) (lf 7896026214343152943150) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 1153051257985663012) (lf 11879702701) (lf 11879702701)) (lf 1007699) (lf 3309873)) (node (node (lf 11745222791) (lf 9298122900026426048596) (lf 11745222791) (lf 11745222791)) (lf 106115288719541) (lf 1925351) (lf 3228009)) (node (node (lf 14429642887) (lf 1098963531296833558) (lf 14429642887) (lf 14429642887)) (lf 11806208975238779502624) (lf 1135037413930598572) (lf 100066027552796)) (node (node (lf 100067236438150) (lf 8559955857719852957704) (lf 100067236438150) (lf 100067236438150)) (lf 1062970472097464460) (lf 140753999085758) (lf 138549069316126))) (node (node (node (lf 1122439) (lf 105565196386356) (lf 1122439) (lf 1122439)) (node (lf 64325255864341) (lf 8707908146763358076998) (lf 64325255864341) (lf 64325255864341)) (lf 8389402717) (lf 3375425)) (node (node (lf 114361021612172) (lf 747682759421771784) (lf 114361021612172) (lf 114361021612172)) (lf 1466539) (lf 16443580645) (lf 3449251)) (node (node (lf 1286299) (lf 792724804284579878) (lf 1286299) (lf 1286299)) (lf 5839052807) (lf 16309182643) (lf 9298122869240100470812)) (node (node (lf 59926672416805) (lf 9002947931467330224136) (lf 59926672416805) (lf 59926672416805)) (lf 12322920488879407022094) (lf 3482023) (lf 105565330604086)))) (node (node (node (node (lf 2483101701) (lf 95669054717996) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994343) (lf 9076861016248450646038) (lf 34637904994343) (lf 34637904994343)) (lf 16443416787) (lf 3375389)) (node (node (lf 9887652997285959254020) (lf 116560447045686) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 31339772698647) (lf 6510338079) (lf 3359055)) (node (node (lf 10182981059645083369476) (lf 1062934733606715404) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12685058205) (lf 16040911047) (lf 95667980976156)) (node (node (lf 999886538786652302) (lf 1062950677531951160) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012103) (lf 16577880247) (lf 7527055295275178770462))) (node (node (node (lf 1006706695) (lf 7896125292435443646508) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 140753863868448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1843415) (lf 3211559)) (node (node (lf 112711552835717) (lf 112163608428616) (lf 112711552835717) (lf 112711552835717)) (lf 7010591510958326464662) (lf 1585320401323032608) (lf 3318163)) (node (node (lf 47832447049751) (lf 891797948303196180) (lf 47832447049751) (lf 47832447049751)) (lf 12819292335) (lf 16040943819) (lf 7527055294175667142684)) (node (node (lf 125906229436549) (lf 140753058881640) (lf 125906229436549) (lf 125906229436549)) (lf 6241787981) (lf 14020088513050675216444) (lf 9298023791147809767454))) (node (node (node (lf 13355835527) (lf 112161863598126) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 8560181059691454447664) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3522869)) (node (node (lf 11879440525) (lf 138553498501216) (lf 11879440525) (lf 11879440525)) (lf 105565532897460) (lf 1876069) (lf 3359083)) (node (node (lf 7896026205551422750854) (lf 127553751547936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 869299194305118384) (lf 1957999) (lf 7896071240443822080028)) (node (node (lf 1035927981531652230) (lf 140746615422984) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7449747527) (lf 17249050849) (lf 117659287601196))) (node (node (node (lf 13490004101) (lf 7896125296833490157620) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 9076861042636729712710) (lf 101716973740197) (lf 101716973740197)) (lf 6241820701) (lf 3506497)) (node (node (lf 1543675923) (lf 936833943771676680) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 16443547813) (lf 3375485)) (node (node (lf 1286173) (lf 1062940781927301158) (lf 1286173) (lf 1286173)) (lf 126457260597382) (lf 8389566517) (lf 95668115193886)) (node (node (lf 90673421238059478307651596) (lf 1153051256106614792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510223433) (lf 3211529) (lf 112163071557696))))) (node (node (node (node (node (lf 90119) (lf 138551351017536) (lf 90119) (lf 90119)) (node (lf 103915728511141) (lf 1153055654421626892) (lf 103915728511141) (lf 103915728511141)) (lf 123159329734856) (lf 3490059)) (node (node (lf 9597722763) (lf 117659824472116) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1153051260938453072) (lf 134702591025317) (lf 134702591025317)) (lf 15101305037) (lf 3260741)) (node (node (lf 14161207443) (lf 1107970729612066824) (lf 14161207443) (lf 14161207443)) (lf 4094074925) (lf 7047274535) (lf 3506557)) (node (node (lf 846763051944411276) (lf 828759098861748272) (lf 846763051944411276) (lf 846763051944411276)) (lf 7047028807) (lf 139104664330421) (lf 117658348077086))) (node (node (node (lf 2483200005) (lf 7896017206044386557996) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 936857579513495584) (lf 61026049810471) (lf 61026049810471)) (lf 52232641372183) (lf 3359007)) (node (node (lf 13758472331) (lf 109964048269376) (lf 13758472331) (lf 13758472331)) (lf 93694038668630720082395158) (lf 15101321375) (lf 3424597)) (node (node (lf 99516339626131) (lf 738675560569667598) (lf 99516339626131) (lf 99516339626131)) (lf 9298023808193998979228) (lf 1621353597059760200) (lf 117658213859356)) (node (node (lf 53330676293663) (lf 1071965573368102982) (lf 53330676293663) (lf 53330676293663)) (lf 1044949476249747592) (lf 7986913385) (lf 7822230222052832739358))) (node (node (node (lf 2617368583) (lf 9298113870836938735660) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 8560226089090658467876) (lf 1450033) (lf 1450033)) (lf 123159665344712) (lf 3375405)) (node (node (lf 2080497675) (lf 116561923440716) (lf 2080497675) (lf 2080497675)) (lf 9076653868811560468630) (lf 17248821457) (lf 3514795)) (node (node (lf 10671546515) (lf 747682760361295894) (lf 10671546515) (lf 10671546515)) (lf 1564831) (lf 13429720636300764741676) (lf 7084360458003596869660)) (node (node (lf 1026919682631049348) (lf 1108015261108060268) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 100344827939109294114947084) (lf 1153060609204256988) (lf 112160789856286))) (node (node (node (lf 1122313) (lf 138550143057966) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9002902921859335503928) (lf 12282388627) (lf 12282388627)) (lf 1728715) (lf 3522871)) (node (node (lf 11879424137) (lf 135250333098102) (lf 11879424137) (lf 11879424137)) (lf 1564861) (lf 7852630117) (lf 3342703)) (node (node (lf 1220745) (lf 891802896575283236) (lf 1220745) (lf 1220745)) (lf 5704884297) (lf 131407344877742) (lf 7822338307344378200092)) (node (node (lf 11611234443) (lf 9002839845076273135624) (lf 11611234443) (lf 11611234443)) (lf 7449862215) (lf 3162371) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 138552156323916) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 7674737328758622568468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 3244301)) (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 9076870070726705397868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980353237) (lf 3211591)) (node (node (lf 29139004465171) (lf 698140415009931276) (lf 29139004465171) (lf 29139004465171)) (lf 8389107757) (lf 7986798631) (lf 6346391615862070296604)) (node (node (lf 1302559) (lf 1062946279485440048) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 1103514964915290292) (lf 6715389548831227346974))) (node (node (node (lf 10000343173) (lf 7822239236948668891180) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510375) (lf 1044949469739221024) (lf 97318524510375) (lf 97318524510375)) (lf 12618104422856248573974) (lf 3244321)) (node (node (lf 11610988677) (lf 9298077853035035983936) (lf 11610988677) (lf 11610988677)) (lf 101717107957927) (lf 1843297) (lf 3424599)) (node (node (lf 12147925125) (lf 936833944174329870) (lf 12147925125) (lf 12147925125)) (lf 4228309039) (lf 128108541542600) (lf 6715389547731715719196)) (node (node (lf 1297089473536073758) (lf 1044949473161969744) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 614411) (lf 206716105818168) (lf 7822239229252087496734))) (node (node (node (lf 4765048839) (lf 138550008840236) (lf 4765048839) (lf 4765048839)) (node (lf 167130062790702) (lf 9076734923155465437220) (lf 167130062790702) (lf 167130062790702)) (lf 778323) (lf 3178801)) (node (node (lf 10671480971) (lf 123158993305676) (lf 10671480971) (lf 10671480971)) (lf 4362543159) (lf 1892581) (lf 3342691)) (node (node (lf 12282224791) (lf 1044920335768289302) (lf 12282224791) (lf 12282224791)) (lf 96716463925156082222497824) (lf 139104127590573) (lf 7084369465202851627036)) (node (node (lf 1324114369164140550) (lf 1108016360619688046) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 990906280989769868) (lf 17249001711) (lf 117658348077086))) (node (node (node (lf 1188989884648439812) (lf 9297978767246163886132) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 29140480991253) (lf 1153051259327840312) (lf 29140480991253) (lf 29140480991253)) (lf 1810525) (lf 3473723)) (node (node (lf 96766553849992) (lf 698140414741495816) (lf 96766553849992) (lf 96766553849992)) (lf 1564851) (lf 7852564517) (lf 3375481)) (node (node (lf 1269787) (lf 1062939682415673380) (lf 1269787) (lf 1269787)) (lf 1459221260487196676) (lf 16443662547) (lf 116558702215196)) (node (node (lf 1053937981860438154) (lf 9076689871766028861448) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 12322848423588385046542) (lf 3260675) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 140747554947094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 64327135158293) (lf 3277077)) (node (node (lf 42333143932939) (lf 112162400469046) (lf 42333143932939) (lf 42333143932939)) (lf 9002857884217955877012) (lf 16980353181) (lf 3391821)) (node (node (lf 46731190509573) (lf 891797947766325260) (lf 46731190509573) (lf 46731190509573)) (lf 12953559197) (lf 15638257863) (lf 7822131141761518780444)) (node (node (lf 86441664369572614550798350) (lf 140749300785200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 57729796874249) (lf 7986798647) (lf 7895981169550786134046))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 140753058463776) (lf 131403384971431) (lf 131403384971431)) (lf 135804116066455) (lf 3309861)) (node (node (lf 13758734477) (lf 117660629778496) (lf 13758734477) (lf 13758734477)) (lf 101717107859607) (lf 1585320401457348640) (lf 3391835)) (node (node (lf 30238650327059) (lf 1107970730014720014) (lf 30238650327059) (lf 30238650327059)) (lf 12953575599) (lf 109412288176133265261412394) (lf 94568469331996)) (node (node (lf 99517413499013) (lf 1071984265065775208) (lf 99517413499013) (lf 99517413499013)) (lf 1679437) (lf 1007731) (lf 7822284265248361283614))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 8560181054193896308774) (lf 12953460911) (lf 12953460911)) (lf 104576584825608356753915930) (lf 3375413)) (node (node (lf 11745353871) (lf 138552693194836) (lf 11745353871) (lf 11745353871)) (lf 12416639157) (lf 1990887) (lf 3260777)) (node (node (lf 14429905047) (lf 1107970730551590934) (lf 14429905047) (lf 14429905047)) (lf 11806208975238511067168) (lf 1067481769849749676) (lf 9297978754052024352796)) (node (node (lf 126456052433063) (lf 7305586267904576503816) (lf 126456052433063) (lf 126456052433063)) (lf 1062970472298815628) (lf 140753998954686) (lf 95669054717996))) (node (node (node (lf 13490004103) (lf 9298023803242437673012) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 9003056051943247773766) (lf 64324987297813) (lf 64324987297813)) (lf 6510321693) (lf 3408193)) (node (node (lf 114361021612168) (lf 792718755695558664) (lf 114361021612168) (lf 114361021612168)) (lf 1466523) (lf 15638241445) (lf 3539321)) (node (node (lf 1302683) (lf 891803996086911014) (lf 1302683) (lf 1302683)) (lf 12027736550504451858438) (lf 1108019665060905138) (lf 123155772080156)) (node (node (lf 59926672416781) (lf 1153035862943596552) (lf 59926672416781) (lf 59926672416781)) (lf 1712209) (lf 3514795) (lf 116560447045686)))) (node (node (node (node (lf 73733) (lf 6715425585324827770924) (lf 73733) (lf 73733)) (node (lf 26941189316623) (lf 792723697592205344) (lf 26941189316623) (lf 26941189316623)) (lf 16443416725) (lf 3391773)) (node (node (lf 9887797112474035109892) (lf 9298113876334496874550) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 65424767508519) (lf 778327) (lf 3408207)) (node (node (lf 10182981059645553156100) (lf 1071941932861472780) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 16980091061) (lf 16040911015) (lf 100066027552796)) (node (node (lf 999903581552459926) (lf 1071957876786708536) (lf 999903581552459926) (lf 999903581552459926)) (lf 13490512009) (lf 16577781975) (lf 95668115193886))) (node (node (node (lf 1543577607) (lf 112161729380396) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 7674593222366639472676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1761481) (lf 3227943)) (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 9076653869361651925158) (lf 15101321425) (lf 3375457)) (node (node (lf 10256632915856606773254) (lf 1044920335634071572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819292319) (lf 16040943787) (lf 7822203199355556839452)) (node (node (lf 98967590576260) (lf 1071986464089030764) (lf 98967590576260) (lf 98967590576260)) (lf 7315529805) (lf 14020088513050138345532) (lf 109961766567966))) (node (node (node (lf 11208417415) (lf 7896161322331974303790) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 8560226095687728234544) (lf 3691421747) (lf 3691421747)) (lf 1810587) (lf 3359031)) (node (node (lf 14026924173) (lf 85221278965768) (lf 14026924173) (lf 14026924173)) (lf 516157) (lf 7315726437) (lf 3178861)) (node (node (lf 1237141) (lf 129752774836256) (lf 1237141) (lf 1237141)) (lf 1153027620231151800) (lf 7449960495) (lf 105563585773596)) (node (node (lf 1400875) (lf 7305649318299359805448) (lf 1400875) (lf 1400875)) (lf 5436399631) (lf 17249050817) (lf 1409068))) (node (node (node (lf 1646729) (lf 112162266251316) (lf 1646729) (lf 1646729)) (node (lf 134702322573477) (lf 1153051260267364422) (lf 134702322573477) (lf 134702322573477)) (lf 8389369933) (lf 3522881)) (node (node (lf 3422724115) (lf 1044920334828765192) (lf 3422724115) (lf 3422724115)) (lf 4362575925) (lf 1892455) (lf 3391869)) (node (node (lf 18143888187405) (lf 1071947981182058534) (lf 18143888187405) (lf 18143888187405)) (lf 1035945575462789254) (lf 7852433461) (lf 100066161770526)) (node (node (lf 90673421238057828838834188) (lf 1152999579327774732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53331750395977) (lf 3227913) (lf 116561118134336))))) (node (node (node (node (node (lf 155659) (lf 112163608428616) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 7674584203072756809742) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 3522827)) (node (node (lf 11476770955) (lf 9298122882434240004148) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 1153055658985029712) (lf 134702591025301) (lf 134702591025301)) (lf 16980386013) (lf 3293509)) (node (node (lf 14161436819) (lf 140747891343368) (lf 14161436819) (lf 14161436819)) (lf 4094074909) (lf 7449927751) (lf 3539325)) (node (node (lf 990878240020267148) (lf 891809493645049904) (lf 990878240020267148) (lf 990878240020267148)) (lf 4899528713) (lf 1135041812513980628) (lf 123155906297886))) (node (node (node (lf 172037) (lf 98967589650476) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 1044943972181000224) (lf 34637770711055) (lf 34637770711055)) (lf 65426780905495) (lf 3408159)) (node (node (lf 95118293049483) (lf 7822338327135587500096) (lf 95118293049483) (lf 95118293049483)) (lf 93696104730989123407855638) (lf 1827031) (lf 3539285)) (node (node (lf 10537312389) (lf 747682759824424974) (lf 10537312389) (lf 10537312389)) (lf 4362592311) (lf 128108541542600) (lf 123155772080156)) (node (node (lf 53330676293661) (lf 1098987171132375110) (lf 53330676293661) (lf 53330676293661)) (lf 1663051) (lf 7986913337) (lf 98966650126366))) (node (node (node (lf 4764852231) (lf 117659287601196) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 8707800041680603316260) (lf 35737416622125) (lf 35737416622125)) (lf 778333) (lf 3457325)) (node (node (lf 3154239499) (lf 9298113888429124780108) (lf 3154239499) (lf 3154239499)) (lf 1515577) (lf 1153045214564942032) (lf 3539297)) (node (node (lf 12282159251) (lf 792718756635082774) (lf 12282159251) (lf 12282159251)) (lf 1581121) (lf 139104127639757) (lf 7822230220953321111580)) (node (node (lf 1368103) (lf 1108015258960576620) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 1153060609204125884) (lf 9298077834343338311710))) (node (node (node (lf 145136138895364) (lf 7084369478396991160372) (lf 145136138895364) (lf 145136138895364)) (node (lf 16308953267) (lf 8560226100085774745656) (lf 16308953267) (lf 16308953267)) (lf 1728667) (lf 3277113)) (node (node (lf 14026907785) (lf 698134917183275016) (lf 14026907785) (lf 14026907785)) (lf 1548467) (lf 893029) (lf 3482023)) (node (node (lf 1515669) (lf 936838887815544859) (lf 1515669) (lf 1515669)) (lf 1459212463857270788) (lf 1990771) (lf 112160655638556)) (node (node (lf 15772000427) (lf 7674737322161552801800) (lf 15772000427) (lf 15772000427)) (lf 6375923727) (lf 3187075) (lf 105565196386356)))) (node (node (node (node (lf 1138823) (lf 1736788) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 8560181044298291658772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1089988771796639890) (lf 3162383)) (node (node (lf 7453250302387237781643) (lf 9298023804341949300790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 9076897092324469669996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832803997) (lf 3260743)) (node (node (lf 46731190509587) (lf 738675560435449868) (lf 46731190509587) (lf 46731190509587)) (lf 8389107741) (lf 6912794663) (lf 6641539521041959993372)) (node (node (lf 18144022421519) (lf 1071953478740197424) (lf 18144022421519) (lf 18144022421519)) (lf 7047094345) (lf 1135041811574325428) (lf 7084324430306089467934))) (node (node (node (lf 11074084997) (lf 7896026213243641315372) (lf 11074084997) (lf 11074084997)) (node (lf 105015240155303) (lf 1098992666072973344) (lf 105015240155303) (lf 105015240155303)) (lf 16577650887) (lf 3178789)) (node (node (lf 13758472325) (lf 7896161332227578953792) (lf 13758472325) (lf 13758472325)) (lf 135802102669491) (lf 53332689952801) (lf 3473751)) (node (node (lf 14295408773) (lf 1044920335231418382) (lf 14295408773) (lf 14295408773)) (lf 4228309023) (lf 15638249672) (lf 7084324429206577840156)) (node (node (lf 1351717) (lf 1062963871671484496) (lf 1351717) (lf 1351717)) (lf 15772262603) (lf 206716105719864) (lf 100066161770526))) (node (node (node (lf 9597689991) (lf 98967723868206) (lf 9597689991) (lf 9597689991)) (node (lf 167130062790700) (lf 1153035864822644772) (lf 167130062790700) (lf 167130062790700)) (lf 778315) (lf 3211569)) (node (node (lf 11745222795) (lf 138552156323916) (lf 11745222795) (lf 11745222795)) (lf 4362543157) (lf 1925349) (lf 3178857)) (node (node (lf 14429708439) (lf 1062934734277804054) (lf 14429708439) (lf 14429708439)) (lf 11806208975238779568176) (lf 139104127393965) (lf 7527091322972686172188)) (node (node (lf 100617059360903) (lf 7305577260705321746440) (lf 100617059360903) (lf 100617059360903)) (lf 1062963875027697804) (lf 17248936127) (lf 9298122870339612098590))) (node (node (node (lf 145140366778374) (lf 7822284277342989189172) (lf 145140366778374) (lf 145140366778374)) (node (lf 31339638464533) (lf 8560226107782356140102) (lf 31339638464533) (lf 31339638464533)) (lf 6510321749) (lf 3506491)) (node (node (lf 114358739894408) (lf 85221278220296) (lf 114358739894408) (lf 114358739894408)) (lf 1564843) (lf 827429) (lf 3408249)) (node (node (lf 237595) (lf 1071946881670430756) (lf 237595) (lf 237595)) (lf 1630279) (lf 16577880275) (lf 9298113862040845713436)) (node (node (lf 1417261) (lf 1153030365385375752) (lf 1417261) (lf 1417261)) (lf 12322920481182422974478) (lf 3350935) (lf 1474612)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7674584207470803320854) (lf 1433647) (lf 1433647)) (lf 7852433429) (lf 3162391)) (node (node (lf 24740957888517) (lf 9298077847537477845046) (lf 24740957888517) (lf 24740957888517)) (lf 9002857885867424645268) (lf 6510338135) (lf 3457357)) (node (node (lf 46732801187861) (lf 936833944040112140) (lf 46732801187861) (lf 46732801187861)) (lf 16980123837) (lf 15638257831) (lf 86871887822876)) (node (node (lf 86441664369572064459407374) (lf 891813891691561016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 14027399367) (lf 7986667575) (lf 94568603549726))) (node (node (node (lf 738671712145571973) (lf 7896107278036934131756) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 131403384971407) (lf 1108015258624950304) (lf 131403384971407) (lf 131403384971407)) (lf 14430150857) (lf 3326245)) (node (node (lf 95118293049477) (lf 9298122889031309770816) (lf 95118293049477) (lf 95118293049477)) (lf 135802102669479) (lf 12986944728738600452128) (lf 3473755)) (node (node (lf 47832446984211) (lf 747682760227078164) (lf 47832446984211) (lf 47832446984211)) (lf 12953575583) (lf 16040960235) (lf 9297933718055750565916)) (node (node (lf 125906229502117) (lf 1099005862830047336) (lf 125906229502117) (lf 125906229502117)) (lf 5436448843) (lf 1007723) (lf 7896071241543333707806))) (node (node (node (lf 10134610055) (lf 7822284274044454305838) (lf 10134610055) (lf 10134610055)) (node (lf 12953460909) (lf 9076861025044543668262) (lf 12953460909) (lf 12953460909)) (lf 1827037) (lf 3391797)) (node (node (lf 783713206178758790) (lf 123159664394326) (lf 783713206178758790) (lf 783713206178758790)) (lf 12953526455) (lf 1990891) (lf 3309929)) (node (node (lf 100615985488019) (lf 91269867290656) (lf 100615985488019) (lf 100615985488019)) (lf 11806208974138999439392) (lf 1135037413930401964) (lf 7527136358968959959068)) (node (node (lf 126455515504774) (lf 891787497707929608) (lf 126455515504774) (lf 126455515504774)) (lf 5436432399) (lf 140753462083774) (lf 105564659515436))) (node (node (node (lf 13490004103) (lf 109963242962996) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 9076843028238220197958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241820749) (lf 3440961)) (node (node (lf 114361021595784) (lf 828747552714588168) (lf 114361021595784) (lf 114361021595784)) (lf 1400987) (lf 16443613413) (lf 3187075)) (node (node (lf 1269907) (lf 936839992360697894) (lf 1269907) (lf 1269907)) (lf 126458200129735) (lf 2007157) (lf 138548935098396)) (node (node (lf 59926403915789) (lf 1153049057083326472) (lf 59926403915789) (lf 59926403915789)) (lf 5436448841) (lf 3547567) (lf 1490998)))) (node (node (node (node (lf 1409392645) (lf 7379508371979579588652) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 936838887815544864) (lf 61026184060967) (lf 61026184060967)) (lf 1098999269653364884) (lf 3440925)) (node (node (lf 9887797121270128132100) (lf 117659958689846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 65424767508503) (lf 6376054815) (lf 3457359)) (node (node (lf 10537312403) (lf 1098963530625744908) (lf 10537312403) (lf 10537312403)) (lf 12684992669) (lf 16577781959) (lf 105563585773596)) (node (node (lf 999903581552459918) (lf 936857584546742342) (lf 999903581552459918) (lf 999903581552459918)) (lf 15638077641) (lf 16577781943) (lf 6715425577628246376478))) (node (node (node (lf 2617319431) (lf 9298077842039919706156) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 7674638258362913259556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1843413) (lf 3260711)) (node (node (lf 7527046286980775231620) (lf 117661166649416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9076653869361651925142) (lf 17248821471) (lf 3408225)) (node (node (lf 10256777031044682629126) (lf 1062934734143586324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564855) (lf 1071986469458493610) (lf 7895990175650529263644)) (node (node (lf 125356406571173) (lf 1099008059235991579) (lf 125356406571173) (lf 125356406571173)) (lf 5436448781) (lf 114852565098911132447113276) (lf 9298059819944828796958))) (node (node (node (lf 13355901063) (lf 116559910174766) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 9076861030542101807152) (lf 12282405043) (lf 12282405043)) (lf 1827027) (lf 3408183)) (node (node (lf 11879440521) (lf 91269867986982) (lf 11879440521) (lf 11879440521)) (lf 499763) (lf 7852597349) (lf 3195245)) (node (node (lf 12416376969) (lf 130852286480416) (lf 12416376969) (lf 12416376969)) (lf 1153027620231151792) (lf 1648378493627318318) (lf 9298023790048298139676)) (node (node (lf 3154485291) (lf 7674584199774221926408) (lf 3154485291) (lf 3154485291)) (lf 7449747471) (lf 17248821441) (lf 138550008840236))) (node (node (node (lf 1006739467) (lf 9298077846437966217268) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 9003056057440805912656) (lf 103916265447589) (lf 103916265447589)) (lf 6241755165) (lf 3547567)) (node (node (lf 5570207763) (lf 1062934733338279944) (lf 5570207763) (lf 5570207763)) (lf 4362575917) (lf 7449944167) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 1098969578946330662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 126458200121478) (lf 68727329169461) (lf 105563719991326)) (node (node (lf 95119232770189) (lf 891789696731185164) (lf 95119232770189) (lf 95119232770189)) (lf 14027432137) (lf 3293449) (lf 117660629778496))))))
set_option maxRecDepth 524288 in
private def p20723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1426d8528968b145c2898a3d149a00745a24ba38a2614a25a6cb4d00d12d06268852883b729145cc81da853b143414e40718a6e1552037c34305f10006037800100e11b2e15b81d88abb14dc2b241db948a076c2ae8a428acf18e437b85f9003a01aa2aec041003a01ac2fd86010bfe17e437c86710d761bdc36586930c822eac51e850f03962d0452685131746159c265855d17392eae278855e975315ac2e0858683b729145cc81da969b2d343404b998a2a1b961cd837a83b7291c5228a430082007403586010bfe19c435d86930c82076c14c850b147a1b9452082b7056a29345c28a168dcb0104522801d00d617fc35d864103b60a642858a3d0ca6291428b81d7042e2e643728a3e97332e641188b9f94920fa450346e5975209322afc5170a51142e28781cc83b7010400e806b0c0219c437286930a16285c5c28a4d03b6157a285c6010ce21b942fd86f90d9617e437b850a9613145c584455f973e28f2285c55f149a142c5a08a3d0a2e07622afc5130abe10cc51e85a30a1e159c265853317392ea61a58a1e83b7145c0ed455f8a2e0ae40edc1db042e293c2e68a490a66141c2af4ba7868a12ac2ea4b5385362d4c0374b9f8a262e7a5d2c21d03952e8e28781cd06ea0a6421085a29743085c06b4b9f8a1e17ec30085ff0df219c435d86cb0d2619041ba81cb0842085c2d184d70ace1594265853314912e765248b9b8b9a293a5ccc23316092e5e1a284ab03392e560368b938c0219c436c852497231aec3204b8f870a14925c6c21f03952e2e2a984d70b0d2e260308aee970f00ec503468f970a1a3c0a04003807a0504001806c96e30a8c5ba468f96e21a3a5c2c50b084e0dd25c1c6bb0bfd0b0e28f805506f90b0616082ed05852e06021818f027d2dfe2c382630ab12df619c86208c2308740e580cb0c7a1bac3084b7b88620df25bcc1cb16ef2d440364b758a0a01240e64b73828218fc5b8c6e30c310a5e02d837a85270a5c173829295c301845704b6f885e0dda5b6c30305fa0bfc4144b6b88ae0cfc2ea458f806606f22c5c32b09362c8a2acc58f09a2162a2abc559099e155a5b4c7030c8f1b9c3234b678af615f445942b383be08aa157c2b3055e0be25b2c33b05752d8e01081f7036104160ba810508d519863798660831705cc0c54b6183ca004a5afc5cd0ae90a7614e81cc96bb0cd41ad4b5b84be0be25acc51d09b1295601f804114a92d5e2e782f896ab0a8c0338b53839a2d4636485f8969f01ac318c631169b1be42fd46518dd619425a5c52503962d2636486ce968f1bdc3264b45968201ac37b85f896871c04352c6f30d492d0631c868b039a165c1ba4b3f8a2214a259ec329069d2cee18083508de31c042d685f18be21bc259cc6f70d152cde22e846907992cd63688524966714442934b3189c20e3c1b4456d8ada11aa012c26f09c600940d94b2f8b0a171a596c4ab068a175a54dc33d15352c8e59184b49657129c2d085d4965305c419880c903292c9e18685430b792c9625b8b2386a62c8636186c50cf506760ba819c963f0ce425185df0baa146418b8487163b172429b83629633128c58c4b1b88de12ca58cc5df162f0ce42eb4b1588522c4e356862886c7171c2e4856b09ee13621b0c36305ca0d82588c5fb0bd700242f585e8961f14ec1d94b0d80be2c3255ec25115792c3621a851f06fd2c2e1a185d88a5713d42954b09856a0762583c4e303612c1628b81d69607099c17c4b0184be0af257fc39706f5184e37c861295fb24cc23546878d761a1a57dc6f90c612be62b585a295ef10c41cb837895eb0e64579c51506f518de218839706f917be2f7863695af004c047c179011d08be117822d05f1189656b862495e3148c11e4aeb95d61892315c3ed0be618aa577c52306f52bb618f818895d71c2435e4ae9824604bc0094189891e0622569c17315a52b9e29181da8c1b1bac3064ad182e62b4234dc7090d352b9634286158dc61852370c6eb0dc1196e2b585868bef17dc32d4ae38df21a02570c52303b12b7e00084e70a8a0da437086eb0d052b7635e86a98e121aa234fc61d0d7d17ce2f9869e95b71bf435f4ad98d522b5e38486fa8d631b1435846ad8be21ab256ac6b10d8a198a564c17315912b4e2498ad1862a062a567c6870d7618d2566c313157502f624980bc8c3f1964379861e959312545644acb8d021be43684ac98646062a563c57b061216ea562c1e3047914c628985268a5f14bc2668530958717d43824ac18122150455d4abf8dfa2ada55ec31306b52ade1838ab68c430b643104abb83c6084255cc3210a9e172a54ec5b315392ade2d984810af616ea55ac327153d2ace5518350956319d430ec6ff0c392abe551834e820b04140ce46578dfe195a556c40708312aae20384289553097c553c1e306320be2552c16f090205fa551c6fd0ce92a8618d812906a92a7e12e82a6953b12042dd4a9b82ea05340ce4a9989e6149a364c6f70c7119f62fb867c8bcf179c36484ca8c971b9c32546498e121922080c1010025067e0ba819e8dfb1bfc37e4a978ce62a5638486248c430c441ad40bd82e602f418f818a8beb17d4310418982e604ac0c4435789ae134c0ba819d029e05342d1435582e6062216ec35705ba0d5225dc16f08ea0c040d3817e897305c424d832b0325111e25d84470971) (ReplayFast.packedGroup 6 0x19fc33246238cfe188a2f6c6c50bd91a6636286c28ce31b1434c46018ce2180234bc6e70d2d196637986588cd71bfc33546058dfe181234ac6ff0d2915a638485688a6b1c2429a466d8e1219b232ec7090cb918b6375862c8c171be430545e58dee17922b4c6e90ad114d636d853489971b3426544558d721152337c6b708a919b635984548cd71ad422a42e38cde0b8a303c66d05c5181633582e28107181c04145ed8c0a020a004c5ed001117962f280088d1f170427b8b8a891f05cc247450b809a142a333c4e916c5190e2508b288c7f0cd455e463980be2bda31bc05f0c6d17fe28b852a821305dc08444b9834a12e20c2c1730309061e0b98186833705d40cd419982ea06622e1c30f153910d628f84348587017458442b780b22c12107c33f1655057e0308ae68097124455c4003841e290c15b804d147a012c001815f0bfe290210ac1450025083e001804b00a20e74218837880d3083c17482148097170c001806900a6285c02582c31485170e001806900a60adc161c523073a0dea034c5c3142e28f4520806900920adc00182c317b518661ce80550c2f146c1bd42c3873a10bc16145ff8bfe01a2301c33b15510ade15b8165000517fe2d48a4d0a4210cc30145c382d2000a168c21f16950ade001816900d2290c1c28003176a29045058a43000603ec3478a4d0b8628f402982b71486148430b81d6856f29040348a3f0b8628f450f834b0b522934290880903b2110414c84e1178a0adc371866705a209ac2ac8a4f0bba200a2e1c0690a062e6c32186710db213845c742b780d2140c36a85248007277c034839300050a0628f8b6e845f1bfc35141418a420adc57c400380d2277c2ff8421140e10bc5268431142e16a45208141147e25a42d28a4f149608bc51e8b71054618e431f86f70dc617e430c8002845f01842918ae103ae0ab411782810b8610e42ac45ff8bfe285c0b18a488bff2e1c50380690c0217fc33886bb0db219045cf8a3d0a0a2dc45ba8a4d0532147c5ea4b9f8c0219c436c8a49140e01a457082b7149a13845e94a49948229245c34b9b8a0a2ec2524c6010ce21b6403485a9149a2e6c3458a48940f290c5038b878002277a503c0690a06180433886d900d2259e27085248d9719c430080008c070ae43014617846208cc5cf460380d216ac2d1856b1495109e27b8ba88283277c0348393084e277c0348967141600645038a4117b2180c210842f0862293450b80fb00da17fc2fc86bb0dee190430b8b71028228f414c8ae08c07277c21389671416281c520842713be01a41228163142e00f400085ff0d7619043018a4d16e228f407a85230d95180e28f8603147a0adc5704a0780d2281c5ee8a1700022f84526851f17be1b2c5c34be18b5201a25efc51f0c0628f415c8ae097bb01a45ed8019007a01b428f8603147a01841bf496792ce059c520460380d214142ff86bb0c821b2c3014bd9807e00f451e8a17056a2b82523c5051749259e21389df00d209140ae8a1701ea259c3658a07885e2f6a4b3c03d09fa148c5a98a3c8d97016c1bf468b89c213fc2924603974a281a213c427148517a629086ca884f277c0208069071a140c12289670d160dd424e8bd90bf618042ff86f90ce21aec2f486d90c82109c51e81cb174a087c10c8a471482059c0b18a0b142e006407d80f7001202441d683f101061a7437f8602948f072c10f8a49053a2e6c526442780d2140c1ba8421148e29040b18a17084e293429082b717ab2be45ea4a4780d2140c4048441148e2f6e2d48a4c97b301a41c68000948f01a429285ab09b613745258a47149d2f5e218837e97ab292c26f852497a714042924bd18b8215425e7c01917291a2e034838d0d161bdc2fc8000979b14545e1c38106f52d1602f8b44886b017c21a837c975f01841bd46df8df21b7a307c6f70c1d2e760fa84e707862eba5b9c04101f62dca5a3cb4704952dce151842716e6142a5a0c6390dee17e40334a458702149a349c4a3098d19a60fa83c3013d01a6522806903b70e0429740c58a2e149a03bc7090cd20b8a034ca4516f629145dc8a4503b601dc0b18a4300d228f44ef807700720074062806c8d03144c5a040c582ce282c00e8a170a1e17ec30085ff0df219c435d86810d2619045c28375149a1084289850b05322be45e48a4a80d301dc01c805d00b2281c50b89df1486145c00e8167141603ec03480c50842109c52682b7168101de5ce80770a5d2e7652189df148200e45ce805d00ae28f4503801d0a1e2de40368217045218042ff8a490ce21aec28886930c820dd414e850b0842293414c856509ae168a5cec01d148200e450b8bc3147a285c00e803900b2281c03486010ce21a4c5c283e9173a293209fc273082e046a062c5f90dee185c2fd86f90bd204fc06280089797135c2b2468f884e0a7c3474bc989d62f1e20b836a978b282c5208a4b052609cc20b87ec978701b45a88bc18536142a0edca4503b62ee44ef4bbf89e62cfa247c48f030d2ef62948bbb899e1592523cba9148d2ee61d1852e96832d042d14bb7839609345a3cb470c712ed60b08a168f03063c3c04bb38dee185a5d8c29b03992ebe2998544975b15c417c4b9181f605025bdc39b0a5d2d1628a839b16f52c161188b048d230a8c5c2850b17221a420edca4503b62e642648a430082)) (q (ReplayFast.packedGroup 6 0x1bcc0e68223044e031c53d8b35150603f415084e106d60da420b8413076e16b437685350ad2179a07eca090cbe2a2404e89f9003200ec0ea8a5716f601ac2fc86c90de60b1c28281cd044e031c53d8a8d0a36286c02f8bd6818f006401d806b0bf22ce42fd837507ce031c2f580fb01fe03f41538ad595aa10a259aca8d0a360e5c31b83771436108407d8b3496f702744fc801900762a341c08395071a2a0c53d851b0c6e0ddc50d842101f6019c2fc8bb31669197e04e89f90032282401d80670bf21b242fd81d514ae02744fc8bb514a20b1c00c8a090076270c4e38b7b14f6143c0e580c70bd603ec277865e976b2eec5464b9f806a2ed20eac1d5151202744fc8a0900762a3400e8bbf151e13ac5cf8a6b1776294403385fb15f606cc13a8b5a973f02744fc801d151a2e7c2fd8afb09da2f6a5dfc1d515122efc5464bdb94a22eee27a8b3e975f2a342be8b3f09e62a3a5c5c60d04de29425adc1671425026e571809d13f2005c306860b037e07bc04d84e106d6043c2f5460d89b613ec306428b806a13ec14581c283ab2a3428e81d514f601841bf843d06f50756281809d13f20e340ea8a090076270c4e3801d00d617ec2fc83dd07c60f9c5718b3906ea2e2c04880ec899f138c010441d8ca2092a1acc503071a006c156c4e31729081629e81ec83ab2a34119851d03aa2a2459f8bbb15190756546851d141202744fc81d5040a0e041c68baf14f5081604e89f90076027459589f883ab2a34119851d138a0ab452881d703aa002c2b2833f099e14f40e081c3040a2d6a156ca8d046602744fc851d09c6006c2fd8afb036609ac1568a6b09da2a3c0128a13151a159420e82b189ae133c2c642ad8bf62bec04e89f900362c1c0f78a8d046614744e281d505620ab42b282590a7a0d6417c4b2989c613fc594802097b3005c01d806a963f005c27f8b94951b2c7c544809d13f20e4c5464bd589fe2f1a5e9c3b506d12a365468b1f151213fc04e89f900022e0c36b8966978f14945e2c6d717832e0c0004bb989c22e525c5c4e1176d2cae036809d003a27e258fc09d13f22cac53d8387151a2cac53d8507013a27e40208b1f14be270c4e3801d00d60f841f283db0bf617e45718afb0d922ce45c6837514ae2e2c52884ef00422ede1b5836908ee101c1e286970cdd2e2e28b8b8a971b14245c64b2b9656016c5cc4bb589ea0a0c0e14bb18a121ae2276c27109d92e7e04e806713f12e3e1da8b7989de0da230cc5150c311b4e28480170da513b627681b2963f14bc5c78a51173e0e0404e89f9163e280c00b8b7900d617ec5718ba989de277a5c7ca8d1716145453d83db171e2a0a5cfca83073229ec5c7ca8d07d2038c5044b8b89ea14a229fc3af0a7d2e1e28a829696f302744fc803f0076295c15b8a08963f1a0c58f4b6f9706019a58fcb1f15052cae5048a8d07d22dec53d4b1f951a036c5954781842e2de2369c22916f11a0e1cf852e8c330e6414b460d978e2a3a1c4c52303ad093e1c48524813b2c7c5dc8a89049e29ec1c2809c849f186452b80531512093c54183a115dd0276544824f150603845048a891526093c54184c5074213840738a03146e008c03f8405076a0da4341860d013a05f45b746199512093c541878114be03845048a3706960112127c78114be16ac5478619071e14e4501802b12ce1b4c3288b8714a213ec0e08a3703de0d2c1274b878c320e3c4b386d115f600945b7c165142518665dc8a8909fe140c546861914f5008601081f1036109be013826f03652d8e18c8aba96ab05240844b4b89ea0702304c07f03e2008402180fb02fa026c2f2860896931a242f781b2808b011410e8505176d2cd65c08a3696570f7c504478181be28243c0839d074229ec1ee8a82964f00bc0de4781946e05940728b2701be2824039807902c2285c3c08a1a96532bec59a4b27964e03ac5414b2787020e3c2978a88963f05a45354b0982fa28da582c5ab151d25a6094831b09260d52384c5050e11197e2fd85f915f61b240d981b103960734182826d03be0cb430283d58cbe0a9a1e7c3cf08b60f5236cc2390db114e64b486e8827b03ec09e420385ae0d6a043c2030a72021a57bc25f05192b9e29081d695c307ac26c4ad789a61542565c53d010f021c0f64ac7876e19b255ec4f1167d2ae61de8b30956b13c42944aa9867e0be254ec2e90315293e28d837e8e131c2437b4a4d868a12ac0cf46e980461ba2525c4e105a10b1617282c49493066419e834103a5291e28e81d90026290e1328108948313241b44a3f88ca0f3251ec4ab0335285e0cd845f142d287e02a8378942f06640cd82ed05de11840848ad694170ec40474a0792ca11aa4efc3bf06d125a656589668e132d244b346ff92ce138401386d10df32b8c1b546f7808a291a379c50503951bae27885268dd30efc59846e78142004a371c4a5033d1b6e24481868db314740eb40098c2a00221bec52306f91b5628a837c8d9b030c2f546c588ea12d2361c03d16a9184602286108b1706942c542d18a0a0b4235dc03b148d1ae601f8ba48d23013434846b7809a2f0235ac5b3164d1ace58f8b1882ff05bc0bf419582e206522dfc5b30b7d06060b78180830705bc0c146a385922ad20cbc171032d064e0b881928cff16cc56345bb8b6616ea2dec5b30b79020e33f80828ccb) (q (ReplayFast.packedGroup 6 0x2f5e18b83390bba0d7a5e7c489062a0d5419c85df02ce0d725e5c31105b20d725dfc09903f52eee21a837d05792a4e549870082ab055415f42778cb209da5dac3390bba0d7219ac33504aa0d6a5d7c12903092d5e27c81c0938b042c4e24b35866a2d5a311c30b0a5615fc3118707166917862f085c88adf15bc20741038ae2040a5cdc2830d27177c349466181921982542c40515092e2e27c81be830709b40c143c5878a113c2594b7b84ba0b2c13b4ad381662b4a5adc3170bba15a25abc2550c412cd62a1847d0b7d2cae19185c8961311f435a4b0586460622568c34f05c209e2565c3a907892abe27b858d09ae1552549c6a508312a3e0e78b6484070ccc1014a8986720d6a541c0ad0146004a53dc3b1079929ae32e85970d45297e55785ba8d4f17dc3534a578afe27f2528c34f146f2a8c2de49fd861227f2330c32f093e04ec2cb8197054e18a6330862894130c7c5044a1b88120422509c6230d4d282624482e2940702c40c282110416049c27c81c293fb09e432c87010b7527e60588ac8938f15f42d649c58aee0a424e1c0b103091d4e1d483f08df304c414846ed80b2004a371c04f01ad1b6638286cd8d3212ca35bc0b504211a8623c867e8cdf129454d465f862e15a21a4c3410691183628f837685070a0c18982570c19192e26985268c271bf433f460d8672177c1af42838bbe0a0a303c4790af216ea2f6c5790b85173e2a1877685070a0c18882d906720d72141c6b3050515a612a833506bd14f61b8842c8a6b097403b452b860a11dc04c84b1822e060a141c4010506202a1a4c0d50dc50a0e29a87dd05060fd41d48349060a14ac451875308fa150c2bd8099078a12c42df434987521d2c444847f069114ae1d487dd07ea14ac40c45358bbe0ce42448315031603a41af452b8a8611f4182825d059615ec2df87010e06196434b8279078a042c04880990db61ca2258c6710e09115627d81be875b0ecc23543498a861ad404c87030d2e0f12171c0b103150a2e27b858909ae1542141c2830bbe0b5c1b041bd806a06f2144c79701321c5a141c33301c61b8c3c485df01d2095412b80e3080209fc13d89fd0e52202c04c87dc84ff1224568427b81921f8a137c489031508ae02f8378844f0ccc16b835c804313bc01041ff813e09ba080c057020106b628781ca82872d3c0104103820609a2041c3ad010617b4350845505c60fc4258834903590276271801b0bf617e457d86c9160e06cc379830503be027209ec01b169e133a04fcbc10c690276282803f0de6073412e832d0456192c3034007827a02744fc8a8d013e075452b803f000e294400d806b17061b5c2fd8afb15c6050c54484ef06d62ebc0d941438a0a138c29241198946175204dc05b0c2d001e546809d13f2089c00383810c2e29ec1c68a890a2214aa003c227151a001c53d851b0c2e01b621e837e800f2a340a1828316b60a0c546809f03aa295c2878227013a27e401f89c5003201b42fd85f90c261b2459c81cb06ea085c003826b04f609fc54985cf05f214f404581ed036a07fc5b08a0301f22c2408c4007893a02744fc801915c61834546809f03aa295c01f80c10ab6270c4e381c30066280c270836b0dd2026c203800705350a0e2708a8d013e075452b850f14d602744fc803f05062f3c509428385162c12113c09f00ae016c53d809d13f22ed4544838d044e2a340ea8a5705122a0c1418289013a27e404f805b14f62ed4544838d00162a340ea8a57007e070c26d84fb074a2a3c00e87e900da17ec2be86f8850702744fc838d0a1e00fc141828514262a3c00c84df00da2e0c36b824e851302744fc809f00b629ec5da8a89071a2a340ea8a570a1e015c50d803f0182156c4e189c707ea0a24320850b000217ec2fc8b3906ea10962128423026e0a6e571803f003a13842f5836b06d20eb423b83f10be619ba144c09d13f22e0c5954227951a027c0ea8a570a1e286c04e89f9007e2d4c53541d580b21b620a1cbbb1511027e04f8167013e0574535813d013a27e4504803b003a01ac2fc8bb30d92075452b8a1b0d6e0a6c5a98b9b14f613f45448a37031e050c1cd842106ed04f604e89f907262a241c886831505047601d806681fb01dc32281fa818f13545e5409f83aa295c04e89f9141200ec5098019018e29ac033813d1436089c504809d13f200ec0ea8a57142600640638a6b00ce04f450d85f90d9217ec3098ba514be027c544811d01fa2a0a139c033038104765468511013a27e400c80e9146e280c0be811d151e088e27981a9873e149a08ec41704e6047204fc1d514ae02744fc80c714d6284c00c8a090076019c2fc86c9174a297c0e681cb0bfa18b4166809f150603a451b8a0302fa03240d4409f818e29ac04e89f9142600640ea8a57141200ec033839309c22a4c2fd8ae306d6105c54785f90d922bec0128a510c1a072c10b8ba514be2a344e286e9013e280c0198acb038a088c1448b56844f143c2828a7b168a2a2209ec5f917661b242fd829b01f60724366813c84472bec571809d13f200641c984e117160dac0e2841704fa2a3a04fc09d13f2284c00c8a090076019c2fd860b03de081c501807f077e027a07ec3dd168a29ea063ca130cbe2a240ea8a570a0a02744fc82c70032282401d8a8d0ab6271c5bd806b0bf617e457186c91766) (ReplayFast.packedGroup 6 0x6d410542b98bf62b8c00a84e106d6104415c85a913250ae62d58991084e265215ac17702ea010401f803d130e25cc4a3843102b60ae415a89930b522612276cbfb002a0af44898005099a13e427b89910c6600dc4c588f50726258c334863509da1862334cb830d0e2ea44c4806b008200f44c38637128d18ce4c8896305d6117417a8467005a24e420f8295082e09d43f6461982ce2612274c3a110110af60bb8179057a004a26ec1a900090af648982f705e20af428885170a2a263c4b9823d130e137447a86830746262459b83bf0706201a26ec04d02f205d41c386d318050af600a800512260bdc17582bd005a00d447a820b12c613744c784e90a6706a44c444e987220f6c5d489870d122d143008947007a01aa273c39b073e261c1ed898889bb13c4234845d0a6e1bac2aa839f07990af600a800509e2244c0b98939057a14dc375838107360e7c1d1898713122cdc47a803700820efc2aa806b036a17ec3f5872315c6045c1b342bd800a13c44c781a913120f6c2748986835313c40d441f382ee0bc417a817502b6058c15e4005800a244c4c68bfb09ce0f0c26e81f712c600bc47a801503e60da43448601005e000447a41f387020e4c1c381f31315137622e846907a60014489898d05d60bdc10887d883e72bcc4c3400597f600140f9807911fd07ce0028bfb123600540f989b30726088c26e89a30c1626f434585330d9e148c3648c0f12f5182e60282390cd225ea299c4ff0a7226bc1cb829689bb0e4c0bc81750082140c0358b8301ae1e0436b897b0d1608e44de422380ca03b20f9c1f307020e1c57989a283e707cc4b684f5044617e436484dd0a5a268c299855f12f514ce0bc81750a1e1ae45d0452d89ea1454274c39b0a591376020803d13462d144a74223823a01ac4a78041168a268a0f9c0210c6a2e0c11189b303e618cc4d14223804218d45c1839317b201ac5948931007e26f4602823912f507ce01086350d0e2e0c5e68bd9175224c430c89ae823b00f4033400584460bac17b821117f6001408e845d08d214ca08ec01511ce00bc01681f3121e137448c8511023a0e8c54c411d9216243c175845d05ea119c48f8295083e047226ec4e7160e18d457d86870da22ae448b83a10c2e24541c285030a49088e0028bfb0c16088c48a84e91232146c00a86df0726137448b8ab915c61b44292850106fe10bc49044e9800a182c11189150a361b92111c60b000a2fec00a87d5123214441c380150faa2464020806b0bf62b8c57d8223121e13a456f4223802a00d448584e706d22f245ff8223123d2b7e0f981b1121d1f5602084dd071a2ff2370cb9317b11b7e28d8afe8ca72e0c3294669807e14143c0464f87020e5404d89a08c670104033460b83ea0bac17b82110fb910760bc81750472035a08ec41704ea208a002c2f7023a085c5fd82eb0422001400a860b0c9e239c01781f3083a243a305c46908ba2474299c1f5178d001617b82f1023a08f4120821717f6005400281f30dc2107627481b1083a18ca002c2f705e2047411e824117f60bac108846908ba0f4c01a8217002a0014299860b0cd207d41258b6f0ca519a61c386de8c1701ac2fd85fd15c6194412581f51216139c5e48369123e2ffc5fc89190a2e088a299c91d03ea1f62002c0050faa00042fd85fd15c6182c32885330cd22472299c03d008214cc12581f5122a139c29183690c6e2ffa299c533121a07d41e18ade8fab01041c086df0c9e1f544d246df87021f5448a464f83ea092c32786df17391f5629182968dc30054234846308ba119c0f98b950496194c5c1800100ce0e040208c08823b047437082eb05ee084460681f30fa9304e24d8bee98130a5c5034b9589fa148c28b896512d6010426e838d17291f560bc81750faa088406b89248dc3302417582f7042204743708c0c982330140764c0985d60bdc108811d181a07cc6044c0f807e2e32604c2eb05ee08440bc817518121f52370c6670c661b845ce4c0d83e62474234845d178f0f4c3ecc3c30fb104765fd82eb05ee0844234817308ba00d41e9811d123a25041e181f50e6205f44af411d97f600bc00a82eb05ee084448488e709ce047448881d709fa145c5e38918921307d43ee411d82f205d410f8509007e072c3208b8301ae04744844c0b80822ee2604c22101ae24220f9cc0903e6246a604c1f103ea25b2603cc07044208744be4c0788d2118c22e8467124e087c57e4c0582f205d406b4c0381ae24a23c0c17902ea1e0406b4c0186560d425ffc3bd0786245a5d0c1cb174224c24e0c28500d624fc4e085fb15c62f225fec50317292fee0bb8179002507ce0f9890e97f305e40bb84ff00262f1e01788e707262f1a597c48d063a2cba5fbc09903012fd629d846a959711c45654bf38b02160c26c4bf189aa13342c644a9867a05340cc414f8952053c0ce469f8d3e12d25f7c19514df2bac25a49f193e20e1c5374bed87220e3c4fb4beb8646171a595c49516552f7e24a8bde97cb04a41494243892a2f9211fc24305de08fa5d7c12b091d1b6618d8bae8d6b11c436c86b48b43101c33641558b4205524e3c2cf138d2fa61a185d697cf12245504be582522f7a5f1c0b315912f8624384a30bb6131a5efc32306a92f76059818697970ce42ef8bca8cab197432a45e1890e17825edc4730cfd)))) (q (q (ReplayFast.packedGroup 6 0x23a402c88f311ea00e410f8901049206fc1c0839f0495087e10f8b471719092e47d8249000614e4474805711da0164479805b11f21a441ed89051202144c29b80d30ac90926001853911d2016447988f511ce092410f8901042e23f402b88ed00b60bdc175824b0422242447f424b91f20d6429b86910aca1464482424991d223d402c88f30072016c47c850f039618f4328824b11fe002c0f8824901a605cc0ba877b0e36068447740098012046a2d4c51b0ab9092e0fa824a83e307bc0f84539818203b20f8c1f116ae23c2001cbfb00f2000a10ec92f043a25e2276c961043a249223bc2f705e211da1f2c385101107ce1ed89008287241c2e089028007000c07b402187220082062c06b16a22e32012c03f16822e32010c021159e2ea2001c003004a050c0628919136a23f40f983e509da25e401f8b8d0c762bec5fd8035004225aa276c17702f2148c009803512d6008431a8b8309da24bc1cb829689db2f0c5ec43e5804a000c06288fd03e6050c1cb8297123224bc4da893d07ca2bbc4bc43e580fe00ec00b8b8d0c7617ac31c80fb129907ce00180c5004a24640a1800505ee0bc44d083e5042e08f44d088fd0082005c0bb8179070e20241ff895b00d617ec5718afb004225ac4dd84ed13320d2c0f981ef0aae17044db8013179200d449e44ed88c60bc42f485d887cb000c0628143136a0fa4602892e818b0bac17b80c50416050c01282f107ca09040ed839f0bfe301c3f044dd8a261762267c3e9124d11de11e8c0487cb0014278814302f20bdc178817501ae157c11e41f38002194c12440c5828600140f983ff09e20bdc1788c11018a08f20f9c39f000a13c4325855482870f940a141bf89e22cca0a1c00503e6000c012891911fa005c0df896b004213bc31a8b83057a050c5ec803f125e10744bc42bd87020e1c30b89a0837f23f427c82bd037e13f428d851d14aa25e403585f90f020f820dfc53709f206fc2a943e18d921ae449741bf85d6117417a8467037e2fcc26c8b5f0b8d07ce0028003004a0bdc17581ef041613e415e83e107ca246400b86df1342010423b84fd17f6146428e8035137225e449e8b7300d625342fc81f31672108415c44778dbe268400b853708ee26e4020806b0bf217f459c86510aca2e1410b894d0492058c4ad834b133111de2e689ba87cb144426e43e18006001447e851103510af61c08617057a2ccc47e42bd87020e1c59989a08007000c15e83810c2e0e4c1ac43b987260e3c47d4359870a23e215ec0030702009417b82f1072624041c288f9052e23a412082210fc50a5e17b82f102f205d406b8af1052d008e2fd8066800700940118003057a0d6400b83b907c20f04020806b0bfa2e0c32886d701da05e40ba80d7042e0f9440483ff080605cc0ba824b049a14e40f78099051206943ba43e58d16257a1f0c3b9099d0f064d28bc50d150ee600182bd0772008c0128359002e001427c83c10dbe0f8427e851d12ea00fc3c0806b125617e436486ba87c3138429b80170aca17344d483e10bf62b8c1b483b50b4a15442e089a687c3005c5ec806b125600fc11c897487831b7c4d543b98046000c15e8359002e140c020806b0bf22ce415c849d0bf62b8c1fa84e106d60da423b8407077203b42ad816d02f205d406080d70f020fc411c869d11be19aa1acc3e500090af6001802500460af400b863307821a3215ec90f09c60d6436f8bd51239000e0128023000a000c1f083e5121e138c0008b830dae149427e850109da0af2001c0230cd211a422e8003079a001427c8023099e14dc2aa81ef000217f43288025049603c410b8c04899f16a40114003804a008c26780030c32008a346c46908c611742338a07027a2ca401f803b134a25d40ea892a8cd3005c30c899f0c67140c60546198dd216ae36586888b532f14345896709fa140427689cc899f027c26743e582ee05e427c8013002a00d448580010bf62e0c57186d717921a2c4b3891f123a14042828537124224442b58b5887c324542818041003a2ee21acc90f122a01041ac4023804603dc1e0c3971011008e4838023120223e447388dd02da05cc1f283db07c223ec26288ef10120ffc29c83c10b521dd425986bd087a11043368771080e1db22d4c8ef11ce0bdc0bb82eb02f202640be88eb0b52212c1058035002516a617582f102ea069c0d187b902ce0d6a29cc17302ea1d9c3e281a31199008e002890711ce009401188fb0b5214e2011c53702f205d436f88f90a06173448280230b56035c2ae88e90a3a011c5c2837511da10840f945ab8b56013402388f3047223a22d5c2eb02e60bc45c288ed02c6057447b88eb11de0d6c1a5817d0e3d008e01184e10d1a2b8c57d8369099e16941da88f1120613e45e845a989fa1404281890511f213b6217837e828310bc0a042bd924225c409e8b29007e00ec4e68981083a24d215cc04106e90ad629b8b58804b0af44c58bfb004a01e41c988f4805b134c2aa4025857a262c5fd8913056a00bc01684e912c624e44c486e90d1217bc012816913090ad615e898b17f613842768015000a23d415a806b057226142fd8ae3002a16a44c985ab0c3200d449c8bc9132215ac142858c8c33059c01b45ab95c600542d545a98bf62b8c00a85a5132226542d485ab88220daa2d4c5c105ee0bac3478559084f) (ReplayFast.packedGroup 6 0x85c01089a8827b000c01c80cb0446016402b80050a6e081c003813d03e21734491413d800a14dc060846305e2005c03585fb0bf21b2459c821d128e251409e86f31286085c01089550baa169414e880912a625241ff85c1050a0a2a10ec50306ea12741fa80050a6e156c0b68b8508460874379850b042e04dc01088e5053508764c085cd1305001e4d0891912f2253400b850f0d2201ac4dc85f9000e0082103c0050a6e000c111805700b2032c10e8231040e26844bc894d0d2200844dc42078196088c10e82290196088c11880050a6e000c02b80590aba0084103897512962dc44d442078006088c02b80590072081a118c0d3000508a65e08640843b193c4d6838d133d081e0f88017040e0e1c4bc894d0d2226e2103c4fd071a2ee20f8c919121a2444490838d0d210756125846305e20bd423385750b8217520e6c387072626820e4c92507d225ba0d5c393131506462848b8d039605f6114892881970bc4001805b05ee018411d805f007200142d480cb131e25cc494898b12260e4c36940cb819605f4499892f1496249a0bec0010bf22e0c36486d7026a1aec5d889b4826b25e4345897c81970e4c0658393125d032e48c894d12f2087400b807f019617e408e40fd806603f2088cba30bb1037e06f89ac81fb13e410481c081bf0e0c4d0408185d611742ab855509ee171a010c5190ac900160028021135e02041cf89b2810300844d7800501020e8447f4081800a00844d78081072e268a040c50309c200141c080810dc2024400280410a0600741c08021135e23840b6893101c601ac00185fb0bf22e0c02b80590d922ce436b894f12f60ae4345842516e9020601089af1236020406e8930800f085c0034081800a0e0401088e102da010400e806b0bf617e41f383e315c62ce45db82b8800f1b240e540059012020447f8387003a268c002805f129e002c026897b0502001c28686c2810300140058021135e0bdc175804f00aa014449889a3070a26cc0408b4b01be03ac10840df8042039c4d74081929e00844d7808101ce246a040c96d12ba02040b2893e810300844d7860901d62632002c0fd000a02044d98021135e03ac06f40fd810226cc01089af01ce037e47f809587262022040c021135e2bd44d18809004226bc1c388ff01ce03ac002404d82ee05e40308012804302544b684ef00520fd422e8469079601344988021123623840b6817302f2037c47f8391007601ac04e85fb0bfa07bc5718afb0c5a02fc5bc836b036600c41dd83b7060a24fc209826d022e04442f5808101ea257412280fd03f6064432281ab095e19b206fc2f705d605cc0bc802b01ca083405f409d89de00a45a781b0809b008448d804d01b62632026c04d00b602544b680211236036447f801b072220240008b830dae0e6c4d9860b0d1626f2026c09512da008448d83f501b223fc00d817702f2268c1c58809009a0104035897b0bf2016459c801300620e9449f84ef03fe266c161894f03aa17a45c28a8c809b008448d83f505ee02541758245041a036447f838b12da006c234817308ba05e4026850f0f02002c1e580be812b008448d817702f200cc009809d012a253a04ec1351346015c1ee8930812b008448d803307ea04d44d18039012a037c09983dd1262036447f81f110120e9427a809d038504d604a80df12f6008448d803307ea11a40b9845d02f2016c49883cb017e081c4c687090a5a26ca04ac135012a01541c189a281bf025402c8061039224c204ec01d173e270204ac021123601ee0198bfa8043024403d8931039a0084118897a8043008406f88ff00f624c41fa846908ba02441e8817702e605e404a83bf0e46004c01a817d12b9025600b803f00d617e459c86c90bf611a422e809107a205cc0ba805b00ae268c4a7850f0a160dd409d81370f061c2c04a85ea8043037c47f801700f623840b6896d004226cc1ca84e3054625ec01f8b1f00d604f404e42a380f624c4048823180b200141188668804300844b641cd81be04d61c888fe8043037c47f801700f624c41c880211752263434482b70c0225ec01f806a81bf01ec4988091009e037c002407b82ee05e409a88ff07be0f744de89a30a3601541bd807b002505f60be893e826b03041fa809100ca03c409a83df137904d609a8233071207261ee89a2826b0e445ec8b5112f60f7c4de8135129e005c5ec85fb15c60f744d181cd16ea07244d941cd8546001c2e689c88393146c29484db13bd04d64bd8017007607245ec85fb0bf22b8c30786c9039a0a6409a460f8992277a0e4c38b072a268c5a289b2826b05dc0ba83dd1346017c218815a8197183c36481c9019604d42f2469d888610ec1bb42ad872a1414156468d80b63012327c38b0c9d19e60d187b28cd305e40ba866780b2035a329c3b917711946400872703421e1a325c98913622e344bb463d89020c3c2de4639952e0d42319c055070a24aa30cc24907be185e1ee89a4871301841c445ff8c8e19e229cc2f108c6175a124c46908c61174233892d15fa0f6c49541f192f6253c4d1899b135e143c1c58b5283b7000c00588f50a7223a402c824905d60bdc0f88211007223fc47381f500b623e4479850f00ae23b40ba8779169623c4333862f0d922ce4285813b03b60dd2125c5cd06c507c600188e711ea002c0f880030a72)) (q (ReplayFast.packedGroup 6 0x5c00280fd003601044ba803f002e01b4032c09f12c9006e036817902ee004c00b8001000a01b4026815f05ee05cc17881790072016c11d8065180e006c10480bf076a007403585fb0bf22b8c364836706d2020c20884c90d1e072c4c14083803a0da426484eb039625fa032c5150ab9006e032817302f225bc00d809d00d607bc2fd80bf15c62e3a032c17302f201940f780bf076a020c2b38b8c8107258400d8b4d16f1019610f809d12c1005e0328003026e057c0208003166e00e4002800109e2019448a801700d617e436480f100b225d45c689a50a6e1444041413780b603c2020c01d0081020e2a881ab09b10106020806d000a05cc0bc81d503e2020c1e480dd017e07bc104809d0391020e0f881d506de057c0368083026e092430c83e9136104de0bb81790dd9020e048804102da07340be80c108ee015c03585fb0bf217f43648b390c5a071c325837507b60f64471897d12a206b428584230436086415081370276020c2f5417d86de092430c817d12ed07c60028abd00010756404800100ca0e7c07b41cd8a0e143c4be41c792be2e344ab415f82be000400284e7157a263a0afc15f130e06a61c3880882bf057c00080050a2a0e4429940c589e22912036c001000a01b406283870722261c0338988818b01b4062898702bf00041cd8808818b002c001806d000a00042788bab018a263c23b83e9125101b6000806d0a2e04d655a800480db04d4036800b0006001400084f1018a002c4ba897d08ee133a09ac06d0016000c002800109e204d40af81a9018b14dc28884d9018a06ae29b82eb08ba07520d4c1c7002a002c23b824902fb00fc0e3806b0bf21b245c686170c95057e005800309e2057a09ac00b000613c409a815f879206a426980ad0aa904d61c38391133d03162a880bb0aa501b6000800b1731019e28a84f1000f0e64293400180020e4c0008007000a06ac17b82f1003a0e1c1c889a1135a019c026897901ba08ec2d480251369019e1c889ad070e268400e838105ee0bc40058031057a24f44da8297125e090401d8067004a17e44bc8bb30a460df40af863708420a645c8894c800300044c5801d026a25e403689a102fa143c01f806b018a0f842fc417d800204d44bc803f000e001404f80fd12d501b6000813512f200fc003898b003a00140b9817900da002c02d809f125e01ac4b585fb0bf2082457186c9017e2e9409ec3b5148101b6000800702ee05e4036896b0066004a036c007026a00044bc898b007e007403585f90d922e344da851b0bf62bec571817309de027c1b581b3006224f408b806d0e4104d60008007027a01340188033127a25ac27781ff02fa266401e813482fb0004003813d009a00cc4b584ef006224f400e800500d602742fd81ef15c62bec1b4836b179206cc1da8411136e09ac5574141883a03d209ec065000a05cc0bc89a1027a25ac1048033017e0f241d28808827b010404f8031127a13bc020801d000a01ac0ff85fb0bf226645718afb16720dac5e481b3082226dc13584f70b1a15ac4dc8b85026b058c4a6409f89de00740b9817900d602742fd81ef15c62f4c05f4001803a000409e8007000a0bdc0b982f102f2050404f800b0072016c11d817d079216a405f81ef041201ac04e896309da04d20bec989039a25da04fc141000204f40038005013e07c44bb803f02f907c617b82f10b52037411d417d8a0a05f20e6c92d16ee1aea0bec00505ee0bc42d487810475027e0a084e1000204f400382f705e208f404f89731312263c1cb829702fa1f8204fc1cd180e027c01d806b026b17e45c186c90dae1bcc09a409f924e027c01f82d0839b0194060809f01ba13fc4bb803f0ca5050609e8007178a018400080650282107436f80f482830bdc178814104820e220a0c0c10d16027e234846308ba119c57e80dd1361000609e8007003a027c0058031006600040e6841d09c22f14345896712de250428081ff139a26742d5868b179205044e541cd87ea019407a40018002001c04f80330062007409e8b830dae07340f8803f055907c65c186d70bf62b8c0028135126e14dc28d8bc912ce25fc28084f7130215ac26c41cd92c213842828524813f007404f81f1039a01aa0f8c3b50bf62b8c59841cd82ee05e401c8012813f04f400e800702e605e405f81ef039a027c58341cd800a05e40b980bf041201344b0803f0a0a2ee209ec007027a007410381f1043a010403585fb15c602440e6421d800a05cc0bc899f0792037405f892b03de082401d896500d618c4583420783e2081c048800508d205cc231845d08ce05e45718afb16620ed405f81ef041208720f8c0050a6e02b405781f0843b2c1c0e68a0683e300c404881f1040f17ec00041f195c600140e6893b1792269c27b8554839b13840b680410a0601ac2fc8b8316721b5c1ba80cb0b6a16dc2f3413d800e00741e0809102da0104281806b0bf617e45c18ae316721b5c1ba868b11c6032e24e850309c2093c1b483a9176d031601f800b002a1e02003c0030072032c1118059000e07340628911002e01ac5c186d702690316001822300b2001c06581cd018a0074282800300722ee2062c0030072262c48c8979136a005c06240078196073411180050a6e000c02b8059019600e4003813d122a25d44a5801700d617e436486f316e2) (q (ReplayFast.packedGroup 6 0x158c2d1439f816e049c0c2439b894e2fa21ccc57104d10ade19782b6872f0c1c23d84b08173124c09380b8871b04cc35140b98172061a10cc21905490e260ef83050c090df619082f886bb0c1c1ae4375859e0b721b7c5970b590dae2be8aac86d30cb429a436785e22b0c35042ad822e0ab21afc1170afa09e21aecabf0cea0d661678350846f0be4045c237011500865968ba706ae0082017c4f9005d0bd60e7823a8387099417c402f805e070a178c30708f6045c0bf42e38902045c52b42c3864e0d4215cc30f0902187437e82b8823b0cbc08e42bd899a162215cc01d158216f215bc13b093e0a9c3148192855b187c13c42ab890227f2019c03300620a32102c31d040a0d72154c2d9013907e617f81f882ab15840aa4035863a00d42e542a3863a161424685ca8543122c1e98465083d0a76114802f051909ce09482730db102a60f480a914150a6e27a84f305250a6633286f4852f2fa42e984a70a42168a114c28d050a07020accb6903f9055e0ac8157002501760ec805d04750766120823b0a3a0762102c22900d9022e0458204852b0bfc1a94273850a09cc146428b8dfa181a143c6fb0c0d0a1614684fb052109b618681fb16d216fa01ac28f09f200d2127c30d0c0d093624e869b0d520fc4228842884972a8c1a942499546170a11ec597080e04ec21442318a221372114c28717bd088e55883508443165c203803f893e00fa10fc151151d08761878aa484370e144f341ff861e07fa10bc25f057508560ce8057033d044659f81108397096c302414d881e11aa015c14d00560afc29081ca80a7090411d851d00a607620d9c3430365084e12d829484130c0c2dd40df8632037c14641b38ac615840d942078ab616440af41ff8dfa1874240801d0b7a02442a08b6283e711b455041f1829608520c8c30303220d4a0f6c1451435076e0bb8261154d075e0d7828c839700ac0a681cb03ad07562558a9a839b161c14841cb80b228f20e4c1210025071e1318574806b0a3c148803503810716130801283672a9c13184d883631bf42df41ad952a06520a1c59f028506ae57082f8832319d437e8024831f098c17c417d89a213342d1416d811607b20afc4ab068a17620aac56309b1050e2cd84d882830c9c559413d8cfa0d4209bc32b032904d62b0853e823b04ec24f819281fb11941e540df85e6084a06ec31b06a901ae033806a8197125c55540c5867e055204fc3f91595006600c811c80cb0c2c032401d861e007204ec3171769020e18f82e281030c540c4401789f2005a03ac3170bc101b624a8bea80c301841be406b89562cb45d38a9b0a32168a033c337029d019623f8bf680a311fc1a88ab117ed013618784810c3a1bf40bf89c50b85012605886d8808f126c09d842909721124537404581662eba020c4970d8900fe58a819280770c6c0c4401f80fe007c004403984ae0d7a015c14d067a0aea014c23d0482021437640258606181a00ec4810301006e249818a802f00cc10481c4802b0aac17082a8800f015c06b40018002001c02a801680030014000801b0702001c1cd88fd09c20094026801503b600c4475803311e2007448184f700c205dc54180af0052240427f868b0dfe1b442088afb036609ac2ac858d0b82135c04040298002001c00d802500c20e5c0a04025873623f447a838111e61414384896711d21b3c02d86c9004a146c346837f042e10c40e5804911d9009602d84768037001c000801b11fa2e1c0008005000e006c47e806711f623a40df83df1201006e404800103b6001447a800702e605e41dc83c901ba23a400d804d017e23cc0f782090dee23c431d802915f62c1a00dc00103b620241dc80dd11d223bc27088f5000e0bdc0b982f10016005401880330dbe23ac47889010482088438d801b036604340128045049a23cc326852306fa2ecc31b8421170223b2012c17503421e7200dc62f0d921bdc1c488f2800f000400d8007004a0d644044025800e006c0128809071e0e144cf4025800e006c0738003004a00ac4c3838509d100ae028805307ca25d448a8959129614140154025809e18cc4044007800e00044c588fd13420094073895b00062464029804f00a225e4497894d0a1e00ae03f818f0c210096003801b01be202200dc01b004a002c0158002804b01d45fd401b800e000447c88fd074a140c00081db012223741c0800502da05cc0bc83c901ba23a40238025017e07bc10488f10052006c317863515f62ce434386d101960dd2012c00103b6138400283c9070200540188033015a23ac4788557028600765e482751691001e000852f07460e7c00385110269006e01484ef0361005e001802b17f5001e47c81f311f5000600280070002005c28b80c4802f00140008007070206fc00380170036057c00e8387004a25d200dc3871349005e0038381000a000428a86ea800f001400084f1002e006c28a800680370014000806d002e0074020815f09e2006c001803900d617ec2fc8ae30d9200ec02c8975171a269429b851109b215940d582170aa204f40e5403b80820014000806d002e006c00e8003007201ac2fc86c909e22af44d281910abe25d200dc00502e605e41e480dd017e24ac104803b00c9005e00d8041000a000400b803f01fa259403684ef013e00f44a582c3132e07fc0ae893a807f) (ReplayFast.packedGroup 6 0xd9e239861284cf03ec02185e48493002c1bc423b81120f1c587422388e615ec378867e82ef0c8c26841578336066422b860a814705dc54182ea80f7167c11187890656055c19d825303c608ec0e7826701460bac17c82fb00f6179c01981c304921fc416784a10c6e04cc15f85cd144509263f7832b0af60b3c124872884470cec12981e30476073c13380a305d60be4189880282af0cec12981e30476073c13380a305d60be4189807b02ae0d243324157949a1142051c33b04a6078c11d81cf04ce2a0c0bb82f9062602b405180b5012201ec2f3803303861844111878902ae28f2111c80306ce20343f8872b06560b3c1114367839e1ca43f78367101e048c2048147148d184619d825303c608ec0e78267150605dc17c8313015a028c03d86110ccb1e2440181a10e5118460ab8a4884cf0cec173826504ce2a0c30841c38676078c11d81cf06421994541817703851996190833b03c60bac581861080670c64019465586022c8a329c4b505170a2c35f4651859e162227ec04909f9088619782208bf70fe42fd44e7822e139a1b6c02706d9086e1c7821a8ba70ccc2e94507863a141a14bc343052d0f2e0d283ca808f06940234435895610d2327c4a7161607ac2cc4619894e0c5c19c85cb8bba18642e5464d81021ca2325c473103116262c484b489c3176c270447f8642153c35b422388fe088a322c4a30bad190620783ac8a0b11e42bc85048aab11cc0d28303059e155433f45b595b6104a124c24906a1088609d822081e3126c23a8351044619cc33d8091152a1a640ca84b701820fd4078438788e612d2120c1a30b6907de2a18a9083eb07d41c38391141907d64e7838313a102de0fb81f5143901ee19d81e3048205cc18f82f904ca099c03d80a7814e02dc009463b8d32198a15ac241056a08ea31cc13b0596165c1978a9e8c6f18e40c94629801e002c314429184be0b5414845018b6611e433541eb83d61402318c3290c6118d60f88b968c670d0406a81988c63167c42a462f952e190a316c247167918a625281f101a2066a30fc6a115b62c6a30cc6090ba9167624b86028b3316742cc84d88c2f2c8425a4613860628dc1a9407b83c601ea308c1e30bce094c03dc23b157601ec105460f952a12e2270c4a3090e175430485d6820315ec1678504810b11ec08b84e0806302140188100833f067c305c2e50315182628c8b1c8c0b016c1bc460388de12d200fc21d003e0072263c4850802131a300c14702a202ba27fc40705eb11e427f41d395ce0afc0e941799112209c2a1887c80b31f9416687e680670cec0f1825f0c06076c0bc82eb0066004c02c82f4851b0bcc174828c815f029405745fd81561b9a03dc4f90569000e03d80028bf70fec45d45f98cfa17a618082c28953035425445e783c6094c12045d1894617422f0c4ab0b95174e1698b008b97177458b45bf8af614222dbc3390ba516d634f84f28b570c5410145a9816a0f3228dc0d50a35169618581f50301168e18a835a8b3f0354526459b944a0e1451643eb86e20faa2c4cb2106a1161e1fc84b68aeb12cc30986be89cf11ec1b544e185e2284c20c42e189ce13844f1413d859e15ec181867f13fa1c1c170813c846f09a411b45718bba0d822b3c5dd165d15565518c008a4f0c442934551868a053a29fc4ab08d514d62498bdc89cf0e4c2734533870e276215bc25d0596165c15b452d8606297a293c25f05a60a42292c3f90d69148e34d861a8a431afc37e86a08a3b094456644cf85b2133a28dc341033d086e1c9821a89db13b403245178af214221b6c41706d900b6266802c8a0f1614283445188a21942218c30f156618f2115c4310455145618a81848a23122c51f841e8a1f0cac24d8b2485870b341614337894a0cdc0ce450d81660f3a285c3490ac9142624084b315b6170a283c25f05aa1be2282c6f10411140e164834e8a03151c29f435985fa0d6227fc6a10afe2a4a17bc30702fd08f624f823c832f0cbc0cb41ed824607b209ac1eb02690bae17b80010a820bac10844fd863e280a023c597008d13ee02f8bba84470c0411144f5861a16ea279c30b030113be007800b017d088e1118180881b048420644ed95862c22274c32b1675139e1c289e089c30e1c53144dd86022c9226dc31d0b95134624a85ca899f0c445ae44c988e611d43b1405186160142233c301030110362068466851f13cc27a828e896311d4238846f0ec912be18e8bf30b9511de099842288d31e543e785430f8502be057801288cf09845aa443582be0d1421a819c88a31144232c1a5034e1c2a1e4c47308ea11bc3b743c187920f02228c4510efd072601881c888c7118c33c875688c706940d3871288a3068c38f43d387a61dfa214c12d006d109618082ff06061cda211c49b14de064a20ec25f1551104e24b84b4842f0984090810880b3015c02c821687d311cc23887c687cf1354266858687c72dfc5f2424b8606092c104401b8166006a1f0c5790a8609b21efc4b715d606521eec63903290f6e166878c87b311cc238846f118d0f4e3bd83d1848e1de21e5c49b06562fba0e6c2910ad60a140e643c9900a0c343eb43c18ffa181c40243bb95b2032a0cbc49f0276065a01cc339007109e632a827880730c4c01c43b99716163c1e742ab8af60aaa1dbc5770b8d0e8e24a83628743))))) (q (q (q (ReplayFast.packedGroup 6 0x11d40d38301067a153c034824509322c8a19ec1a703aa0ca424c81830ec6091c166883085df125c3b8402b867a097c16a802a85a7069c26e4183834e060a162c2470e690aee123884c81a30ffc06881c683932a8436c80ab0142072214cc5970a090a3e1238b22830711d432a40a9817214d400d811f05ce087c0544159890216cc182809902b22c2437d870500ee17d40c1426584ba0cb41c483d4841318e414c836e84072ebc09581b282b3150c04c8159161102a600980cf0151079623c8208801b0b9c162400b801a002c0ad40e381c629320e9c1d30575036e06d8a4c833b05ac0ccc07d088901a60348211036a0bbc0f281f1033a066422f80d102421bd20f5c257040507260f8845908ae06740cd82ed01a214dc0e4810883a30a740b5412384ca048c50d41c7815e0f3a0c5c0650a46062a0a1c2d304be0a3c294855f0a26174a035c06b149900d624882d504be00d418e83430b06050a01ec4e70d4e0d02011c03d004504d609a85470a961b9c2cc8581038d04d624884db026a1bac2c185630c9d050e2c0814302aa2c040f581d117e5050e248860903d6050a0fcc1df0e1217fc0fc4197847a2c4c0cb42b585da098e179826305690d7e1d483ea8373017414641b784a6078c27e415785aa06e202ec25303c60172053c0b10a6e055c0a580a6830f049c0c341b389ae05aa014c32103c6083455d834303b606dc01485630ac206cc22e84ae86830c1c1af42ad860e0e5c2be82ac8527199c15d405d89520d0402e428d8bc600820e6c30308fa29420e1c073002500862558345004106e601d825f154204a418d81cd16d5028e1a1825303c60c840e180d301460a3458181b903a2158c30940238bd6008a090c121025a004a09cc49515422c145958aaf00d9037e14985c101bd006609c8b110031102e166840a8b43101c33444e189ce284c2954419880e1062104c40704110fae24e85a0840b0c74270418b893a0ea41fb83ea824b177410240dd8636037409285fd031516de1298aba851b078c19d86d084030804146401f81f6007a20fc3270ec50c562cb8222807f0cbc2cb803e840b0ce41028086855f1c243cb4103891a170420f4087862a0ce40b985dd16562f7c564865f013a18442ae80870b6e0be415781028a3f0fe4376405d81aa017431942958ce6147c14a478785fe0bf441047838d7e18da3c0c7970a861f4a379c0cf01a6004a338c2ff0e190f1623886990ce20f1235bc4990d6d1aee3e98b090f2d136618786f283cf101451841b995061aec108806903ce2d840dc84d88c6f126431b40398bba00e237bc24501e5029e5b080a688170cbc205463788e2161a09fc027027d13ae1fc86f686db13ac1b640f1834e03c2287c32b0c6d0e8e0d2850e86470c8c1d1477f86520cac3cd477b86520cac3ce4631864e18c23b7c473060616223b1c475060216223a9c0c918251c9e1fc88aa8e4711c423788c48e3711d4238873a86cf0ca41b34713911e2c2441546ed86621bb21b3c2470a860d9a385c5e910a91c261948247052918b617f862c8dff009456d86c48df30c3c24d868c8def12643a946f585e604245b0463d8c7a16f4379c3090e951bc62668ad689f3084427c820a814f004c053808e8bef17dc3634385870a28d2376c0c907bd03f622c80fc8dd7124425746e989320ea41fc83ec810b11bc178861d0d7e12d42be844d01091b9e0aa864e8dcb11cc23a875e8dc311d42378758870b0e1451540bb81760f3a299c6e1070a14ca370ca270726275a037c1e300dd14ee195835887bf126c1ef408d8a7602341d946df89321a3236bcb6710ea15e443744198af21062369c21b13e1054e5c4809b158905260a981488da309941be46cf88de11c43e046cb8af215ec3d246c987fa2c6a0a4c14900251b1624c83f916351b0e24c83f90c3d17be22682f4899717bc26541ab83a206aa35dc54d0a92136235cc30703011a462aa887a899f0ca4348439f863e0e7a128c251099d09de380825d04ed189631286428d6f0c34346469f86561f32348c32710a5178623a877280d70d140ba83170bc21774035808b175a2e9a204c57b08111a2623986888d1b181c56d8602835b03040d6868b8d7a0e1a344cb0915b6161a30dc2cd0b11147e240861b0df6169431e437f8a3e0dfa2fcc5f90d8d0dfe1bf8b0d0d0f016c51e440b8602068409d849f0c6d071e20581c68cf30bf416146098b9a1822336c091175d05062bd814083db06245d782e705ca02ac05081ec833f14d405984930172047c0cf45b5863e270a292c4990a49135e0a381510bf907b60f6853703e206620abc53702ad067e0c582e50a6e06640cf814b09ae07c229bc0d1019a004a28cc2d70139142e23985b50cfd135e230864480632e5c5648bdf0062293221aca4d013610d2219c5850095106e0d08220820b176c5968ba70a32142c29b8b2d0a76135c1a28b97174e12940ba848717ea171408284330836103a335c34309c119a62be8084818b097c16a80c48387094c0e1428786063002104c66d050d05061818141041119162fe8a9d011d172e19c83170922172a309c34304a62b12308c9f917c600b4595460b88e612641fd85748bcf0ffc07b45e588022f82296c31d0b1913465f68a81072627d220ec319083912861a1864488a31c0438386590cfa2b42204c2cf0a59) (ReplayFast.packedGroup 6 0x22d401a8221111904d635f861d00ca2cd409a88aa822b167c11c81150f26167c3cc84990b3e0d443864115847e126c11c81150e662cd439784250d19045611f82390df2210a03fc32b061e126c0b884b50796108c35f861d0dfa05fc0c0801f0b7616f408a807f09ca105413385010dba0eac1d48544847f1f7c11cc59f047208fc38a86b70e3108fe2cf823904b608fa108c3c9096a2b6c108425b8616096a11fc2390b3e1f4a11cc8190792126c1868239093612d435f86fd061a16f430e85a50b1608fc131cb35116108fe186849b0ca508e6346876c8467126c187868d025d08b623984750e6d08a637e801d0aee06aa108c7c90bda1c5a0d5c5c309ea1c320aac13b0a1d000e0aa8343000606ac11f418f846608b414b8539031d07a611481c107c504fe1b68ae5027d034e1a181db0632094c05a80d305d601ba069c31903c6094c05a808f03fa084427c80d30025033e3a682691055023e0f480cf0762029404740d381a6098a11ac239046a014c07a429784660a5a0a4c78b02921de2134c30b08ea05fa0fec25303c60c6421341d780be05b20e2c11d02762a5435e8413089200fa0a4c30d03f904460a482690fc6005408881c50f9a068c198817106220b64154884711b21dc42d9896902521b644648091070d044613481c50fc6005413481490f9a0cc40b8831102220b64154884711b2077c2d984ed0ee204a436c809103ad044600a87e304d205243e688c90662126c56982a9057a211c3b881110969052613487e3002a052416f837f03460b640508728870f077c0eb437f85b20c441bf825715110dfe15482d901420ce4310824508721e5c23881df0e2e02643e983e10f91075e584830d0a86075a16fc14904d20ce415482df0c42095c394881909da1f7216fc26905b202820a4c26905be05240d182d906fe02843b3437f92d20dce0d18728829309a416f87e305b20274050843907920a1a088c6bf0c3a1af454a830b09e605fc04881108143103409486d9014202ac2fe814900e605aa16fc269002a1f1416c809d087225a438b87d3087a20243e4857909320b7a1b7c0790385096e24c81fd8d1a1f220ebc6fb0e0601dc323825b03ae07f21b3c2c702d504be187849b182604bc2114351861e1a3219ec47308ea1c6216fc3fb0a110b7607986e301ed060e59181830ce10b4623a846f0e290af623985e085770fe43b342b388e611bc46a427d88e611bc3e54269802a09a415981a50f9a0acc0d381a5095a09f438b42b3895a1ee445a81a30eba09f612185e3095a0c6c00d840d0db217f421e8073101214bc20284d084d3204c3f1827d002a09a415982bb0662126c15e87770ede0b3406287f685771f8c45c8473050d0ace13e80150fc609a415982bd057603243b3847107950af623a80c907950aee32180c9152a0f2c339846f0e121db42198734856709f400a87e304d21d7414cc475050f0cc43a9427d802a1f3400a87e304d210e413e87c90e2e11bc18083290932162416680c50f5d09f600a87b884d30124134827d048622d44b488d9108e0d9c464427d8936090c13e840d025200ec36c896907b202ac05085fd029201cc25a816b0d8e0b1c33e828705760b7213ec243093600ec4b483d9096a1afc37e83c084d3090c13e804904d109f602484ad0bc60964510426987a21ee2126c07d0bcd044608581108463097c18d81290db2135c0e841c584ae2df2097c01f0c3a1afc1c3401f8086007c0bf411185b20c440c98195026603040b581d100e601e41798a0b0389038e163858881b712643b14015802a036c1a28b9701c621cc01085dd02222224413852510f9038e5cb834501b6005443980e30223095c189816306b5038e0cf80e30e9503462558345149a0ffc06883a509e20442071c4750956172c1a28215172e05140578a4d019a07c403c813303aa1544442849910d622242cb8231110604bc01b80e301ee0fd41ff84b3049a21da071c0e3077106ee26a82bc824315cc13440db802a05d41a284ab029e29345cb8215019a07c4090807910060c4431080db01c6095c04582f902da10a425681bb04fa04441d284450a2217ec369880882db0dfc527815e81172934255834502da022c1ab815e849b2b7429e41c989560d1434081c902bd08c61dd85ec843b1d7c39786b70eb1072e3b684190eed07261188bbc829b1c4c44540df85661cd200ec6fd0c3a0c3c00e821d0b7a024408585410541029e19681ca802b00544278015068e12b40ea828d00621d2c1948475034e0c0424c861b10d501a61668298805716d4041839f023e116c053401580d2053406f81c900561c6c39d8739064e0b342a88a4d172e1cfc0608133092e165c1fc84b30d7a1b04363869b0cba1aa412685f10cfa1ba400a82a70a7a16b42d7837305be137c168834e829b25a43a080df834e00ac06f86c70cfa1c2a046c0c7011a053206fc475093212d2034c1c90e5201a42558345042a29340668121172e07c40a28021095a0d1c1468551065211d40d38301067a2a0c0da80df058e0d4433d8699082612642c388c880d32e5c5268145095a0d1c146855100d2153c15180d1088901a62a881c900d22e5c09981d5058a0ca43fb87350ee21264166859705fe0d3c33986a9019614f43b684410ec101a65cb814509560d1410a80af095a0d1c146831d0652)) (q (ReplayFast.packedGroup 6 0x1cc4068867b0d320aec25940d1860a1cec3ab874f048e0b2459e401d803a033e5cb8a4d019a07c403c806703ae051425680d10889031e1658314818b091c20440c382be031c11b401d8b3e005400e81a703aa1544053c8b5014322c4446803d84ba0b2c01e401d8b3e2934060875d002a1d0416282fd06520b3c1a786770be219cc324876d138e16440af855b01bd000e00e846d154211d4239826b0142005400180a70186159c3bb40c3803a11b455084750eb9029e1e482a90dc1000e001801d08da2a8423240a1803a11b45508475166a1d74001801d166a167c2368aa100bf0694021401d803a09ac2cf8014809b1c141fc83c480871c5c0d387b880771eec0d38718803f15ac1d0401d8f12000c0d28043003e00ec4588003034a007c02189690936007441a8727061a0a2c259401d8006007c021801d034a087c44781a512d222b401d88b3009a08f435686c10d8901364b488ad007622cc45b843d008f0d94404404386720c4400e818d04d612b416c8621166a0444210801f007604a428a823104e6038c05580e501d209840ad81e900be0a6c1d28444803f0dcc001401d8486000c15481a3001306943ae4003818a00ec00e826b0006005400f8009067a04443f184130d8e19f438487b904d6000c0888015003e002419e84130d7e1bf4062813108420c4416c804704be0ccc2938577035611040e880430f7d011e1358003002a002438b801d061605bc13582d90622000c0888015003e002419e84130d7e1f8c0ef87d30b66013405387ae803b002400e401f818a00ec00f8475001209ac00180150e2d007e062803b003e09ac00480030222125c00a87e3096a1b1c33e81490e121ee200fc26b018a141c00480030222108400a870d0142011a004c0c50076055c00f800900061f8c37281930459007e13582d90622031404080090262000c088842102ae11cc23a801f04be0ccc22081d10992010e14e84fb028614ca004c00904d6031401d8149054615042838585063a000c3f1833102e204c40888421089611d4021811503be1c2412382ff03f219cc03b81af0425002613580c50076052428380030fc60cc42088111092e304c25a842301861af435f86c702762a5430e867d01b61c243a680cf09e6025c00440db818a00ec28380db0e5905262b380c584d6000c00a8111092e060c0a48183033a072c13580030fc60cc40c1818f0222125c25a84230d7e1b1c09d86fd0cfa079c0948535043e053438480c483cf079c384821c83cf1cdc39980250e5d072e1358183033a000c3f18331031e044424b84b508461afc099822f095a09ac088842101c604a408581cb033b07cc1e44183831e09ac0018111092e00543f1819d0552090c16887110e1a0ca41238182833b063c00187e30552090c0ab846f0dc21ccc0c9c62f0e11063e13580030222005406d818f02f6125c10887d2831f09ac0018111002a036c02086c70cfa1f8c0c7870905521ee20c7c26b0006044402086c70cfa00543f182a9055e1e3a0abc003050e1f8a071c2d90339036e00182990fc5019623a8752803b09ac00180150f2d000e00e80030b3e00ec38b80030872019406d8475007600742cf87d309da1f1411486bf047d019606d806508ea000c01d801d0b3e1e6421c879508261afc30e822908ce0a243c840db8b3e007403280030a0e036c3d740a18f2a0f6c3c68497083d019600e8220808f159c3c7401f8eaa07143b9401d800600ec394800304d600ec00e80470a0e007c24d841108ea12d421286bf0c3a038c40c401f8e6a08b424d826b082212d411684250d7a1afc54a861d09721f7c195849b003e1a2a023c01d00ca000c01d849b014219cc33d86a90d3212d423a87f7008e1dc2050c7290bd21fda00ec00300762cd424d80a10a0e1b9425a8003166a00ec0508507106a1b9435f86fd117213d42bb8b090eba007445540a180ca000c01d8b350936010c23a80a080871d340e2875a801306540c9804301f60022071c4730656126c14a860f003f2a5400f8194814312d435e8a95111a047445a40658872000e001859f0f1100d623b816a8007126c0018129095a0284032832b006a0bfc550846d088a108c2c4807d02660d9a01ac065068e028424d8003095a00d409a85e3096a1af435f8a950dfa055c062811d1082009442440c59066009441640658936000c0948065006a2cd429a872711561ad445c40a18936000c0f3832b018a0bfc55080a108da038a062c1e706560d1c25380c5081a0d0c0018129063612b401a81350bc60f2c211839b0baa030409986d90a6a02842fe8169087a10bc0318405031e08d20f3c003025212b401a8b350a6a178c393843d03cd087e16a8230826b11cc2378844806b090c001c0030b3e00d43cb4115838a1cb2001c0350e6a126c23a84b50d8e19f435f861d022a0c7409a832b06020f2c25d8c011646030408582c7048a08e412f821f05222bdc1428581000508e6363867d006a17a44184135806a019659a8834806b167c09a87170472167c09a82d1022a036c3d780c5006a019411fc4130f99019635f861d00ca1f1206dc327059a036a11cc1350443167c59a87b8826b1ca409a8115061611d424d84b50d7e1b1c30e867d00ca0b0c40580350fed04d609a826282ff17ec0f341358936180c08a81350d7e18740328b351156) (q (ReplayFast.packedGroup 6 0x20220acc3fd06ca1e9433683c482230344055804d05fe000c5828111087a04d42388114826b1fb41b287e8822303440268b050156007421e81018f920d943de40d790fe1a3443c40ab809a10e405580130e46000c09a887c8157004c031c01d0f89013617f801301a2007400180d70256018c23881590156123c048804d0936069419580c50ca2221a026c7cf08d2013458440ab82b2018c00180ab08e20bfc19581a5092e031444480db892e1942062c1a50d1102ae001801d00c60564055849708e21f4c1fc8574815714943d4406380260074001815900c6036c3e1406382b2035c17f801301a20074001849700c61dfc06281a502020444055812302560bfc24785fd00e6080c163864b0b11040624b82ff10fe1f8c239828e818b1dfc1f487a30f8e03143cd40ab8aaa225a031c0d101ae04ac24780ab0312000c00e801302b204040d2849705fe12b42ab85e3147205e408888950246135c2fe86f300e6073c006806308820a02080c12b07d21e8c3e380c702021eac2c88189091e048c26b85fd039e00320acc0d1160a035a0abc8870d1a220206dc6911195035e08f80d701b6051e238813585fe045619581a50229047e009880a81af007400987c50f9a035c009801d000612b42ac85570fa6178c3e4857903ed035e009801d0d9e034400183f917be042c24b84b30d7e035c24b84b30d7e08bc1b587c881af08bc34a8ac901222f7c08587a501732ab42bb81770a82027a047c3270a0501460018146802703445f18045011e126429a811f017202cc249800301ae22e4458805110e604d428683cd07620ebc009855300e6016c27883a507f6202209ac0d1008a023c45884990c3d01461fa861f00a1035e04780d10932006c1748535023e02e45f180b3008a05641fa80511172187c458408f81a2006c17482fb0a6a047c05c8be301660114249801d02ae056c24d832b011e04d40c180c10de606541ef8a9507ea19cc1a9824501ee01cc53d80d6811f006c17482fb0a6a047c05c8be301660114195849b011e11cc0c180c10de6065454a86730e121f8a047c32b0936023c15981830182065454a86730e1221920c1ca0b02b2004c1fa8073164a0914076408f811e1bcc009815900e60fd4076824505660e8a0adc01d01a201145f1827d02ae006c17482fb0a6a047c05c80b302b60f4c3e980030f921e9c2bf877b0495056e00e86f302b5055e068801d008a2f8c0d2827d00360ba417d8535023e042c05c80b30006060c37983d3030e055c3e487a70afe0b3c2284187834a1f4a0c1c01d034a056e13e815907ea1e2c0ab87050d321f2424c8b1a82b3282c0e180ee82af000c36585ba82ab21c40e288668277110445840df82e204ec06f414d803a1e5a0a5c3f91079051e30188228247051c091414988e2147a0a1c6370f45034640180d10262050c23a872882870cac24d84b50d8e19f41ac80da826300743c44129866203241fd83de822b126c328411185920552071c6370f89036e00187ee81ab0b3443540d1803a017a035c0910ded01460018872806f00dc3d081a30e8900de0d281a70e1d007606881d5003a10e444f801d01a2167c00a8b9702662934060843903da097401b82cb01b60cb4028806b0ee223640b783070b662f6c37d869b0cba01dc15281df044a13ac41d40518ee2211c45a81a700a2232201bc59f002a00740688b97149a03340f88079068a12ac10a8ae9087205140f680af006e06bc16580db01aa01ac3b8830711b215ec13b8bda81ab1dc4423849901aa22d206dc01d01a210e42cf886281a3075406887f681ab0ca40d38475048e07e4169854107ea071a068c59f002a031c00e81ed0b3e2e5c099801501a2035441a806b1099035606a816f0b3e2e5c099801501b6037e196825d092e0b2c2cb8265054e114c56a40db803a07b42cf8b9702660054068885900d6219206ac01d03da167c5cb8133002a03443ae806b0eed034624b8327059203440d3876281a31cd416487410c5a29ac33940cb8d9a198a018c1a70cf1007600e8b97028a293429b8127068a12ac10a85fd0a2a032c25680310519033e08582f48197146c31980d508ae11840a581450bfa19140c38012814f000c413401d8aa2032c068801d11a20d1c23a85510b3e033c071401d8196154446880d10196167c00a855103aa0074053859f002a075442f8329092e226c164876281a31db4065c59f002a15440ea801d0e520bc430e86750d7e167406580d1019e18dc06d40d18b3e0054178861d0cea07542a886bf0b3a22d4065c67910a61c24417401d803a12c42cf81d50aa2005406580d102de069c06f80e311322104457885d065a01ac0ef815911a5038e00a80df172e04cc0ea88b100d6038c24b83f90b7d038e24b889d10c20fe412e832d0596165c259863b054d037e0ea88a71186224403580c7118d03463b680cb8b3e00542a881d5003a12c406881a70196036c45a806b0d862124450809904ba0b2c15640db83aa22a4449806b04ba232c16582e28197167c5cb8a4d0266030424b80cb002a045c20382f503aa036c035803d112d036e00a803d111503462cf8551003a12c43b882ef172e04cc52680c1002a075406880cb03aa1d5c3a7806b018e1da2068cb970266293406080d101970fe41d484b30d7a1a6c35483f1040e032a068c015068e) (ReplayFast.packedGroup 6 0x52443e40238e52000c058831f030a042c041846d13f2012401580090f4e04f43e940098006002401d89f90162012418f818515da042c011887300be126c45888b911561a8427f8705116a1a64364843d1149017e04b87b9004700ec00180b1063e06140858aed009227e404b8009095a069402f87d30f921f142bf85e30ab2008c1df8a0480bf06943d3403b8eba025c02f402984a60d0c01d81db00521bcc2a0854d056a00045534097800600ac3ae8009000600ac15d8015172e15440ea813305de1d9c3b887f708e2023e2cb80cb0d45002600180bd0eba002400180bd00bd00261da8003017a00242dc84ad0371021e24e853c810311e420c404b85fa023a020c1a109d100ee05681fc806f0c4c0f5403583de00d200ec1070241006618080f080130024009c1a71005002600987670eee002400180190086000c2a780b5064216dc025801d0aa207545268b97019a075c0f88441079e01e434181630e3a1c8416582e0803b0ac41a28bf10aa20754255856515f2176200cc015006d004e001826b002a118c009875f034a00ea00ac05d0029004e05a831904d6153c2db80150012010a001c1310936006400e80350026020402080870006025c413867f0e0a1a640a584b6812f025c01a884c812f004c2ee801d00320104256844102fd021e23a84710e610106098849b012e11d400e80350006010442684b50d7e1bf433f8826808301040098019091600d430c8846808304c40098097003a00d400180410d7a2a5408e8087109a142c41340878a3220c200ec035003a025c0d18796806b00642208087026200640018097034600d446088770a1610e445f4035812e021c01a860b103100d609881a308ea004c24d80190102104400184ad111204bc25a83310d7e1f8c30e86fd04aa00d427980b70c79025e009864d0031021e0098131003202040018317091a177411385690c32021c23a81a31012024e09487e2810f1d2c3fb877101be1d0201ac2551716163c59381bd08aa0a8407b84410809006600c80351085018e184868c806b018c00c801315a6024c01a884d0d8620f201ac063006a004a031c0630032021c049c019014d021e01f873480c7007400c8796804717bc30f401980c611cc0118013003200740438ad301262f6c38286990f12126c259880b07fa056a049c30d08e6000c00e81790b7a1c1434c87a7093612cc43e83fd087a21da043c06308e60074001808717b61c1434c813109360dcc25a40878f4e220c24d830d0d1a068c3a540638046206201fc1a30109008e00980190046049425385cb101600fc39440238026000c04380190026007400184a7067202742ee85cb0baa0b1c2c887a70f8a1f242be85ad0dde18742958716803300640118471012605c424d88190d6a203c03184071025024e00c8023003a024c24b87cc8127000c2ac83b50aae11c435d87d30f9a1bec2a186b50f9216cc2bc8407137e2b1a031cb090df616cc56340198026000c0438018807f126c23880990481008e009802315a600fc03188c900262b4c0018093118a004c56981150fee16ac16b88cf09fe042c28a80e50365024e569887c80c7004c0118ad300c500fe0098023006b000c0434023800600641e48013003a12b401f83050126126c39481a3096a021435f861d0dfa09a40c08ab70216024446388d3056e227416b8023006a2182049c7c90e2e1f3408b84ff0fa50136300816a807f0f243d3849b0e960c2c0d18157096a035c0e286bf0c3a1bf413481810216024401f8607110500fe1e484ad10da0b5c04b802384aa093422240198026008c01f804d0a320c1423a81a3093612d435f861d0302024c134810d02260214009809d0bba05a40b189db142a00643fa404d807e008c0098519009a1d443b580df16b61cf2026c7f7022a1c9201fc0230026007438b8519003a1f2400e8785007a1df2011c013062e007400187a70936013423a81a3096a1afc30e8269021602ac16b802301fe043c07d8869007e2202055c4ad066a025e3f180358662066401a4023861611d40d1849b096a1afc30e8181012e024c009809d0bba05a40b189db00462852026c5190e921d1c3a185dd032e197c13d4013809a20d402680c5023e02ac0098003095a155c2f1805108720442062c11f015601340688b05087a02e605c8808815702ac06241158afa0b2c10440ab8006004c02687fb095a02ac2ab85e300a21104088c5590dae2a42055c04d01a22c144588003003a01340688bdf0216004c05588730e4e11c425986bf045e0dac45a40c59012013400987fb07fa12b406285570bc6014454240c5809a034458280b986ca22c2055c49709361eda028c54311710136062804d002603440018051017211c40d2849b0c2e02ac0018b6d0656069424d88290d1a208c095848f087220940e2881d0ede048c16385fd00e6080a05cc8210aaa20fa028c0d1018a01340098b05028e11c402882fd02290146009804d018a0344582814708e22f7c56480910216069424d800300a2208c08886bf087a1a5411780b91049051e0018787104220e423781148223000c4118365103d0316026814c81570cac0d28358809b02ac0018111009a051c24d80c511110136026815902ee182c0ad4177803a04443e9415982220344055804d003a000c3d48b090a861c140ac815b887a)))) (q (q (ReplayFast.packedGroup 6 0x174201bc003102e00dc5f0843f08861004411881f06ca208201bc003102e179401b803b8006041440b40378f2e000c40b843f0006205c2218037107620dc1b28840806f1cd40d085a1108500d601a88110af61fb201ac5790afa1fc2019c3a9005d00c612e82cb04f218e2017c49f02e216cc0f2402b8006205a014cb43010100762ed801c804709741658660803b2b24582806d165613dc24a817309462f845f882b10b1a0c8c2b6823b0ba100663b6835f0ecd00565f189f90271004e50f83790013016c07640038012005400180230026006401b8251003a10f40d1886b038a221200ec01d0006008c00c801301060c4c00a80090346094c01f807711aa00ec462401d8006008c00c825317ad006600e8019002a126c00481a3002622e4187868d0275006600a80090006008c129801300fa0cac00c82cd0fee0024009807d002a000c0118253065600641638033003a126c0d1802b00f606b43f8401d801200540d180030046004c01480a3005e007421e8154803b002400a81a308ea126c011800304a6078c23f802f0e4e12dc35f86570c3a028c0148321060e00fc35c82f70122042c175820b0b6e01bc0d7801d00c500be00180230146004c1298029002a002403e832b0066035400c40158006008c00a825100ba1e9c001802304a60054009807d00ba00d431f82c7006e002403b87af0932097403287c8802b000c011805d0026002400a80310f4200bc3dd80d309321c9c28b84410f6900c600a8003004601741298009034e0c0403b803100920c64069802b008617a433a82b90fa5010e3d687b10dfe1eaa018c009034e0054001802300ba078c129847f014600a40a185f90f3d00ae129802a805f0054001802300ba00a43d34015802a000c011805d0f710056001802300ba002423a84ad034e0b3c042802f0bc6010c00a87cb02821eb200ac023005e000c02e8013001205ec21b8014805f0024001802300ba078c129847f0146069c3d7803101c5008e3f1802f0662008c00440498f521b7c3d2402f805e019c001402f80120124009800300a600bc12b808317ae068c32181490c4e2afc467402f8092014c004803f060e01dc45880c9005d014e0248009007e01dc42f4033865600ca024c0030026012412b8bd7001201f423a8053006a017c03f408384ae02d4126407f887a1f3202fc4970aea1f4a029c25706260ce41ad8163172d0126004804900be014c04287c900ef110400940538092017c0294065963617dc1a0405f802600242a8844100be0214468405f8012069c45a4049801211d402f824500ca012420986c70cfa0dd43dc406580120c1c009847503aa110405081a70c62036a02fc009060e11d402f80530f3a01dc3dc405f892e0024183801300fa11d40018a4d172e0754066813303e202b407b83f509661afc11784e700be110403288b100ef0ca406d40658012069c458405f8012125c23a84b30d7e08bc27380130882215c0478850806b0fd41fc80f7016a1f12019c2cf0031001e0f880068027004c404402f89360cac019402383460192009c0130686000c129800908ea017c0d1849b096a1afc30e8035062600dc5eb8251057214bc01180910d722222011c31303c6094c28e820b004600bc0a98532806b020c009805f00ee00240018253006a068c23a849b096a1afc03f88b903fe21ca03fc1a308ea01fc40c408380be01dc00481a308ea126c25a86c70cfa1afc37e8ab70a7622e203bc01300be00240d18475093612d4363867d0006028c014807710e617a4435407780060c840f182530052028c00481a308ea126c25a86c70cfa1afc32b861d06860c1c01f86b905ee024408582eb0b6e082c1be81af003a14ec031c88d11622dec2468103076d017e001801300ba1e22021c00300ba00240bd820f002b010c3e9850b0f99004e00180130672095c3108bd7001211d400a81a300be1f8c198806280bf00240098003067200540d18475093612d435f86fd0c3a095c189835b17ae1ae455b809110ca0cc460980c102d203b200ac0030672095c310805f002a1e9a02fc00304ae2f5c01b805f01260024183800304ae0c4c19c835b058e2f5c01b816f006a020c12e832d012e16cc2bd8ab704460aac37d87010b26165408980770cb217c40f08b7b0b622c1c27184ca812f1f4c2a888d88127000c12b8bd7006e020c06388188107182c451405f80be1e742a8886280bf219406388548027004c02f87e3001211d4094800304d6019e00a878880c708cc444405f8026017c00484750125017e001801300be1ee43d383fb088e1b1c33e877b06b1017e2568551086a075402f83fb080a07242cd405f949a03345cb81f100f20a342a780bb0d0614ca029c0490011004e0098008809305ec0d1804280770ae43c14031964200c2019c2cf034a0f72015c2d50065008e02980ec8013000c0048257062600ac0018009006e1fdc011831304ae1ddc2d983390c421d2c26c825d018e15ec5ed87710df61c0438180670cb21a5c38b8b7b02e20cbc0d7807703ba082c1068091016a150404f8766805702c40c2833902ce168a011c0030072002600180090e5200ac02489f915da008c3dc849b116221cc03188b880471ca400180bd15da27e40db80490012008c01d805f0292219442f85210c6d017e42d88cf118a1894350403b8fc6) (q (ReplayFast.packedGroup 6 0x91423c8032807b02cc3c44023800a00ac0108be705b5007e1bc860500e900664fd81a914f9002e45a87b9111a216401187ee800b01dc002807d01d60394297816500160194050400b80561b6c0598021012d001603b802b0166008402e843f000a002c0b58127025a003e001871f0ffe1fec3fe87d709c21f9a002c05d00ee00ac22180050a5e02cc02284c50982003c2ab809f0042021c00c801f02fa0704033866514da294c5488be704e20162007c02b0042021c02e803d0942003c038403d803e1712007c17d003100160158443087e01dc02e800f097a1314260837709aa1334269802d00a601bc0338004801f00ac2218077049200ac03b8443087e02dc297802b00ba0de43028377001e03bc05f8be70c2206ec01a803c816f01dc0158443087e017425f84c306f218141bb800f01de135426980bf02e601ba051c093014502ce010859f010d0146010805d106a014440540b186020bfc39a40a1814201240478a26815b0b5412f81d105ca074a055ca6707ca2982054c3b105b9029e0eb868702d9028651283e51459026604789ec8113022404c409f813e0282051c9eb011e27ca050c9d907ca275a00fc019003e128204fc0950352289a04cc3c707650246262802a80f7110c015406d943e181407a402180420284015402180f6202c036802b048a16e405181df0a860c3458487030c8e027c0fd809104fe2e6c04c84830041028e02e87dc81431acc40c409988fa150c0ef826d0122026413f872880eb13bc077406d84aa017403a802b00da206c5e78bcb087e217c40587ef0c461d0203ac02b04aa028403a8864814300ac359802b00ba01b42ab409f86162efa014c0290c0d0276187830d0e69025e00e880303421e22049c3911011023e1c18808811b0e544044003868e000a045c3f3089e0fba043c05d04b1014e2e4852d0b8900e60158039087610fc0298802810b1ff438f81170fcd018e40480630daa07d2041c385101102061b88808808b0e94022880880ff10b4226842a80f701b40154077887600aa02dca4d019a129428d8551091207b40cf805a80c7018c1c98391142101be1bc800f00221902036c48508021a4a035c36100d3177c015406790161f742a18818807f100401f4065873a287a022c21b0089018e4e8838f13a50176015801b04ae200c21d8053800e204a022c6d307220e0c4f44043949a033431a403d950e01245454037887600763ae801d0ee1009621f88b080431db42bc8776803b001c00dc43f0055001e0158007003a10841a384a30042009400d81a1101e106c01b85db040a131c19f8343112a00f442a4037800e006c407847b0602068421080210702127c40c8607006e010c1f3837706e2014a01bc30103420cac37d87050e0e2a542fa867d026e119c1a980c100d500862218808800f1e240158421094a0d241a38021149a0334261800700b500760158037068e110c00e805d0f9100765f3801d080e2f9c3f78347008a01743de83650f8901160cf8535019e1f4a01bc17b003700ac00d8045098a100c2008015006d011600d803197c200aa00dc02b031a00c43bb8be709121fbc167843f11aa15f422188c1008a08243fb833f06ca233c00d80b30a6a0b9c1e6816502ce05741d880ef01520a4a022c8c111aa10041b288ce80631ca40158be7087e0c0c3f782cf0062203c01783a9101500c63f7857b0802006c022853505ce0b942ac810b02ca110c0b3815d09fe00c44f288bd14d21fdc1c582bf0502299202fc59f004101760038a4d019a15441a484a5004210fc02e4007949a03345cb814506de0d2400385510c5210040cf80af000603dc12c81b508510176261805b972e0514526834502ea016c046815e80b705d41ab856f0759014e2628a2a80971e043e240418e6a173c3b340338606294200cc3430231000e0018817008200640f7803300962f842008403087e23244688365117d012e3b8888511b21a7c1ae81a10f9901060158025803207bc01280338cde0d245cb808b028a00cc0828324806729341a2817505f20e640614025803200cc394802500821f4c5f08401080610fc08087c48083128c0d085a1056e10fc46a889b17c2176c19f84010806175c46288bd0ab6062a012c2cf004900de3b3876106ca1db2019c03311122f842008403087e04d443e40338e961e9c2dc82ff0656127c0d0829509da2a5409b887d080210fc2ac88830af200bc1eb8a2e80331fbc01b801911b2000c46b85b3059e0bf43b8816f156e1bec383865d0cfa01043e6866f06922e5c44f84cf10c604cc12e83690432012a00cc003006e006401988da807b127c32183a906e20fdc064862a806700643f780370eee00cc33788a3172e00f42cb813311aa1a8c33184410d62021c46040338fa606842d0843f11a900663f78037003200cc029859f0519014e00182cf156e1c1c33e80410fa100ce00c8ab70e021a9427386fb0cba00cc337843f11362e5c2cb838c80670b3c00c8025956e1c1c33e80410e021a94273843f0f9100660018775003219bc21f876d00d21fda00cc2fd087e006420087670e2e00cc3b640198e6a1c5c17e81710b661db423c8025005e1bec1d3803f003101261c78808808715e42628a3a807f12142d44037806e000c40b843f00060c8440b866b0642121c2ed85c90b8e15245f883630aba) (ReplayFast.packedGroup 5 0xcc1f2804a80bf11ac04880210a5e26ec0738021012a241a025c1a913ed010e021809102c208ac025405980b201240478a7480bb01b4022405b87ca296202cca7f07ca29c2021c077012214bc02c804502ca010c5cb852f00b202440508069012d010e0218bdf0aad0166048807706ee00c4378402b89ee196a006c00d0055003e007802a807f00fc01540558ba200aa029c337005501465f3802a809b0a0c0154043941200aa020c6db005500ee58c802a807312f4015402f898200aa016c02d00721bc2012c1d5068a00ec45c814f005e057c2c8802b116a2e5c099805b0eba0c3c221808100fe1aac37e8607004900be446802b008601e405388b50886017c29780810b2e173453b89ed087e0234017403d94660f0c500400986f6001402a8008806f0014036402f893a12940ba8345149a2e5c0608133028a01fc35785f301160fb42ad83a70bae1764261802e806727bc04a852f14f100be2b7853e80531004015402394660f945144021880600aa00ec00501ed006634e802a801f1314050400d89120372002c00f00560014242840117c210fc21d80b30042017400387b9116220d445c830d005e093c01483a70df6042c3548535047a00744468117079a00343f7400f805600142008be1087e10ec0598021048a22d43e688d111b20cac0c884790342102401b8be70fdd003607282d500990016002802b00420174221843b001a03ac07484c5010e003c564826f0db6155c17381670066019c00c400f807a0084015843b087e0174007400d807a0014006802b0876008c001815d02a2010421f844300420214031400d800a01040158443001a012e2978044808f023c04989ee803f028c53881a913e50036015801f0912110c21d8061008e059c1aa860d0019011e01584430876018430682c0803f00ac221843b003e010601580e502ca1b6c21d8021088602cc2978065008100f6002802b0166008402e8be704be0b5401e80eb00fa01cc21d816102ca02b4019852f0083025c050403d800a0b540158be7088610ec12f80b3004214bc0438033012e027a019c33b00c213ec5b2401f80ba007a011c15d09ae1b6a002c0050046008416d831d0056008433580868047008c002802b087610fc221805d00660144405803d0a861cd43ed80b300ba011c3e4840b105900f60288811102a0174059804b00ba010420d87f8806700ac21d843f0886008401e80330eba017401080331172027401088b90902014c05c888b114e08f42bc81b10d55014e01087fe80670b1c02e824501620cac01981a1069a19cc54a843103421fe408e881480671cac1958245006607343b240338656))) (q (ReplayFast.packedGroup 4 0x46004807b0002004c00f8093011e059c4f08009008a13c429885a70021004e000807b0012008c00e80b500361a3c023400180460ed403d8049011e006c03b8009000a05a40b28161002a14bc0098a1914c603ec09f805900020d842b880530d1e156405a8251015200fa000c049011e14bc513800514b6298c1a58a190a8200040048025006200ac347855914ee080420e829f0fe5008e03d804300ee0024002802300da0096024808f14f1008e03d804309e206fc298805480430014004807700f6017400cc07b0a5d00560048036802701240478a0e800f14bc003401181260262003c009000a01dc036801b01420114003816101b228f400880150cc90046004801100a21992006c009000a016c52e4007800a0024079804f0036001c0068ac90021001e00d80771026025c00380248023156401a80588013004c341804d00220084004809100660384041807702ca01e40b080730082285c04b400980220084004401380220084002801900ee004a00cc029005a02440108011009a00e4341880b003200cc070807702ca0584020819b012d0066008803d0042008c1f283c313fd004601c802f0022022426980190122039c010868300650046341805f01ce0084048801109aa0064019401180ee006c04880e70042103c00883790067) (q (ReplayFast.packedGroup 3 0x60b4807d0a5e01dc0008009000a001c036800d001e00441a580031005001e001807d000d000e005816900050046055808f0092298a005c00500d5000e002807b001203d42978045013600ea000c00102d20082000c009000200441e780a501fa14340108077000a01cc0b2816101b20dbc51e8109042e290c17382ed05e6000c1ad81d900150046405807b00ee000400a8049011e0ef42978a72800301ec0048077000a01b40048001003a008c1da807b0126023c009801f0022273c013836d082e1a1430a801b02c6275407d811b04d609d400b89dc8037273c002800901ea00741da816b13c2015c09f80f9015d) (ReplayFast.packedGroup 0 0xc80090002011403d8077006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20723 : (runProg 6 (evenMask 217) (s20723,get4 s20723 0) p20723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h34 h56 h60 h64 h76 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u72 := (R (R (R (R (R Z4795 u8 8) u20 20) u56 56) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s20723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5368 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R Z6940 u80 80),Z1128,Z1128⟩,(R u72 Z2071 72),Z3359⟩,⟨⟨(R u1 Z206 1),Z5632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1346,(R Z7807 u64 64),Z1346,Z1346⟩,(R u45 Z2339 45),Z3633⟩,⟨⟨(R u65 Z434 65),Z6014,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1503 29),(R u49 Z2577 49),Z3876⟩,⟨⟨Z695,Z6442,Z695,Z695⟩,Z1818,Z2979,(R (R Z5198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R (R Z7433 u64 64) u80 80),Z1158,Z1158⟩,Z2189,Z3456⟩,⟨⟨(R u72 Z275 72),Z5696,(R u72 Z275 72),(R u72 Z275 72)⟩,Z1374,(R u45 (R u39 Z2397 39) 45),Z3688⟩,⟨⟨(R u76 Z488 76),Z6094,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u93 Z1535 93),(R u113 Z2616 113),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z780,Z6578,Z780,Z780⟩,(R u108 Z1862 108),(R u127 Z3044 127),Z5236⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,Z7514,Z1198,Z1198⟩,(R u108 (R u76 Z2283 76) 108),Z3505⟩,⟨⟨Z300,(R (R Z5784 u56 56) u120 120),Z300,Z300⟩,Z1410,(R u108 Z2472 108),Z3760⟩,⟨⟨(R Z536 u12 12),Z6218,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u93 Z1593 93),Z2734,(R (R Z5111 u56 56) u120 120)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6678,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R u34 Z1942 34),Z3195,Z5278⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z7697,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨(R u72 Z386 72),Z5935,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u29 Z1473 29),(R u49 (R u34 Z2525 34) 49),Z3813⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6350,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R Z1657 u80 80),(R u127 Z2828 127),(R (R Z5153 u56 56) u120 120)⟩,⟨⟨(R u29 Z1057 29),Z6830,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u39 Z1989 39),Z3306,(R (R Z5330 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1140,Z7165,Z1140,Z1140⟩,(R u109 Z2116 109),Z3372⟩,⟨⟨(R u65 Z227 65),(R (R Z5648 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,Z7835,Z1351,Z1351⟩,(R u109 Z2359 109),Z3641⟩,⟨⟨Z455,Z6030,Z455,Z455⟩,(R u29 Z1507 29),(R u49 Z2588 49),Z3881⟩,⟨⟨(R Z720 u80 80),Z6462,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1824,(R Z2994 u124 124),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5441,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1167,(R Z7456 u80 80),Z1167,Z1167⟩,(R Z2212 u44 44),Z3463⟩,⟨⟨Z282,Z5719,Z282,Z282⟩,Z1384,(R u109 Z2421 109),Z3716⟩,⟨⟨(R u76 Z497 76),Z6122,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u29 Z1555 29),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z6594,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,(R u45 (R u39 Z1873 39) 45),(R u60 Z3061 60),Z5245⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5497,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z7542,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u45 Z2298 45),Z3536⟩,⟨⟨(R u39 Z320 39),(R (R Z5803 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1414,(R u49 Z2490 49),Z3765⟩,⟨⟨(R u76 Z542 76),Z6250,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1620,Z2769,Z5121⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6686 u64 64),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1966,(R Z3208 u125 125),(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5591,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1304 u81 81),Z7709,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨(R u72 Z395 72),Z5958,(R u72 Z395 72),(R u72 Z395 72)⟩,(R u93 Z1486 93),(R u49 Z2529 49),Z3833⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z6370,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u34 (R Z1735 u33 33) 34),Z2916,Z5163⟩,⟨⟨(R u93 Z1082 93),Z6850,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u39 Z1996 39),Z3319,(R (R Z5342 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5401 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z7266,Z1145,Z1145⟩,Z2136,Z3385⟩,⟨⟨Z247,Z5673,Z247,Z247⟩,⟨Z1356,(R Z7847 u64 64),Z1356,Z1356⟩,(R u109 Z2363 109),Z3649⟩,⟨⟨Z469,Z6050,Z469,Z469⟩,(R u93 Z1527 93),(R u113 Z2602 113),Z5062⟩,⟨⟨Z732,Z6482,Z732,Z732⟩,(R u34 Z1831 34),Z2999,Z5213⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5450 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R Z7467 u64 64) u80 80),Z1180,Z1180⟩,(R u108 Z2224 108),Z3489⟩,⟨⟨(R u72 Z287 72),(R (R Z5734 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1391,Z2450,Z3722⟩,⟨⟨(R u76 Z501 76),Z6150,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u29 Z1567 29),(R (R (R Z2680 u84 84) u120 120) u124 124),Z5093⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6614,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u109 Z1906 109),(R (R u60 (R Z3078 u44 44) 60) u64 64),Z5256⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z7559,Z1229,Z1229⟩,(R u45 Z2306 45),Z3547⟩,⟨⟨(R u72 Z331 72),(R (R Z5839 u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,(R (R Z1434 u12 12) u20 20),(R u113 Z2508 113),Z3794⟩,⟨⟨(R u76 Z546 76),Z6278,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1629 u64 64),(R Z2781 u120 120),Z5131⟩,⟨⟨Z980,Z6756,Z980,Z980⟩,Z1974,(R u127 (R Z3258 u125 125) 127),(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5602,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1322,Z7773,Z1322,Z1322⟩,(R u45 Z2331 45),Z3613⟩,⟨⟨(R u72 Z402 72),Z5974,(R u72 Z402 72),(R u72 Z402 72)⟩,(R u93 Z1491 93),(R u113 Z2549 113),Z3860⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6394,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u39 Z1770 39),(R u113 Z2934 113),(R (R Z5179 u56 56) u120 120)⟩,⟨⟨Z1107,Z6857,Z1107,Z1107⟩,(R u39 Z2001 39),Z3333,(R (R Z5350 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,Z7364,Z1149,Z1149⟩,(R Z2159 u44 44),Z3427⟩,⟨⟨Z267,Z5687,Z267,Z267⟩,Z1360,(R u45 (R u39 Z2384 39) 45),Z3677⟩,⟨⟨(R Z480 u12 12),Z6078,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u93 Z1531 93),(R u113 Z2612 113),Z5071⟩,⟨⟨(R Z771 u80 80),Z6510,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1850,(R u127 Z3037 127),Z5220⟩⟩,⟨⟨⟨Z88,Z5474,Z88,Z88⟩,⟨Z1193,(R (R Z7482 u64 64) u80 80),Z1193,Z1193⟩,(R u108 (R u76 Z2272 76) 108),Z3498⟩,⟨⟨Z291,(R (R Z5748 u56 56) u120 120),Z291,Z291⟩,Z1406,(R (R Z2460 u44 44) u64 64),Z3741⟩,⟨⟨Z529,Z6186,Z529,Z529⟩,(R u127 (R u93 Z1583 93) 127),(R u113 Z2714 113),Z5103⟩,⟨⟨Z928,Z6666,Z928,Z928⟩,(R u34 Z1931 34),Z3158,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5538 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z7652,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨(R u72 Z380 72),(R (R Z5858 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u76 Z1451 76),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3800⟩,⟨⟨Z555,(R Z6314 u80 80),Z555,Z555⟩,Z1643,(R Z2786 u120 120),Z5141⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6787 u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u39 Z1982 39),(R u127 (R Z3263 u125 125) 127),(R (R Z5318 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z5618,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1330,(R Z7786 u64 64),Z1330,Z1330⟩,(R u45 Z2335 45),Z3617⟩,⟨⟨Z406,Z5994,Z406,Z406⟩,(R (R u93 Z1499 93) u125 125),(R u113 Z2555 113),Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1813 u97 97) u103 103),(R u60 Z2958 60),(R (R Z5193 u20 20) u84 84)⟩,⟨⟨Z1117,Z6876,Z1117,Z1117⟩,(R u39 Z2032 39),Z3351,(R (R Z5361 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1131,Z7029,Z1131,Z1131⟩,(R u72 Z2074 72),Z3363⟩,⟨⟨Z218,(R (R Z5634 u56 56) u120 120),Z218,Z218⟩,⟨Z1347,Z7810,Z1347,Z1347⟩,(R u109 Z2356 109),Z3635⟩,⟨⟨(R u65 Z440 65),Z6018,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1504 29),(R u49 Z2578 49),Z3877⟩,⟨⟨Z696,(R Z6446 u64 64),Z696,Z696⟩,(R u34 Z1819 34),Z2990,(R (R Z5199 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5436,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1160,(R (R Z7443 u64 64) u80 80),Z1160,Z1160⟩,Z2204,Z3458⟩,⟨⟨(R u72 Z276 72),(R (R Z5703 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1380,(R u127 (R u109 Z2411 109) 127),Z3708⟩,⟨⟨(R u76 Z489 76),(R Z6098 u64 64),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u93 Z1536 93),(R u113 Z2617 113),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨Z781,Z6582,Z781,Z781⟩,(R u108 Z1864 108),(R Z3049 u124 124),Z5238⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5490 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,Z7531,Z1199,Z1199⟩,(R u108 (R u76 Z2286 76) 108),Z3506⟩,⟨⟨Z314,Z5796,Z314,Z314⟩,Z1411,(R u108 Z2473 108),Z3762⟩,⟨⟨(R Z537 u12 12),Z6238,(R Z537 u12 12),(R Z537 u12 12)⟩,(R u127 (R u93 Z1594 93) 127),Z2754,Z5115⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6681,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u34 Z1943 34),Z3197,Z5279⟩⟩,⟨⟨⟨Z139,(R (R Z5573 u56 56) u120 120),Z139,Z139⟩,⟨(R u93 Z1287 93),Z7699,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2321 109),Z3578⟩,⟨⟨(R u72 Z389 72),Z5939,(R u72 Z389 72),(R u72 Z389 72)⟩,(R u29 Z1483 29),(R u49 Z2526 49),Z3823⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6354,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R Z1658 u80 80),(R u127 Z2831 127),Z5155⟩,⟨⟨(R u93 Z1070 93),Z6833,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z1990 39),(R (R Z3316 u120 120) u124 124),(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z7207,Z1142,Z1142⟩,(R u109 Z2121 109),Z3373⟩,⟨⟨(R u65 Z232 65),Z5654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R Z7841 u64 64),Z1353,Z1353⟩,(R u109 Z2360 109),Z3642⟩,⟨⟨Z459,Z6034,Z459,Z459⟩,(R u29 Z1508 29),(R u49 Z2589 49),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R Z721 u80 80),Z6470,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1825,(R Z2995 u124 124),(R (R Z5206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5443,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1172,(R (R Z7460 u64 64) u80 80),Z1172,Z1172⟩,(R Z2213 u44 44),Z3464⟩,⟨⟨(R u72 Z284 72),(R (R Z5721 u56 56) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,Z1385,(R u127 (R u109 Z2424 109) 127),Z3718⟩,⟨⟨(R u76 Z498 76),Z6134,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u29 Z1556 29),(R (R Z2677 u84 84) u120 120),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R (R Z799 u8 8) u12 12),(R Z6598 u64 64),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,(R u45 (R u39 Z1885 39) 45),(R u60 Z3067 60),Z5249⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5499 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z7543,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R u45 Z2300 45),Z3540⟩,⟨⟨(R Z321 u8 8),Z5805,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u60 Z1417 60),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3767⟩,⟨⟨(R u76 Z543 76),Z6258,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1623,Z2777,(R (R Z5123 u56 56) u120 120)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6690,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z1971 u98 98),(R Z3209 u125 125),Z5296⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5594 u56 56) u120 120),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1307,Z7725,Z1307,Z1307⟩,(R (R u109 Z2328 109) u125 125),Z3591⟩,⟨⟨(R u72 Z398 72),Z5962,(R u72 Z398 72),(R u72 Z398 72)⟩,(R u93 Z1487 93),(R u49 (R u34 Z2530 34) 49),Z3854⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6378,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u34 (R Z1736 u33 33) 34),(R u113 Z2921 113),Z5172⟩,⟨⟨(R u93 Z1083 93),Z6853,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u39 Z1998 39),Z3320,(R (R Z5343 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1146,Z7285,Z1146,Z1146⟩,(R u34 Z2145 34),Z3413⟩,⟨⟨Z255,Z5674,Z255,Z255⟩,⟨Z1357,(R Z7848 u64 64),Z1357,Z1357⟩,(R u109 Z2364 109),Z3651⟩,⟨⟨Z476,Z6054,Z476,Z476⟩,(R u93 Z1528 93),(R u113 Z2603 113),Z5064⟩,⟨⟨Z747,Z6486,Z747,Z747⟩,(R u34 Z1834 34),(R u60 Z3003 60),Z5215⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R Z7474 u80 80),Z1181,Z1181⟩,(R u108 Z2225 108),Z3491⟩,⟨⟨(R u72 Z288 72),Z5736,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1393,(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨⟨Z512,Z6154,Z512,Z512⟩,(R u93 Z1580 93),(R u49 Z2682 49),Z5095⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6654,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R (R Z1920 u97 97) u103 103),(R u45 (R u29 Z3115 29) 45),Z5259⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5526,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1230 72),(R Z7560 u64 64),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u45 Z2307 45),Z3550⟩,⟨⟨(R u72 Z332 72),Z5841,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1440,(R u113 Z2511 113),Z3795⟩,⟨⟨(R u76 Z547 76),Z6282,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1630 u64 64),(R Z2782 u120 120),(R (R Z5134 u56 56) u120 120)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6758,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R Z1975 u98 98),(R u127 (R Z3259 u125 125) 127),(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z5604 u56 56) u120 120),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1323,Z7782,Z1323,Z1323⟩,(R u45 Z2332 45),Z3614⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5978,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,(R u93 Z1493 93),(R u113 Z2550 113),Z3861⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6402,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u39 Z1783 39),(R u113 Z2939 113),Z5181⟩,⟨⟨Z1108,Z6860,Z1108,Z1108⟩,(R u39 Z2002 39),Z3335,(R (R Z5352 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5427 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,Z7390,Z1153,Z1153⟩,(R u108 Z2165 108),Z3451⟩,⟨⟨(R Z268 u8 8),(R (R Z5689 u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1368,(R u45 Z2386 45),Z3680⟩,⟨⟨(R Z483 u12 12),Z6082,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u93 Z1532 93),(R u113 Z2613 113),(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R Z772 u80 80),Z6514,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u108 Z1852 108),(R u127 Z3038 127),Z5226⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5475,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,(R (R Z7487 u64 64) u80 80),Z1195,Z1195⟩,(R u108 (R u76 Z2275 76) 108),Z3500⟩,⟨⟨Z292,(R (R Z5757 u56 56) u120 120),Z292,Z292⟩,Z1407,(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨⟨Z531,Z6198,Z531,Z531⟩,(R u93 Z1590 93),(R u113 Z2719 113),Z5106⟩,⟨⟨Z929,(R Z6670 u64 64),Z929,Z929⟩,(R u34 Z1935 34),(R Z3181 u64 64),Z5266⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5555 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z7654,Z1254,Z1254⟩,(R u109 Z2315 109),Z3570⟩,⟨⟨(R u72 Z382 72),(R (R Z5864 u56 56) u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,(R (R Z1461 u84 84) u124 124),Z2522,Z3801⟩,⟨⟨Z564,(R Z6326 u80 80),Z564,Z564⟩,(R Z1653 u80 80),Z2787,Z5142⟩,⟨⟨(R Z988 u81 81),(R (R Z6792 u64 64) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z1983 39),(R u127 Z3293 127),(R (R Z5321 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5619,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1335,Z7789,Z1335,Z1335⟩,(R u45 Z2336 45),Z3618⟩,⟨⟨(R u1 Z408 1),Z5998,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1500,(R u113 Z2557 113),Z3873⟩,⟨⟨Z671,Z6430,Z671,Z671⟩,(R (R Z1814 u97 97) u103 103),(R u60 Z2959 60),(R (R Z5194 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z6877 u64 64),Z1119,Z1119⟩,(R u39 Z2035 39),Z3352,(R (R Z5364 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5371 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1132,(R Z7035 u64 64),Z1132,Z1132⟩,(R (R Z2077 u103 103) u120 120),Z3368⟩,⟨⟨(R u65 Z221 65),(R (R Z5639 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z7811 u64 64),Z1348,Z1348⟩,(R u109 Z2357 109),Z3637⟩,⟨⟨(R u65 Z447 65),Z6022,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1505 29),(R u49 Z2579 49),Z3878⟩,⟨⟨(R Z718 u80 80),Z6450,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u34 Z1821 34),Z2991,(R (R Z5202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1161,(R Z7453 u80 80),Z1161,Z1161⟩,Z2207,Z3460⟩,⟨⟨(R u72 Z277 72),(R (R Z5713 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1381,(R u109 Z2412 109),Z3710⟩,⟨⟨Z491,Z6114,Z491,Z491⟩,Z1552,(R (R Z2651 u20 20) u56 56),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨Z787,Z6586,Z787,Z787⟩,(R Z1867 u98 98),(R u60 Z3054 60),Z5240⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5492,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z7540,Z1201,Z1201⟩,(R (R u108 Z2289 108) u124 124),Z3527⟩,⟨⟨(R u39 Z315 39),(R (R Z5798 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1412,(R u108 Z2478 108),Z3763⟩,⟨⟨(R u76 Z539 76),Z6242,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u127 (R u93 Z1595 93) 127),(R Z2757 u56 56),Z5116⟩,⟨⟨(R Z934 u81 81),Z6682,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1948,(R Z3205 u125 125),(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5582 u56 56) u120 120),Z141,Z141⟩,⟨(R u93 Z1292 93),Z7702,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2322 109),Z3579⟩,⟨⟨(R u72 Z391 72),Z5947,(R u72 Z391 72),(R u72 Z391 72)⟩,(R u93 Z1484 93),(R u49 Z2527 49),Z3825⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6366,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u34 Z1723 34),(R (R Z2836 u103 103) u120 120),Z5158⟩,⟨⟨(R u93 Z1076 93),Z6836,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1994 39),Z3317,(R (R Z5340 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5388 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z7257,Z1143,Z1143⟩,(R u109 Z2122 109),Z3375⟩,⟨⟨(R u65 Z233 65),(R (R Z5659 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z7844,Z1354,Z1354⟩,(R u109 Z2361 109),Z3644⟩,⟨⟨Z465,Z6038,Z465,Z465⟩,(R u29 Z1509 29),(R u49 Z2590 49),Z5058⟩,⟨⟨Z724,Z6474,Z724,Z724⟩,Z1828,(R Z2996 u124 124),Z5210⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5447,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1175,(R Z7462 u80 80),Z1175,Z1175⟩,(R Z2214 u44 44),Z3471⟩,⟨⟨(R u72 Z285 72),Z5723,(R u72 Z285 72),(R u72 Z285 72)⟩,Z1388,Z2435,Z3719⟩,⟨⟨(R u76 Z499 76),Z6138,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u29 Z1564 29),(R (R Z2678 u84 84) u124 124),Z5090⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z6606,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,(R u45 (R u39 Z1886 39) 45),(R (R u60 (R Z3075 u44 44) 60) u64 64),Z5251⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5504 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z7544,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R u45 Z2302 45),Z3545⟩,⟨⟨(R u72 Z328 72),(R (R Z5807 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,(R u60 Z1420 60),(R u113 Z2506 113),Z3774⟩,⟨⟨(R u76 Z544 76),Z6270,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1627,Z2778,Z5127⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6694,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R Z1972 u98 98),(R u127 Z3242 127),(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5596,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1315,(R Z7726 u64 64),Z1315,Z1315⟩,Z2329,Z3594⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5966,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,(R u93 Z1489 93),(R u49 Z2531 49),Z3858⟩,⟨⟨Z618,Z6382,Z618,Z618⟩,(R u34 (R Z1737 u33 33) 34),(R u113 Z2927 113),(R (R Z5174 u56 56) u120 120)⟩,⟨⟨(R Z1091 u81 81),Z6854,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u39 Z1999 39),Z3323,(R (R Z5345 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5406 u20 20) u84 84),Z35,Z35⟩,⟨Z1147,(R (R Z7306 u64 64) u80 80),Z1147,Z1147⟩,Z2146,Z3417⟩,⟨⟨Z256,(R (R Z5676 u56 56) u120 120),Z256,Z256⟩,Z1358,(R u109 Z2365 109),Z3672⟩,⟨⟨Z477,Z6066,Z477,Z477⟩,(R u93 Z1529 93),(R u113 Z2604 113),Z5066⟩,⟨⟨Z748,(R Z6490 u64 64),Z748,Z748⟩,Z1837,(R u60 Z3008 60),Z5216⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5460 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R (R Z7478 u64 64) u80 80),Z1187,Z1187⟩,Z2235,Z3495⟩,⟨⟨(R u72 Z289 72),(R (R Z5739 u56 56) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1394,(R (R Z2458 u44 44) u64 64),Z3735⟩,⟨⟨Z524,Z6162,Z524,Z524⟩,(R u93 Z1581 93),Z2705,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨Z926,Z6658,Z926,Z926⟩,Z1924,(R u45 (R u29 Z3124 29) 45),Z5261⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5528 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1235 72),Z7599,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u45 Z2312 45),Z3563⟩,⟨⟨(R u72 Z334 72),(R (R Z5848 u56 56) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u76 Z1442 76),(R u113 Z2512 113),Z3797⟩,⟨⟨(R u76 Z548 76),Z6286,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1631 u64 64),(R Z2783 u120 120),Z5136⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6770,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R Z1976 u98 98),(R u127 (R Z3260 u125 125) 127),(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5606,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1327,Z7784,Z1327,Z1327⟩,(R u45 Z2333 45),Z3615⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z5982,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,(R u93 Z1494 93),(R u113 Z2552 113),Z3864⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6414,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1789 u33 33),(R Z2942 u125 125),(R (R Z5183 u56 56) u120 120)⟩,⟨⟨Z1111,(R Z6862 u64 64),Z1111,Z1111⟩,Z2030,Z3337,(R (R Z5356 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5431,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1154,(R Z7399 u80 80),Z1154,Z1154⟩,(R u108 Z2178 108),Z3452⟩,⟨⟨(R Z269 u8 8),Z5691,(R Z269 u8 8),(R Z269 u8 8)⟩,Z1369,(R u45 (R u39 Z2393 39) 45),Z3682⟩,⟨⟨(R Z485 u12 12),Z6086,(R Z485 u12 12),(R Z485 u12 12)⟩,(R u93 Z1533 93),(R u113 Z2614 113),(R (R Z5076 u20 20) u84 84)⟩,⟨⟨(R Z773 u80 80),Z6518,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u108 Z1853 108),(R u127 Z3042 127),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5477 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1196,Z7493,Z1196,Z1196⟩,(R u108 (R u76 Z2277 76) 108),Z3501⟩,⟨⟨Z293,(R (R Z5770 u56 56) u120 120),Z293,Z293⟩,Z1408,(R u108 Z2466 108),Z3758⟩,⟨⟨(R Z533 u12 12),Z6210,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u93 Z1591 93),(R u113 Z2720 113),Z5108⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6674,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R u34 Z1936 34),(R Z3182 u64 64),(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z7661,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2317 109),Z3572⟩,⟨⟨(R u72 Z383 72),Z5875,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u29 Z1468 29),(R u49 Z2523 49),Z3810⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z6330 u80 80),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R Z1655 u80 80),(R u39 Z2803 39),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨Z1042,Z6797,Z1042,Z1042⟩,(R u39 Z1984 39),(R u127 Z3294 127),(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z5621 u56 56) u120 120),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1342,(R Z7790 u64 64),Z1342,Z1342⟩,(R u45 Z2337 45),Z3619⟩,⟨⟨(R u1 Z414 1),Z6006,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 Z1501 29),Z2575,Z3874⟩,⟨⟨Z682,Z6434,Z682,Z682⟩,(R Z1815 u97 97),(R u60 Z2962 60),(R (R Z5196 u20 20) u84 84)⟩,⟨⟨Z1120,(R Z6900 u64 64),Z1120,Z1120⟩,Z2041,Z3353,(R (R Z5366 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5373 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,Z7087,Z1133,Z1133⟩,(R u45 Z2084 45),Z3370⟩,⟨⟨(R u65 Z226 65),Z5641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R Z7816 u64 64),Z1349,Z1349⟩,(R u109 Z2358 109),Z3639⟩,⟨⟨(R u65 Z452 65),(R Z6026 u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1506 29),(R u49 Z2587 49),Z3879⟩,⟨⟨(R Z719 u80 80),Z6458,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u34 Z1822 34),(R Z2993 u124 124),(R (R Z5203 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z5439 u56 56) u120 120),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1165,(R Z7455 u80 80),Z1165,Z1165⟩,Z2209,Z3462⟩,⟨⟨Z281,Z5718,Z281,Z281⟩,Z1383,(R u127 (R u109 Z2420 109) 127),Z3715⟩,⟨⟨(R u76 Z496 76),Z6118,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u29 Z1554 29),(R (R Z2675 u120 120) u124 124),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨Z793,Z6590,Z793,Z793⟩,Z1871,(R u60 Z3056 60),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5495 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z7541,Z1203,Z1203⟩,(R u45 Z2297 45),Z3531⟩,⟨⟨(R u39 Z316 39),Z5800,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1413,(R Z2485 u80 80),Z3764⟩,⟨⟨(R u76 Z541 76),Z6246,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1606,Z2768,Z5120⟩,⟨⟨Z936,Z6683,Z936,Z936⟩,Z1954,(R Z3207 u125 125),Z5283⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5587,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1293 93),Z7706,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2324 109),Z3585⟩,⟨⟨(R u72 Z392 72),Z5954,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u93 Z1485 93),(R u49 (R u34 Z2528 34) 49),Z3830⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6369,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u34 (R Z1734 u33 33) 34),Z2893,(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R u93 Z1077 93),Z6848,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1995 39),Z3318,(R (R Z5341 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,Z7259,Z1144,Z1144⟩,(R Z2133 u97 97),Z3382⟩,⟨⟨Z244,Z5661,Z244,Z244⟩,⟨Z1355,Z7846,Z1355,Z1355⟩,(R u109 Z2362 109),Z3647⟩,⟨⟨Z466,Z6046,Z466,Z466⟩,(R u29 Z1510 29),(R u49 Z2591 49),Z5060⟩,⟨⟨Z729,Z6478,Z729,Z729⟩,(R u34 Z1830 34),(R Z2998 u124 124),Z5211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5448,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1179,(R Z7465 u80 80),Z1179,Z1179⟩,(R u108 Z2223 108),Z3488⟩,⟨⟨(R u72 Z286 72),Z5732,(R u72 Z286 72),(R u72 Z286 72)⟩,Z1390,Z2444,Z3721⟩,⟨⟨(R u76 Z500 76),Z6146,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u29 Z1565 29),(R (R (R Z2679 u84 84) u120 120) u124 124),Z5091⟩,⟨⟨Z883,Z6610,Z883,Z883⟩,(R u109 Z1905 109),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5517 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z7545 u64 64),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,(R u45 Z2303 45),Z3546⟩,⟨⟨(R u72 Z329 72),(R (R Z5812 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,(R u60 Z1426 60),(R u113 Z2507 113),Z3793⟩,⟨⟨(R u76 Z545 76),Z6274,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1628 u64 64),Z2780,Z5129⟩,⟨⟨Z979,Z6755,Z979,Z979⟩,(R Z1973 u98 98),(R u127 Z3246 127),Z5301⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5601,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1321,Z7770,Z1321,Z1321⟩,(R u45 Z2330 45),Z3595⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5970 u80 80),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R u93 Z1490 93),(R u49 (R u34 Z2532 34) 49),Z3859⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1765,(R u113 Z2933 113),Z5176⟩,⟨⟨Z1095,(R Z6855 u64 64),Z1095,Z1095⟩,(R u39 Z2000 39),Z3328,(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z7312,Z1148,Z1148⟩,(R u34 Z2156 34),Z3422⟩,⟨⟨Z264,Z5678,Z264,Z264⟩,Z1359,(R u45 Z2383 45),Z3675⟩,⟨⟨Z478,Z6070,Z478,Z478⟩,(R u93 Z1530 93),(R u113 Z2605 113),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨Z750,Z6498,Z750,Z750⟩,(R u108 Z1849 108),(R u60 Z3009 60),(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5467,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1190,(R Z7481 u80 80),Z1190,Z1190⟩,(R u108 Z2270 108),Z3496⟩,⟨⟨Z290,Z5741,Z290,Z290⟩,Z1395,(R Z2459 u64 64),Z3738⟩,⟨⟨Z528,Z6182,Z528,Z528⟩,(R u93 Z1582 93),(R u113 Z2708 113),Z5100⟩,⟨⟨Z927,Z6662,Z927,Z927⟩,(R u34 Z1925 34),(R u45 (R u29 Z3125 29) 45),Z5262⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5535,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1241 72),Z7625,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u109 Z2313 109),Z3564⟩,⟨⟨(R Z352 u103 103),(R (R Z5853 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u76 Z1445 76),(R u113 Z2515 113),Z3799⟩,⟨⟨Z550,(R Z6298 u80 80),Z550,Z550⟩,(R Z1632 u64 64),(R Z2784 u120 120),Z5139⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6784 u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u39 Z1981 39),(R u127 (R Z3261 u125 125) 127),(R (R Z5316 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5613 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1329,Z7785,Z1329,Z1329⟩,(R u45 Z2334 45),Z3616⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z5986,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,(R u93 Z1496 93),(R u113 Z2553 113),Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1812 u97 97) u103 103),Z2946,(R (R Z5188 u56 56) u120 120)⟩,⟨⟨Z1114,(R Z6873 u64 64),Z1114,Z1114⟩,(R u39 Z2031 39),Z3339,(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,(R Z7403 u80 80),Z1155,Z1155⟩,(R Z2187 u98 98),Z3454⟩,⟨⟨(R Z270 u8 8),(R (R Z5694 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1370,(R u45 Z2395 45),Z3684⟩,⟨⟨(R u76 Z486 76),Z6090,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u93 Z1534 93),(R u113 Z2615 113),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R Z774 u80 80),Z6570,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u108 Z1861 108),(R u127 Z3043 127),Z5235⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5479,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,Z7504,Z1197,Z1197⟩,(R u108 (R u76 Z2281 76) 108),Z3503⟩,⟨⟨Z298,(R (R Z5775 u56 56) u120 120),Z298,Z298⟩,Z1409,(R u108 Z2467 108),Z3759⟩,⟨⟨(R Z534 u12 12),Z6214,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u127 (R u93 Z1592 93) 127),(R Z2731 u125 125),Z5109⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6677,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R u34 Z1937 34),Z3183,Z5275⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5568 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z7680,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2318 109),Z3574⟩,⟨⟨(R u72 Z385 72),Z5903,(R u72 Z385 72),(R u72 Z385 72)⟩,(R u29 Z1469 29),(R u49 Z2524 49),Z3811⟩,⟨⟨(R u76 Z599 76),(R Z6334 u80 80),(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1656 u80 80),(R (R Z2809 u56 56) u63 63),Z5146⟩,⟨⟨(R u29 Z1044 29),Z6798,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z1987 39),(R u127 Z3300 127),(R (R Z5325 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5623,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z7805,Z1344,Z1344⟩,(R u45 Z2338 45),Z3620⟩,⟨⟨(R u1 Z415 1),Z6010,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u29 Z1502 29),(R u49 Z2576 49),Z3875⟩,⟨⟨Z694,Z6438,Z694,Z694⟩,(R (R Z1817 u97 97) u103 103),Z2965,(R (R Z5197 u20 20) u84 84)⟩,⟨⟨Z1127,(R Z6937 u80 80),Z1127,Z1127⟩,(R u72 Z2069 72),Z3357,(R (R Z5367 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20723 ok20723)
