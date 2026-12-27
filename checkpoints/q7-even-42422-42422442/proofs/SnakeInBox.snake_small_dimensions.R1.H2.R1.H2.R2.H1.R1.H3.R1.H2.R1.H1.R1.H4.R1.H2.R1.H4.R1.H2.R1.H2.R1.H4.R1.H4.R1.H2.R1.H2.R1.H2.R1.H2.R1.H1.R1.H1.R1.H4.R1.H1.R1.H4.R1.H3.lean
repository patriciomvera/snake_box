import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s22326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810731499300257808) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 1130512367248523272) (lf 15637880997) (lf 15637880997)) (node (lf 6510223437) (lf 1153035863748902932) (lf 6510223437) (lf 6510223437)) (lf 7986913369)) (node (node (lf 79791760533807327459983364) (lf 7379409281792660979736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653869361651925158) (lf 1130537657895387172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 118760544075846) (lf 761939) (lf 761939)) (lf 3359007)) (node (node (lf 86321931657363) (lf 7527172387765978988572) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548473) (lf 1153003977105915912) (lf 1548473) (lf 1548473)) (node (lf 1153045214564942032) (lf 9003056033251550101540) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539297)) (node (node (lf 972861642219094152) (lf 14362001452) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107132035269) (lf 8781388846397831544844) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 9002983999846767853648) (lf 128108541542600) (lf 128108541542600)) (lf 89620667023388))) (node (node (node (lf 1597587) (lf 86864371630096) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 1130493675953225742) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 17181098006) (lf 1761367) (lf 1761367)) (lf 1711436585662906428)) (node (node (lf 11476770955) (lf 918817891967942680) (lf 11476770955) (lf 11476770955)) (node (lf 12416622745) (lf 1130537659237564472) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 135254426697816) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 47830836387863) (lf 963857187447603230) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026932878649893058) (lf 7674674271766769500168) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 9076734934150581715000) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 121506572181645) (lf 1135017065582231598) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758980235) (lf 114358739402766) (lf 13758980235) (lf 13758980235)) (node (lf 138554371817700) (lf 1153056759033544792) (lf 138554371817700) (lf 138554371817700)) (lf 900827138461597726))) (node (node (node (lf 13221568645) (lf 112155286683664) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 13153894427) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 107763145932836) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 112160656171146) (lf 9298077831044803428376) (lf 112160656171146) (lf 112160656171146)) (node (lf 1564827) (lf 1130538759688732742) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 7231871364596804927524) (lf 16980353181) (lf 16980353181)) (lf 3178821)) (node (node (lf 118208171532423) (lf 7896107270340352737310) (lf 118208171532423) (lf 118208171532423)) (node (lf 44535120453701) (lf 9002947931467330224136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7969885260326791331908) (lf 16443613413) (lf 16443613413)) (lf 3539327)) (node (node (lf 303139) (lf 8265060178308352278580) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 82473304375316) (lf 130305886871749) (lf 130305886871749)) (lf 7986913395) (lf 100066497314862))) (node (node (node (lf 2617434119) (lf 1008918473160097808) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 16846323828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 118759604551736) (lf 5973401625) (lf 5973401625)) (lf 3408145)) (node (node (lf 1224988445433233416) (lf 1008892084880769052) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072765) (lf 1130534364192292972) (lf 2072765) (lf 2072765)) (node (lf 53332555800657) (lf 7969876235535350530084) (lf 53332555800657) (lf 53332555800657)) (lf 3359063)) (node (node (lf 48929945329673) (lf 117653515911212) (lf 48929945329673) (lf 48929945329673)) (node (lf 57730333810761) (lf 90169349013516) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 1153052359644790852) (lf 16040927463) (lf 16040927463)) (lf 138546787147792)) (node (node (lf 10847144907794593103878) (lf 9298077857433082495048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966988999) (lf 8560027921910960783380) (lf 14966988999) (lf 14966988999)) (lf 138554908639412) (lf 1135017070347386952)))) (node (node (node (node (lf 1138821) (lf 10200743952) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 1130531058946473992) (lf 15637880969) (lf 15637880969)) (node (lf 53331750363153) (lf 1153040261795479572) (lf 53331750363153) (lf 53331750363153)) (lf 7986683961)) (node (node (lf 9740205143287027277828) (lf 8264852997332330070040) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515577) (lf 1130512369261789222) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 135253218738246) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490079)) (node (node (lf 99516339658901) (lf 7896125283639350624284) (lf 99516339658901) (lf 99516339658901)) (node (lf 565315) (lf 108860778528776) (lf 565315) (lf 565315)) (node (lf 843843) (lf 9076897052742051069988) (lf 843843) (lf 843843)) (lf 3342691)) (node (node (lf 972878684850651272) (lf 900818886352863278) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 128107668971721) (lf 7969930265536739541004) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 8781695128555888640080) (lf 15906726059) (lf 15906726059)) (lf 918823944650850332))) (node (node (node (lf 1409359877) (lf 918821190502694928) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1130504671472320532) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 7969732112650693017622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345131228)) (node (node (lf 13624500363) (lf 1134990677302951960) (lf 13624500363) (lf 13624500363)) (node (lf 499755) (lf 936856485035114564) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 135255500439656) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 84023517546404981246148614) (lf 918821190502826014) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1026932878448541828) (lf 7969876220142187741192) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 9002983986652628320312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391869)) (node (node (lf 990895282651873420) (lf 14362001454) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162629) (lf 135249460641806) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153055660595642472) (lf 1957999) (lf 1957999)) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 900818886352863248) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 13288824902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 127554355527716) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 17043571204103) (lf 8265105198911463276568) (lf 17043571204103) (lf 17043571204103)) (node (lf 2056371) (lf 1130533262801600592) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 8781397866791225835556) (lf 794719) (lf 794719)) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 7896125284738862252062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 48933703852103) (lf 1153040260990173192) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 7969930296323065118788) (lf 16443547813) (lf 16443547813)) (lf 89620801110032)) (node (node (lf 1351843) (lf 138550545711156) (lf 1351843) (lf 1351843)) (node (lf 130306155323533) (lf 90169885884436) (lf 130306155323533) (lf 130306155323533)) (lf 16577880275) (lf 123158389325870))) (node (node (node (lf 10134560903) (lf 16912449552) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 2097179) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 135252279214136) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 1204243) (lf 10469359644) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1130538762775740532) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 8560181053094384680996) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490135)) (node (node (lf 10330573028832560988168) (lf 12080021548) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135164195684672269221896) (lf 114358605185036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 8560226107782356140102) (lf 16577847527) (lf 16577847527)) (lf 83567380381720)) (node (node (lf 1035927981061849222) (lf 9298122893429356281928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730767) (lf 9002839851673342902292) (lf 16040730767) (lf 16040730767)) (lf 974935) (lf 1135019264605519939)))) (node (node (node (node (lf 1138823) (lf 85764859985936) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 140747891343368) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206733) (lf 90170020102166) (lf 15101206733) (lf 15101206733)) (lf 7047159865)) (node (node (lf 10268778629) (lf 918817891967926296) (lf 10268778629) (lf 10268778629)) (node (lf 3825639449) (lf 1130538757541249062) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 129756331606096) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 702645114753925252) (lf 123155772080156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1153030367398641702) (lf 1990885) (lf 1990885)) (lf 3441009)) (node (node (lf 1302683) (lf 1008905279020367918) (lf 1302683) (lf 1302683)) (node (lf 7969930299079227113608) (lf 8707836057283482812428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 1153051260938453072) (lf 1941613) (lf 1941613)) (lf 13087506460))) (node (node (node (lf 2483134469) (lf 98959536521232) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 1130504671606538262) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 7305658333195195957270) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640652382)) (node (node (lf 42334217707533) (lf 100065759117336) (lf 42334217707533) (lf 42334217707533)) (node (lf 11584834534455200006170) (lf 1044942876092203076) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369933) (lf 17181802604) (lf 8389369933) (lf 8389369933)) (lf 3424567)) (node (node (lf 118208171548823) (lf 1134993975837835294) (lf 118208171548823) (lf 118208171548823)) (node (lf 12027736550504384708614) (lf 7674737322161552801800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 1153049060304551992) (lf 7315693605) (lf 7315693605)) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 1135030259721961518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114947140) (lf 7305649321597894688782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976937) (lf 10939121708))) (node (node (node (lf 1105927) (lf 900819985864507408) (lf 1105927) (lf 1105927)) (node (lf 103916265447573) (lf 14496235547) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 108862791794726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 9961448974183116652550) (lf 86871887822876) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4094074925) (lf 1130531064315183192) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 7305739405685070168100) (lf 778271) (lf 778271)) (lf 3342663)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 48933166964745) (lf 1153051256106614792) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 9002947964452679057476) (lf 7047274567) (lf 7047274567)) (lf 109955995164688)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 108861583835156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679221) (lf 12214362166))) (node (node (node (lf 11208351879) (lf 702645107840745496) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 1130504672546062372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 118760409858116) (lf 123709622395033) (lf 123709622395033)) (lf 3277079)) (node (node (lf 14161191059) (lf 7527082315773431414812) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 1152999579059339272) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 9076689887159191650340) (lf 141302345490641) (lf 141302345490641)) (lf 3473755)) (node (node (lf 101715094462601) (lf 1008906378532012076) (lf 101715094462601) (lf 101715094462601)) (node (lf 110514274869385) (lf 130851279847436) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8707836089169320017990) (lf 16577781927) (lf 16577781927)) (lf 10201096216)) (node (node (lf 1368201) (lf 9298167931624653324364) (lf 1368201) (lf 1368201)) (node (lf 1071978771065159878) (lf 8560172037099036901396) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 135805189939383) (lf 15033172035)))) (node (node (node (node (lf 1204363) (lf 918820090991050768) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1130531059214909452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 118757322850326) (lf 1728595) (lf 1728595)) (lf 2056427)) (node (node (lf 900803497552822404) (lf 1134990677302935576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515703) (lf 1062950674377408539) (lf 1515703) (lf 1515703)) (node (lf 2056415) (lf 127557845188696) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 810733705035423876) (lf 86864505962526) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 97926681079912863791333380) (lf 17180983304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1153030368606601272) (lf 1990887) (lf 1990887)) (lf 3252619)) (node (node (lf 10478020865789331144716) (lf 1135007169977434158) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8560262142083443753096) (lf 90169483231246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 1153049062452035672) (lf 68726792233005) (lf 68726792233005)) (lf 89620801224734))) (node (node (node (lf 4630814725) (lf 123151745122320) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1130538756467507222) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 8707908120375079010326) (lf 135804653084887) (lf 135804653084887)) (lf 1720439936224313406)) (node (node (lf 112710479093893) (lf 9298059816646293913624) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548443) (lf 972886381565771846) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 135256305746036) (lf 16980386013) (lf 16980386013)) (lf 3473723)) (node (node (lf 100615985488019) (lf 7896026205547059920926) (lf 100615985488019) (lf 100615985488019)) (node (lf 15503909063) (lf 1153030365385375752) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 9076897063737167347768) (lf 15906709733) (lf 15906709733)) (lf 3408255)) (node (node (lf 999886538786652302) (lf 109963242962996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114897932) (lf 1153022669206519822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317522370640) (lf 112161125400620))) (node (node (node (lf 4764803079) (lf 963880277192015888) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 16846225512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 17181229094) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 9346855575561) (lf 810733698323677212) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 1130534363923857512) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 9002839860469435924516) (lf 1827031) (lf 1827031)) (lf 3375437)) (node (node (lf 48929945346069) (lf 98959536537644) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120437257) (lf 81373255860236) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1153040265016705092) (lf 7449927719) (lf 7449927719)) (lf 548880)) (node (node (lf 12148056197) (lf 8265105215404137693238) (lf 12148056197) (lf 12148056197)) (node (lf 8707854107422429315212) (lf 134150351650836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 138554908754148) (lf 13422362691))) (node (node (node (lf 13356032135) (lf 8264843990133075312664) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418967) (lf 1130522264732368932) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374549144) (lf 134153572876356) (lf 119311374549144) (lf 119311374549144)) (lf 3440925)) (node (node (lf 1220629) (lf 9297969746852769595420) (lf 1220629) (lf 1220629)) (node (lf 1564831) (lf 82472499068936) (lf 1564831) (lf 1564831)) (node (lf 141302345441489) (lf 8781623046772594769956) (lf 141302345441489) (lf 141302345441489)) (lf 3408225)) (node (node (lf 119307280490633) (lf 1135017065582231596) (lf 119307280490633) (lf 119307280490633)) (node (lf 128107668906183) (lf 6789140486433576091660) (lf 128107668906183) (lf 128107668906183)) (node (lf 860263) (lf 1153051260267364422) (lf 860263) (lf 860263)) (lf 734173611149213724)) (node (node (lf 15637733513) (lf 10402988040) (lf 15637733513) (lf 15637733513)) (node (lf 1071978771065127054) (lf 1153030366190682132) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1112522164304265398) (lf 702645106632753168))))) (node (node (node (node (node (lf 155653) (lf 819738698689216528) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 936833943771676680) (lf 1515657) (lf 1515657)) (node (lf 53331750395921) (lf 8560262109091584475156) (lf 53331750395921) (lf 53331750395921)) (lf 7986913337)) (node (node (lf 9740205138888510980100) (lf 7526983234382605828120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925142) (lf 1130538757407031332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 127556637229126) (lf 761931) (lf 761931)) (lf 3408159)) (node (node (lf 99516071190675) (lf 109961632350236) (lf 99516071190675) (lf 99516071190675)) (node (lf 2105533) (lf 91268592222216) (lf 2105533) (lf 2105533)) (node (lf 1153045214564909264) (lf 9076843009546522525732) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162467)) (node (node (lf 972878684850667668) (lf 15033172012) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128107668906181) (lf 9076536751577721241612) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 9076770976141740277840) (lf 7449976939) (lf 7449976939)) (lf 107212853067804))) (node (node (node (lf 7158066364012550996100) (lf 86864505847824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 1130531059349127182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254343) (lf 6125057705276382412822) (lf 65426915254343) (lf 65426915254343)) (lf 1711436585126035516)) (node (node (lf 13624254603) (lf 10200924184) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 1130538758749208632) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 17181638744) (lf 2056395) (lf 2056395)) (lf 3506477)) (node (node (lf 47832447000599) (lf 1008893184392396830) (lf 47832447000599) (lf 47832447000599)) (node (lf 918844288368394372) (lf 1153022668803866632) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 1153035866164822072) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 13690830894) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925323) (lf 118756785979406) (lf 1925323) (lf 1925323)) (node (lf 130307833233612) (lf 9003074085033454960744) (lf 130307833233612) (lf 130307833233612)) (lf 918821190502998046))) (node (node (node (lf 10000375941) (lf 376848) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 108862657576996) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 918820095354028164) (lf 117657945423896) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056383) (lf 972891879123910736) (lf 2056383) (lf 2056383)) (node (lf 1135030266232406172) (lf 7305658340891777351716) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3195205)) (node (node (lf 118209782210711) (lf 8265042151815214858270) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166964805) (lf 1153035862943596552) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 8560181070686570725444) (lf 15906676933) (lf 15906676933)) (lf 83567380201488)) (node (node (lf 319523) (lf 9298077846437966217268) (lf 319523) (lf 319523)) (node (lf 121510062301381) (lf 7674521155976508391444) (lf 121510062301381) (lf 121510062301381)) (lf 16577896691) (lf 112161125400622))) (node (node (node (lf 4764917767) (lf 1135019264605519888) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 16509747227) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 127555697705016) (lf 6510288969) (lf 6510288969)) (lf 3440913)) (node (node (lf 1225023080250851340) (lf 810733698323693596) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12685058205) (lf 140754334613612) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 8560172045895129923620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 48932092846101) (lf 123151745138732) (lf 48932092846101) (lf 48932092846101)) (node (lf 48933703852041) (lf 101164465455116) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1153055658179723332) (lf 16577798375) (lf 16577798375)) (lf 138551552344080)) (node (node (lf 10847144912192639614982) (lf 117661166649416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040730823) (lf 8560036929110215540756) (lf 16040730823) (lf 16040730823)) (lf 2023543) (lf 13690830915)))) (node (node (node (node (lf 1204357) (lf 1008889885857349648) (lf 1204357) (lf 1204357)) (node (lf 1044936279761125512) (lf 1130533257969762312) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436416017) (lf 8707908119275567382548) (lf 5436416017) (lf 5436416017)) (lf 7852597337)) (node (node (lf 10268778631) (lf 9297870665461944008728) (lf 10268778631) (lf 10268778631)) (node (lf 31339772813337) (lf 1130522264866586662) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 17181491270) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 99516071190661) (lf 8265060165114212745244) (lf 99516071190661) (lf 99516071190661)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1153056755543883812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 237595) (lf 918833285130780718) (lf 237595) (lf 237595)) (node (lf 119311039013001) (lf 8560226075896518934540) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 9076843033735778336848) (lf 16040943819) (lf 16040943819)) (lf 918820090991370268))) (node (node (node (lf 2483101701) (lf 10603446288) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1130537656821645332) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 8560027923010472411158) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 1130517868833275972) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 17181769832) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 87421443301523) (lf 10603577374) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 8560172030501967134728) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9076770962947600744504) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 15033172014) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388872717) (lf 17181032462) (lf 44535388872717) (lf 44535388872717)) (node (lf 909419) (lf 1153056760107286632) (lf 909419) (lf 909419)) (lf 1008895937332641822))) (node (node (node (lf 13221666949) (lf 918833285130780688) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 16845946950) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 134151425392676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3416479)) (node (node (lf 25840603766799) (lf 9298167903037351002136) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056363) (lf 1130537660848177232) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 9002758795676143108132) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 7896026205551489900690) (lf 9298077834343338311710) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729796874311) (lf 8707908112678497615880) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8560226106682844512324) (lf 15369543845) (lf 15369543845)) (lf 107212987154448)) (node (node (lf 1368227) (lf 8265105214304626065460) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 91269397528596) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243) (lf 12080144436))) (node (node (node (lf 11208302727) (lf 1135030259721961488) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 2097307) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 17181376568) (lf 123709622509769) (lf 123709622509769)) (lf 3277077)) (node (node (lf 1543675923) (lf 963856087935991836) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 140754334679156) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 8707755005684329529380) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359067)) (node (node (lf 84122774184073) (lf 1008905279020367916) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455614661) (lf 118756651761676) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 8707800060372300988486) (lf 16040911047) (lf 16040911047)) (lf 900803493190197272)) (node (node (lf 1368229) (lf 117661435084876) (lf 1368229) (lf 1368229)) (node (lf 13624729743) (lf 7305793440084505690132) (lf 13624729743) (lf 13624729743)) (lf 974903) (lf 1135019269370642508)))) (node (node (node (node (lf 1204359) (lf 85764994203664) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9395462156) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 101165136543766) (lf 15101206729) (lf 15101206729)) (lf 1693418338862694456)) (node (node (lf 110511187370117) (lf 10200907800) (lf 110511187370117) (lf 110511187370117)) (node (lf 1405154423445291032) (lf 1130511270958104632) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 130855843250256) (lf 1810587) (lf 1810587)) (lf 3162407)) (node (node (lf 810733705035423890) (lf 138548935098396) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1153035864956862502) (lf 1876163) (lf 1876163)) (lf 3457393)) (node (node (lf 1269907) (lf 12214255662) (lf 1269907) (lf 1269907)) (node (lf 8560226109437932765320) (lf 1153052355886694412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501005) (lf 8707908156658962727000) (lf 8389501005) (lf 8389501005)) (lf 963877533110681628))) (node (node (node (lf 4630618117) (lf 109955994976272) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 1130512368188047382) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 7674674279463350894614) (lf 119311441748167) (lf 119311441748167)) (lf 210014640652350)) (node (node (lf 24740957888517) (lf 8264961083723387158552) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564861) (lf 1130531062973005892) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 134156391448686) (lf 6241755165) (lf 6241755165)) (lf 3277113)) (node (node (lf 100615582834823) (lf 98966650126366) (lf 100615582834823) (lf 100615582834823)) (node (lf 14430052551) (lf 7969885227341442498568) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 9003074058645175894072) (lf 7852564549) (lf 7852564549)) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 7379517383576880857140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344237589254090412032012) (lf 7969732108252646506510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449944145) (lf 13086605356))) (node (node (node (lf 1006706695) (lf 12214255632) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025301) (lf 14496784472) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 114360350015526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 10671480971) (lf 7895918118056491204636) (lf 10671480971) (lf 10671480971)) (node (lf 4094074909) (lf 1130537661385048152) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 7969822192339821985828) (lf 15101321431) (lf 15101321431)) (lf 3408201)) (node (node (lf 1253401) (lf 8265105202209998159902) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 1153052355618258952) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1153035866970128452) (lf 7047274535) (lf 7047274535)) (lf 109964249595920)) (node (node (lf 10773348923200854310916) (lf 7896125297933001785398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8117504253868195217548) (lf 118757188632596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566517) (lf 918844280247222307))) (node (node (node (lf 13355835527) (lf 6641530511643681980440) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 1130511269615927332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 127556503011396) (lf 123159866687688) (lf 123159866687688)) (lf 3424537)) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 81372987424776) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 1153030367264423972) (lf 123709890961617) (lf 123709890961617)) (lf 3539291)) (node (node (lf 119307280507017) (lf 918844280247222316) (lf 119307280507017) (lf 119307280507017)) (node (lf 119311039013063) (lf 135249326424076) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 1153040265150922822) (lf 15503777959) (lf 15503777959)) (lf 13087473688)) (node (node (lf 1908903) (lf 123159664394326) (lf 1908903) (lf 1908903)) (node (lf 999913480043151502) (lf 7969885233938512265236) (lf 999913480043151502) (lf 999913480043151502)) (lf 135805928259798) (lf 15033983072)))) (node (node (node (node (lf 1335435) (lf 10469212176) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 1130533258238197772) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309215443) (lf 127553416003606) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 1138699) (lf 810731499300438040) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 1130533261190987832) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 129756868477016) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 1237015) (lf 900806791724892190) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 1153011673687425032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 7969930289725995352120) (lf 1892547) (lf 1892547)) (lf 3375481)) (node (node (lf 10478164998020038606868) (lf 918844280247222318) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663051) (lf 91268994875406) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 9003074076237361938520) (lf 139104127639757) (lf 139104127639757)) (lf 89620801241118))) (node (node (node (lf 9463472261) (lf 138546786959376) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 11141341222) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 1153049058022850582) (lf 122610110881943) (lf 122610110881943)) (lf 17249050849)) (node (node (lf 85771370446980) (lf 112160387203096) (lf 85771370446980) (lf 85771370446980)) (node (lf 2056381) (lf 1044943975603830854) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 17181868148) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 118208171532435) (lf 8264961087021922041886) (lf 118208171532435) (lf 118208171532435)) (node (lf 14430036103) (lf 7969930263337716285448) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 1153055657374416952) (lf 16443580645) (lf 16443580645)) (lf 3441023)) (node (node (lf 999903581552459926) (lf 9298059832039456702516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912724082885) (lf 8707836058382994440206) (lf 114912724082885) (lf 114912724082885)) (lf 202317522337872) (lf 112163272884268))) (node (node (node (lf 1543626759) (lf 1008916274136809488) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 15838961772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 107764488110136) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 44531361898509) (lf 918820090991181852) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107741) (lf 1130537662458789992) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 9076626836764408348708) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 31337759301641) (lf 100059182383148) (lf 31337759301641) (lf 31337759301641)) (node (lf 57730333745221) (lf 8559955859918876213260) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 8707908145663846449220) (lf 7986798663) (lf 7986798663)) (lf 1597456)) (node (node (lf 1026919682161262724) (lf 112163608428616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898083468) (lf 135249863294996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513980596) (lf 13423370312))) (node (node (node (lf 1122313) (lf 9297861658262689251352) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 1044925283906158628) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 135253084520516) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473693)) (node (node (lf 29139004497941) (lf 100066027552796) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (node (lf 9445746397716005191888) (lf 9002983975657512042532) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473761)) (node (node (lf 119309428007061) (lf 13690830892) (lf 119309428007061) (lf 119309428007061)) (node (lf 119310502125705) (lf 7305649320498383061004) (lf 119310502125705) (lf 119310502125705)) (node (lf 860233) (lf 1153055658313941062) (lf 860233) (lf 860233)) (lf 711654507528044572)) (node (node (lf 1515685) (lf 1130494775062216712) (lf 1515685) (lf 1515685)) (node (lf 1071978770662473870) (lf 7969930269934786052116) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 135805122822326) (lf 711652306021711888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900803493189845008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 1130517864806744072) (lf 1908921) (lf 1908921)) (node (lf 5436448785) (lf 8707836061681529323540) (lf 5436448785) (lf 5436448785)) (lf 7986815065)) (node (node (lf 9740205143286557491204) (lf 86871619387416) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076626847213796245654) (lf 1130504672680280102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 130855172161606) (lf 778315) (lf 778315)) (lf 3440927)) (node (node (lf 99516339626131) (lf 7896107269240841109532) (lf 99516339626131) (lf 99516339626131)) (node (lf 2105529) (lf 101164197019656) (lf 2105529) (lf 2105529)) (node (lf 1153045214430691536) (lf 9076861023945032040484) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195235)) (node (node (lf 7969822186296669536392) (lf 1008923970718318636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 119310502109321) (lf 8707691942095406694412) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 1153040265822011472) (lf 16040960235) (lf 16040960235)) (lf 900805692213452828))) (node (node (node (lf 1089541) (lf 810734797835190288) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 1130493676355878932) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106488855) (lf 6789140491931134230550) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719085)) (node (node (lf 11476787339) (lf 963853888912736280) (lf 11476787339) (lf 11476787339)) (node (lf 1515673) (lf 891820488761327684) (lf 1515673) (lf 1515673)) (node (lf 1663131) (lf 129757942218856) (lf 1663131) (lf 1663131)) (lf 3359023)) (node (node (lf 47832447049751) (lf 1134993975837818910) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412634141899923931268) (lf 7305793433487435923464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8560262128882793775160) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 963882476215304238) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663115) (lf 127552879132686) (lf 1663115) (lf 1663115)) (node (lf 138554371817676) (lf 1153051262549065832) (lf 138554371817676) (lf 138554371817676)) (lf 918841536971112478))) (node (node (node (lf 11074117765) (lf 123151745138704) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 16845930564) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 114360215797796) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 112160656171140) (lf 123155503644696) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466539) (lf 1044949473161969744) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 7969741127546529169444) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 118209782145159) (lf 9298059819944828796958) (lf 118209782145159) (lf 118209782145159)) (node (lf 57729259987013) (lf 8560262102494514708488) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8707755023276515573828) (lf 15906676901) (lf 15906676901)) (lf 85766403489808)) (node (node (lf 352291) (lf 117659824472116) (lf 352291) (lf 352291)) (node (lf 130306155323589) (lf 8559964871516177481748) (lf 130306155323589) (lf 130306155323589)) (lf 16443662547) (lf 548910))) (node (node (node (lf 4765048839) (lf 14362001424) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 16510050422) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 130854232637496) (lf 53332287234073) (lf 53332287234073)) (lf 3457297)) (node (node (lf 1225023080250851336) (lf 819740897712652316) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980091061) (lf 1130537662861443182) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 1153029267752779812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599)) (node (node (lf 48932092846089) (lf 138546786975788) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729796874249) (lf 107761535320076) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153056757691367492) (lf 15638257863) (lf 15638257863)) (lf 702645109250031640)) (node (node (lf 12282290311) (lf 123158724870216) (lf 12282290311) (lf 12282290311)) (node (lf 14027382927) (lf 7674674278363839266836) (lf 14027382927) (lf 14027382927)) (lf 974963) (lf 13691805772)))) (node (node (node (node (lf 1335429) (lf 1134990677302771728) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1130537656016338952) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 9003056024455457079316) (lf 6510223377) (lf 6510223377)) (lf 7852597305)) (node (node (lf 110511187370119) (lf 83565971079192) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825655861) (lf 1130531060959739942) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 118761215164496) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 99516339626117) (lf 9298077833243826683932) (lf 99516339626117) (lf 99516339626117)) (node (lf 614467) (lf 118756383326216) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1153022670817132582) (lf 1892581) (lf 1892581)) (lf 3375473)) (node (node (lf 253979) (lf 12080021550) (lf 253979) (lf 253979)) (node (lf 128107668906121) (lf 8781587004781436207116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1153049061915164752) (lf 16040943787) (lf 16040943787)) (lf 918841536836894748))) (node (node (node (lf 4630585349) (lf 1134993975837704208) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1130538756333289492) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 8781388851895389683734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513899808129212)) (node (node (lf 24740957921293) (lf 8264952076524132401176) (lf 24740957921293) (lf 24740957921293)) (node (lf 516139) (lf 972885282054144068) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 134156257230956) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 118207768879251) (lf 963857187447619614) (lf 118207768879251) (lf 118207768879251)) (node (lf 12027736542807803314182) (lf 8707745983091911983112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 9003056044246666379320) (lf 7047258181) (lf 7047258181)) (lf 3441021)) (node (node (lf 1302559) (lf 16912449582) (lf 1302559) (lf 1302559)) (node (lf 59928820162573) (lf 6125057700878335901710) (lf 59928820162573) (lf 59928820162573)) (node (lf 909359) (lf 1153052362329145452) (lf 909359) (lf 909359)) (lf 1008913529518686238))) (node (node (node (lf 13221798021) (lf 12080021520) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 13959913552) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 135250937036836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251)) (node (node (lf 25840603750411) (lf 711654505984540700) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056347) (lf 140751448268880) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 9076545771971115532324) (lf 778327) (lf 778327)) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 117658348077086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120453641) (lf 1153049057083326472) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 8707800059272789360708) (lf 1892455) (lf 1892455)) (lf 13086588944)) (node (node (lf 1400995) (lf 109963377180726) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 101165002326036) (lf 121509793800333) (lf 121509793800333)) (lf 16309182643) (lf 1008913530995081268))) (node (node (node (lf 13355786375) (lf 5829873772398985314328) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 2097403) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509721) (lf 108864805060676) (lf 123709622509721) (lf 123709622509721)) (lf 3162391)) (node (node (lf 10134659219) (lf 1008892084880785436) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 7674476113383164837896) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 8781541981979301953572) (lf 123710025179345) (lf 123710025179345)) (lf 3391835)) (node (node (lf 101715094462613) (lf 1135006070465789996) (lf 101715094462613) (lf 101715094462613)) (node (lf 119310502125765) (lf 127552744914956) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1153035867104346182) (lf 16040911015) (lf 16040911015)) (lf 900827138058944536)) (node (node (lf 12416508069) (lf 138552156323916) (lf 12416508069) (lf 12416508069)) (node (lf 14966907023) (lf 7674728321559367811092) (lf 14966907023) (lf 14966907023)) (lf 7986667575) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 810733698323546128) (lf 1335431) (lf 1335431)) (node (lf 11068316684945203691532) (lf 10403020812) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085556937) (lf 108861718052886) (lf 123709085556937) (lf 123709085556937)) (lf 2072827)) (node (node (lf 13490004101) (lf 963853888912719896) (lf 13490004101) (lf 13490004101)) (node (lf 12416639157) (lf 1130522266074546232) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 135253889826896) (lf 1827027) (lf 1827027)) (lf 3211559)) (node (node (lf 810731505810817156) (lf 8265105201110486532124) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1663171) (lf 134149546344456) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1153049059096592422) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 1269899) (lf 963870381587218478) (lf 1269899) (lf 1269899)) (node (lf 8560262138234951729288) (lf 82472901722126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389500973) (lf 9003056061838852423768) (lf 8389500973) (lf 8389500973)) (lf 1134996726765027356))) (node (node (node (lf 2483200005) (lf 112155286667280) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 1130531059885998102) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 1153035863883120662) (lf 119311441748119) (lf 119311441748119)) (lf 210014640521278)) (node (node (lf 42334217805837) (lf 109961363914776) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548467) (lf 1130533261996294212) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 135255903092846) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 118207768879239) (lf 8264952079822667284510) (lf 118207768879239) (lf 118207768879239)) (node (lf 13490512007) (lf 8560181037701221892104) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1153051259327840312) (lf 7852564517) (lf 7852564517)) (lf 3359103)) (node (node (lf 105014031999119) (lf 8264961099116549947444) (lf 105014031999119) (lf 105014031999119)) (node (lf 100344827885064449117683724) (lf 8560027918612425900046) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726417) (lf 98966985670700))) (node (node (node (lf 1543577607) (lf 918844280247222288) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 16846094424) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 130853024677926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 10671480967) (lf 8264852999531353325596) (lf 10671480967) (lf 10671480967)) (node (lf 8389107765) (lf 1130538760896692312) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 8560118002699601379364) (lf 1843423) (lf 1843423)) (lf 3424585)) (node (node (lf 13745439023113) (lf 9298122870339612098590) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933703852101) (lf 1153055654153191432) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 8560262135479863541828) (lf 7986864231) (lf 7986864231)) (lf 112163272884240)) (node (node (lf 10773348927598900822020) (lf 123157516910646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707800064226900869260) (lf 127553281785876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852564533) (lf 918844280247222339))) (node (node (node (lf 11208417415) (lf 7526974227183351070744) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 891802896575283236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 129755526299716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375389)) (node (node (lf 14161207443) (lf 7896017197248293535772) (lf 14161207443) (lf 14161207443)) (node (lf 516127) (lf 7674512142180183867400) (lf 516127) (lf 516127)) (node (lf 141302345474265) (lf 8560262117887677497380) (lf 141302345474265) (lf 141302345474265)) (lf 3318163)) (node (node (lf 119309428007063) (lf 13422362668) (lf 119309428007063) (lf 119309428007063)) (node (lf 128107132035271) (lf 17181016076) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 8707908146763358076998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963853888912908312)) (node (node (lf 12416508041) (lf 138552827412566) (lf 12416508041) (lf 12416508041)) (node (lf 1071971074081079438) (lf 8560181044298291658772) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 135805928259766) (lf 16912769148)))) (node (node (node (node (lf 1597579) (lf 1008892084880637968) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856010252) (lf 10403037198) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134419) (lf 129752439291926) (lf 14430134419) (lf 14430134419)) (lf 1711436585663037532)) (node (node (lf 1006739467) (lf 819738698689396760) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 1071957873766367259) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 130856380121176) (lf 1728715) (lf 1728715)) (lf 3375405)) (node (node (lf 17044108140563) (lf 918821190502809630) (lf 17044108140563) (lf 17044108140563)) (node (lf 11953940561512599404548) (lf 7305658325498614562824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 8560226100085774745656) (lf 1892515) (lf 1892515)) (lf 3408249)) (node (node (lf 10478164998020038606860) (lf 13422362670) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1679563) (lf 101164599672846) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 9076897081329353392216) (lf 139104127590605) (lf 139104127590605)) (lf 810734798842003486))) (node (node (node (lf 10000343173) (lf 98959536537616) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579221) (lf 12348489755) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 91270471270436) (lf 135804250415303) (lf 135804250415303)) (lf 17249042656)) (node (node (lf 918820095354028164) (lf 7896125281440327368728) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564851) (lf 1130531063107223622) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 17181884534) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 118209782145171) (lf 7527172388865490616350) (lf 118209782145171) (lf 118209782145171)) (node (lf 8486466154191170060422) (lf 8560226073697495678984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1153056756886061112) (lf 15638241477) (lf 15638241477)) (lf 3473791)) (node (node (lf 999903581552459918) (lf 112162266251316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 130306155323595) (lf 1153040261392826382) (lf 130306155323595) (lf 130306155323595)) (lf 202317388120144) (lf 548908))) (node (node (node (lf 2617368583) (lf 1135017065582231568) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 16846258284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 108863999754296) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 44531361898505) (lf 10469343260) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548469) (lf 1130538761970434152) (lf 1548469) (lf 1548469)) (node (lf 1826975) (lf 1153022670682914852) (lf 1826975) (lf 1826975)) (lf 3457357)) (node (node (lf 48929945346057) (lf 112155286683692) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 8707529812508821061644) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1153049061109858372) (lf 7986798631) (lf 7986798631)) (lf 123156241842192)) (node (node (lf 1368103) (lf 7896125307828606435400) (lf 1368103) (lf 1368103)) (node (lf 14027415751) (lf 17181081620) (lf 14027415751) (lf 14027415751)) (lf 138554908754100) (lf 963880284506996808))) (node (node (node (lf 40133852274697) (lf 711652306961285144) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968320663) (lf 1130531060825522212) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866572952) (lf 17181474884) (lf 123159866572952) (lf 123159866572952)) (lf 3490077)) (node (node (lf 29139004465157) (lf 7896026204447548293148) (lf 29139004465157) (lf 29139004465157)) (node (lf 17248542905) (lf 7305586267904576503816) (lf 17248542905) (lf 17248542905)) (node (lf 1013431976714764496) (lf 9076770951952484466724) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 119309428007049) (lf 963882476215304236) (lf 119309428007049) (lf 119309428007049)) (node (lf 128106595147913) (lf 7969732107153134878732) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8560262142076933308496) (lf 15638257865) (lf 15638257865)) (lf 878288799225069596)) (node (node (lf 1351817) (lf 1130504670667014152) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 8560226080294565445652) (lf 1712209) (lf 1712209)) (lf 1112522164304265398) (lf 83565836697616))))) (node (node (node (node (node (lf 1106053) (lf 918817891967762448) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 1130522262853320712) (lf 1908873) (lf 1908873)) (node (lf 6510223433) (lf 9002983966861419020308) (lf 6510223433) (lf 6510223433)) (lf 7986815033)) (node (node (lf 9740205143287027277830) (lf 7895918115857467949080) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9076653869361651826838) (lf 1130511269750145062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 134153707094086) (lf 778267) (lf 778267)) (lf 3473695)) (node (node (lf 86321931657349) (lf 112160655638556) (lf 86321931657349) (lf 86321931657349)) (node (lf 140750240579768) (lf 107761266884616) (lf 140750240579768) (lf 140750240579768)) (node (lf 843877) (lf 9076870031144286797860) (lf 843877) (lf 843877)) (lf 3309923)) (node (node (lf 972878684850667656) (lf 1135030259721961516) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128106595131529) (lf 7674728317161321299980) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707908152260916215888) (lf 15906726091) (lf 15906726091)) (lf 900827138327379996))) (node (node (node (lf 872488965) (lf 900806791724777488) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1130494775867523092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426780905495) (lf 7305649325995941199894) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719069)) (node (node (lf 13624270987) (lf 1008889885857529880) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 1130512371275055172) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 134155988795496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408175)) (node (node (lf 84022336846697872777953286) (lf 900806791724908574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026930679425286276) (lf 7674728314962298044424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 8707836081472738623544) (lf 1990819) (lf 1990819)) (lf 3375485)) (node (node (lf 990895282651873428) (lf 1135019264605519918) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1679437) (lf 129751902421006) (lf 1679437) (lf 1679437)) (node (lf 138554371768524) (lf 9076897090125446414440) (lf 138554371768524) (lf 138554371768524)) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 138546786975760) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 13288128539) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 118758262374436) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 1171471) (lf 138548666662936) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 1130531063778312272) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 8560036937906308562980) (lf 6510338135) (lf 6510338135)) (lf 3293509)) (node (node (lf 6715326495144419672198) (lf 112160789856286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 40136939708425) (lf 8707836055084459556872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1153030369411907652) (lf 16443547845) (lf 16443547845)) (lf 107212852920336)) (node (node (lf 417827) (lf 123157382692916) (lf 417827) (lf 417827)) (node (lf 114912724033677) (lf 1153003977911222292) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515) (lf 123156241842222))) (node (node (node (lf 9597689991) (lf 15033171984) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 16846340214) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 134152767569976) (lf 6510288921) (lf 6510288921)) (lf 3490065)) (node (node (lf 1225023080250834952) (lf 918820090991198236) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16980091037) (lf 1130538762373087342) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 7969885242734605287460) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473751)) (node (node (lf 10330573028832560988180) (lf 918833285130780716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57730333745161) (lf 108861046964236) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 7969930297422576746566) (lf 15638257831) (lf 15638257831)) (lf 711652308504789016)) (node (node (lf 15503646887) (lf 138551887888456) (lf 15503646887) (lf 15503646887)) (node (lf 14966988943) (lf 8560117993903508357140) (lf 14966988943) (lf 14966988943)) (lf 974951) (lf 963882483530252364)))) (node (node (node (node (lf 1597573) (lf 711654505045000208) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 1130538755527983112) (lf 3154485291) (lf 3154485291)) (node (lf 14027432137) (lf 1153049057888632852) (lf 14027432137) (lf 14027432137)) (lf 7852466233)) (node (node (lf 13490004103) (lf 810731499300421656) (lf 13490004103) (lf 13490004103)) (node (lf 3825655833) (lf 1130537658029604902) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 127557308317776) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 680003) (lf 127552476479496) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1153029267886997542) (lf 1925349) (lf 1925349)) (lf 3408241)) (node (node (lf 1286299) (lf 963869282075574318) (lf 1286299) (lf 1286299)) (node (lf 8560262142083443769540) (lf 1153035863212032012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 9003074071839315427408) (lf 15772246187) (lf 15772246187)) (lf 10469531676))) (node (node (node (lf 1409392645) (lf 3087368208) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 1130494776001740822) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 9076536757075279380502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9335178535360133824700)) (node (node (lf 42333143965709) (lf 9297969744653746339864) (lf 42333143965709) (lf 42333143965709)) (node (lf 417835) (lf 1130522266879852612) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 135255768875116) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 100615985504407) (lf 1008893184392413214) (lf 100615985504407) (lf 100615985504407)) (node (lf 98531217821732469624815622) (lf 1153029265873731592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 9076843020541638803512) (lf 7047258149) (lf 7047258149)) (lf 3473789)) (node (node (lf 10551816850382935736334) (lf 1008923970718318638) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928551661581) (lf 6789140487533087719438) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935654) (lf 1153056760912593012) (lf 16040935654) (lf 16040935654)) (lf 1134993975838007326))) (node (node (node (lf 7231862348606289805445) (lf 1008905279020367888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573461) (lf 16846028880) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 17181212708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 9961376916589078724614) (lf 7526983236581629083676) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9224227824150015983770) (lf 1044953871208480856) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 7231952429390097743908) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 7896026205551489900678) (lf 123155906297886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57730333745223) (lf 9003074032256896827400) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 8781587035567761784900) (lf 7449944167) (lf 7449944167)) (lf 13086605328)) (node (node (lf 1466531) (lf 7896107283534492270646) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 107762072190996) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 900819991971561526))) (node (node (node (lf 10134610055) (lf 702645107706527768) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 1130494776941264932) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 114362363281476) (lf 119311441666201) (lf 119311441666201)) (lf 3211543)) (node (node (lf 12013707411) (lf 1134992876326207516) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 8707493781512778776584) (lf 516151) (lf 516151)) (node (lf 141302345490649) (lf 9002902910864219226148) (lf 141302345490649) (lf 141302345490649)) (lf 3440987)) (node (node (lf 119307280507029) (lf 12214255660) (lf 119307280507029) (lf 119307280507029)) (node (lf 128106595147973) (lf 129751768203276) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 8560262136579375169606) (lf 16577781959) (lf 16577781959)) (lf 918841536568459288)) (node (node (lf 1515687) (lf 8265105227498765598796) (lf 1515687) (lf 1515687)) (node (lf 16040648847) (lf 7969876226739257507860) (lf 16040648847) (lf 16040648847)) (lf 7986667575) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 900805692213133328) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059428) (lf 828739301008433164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123159329734856) (lf 114359276273686) (lf 123159329734856) (lf 123159329734856)) (lf 2056435)) (node (node (lf 13490135177) (lf 1008889885857513496) (lf 13490135177) (lf 13490135177)) (node (lf 101717107974297) (lf 1130531062167699512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 17181573200) (lf 1827019) (lf 1827019)) (lf 3260711)) (node (node (lf 810733704834072708) (lf 9298167905236374257692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1728707) (lf 135249057988616) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1153029269094957112) (lf 1925351) (lf 1925351)) (lf 3506545)) (node (node (lf 1286173) (lf 1008906378532012078) (lf 1286173) (lf 1286173)) (node (lf 8560262142083443769480) (lf 1153003977508569102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 9076843038133824847960) (lf 7315497005) (lf 7315497005)) (lf 1134992876326379548))) (node (node (node (lf 4630683653) (lf 360464) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 1130537656955863062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1153040261929697302) (lf 122610110881991) (lf 122610110881991)) (lf 210014103650366)) (node (node (lf 112710479093899) (lf 7896107267041817853976) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548459) (lf 1130538759554515012) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 17181818990) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 118209782161559) (lf 100066161770526) (lf 118209782161559) (lf 118209782161559)) (node (lf 118210990497927) (lf 8707754990291166740488) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 1153052358839484472) (lf 6778560549) (lf 6778560549)) (lf 3383707)) (node (node (lf 855771350710796430) (lf 7527172400960118521908) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939109294114947084) (lf 1153011674090078222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522370664) (lf 109964249595948))) (node (node (node (lf 2617319431) (lf 13422362640) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 15570526312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 135251071254566) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 86871016292486) (lf 85764994334748) (lf 86871016292486) (lf 86871016292486)) (node (lf 4094009373) (lf 1130533264412213352) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 8707691955289546227748) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 31337759301653) (lf 9298167906335885885470) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729796874309) (lf 1153056753664835592) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 8707836088069808390212) (lf 7449927751) (lf 7449927751)) (lf 1335312)) (node (node (lf 88255274414894044026257412) (lf 138550679928886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854109071898132620) (lf 129752305074196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 918844288233209928))) (node (node (node (lf 13355901063) (lf 85772107743256) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 1130512369127571492) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687640) (lf 130855037943876) (lf 123159866687640) (lf 123159866687640)) (lf 3391773)) (node (node (lf 14161436819) (lf 8264952078723155656732) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 1153002877594271752) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 8707836070477622345764) (lf 141302345474257) (lf 141302345474257)) (lf 3375457)) (node (node (lf 101715094446217) (lf 1008916274136809516) (lf 101715094446217) (lf 101715094446217)) (node (lf 114912455614601) (lf 6125057699778824273932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1153049061244076102) (lf 1908841) (lf 1908841)) (lf 1134990677303123992)) (node (node (lf 15637880999) (lf 138553498501216) (lf 15637880999) (lf 15637880999)) (node (lf 1071978771065159822) (lf 9002902902068126203924) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 135805928128694) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 1134992876326060048) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 16845488142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 135249997512726) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1711436585663037500)) (node (node (lf 9597722763) (lf 900803493190025240) (lf 9597722763) (lf 9597722763)) (node (lf 1515701) (lf 1130534360702631992) (lf 1515701) (lf 1515701)) (node (lf 2056403) (lf 134154915053656) (lf 2056403) (lf 2056403)) (lf 3391789)) (node (node (lf 30238650343447) (lf 10603560990) (lf 30238650343447) (lf 30238650343447)) (node (lf 112713432342661) (lf 1153012773199069192) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 8707800052675719594040) (lf 1990891) (lf 1990891)) (lf 3424633)) (node (node (lf 85837127663780156267462668) (lf 963880277192015918) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15772262603) (lf 108861181181966) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 1153055659521900632) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 900806791725080606))) (node (node (node (lf 11074084997) (lf 100059182383120) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 16845832248) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 101166076067876) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 112159649513604) (lf 8265060162915189489688) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564843) (lf 1130537660177088582) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 6789149506826970382372) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 100615985488007) (lf 109961766567966) (lf 100615985488007) (lf 100615985488007)) (node (lf 1646665) (lf 8707800026287440527368) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7674737355146901635140) (lf 15638241445) (lf 15638241445)) (lf 3506559)) (node (node (lf 8191210140077751713934) (lf 7896125296833490157620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724082829) (lf 1153052356020912142) (lf 114912724082829) (lf 114912724082829)) (lf 1990771) (lf 138551552344108))) (node (node (node (lf 4764852231) (lf 13690830864) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 15973179502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 114361557975096) (lf 5973401673) (lf 5973401673)) (lf 3375377)) (node (node (lf 44531361882121) (lf 963856087935975452) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548445) (lf 140753058881640) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 7305793448880598712356) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 31337759285257) (lf 376876) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 8707538819708075819020) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1153051260133146692) (lf 6912794663) (lf 6912794663)) (lf 123158389325840)) (node (node (lf 10846928735012479320070) (lf 8265060189303468556360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027415695) (lf 6789140490831622602772) (lf 14027415695) (lf 14027415695)) (lf 134706416615604) (lf 1135017065582231619))) (node (node (node (lf 9739988966106397196292) (lf 711652307095502872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7010591510958326464662) (lf 1130534359360454692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 114362497499206) (lf 778333) (lf 778333)) (lf 3522845)) (node (node (lf 10182836929063844724740) (lf 8264961085922410414108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2105535) (lf 7674521149379438624776) (lf 2105535) (lf 2105535)) (node (lf 1153045214564942040) (lf 8781695104366632828964) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 1008918473160097836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 119311039013061) (lf 8560027917512914272268) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 8707836094666878156880) (lf 15638241481) (lf 15638241481)) (lf 89620667007004)) (node (node (lf 1908901) (lf 1130511267736879112) (lf 1908901) (lf 1908901)) (node (lf 5436448841) (lf 9002947938064399990804) (lf 5436448841) (lf 5436448841)) (lf 7986913385) (lf 83565970915344))))))
set_option maxRecDepth 524288 in
private def p22326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc441934eb1893a125c225466d8e4619b2757c26903c53a6e2ad8e9501113a1e02c8e9b010902260e180889d0310842fb41bb837639721bcc56506260de4740426f861609bc7438ea51d2b3a543674eab8a7a3aaa756c443094d1c962ab832c84f70294108427784ee09ec16747058e4a1c142854e558386015c044c55d1ca9021e2c285a28003021c00080889d570dbc2c04ea9861200b418d4e2982da38a2751c3111d45391e2e186250bb11b0e72386c29d4f00b42294ea380963a8a752c1c30abe078a751c383064d3a8618581c30abe078c1978e9f84ca10842fc4e9d8d9e3a540f04e9b8cb63a6635e86d11a71156e185855b08460cba74bc25302293a5637a86988c8319043604e938ad21ca4748c51f0b5d3a3e1e780be887710ec21a84a69d1b168428f85d888a70c24299831a88a3114424a84529d1711f419984769d13151c7204dcd86223732001c0550252000c042470b84de1c2a743c55b084e0cba125c0430032028412582ce9d0b021432cc6f50cb10a1e2b7806d06790a1614282bd050d38b601d85fa8e330704716470b83861c2a32ec7190cb93a0e29285191d0310fc19e4e7f8016001c0a34e7d800e0522385c55300c2078a338c1c301d6055c13481e302521a5c131c70b0ce1097e13182b504bd39ee26984fc9cf31354280414f829e2f340b08c60829f057c0b28bd28297053c009814a8bc30e741f945dd8bc214442ee45a7803202dc6ea45a58b4e143c2d24e7789fe0e2c2804e75896202c42418599043639ce39786a18e2a1a82738c20f044d39be2c285ae9cdb027c05d4e6b81a6008a0f4c2fb03d139a607681489ccf143428785ae9b9337241134e658162242a731c5431bf1074e0e080310426074a730c5c30e51397e07681149cbb027c06b4e5b89b2129a2fdc09f017d17de2fb85190bf537860c88de1094d1d06245848f07e1141618884b7065106ee26e81ba8a07141424585028d771d0415886bf0d753966139873b0d631c8435841a9831e06a272bc4d709f9092e125810e9c8b01647224e5584d6078a364c6550c831904364832c9b3b00542944d398abe0cb6185832c86430c441904d2b9a7218343058d2a9a7334e43088d9c9ca70c2c032832e9ca308b41674d258c0618046924e4f80960442726c6930ca9392e07a8435083d392642685d310d11a3e3478e478e4a195a722c30b065a020c721c6c90e461952515caa1048228aa720c311070a01041934e3f8a52185c2e484a69c7b150431285a09c77012c19346c78b8e17620ebc1c10d8e075a38fc72d0c261936326871e86330c2418c4e398e461b2271bc1c103a538d603480988b8b185c2e24e33861214b41ab83189c630e741e94e2f89aa13f22e2c5c5094d38b6120852f006a0752062c0ed0221030606080090189373e17d8dce9c570634176811f036131462f4863089070b642cc8622877306440dd43b5876a120c1dc462d8962164c6e04119897a18b2089c11300160462322c04b0645190e00286450c850efe05183bf017d30562738ba38c6e2e566db86f68ce71c84339427d8a7a0c82028c05500ae01640288b95182a31440f98c8304fa15c4644860703de317213ec1f31906072c0f781e918ba09f43038c88973714bc0e94b9581be01540298b9b182e0f945ca4b9b81be015c0288b9b18a607cc70181ef191e09f462f860719292e6e02b805300a22e6c2b98e2103de0f940f98ba5174618445ce4e21862638826c5c235059d348611682809a3b012c08a4d1b9b16346c68e86051a41362e7158d7d0c12362a715c6110c0e360a714c0ed02991ace38586b297370f945cd4e278786129a1f0c3dd07c211142534e258a9601341924e238e4a1a3a710c43f06e60cf270fc43d0bf1385e25b839d08220f4a329c68b09ce194c38046819c2e1a0270ec1cb03d1386e07681469c33105427e4e178e6e1bda70ac3e907de31fa709ce0909cd38160c78e049c07072c2b981e88d8b12dc20a83d28cd7063c70140ff81fe1b14385866a9c23170c2ec4e0f8c2a18b2706c7250d851b8639b86e09c17199c37c469f8e561a7a704cdbd0df11ba637f86e89c0f19343724dfd831e37f2702c4bf1c070b7c0d446c78d8e1bd43484e01897a0f626ffc6ad0e4219e26fec4c105ce06a26fdc5d305aa18826fcc5850b4137de38985b89beb158c2c04df38a1a17d26f8cdf10c1618346304df198c6183c64c4def98ce327c3088ca68e6b19f439847298ad217d2325c7290b2a192c38785bc8e271cd439b870c8c9f193c3894ddb85ae376a6f6cdb70e4d37ae39c8dbd1bc70b4c6f14de9817206a26f3c1cd039e0b3a6f2c3a1094d378e25a85d30c4119de327866501c5199e39586768ca319443334de181ea06ea355c72b0d55377e18a8317094d36fe6df85bc9bbb165410d4ddb896a16543114dd9831612d40cd4dd785c604240d34dd58352069417181149ba70a740c34dd1896a18826e7c191025e06ea6e6c547064d372e34686938e461a4a381c6410e06142a6e4c6370e7a1aa638a86a89b8f089c38686a58e6e1a926e2c0ed004506f60c881bc9b8707641054dc18b72188c6dfc70f1b7b1cac3944dbb8e6e1a026dcc73f0d131bfc3444db78e6e1cd26dac2b5050119f6328867c9b6719dc3958660834f063c0d344eb812e0622274c4eb08fe13a26d8c3a307e1) (ReplayFast.packedGroup 6 0x1b3619f80970cba0e1430886cc96f3334465f80cf16f11b366738cc5019e2df232ecce9198e2dfc067c05d013a036c69c8e990d9a099432e814b035a033a31fc20302e2023c04b8c4506f6338a074cce10d821a4c31f81e301d209940a64ce399c63b5c5e48c3f02c6311a671cedf101105c60f8817099c300cc7754c2d99de2e662e18ecc82e3081c0b8417782460cba0b8cb9902ee05c41018f089733080c1438b9881a330ac2d98c2c800b00140684c418082216629e832482ef05dc23c8858987b154c2af8ce896c308b412d4859988a3adc0368ddd1de505de42c8b6102ee05c40f8817d1e1130be16f81a690b32d840bb8858976718445d94c1184d23a625b0c06d050e37745b0817d17333b9461f4b6180da37741438ef482ef31140bb8b99185e3112428c5631d7105de5b0885102ee00ec19185e109aa11ca5b0c85102ee00ec6228f011bdd21460bb803b1ddd05de5b08c4502e23c1c0bb817d19c23b7c4288c4107563b6471889da90a301b41438ddd1bd20a146088c3f10a230f2670cb99185f310c1a08c40973301b46ee8c4106ae3122002c65d000905de5cc8c4502ee3c0c7838ce110b305c46218f0b13c519062a8805f006619047754177988a3b7c0bb8f0719c205c442c41779e0e05c403682871bd205da428c26910a130466158c250c0e30ba0bbcc1102ee3492608cc11188e016c6248bc918822d8461e86bf01d600bc184809d03863bfa670ce7500da37746718ce106ae33d2321c09d0c85216642c8c431e17311c2128c109e0f3bdc7834f09987a30fc784826918213c2674c8c429e0f010476c8eb30646150c7674f059892184461f4ef780823bbe0368ef69dc33b847774f0380da3772780c53d1d6529d653a8a77094d3ba626e81b89dcf09a41358c2e9dab0eac18c417182e23b9c01d8ee9188905c603481711bba3b9c020800b188a39d40b98149029a0bec76a81bc9dff18fc3604171988a3b9c0058041007605c4774c8571dbf2e6406d8b609a4b3b7c778417180d2338c7748ebb1bd238ec0b881731a4a334a774cee919d20d5c66f4ce386c20d546714efd89aa11ea77dcdbb03613be61d283f69def0cf42868eb29dcf3b9c1018c3e9deb3124623860518993bce6248361188d3bc66698eef99b6181466a4eed9d2a392a775c3ab1c653ba61a5834119c53b9e10380691dbe05cc04c4ee59892181c6264ee18c1218446814edf988e18446244ed781da38ea763c495093a0fca75bcc470692310a750c4d7037937be6f78ce7069633d274bce2f09aa3b8273ace7519ce0d046704e7586aa0d2466f4e3d89aa1782692cbb319ea331467e805d1a4a022271dc149029a0bec6f8c4dd037934962a9805d0d321b3c6928ce706960cb26f7c361069233a26f4c573067937762b2833c819b03343214dd59c5e135476b4d259d76181c67e4c5180ca3a822e2cddf0b892e6e1888e3a849706541254737831e3752392c5691d8d155e2ab87248e570b6473a47238b0a38f2390c2d91bb91c566f88dee8e130c44772470782f63a5a137c06504dd1bfe0328eb68dfb17fc69246f583822e6a379c4cd18a1066e0c5819a835f06340d741b3831a06ca378c4bf1bd107560e081d4833b062c0ce419f8316067a0ccc18b03310c76184831c836306340d841df8386077a197c30b065d07860e181e086630c2c19846bf86b63b7a345c6bf0d1519fe35f867e8cd31afc33446df8dfe1bf235ec6ff0dbd196e35e865a8c931bd432446cf8dea1b3a36ec7150db91b5e38a86d68ccb1c5433246d58e421b52356c7210d591ade39586b68c8f1cac32346db8e561b6a35cc7370d711abe39b86ae8c7f1c8c31f450b8e12142a376c7070a15122637984888dd71bc424446b98dd6122235bc6ed09110ac635c82b08c8f1adc15840058c8e001231fc63f0009192632480049d1b18942a08e8c9d4b147c2d04e8380ee3a0a725c0651d490a1e189828683d3072c0f441d38a62074a710c3171c9534e60328d388233185408c46458622191213ec31104f9084603b8e20839b073410841a3831e068a0d2c18f034906ae0c781aa83b707240ed432386220c8a194c311065118ae30a862a8c531854314433d86260cf211bc1cf046d107e18b841e837306440dc41bf832206fa0dbc191036d18be30a862e9ba30b6c6e8432586220c9275dc56f1d7509ee0e6827a9c0701e47014e2586223892772c3c706493b8e16282bf05013b8624783f686370d6c18d4edf806e0c6a087c10f1dbb006405d4edb86f60c4c21e82869db3122c76bc48f07e53b5626b847a9da708e408a469b8d7a1a6a768c48d08953b3e1ce83d69d9b15a42f94c1589923052765c4dd1d930e741f845a7897e169a18dc3090a5a0c6a2e2c5c5094e03d420f4ec79d2217ca762c1c304420782761c3090635078e0e181e29d5f070c2a98eae84f7162413d4e9d85ca0b3a392c1c30e4a088474e46c98aa21b22723c5411c8d3b062a8832c9d7f00a40b080848ddf10a4372c4890dca1c843774ead8d860212223c4471d590de603b83789d7b0fb42534ebb862601dc224833c8ce3018433843f985ee0a0a1fac3f5092e0fe2751c53d1d450c9e1888047064d1ad639b86b505613aae2b28eaa9d73170c2f94eb784d23a9275ac179007a026274cc0651d323a9274dc0651d353a6674c869a9d67)) (q (ReplayFast.packedGroup 6 0x12e476a4eff8ba6279a395c20f0e553bd6114827e9dd70bc410780cb0b5a3baa779c2e10c762bf2778c41109f93bbe1708e0e9dd7089c354873d1dc13b9e16e82a1060d3b962d68ee185ea134431b4edf8212068a675c40119d5340607c8d009db318ec3158e0f173715045cd85a29dab18ec7074ed3984e0fea748c5191d213afe25886229d7b083c28445c98b92107a75bc2dd060d1c7e38f8dd09d5f02ac25481a88d4716b4319419f8d4619f40cf4ead8ad216ba74ec5490a8a18ba74cc20f043539d61738e0e890712c424146ed873a0f42324c6490dd9341e2668d0699d333ac2dc848519d21c3a723c5ad0c5938ce2648cd29c6316b431b4df7845a09726f7c5431d6537160f2827e9a4b134466946bd8d7a0ec2685c5930761188616a86209a131ac43424d078bd218d2310c2490d5a1cb43104d05854a022c0c3461d9b7e1872681c10904b934062e7825c99ff17ac4e74cfd89a611b427f4cfb88da38ba67cc5ad19d533d620f8cc8999b14446664cf389aa13fa678c4050c5933be2e989b899db1cc436f84e299d737dc31b4ce98db60eda673c4d71b9d18e62f7822b0c71249e17982f5124d338e22d84e899c30bd431a8db90365337e07d819a99b71ce46de8dfa99b312141db46398d7618e266bc4bb185d33562f7863499a70bbc2f5863499a308ac35a46e98dd21cfa35ec6bd0e61333e39786dd076d333628f859e9997046c2f18282986312ec3354b1d897606a257ec2f705360c1a57dc6650d0d018e6188afd00ca018c57d4afd98622c740308afc9863015402b80591861171602b83510abe0214721832e86fb0df4781448d891a1712664c043022e063c0d084a6998f01bc6e24cc58abe0782661c5df0bb208b474e43db81de08da158c52f0056195c32a8e230d261bd40ea83db05a2083c1584cc189b60ee2028c08500a20002158c55300ae0f6c0f1822b05d6089c35482b0997f00b40b284539d5a114a18dc0291d7e1b0c18d4c4b87063aca5cdc51f0bbd142635a869d0435049e29e8b9a819b195433686930cae070c5c1826901d614240ef80cd024d1afe29b86be9893136c0de45c78b8e08da1e6c3cd188f011c191404d8a9601341944c43805a021261ec37f1d6530b621f836d1bd130ae2a5804d1d6530a61ee8c27886e10cc25346c1808e1b02612c15501091c2629e83810e11308e0258dcc8e13011c3844c11876e1bae36e86ea97bf0dbc75943eb87d63af25d9c24317652ed629d8580976714d40ea4bb18a6e3b525d7c22d05052eb607683b8973305cc71a4037806e09040ea4b8380c209a40f14b818aae1a325bfc5610b012df6020832296f7388c14681d496f3388c0ea4b7789ba0ee253ec10905c629ee25f81a68d830f1c19146bf80723b4c0ea43db8aa607821eac3d5091e0f6a31fc48b07e1049e0758157024d0e362c4865c84df1a8415841f589ca1adc37c4171845a0962067c0cf03ea18fc19580cf02e230fc35f838d188e183c304826e8d7f30fc62486070c1a31343608c4a8937126c25283f28c83145c2cf463f819e05c432086bf0c7e07d466886070c1a33c467786c18ae23ae22c6c58d0cbb02840e646418c82197462146bf8d7e33a41c68ce68d7f0dec1be8cf48c7f18fc0b8465d82e20df46244641819e15dc0fa8f048c7f0dec623458b85f237c213ac3a91c6509be1fa8c4d1732312a074c275029903460308eae819f081c0b8833f0406033c0688cc719aa3044674837b19ea3b84307856f1d723402068c0cf040605c419f80e9175a2ebc1348e9901a22ec2074c0cf02e2311407482030d8103a6101833f01d2162c668826f1d32336c13285f68b170dec6698ee10c1615bc75c8cd881d3016c19f8eaf0d321b3c69c861101d20dec30385b319e218346168cec819f080c0b8833f188a033c5d68bb5175e03445d886071d3209942d986be8aaf38e469c40d186f62eca067c20302e20cfc62280cf184630942ab8c271d3203441328e931dcd155e6158203184a0dec3088c28819f080c0b8808f012e025419f80cf0c8218fc32e8a7d14f633a46638cd500be155c74c8cff04ca09ac0a6814b1a0603d42b4858a8cbb311432e86c1997e16cc303860d199233345cc8cca8cbb30f432e8cd1199e34e42968e990d960994706814d003203b45ef80370d81197602e8c450cba078c0f0808904ca088435f46c186320e9c05f46bf8c1a31142da85f71a16341c68287231a11197634c86cf1a72181c2da8cf10c1a33cc6758e4719dd18fe32080cf040605c40478097067e0e1431f8a7d14f633a46638cd519ea017c74d85571d32340c67f82650ad205340a580f50b173b6426e84a70b1616ba31fc203011e025c04a833f188a18fc6688cbf1d3209940a680191d1e16d466b463f870a19741c2808f012e025419f8c450c22339c74c8265029a0064747863e8c83080c0b8808f012e0dec1b88641197e017476b8cd50aa6334c6678bdf1de21afc2b786c10c161a4c66c81e30b8609942fc4641988a190462446cd896e0f4232ec6111989190630880e88c7f16d467b40e98c0e33f43068cfb0b863b342d98cf8819f080c0b8808f012e0cfc622863f0cba2de43668b77019e330c3208cc0819f070c06780e90612337a5bbcb7b16ee017c2ab8e991702181c1328e93170503a604e805d187a033c66f803301d1) (q (ReplayFast.packedGroup 6 0x40442f1811b1f89408e2d688eca0430b6c7b3501f9cd63ba280ec5e919c1406e16d8dd8a03324bc2e288a6a02f0bd42688fc31dc140562f489d8a0270d145985011845a09fa57bc15915ed403e26e900d877201bc0de41b7832206ec0db500b8666402626c83f0a00f00ec04c50058bd632dc7498cbca007158c2fa500188163ffe2bd85ba9feb3fd44cb4ffd9fd222227fdc41f094d3fe64cb89af125e3fde26782f519aa04947e14ff59fde24ea7f9cc9b193a16c464c424d849a0b3a072c40b01c93f4626e83b91fa206f27f8c06902993fbe1788fe89fdb002c0a64feb807a097a7f4c5ad1f363f9e6dc8ee09b8b04fc6e24fe58b2216f27f1c4cd1c613f860a182829fbf13447154ec79d8e11327eec5eb0c653f6e0a68fd9845e03b412c4487890e18d27ebc5e31ef13f5673581bc8d4717ac351421f843e18ca7e9c4d900f13e8e03d8fa29fa304ac73549ef880a27ba7e7c33307213f360ec825e9f97042c12c417582ea0ee27e4c9231f1a23527e3cf8d11fd3f167bc8fc39b7206c2665cf79199606c27e0c7351ec93efe2548dd69f3713447cd426d84da08927dec72112453eee4b18f8d11d93ee62ca820f042d19de33b86869f6f258c7c788ec9cd70354735427184521ad210fc2af043e09c27dac2f103653ece25a82db03363ec639a8dd09f5f1a8433d4fad9cba001c2fd4fab8bb20972086c105021a008a7d4c5490bb10ade16282b704b53e9e1dc8de102993e962ca897e9f47031c0704acf85b212d47c787350c451066082802287431064216439f873e0e840e643d78926129456783d69f43069c0d48043017d3e7e0d481a7008617ea7cec5cf0c3d3e6e06581b29f3304940d745f98a2214342fc4833862a20ca7cbc01902993e5625f8c97079206a2052c0a503990f5620783d49f27103c7674f91844e031c0de4dbf8b2610146df8ebf8b263afa7c7c4b51e2d3e366ed84b50e6a3c5a7c5c59519613dfe17181a69ec313641fb40cd86661142030c061019933e61798cf8891b12742464f4380ae3d0a7a2c3511e890146018805086370d6c18d45a78012169a78ec5471e3938c61798e308a6b14d47b0432d80b20cb279ec0291e79340e1718d0299bf0b4c66f4bb180622ec2074c0f301d13a3e0238e8e9efb0b5c79c4f7989a23dfa66ac2ef19a93dbe26a8f7c9edb13547bc4f6585b63dba7abc4b71ed939be2b48e6e998b01946624ea786ba3a9a616c077185934ae17c8ea09a5334ac2ff86070c0a34a2378c18f0de1171e2a28f64849f093c2e343298a8e0ca2788c3131ead3b561708ed49bd313047884c41870e310203cc0791bd13e2630a818f05ce18bc2ce859b094e106c2944f8785f23c927c2c4ab0802139a79cc4b31e713e0e25782d308ce13947058f369f0306a479a80be9eff0bd431a4d0185b612d43338dbd033634046e84cd5899a33527bec39d08220fda78ec321097e3c727b3c4b31ecd3dee2b7844306793de625b841109f509b66db86370c66121c13686b49eef06cc57d80e49eeb133c09081b09ee711742744f7189ca2e5431a4f6f896a06727b6c39d08220f5a7b5c40501c5099e13383f69ed3194c0d94f67815e0672133ce5d00e60fc2111c26704453d9602281da87970e7425383c307ed0f061e083cb094d171e07785c68d7f388c35f432980960ca2761c0390a6e3b0a7b1c4f90c79285650a80d914393d8612381d49e9f150c7a74f5f881e17827aec06f02a13d1e48080ad12e5294e5218a53068629226cec0171b393a16207859e806f00dc0af8e850d2100de29b80368cdb1a343368128879f150c02383cf06510c66296831886d70dac7a34e139c26188a7adc3c901813d2e0258f4a830704dc0c1484b8d1e1c62418c831016a212a71bcdcb1c6d0cb61a3832c9eb3010c05d4f57832606540e5807900453d560ca819101ad2b3e252818f0926065406080bb008e0f42000c15b00012aee26881b29573037c50a4ab1896a0b6c31145c589a234946dc8e2a884b057421285c4955b157c3384aa5954a2aec1a2835b15712a965528ab1069e2ab255dcabb06862b3a419c31307e1205e42a8817016a20ca670c4d119c13d4e29c85a30a2e160212bc04904ad3d262a18f489ea302d441740878a86021a7a7c37f1e91021e1e280869e9b01641974f4b8326063c0884f478a863d1a7a4c3c506413d1e1e283249e8b01647a1c16501093d0629c83890b013cfe72586990d9e0cc2028c05103a53cf602a815500fd0146348865900a11a0626586809e7715447224f39816a067279bc4af19bd3cd66fe80431e093cce09d814100453cc6264818b095e1ada12bc2571e1d3cbe188831507a13cb62648e33172a1392795c2fb09b6050c1dc4f298a3214342ef4f2785f604bc0db41b989b604c40dc4f2589b604c41dc4f2385f604fc0db4f21895e3c5a78fc4af1e2e382c2724701895e3c5c70584e68cd313a407186690e013c762a38c231d6602e40d54497893a125c22746818366087634084e48433087415482189e3736dc6dd82f51dc206cc2d48f19818e0fea78bc2d7015a067278acd4b167a0d1c6b44f13984e0fca788c2e70c5539d62608e749e0b13047824f0f8a92076a783c4c11e0d3c3626c833b07f53b7e1718ede9e1704d40c34f098976375a783c1091e0b0b9c0d34f0385ce37f41e481189dab) (ReplayFast.packedGroup 6 0x408c1708879199639bc38f427384e61a8a113d02311da0bcc17082270b22165c48584bd19961c7e632862f1cc231a2113c20f0436142434e8a9d1532285c3528f5b0b0a030411384dd073a16bc063856b07e5092e097902301b623dc6e788791e560a4448a8c650bd206de3928c68823316442cb8119121504be136812f036e08fe17982ef132d06de05682e105f218540db823f054a0c1438f88a701f62dd41258bdc836f0be406d8991136a16b410781b70d4508fe05680db0e3e265c11f85eb051a1eb238fc0ad05f237c410786b10d4e410a097c299015a036c097871f05e6264238fc2f31b9e08fe45380fb0522043a097c2f901b63cac0978991139616b41078fe3036f1cf426e8f90825f3cac14c80ad05ae06dc4d78d070e721cf43338665033203e407d88a7025e3c9c7d1817e836f0a6417c820f015a0b5c0c580db0d621ce40db82179e2e11fc71841b78cea19ec35a86a104521c7c10a821716c608fc0db812f021d1ac616b818b0cce1a7c3238199047e0852136c26d1f923eea125c24b1eb1043e5b18bcd0086043a355c2db0d6109b613689f68c730bac2d684cd0c71188633a867b0d6a1a8438f426d8c421aac13688ec8d571aac06d9057138d1c7e157823b04291aae06d88e112d612d46fd87310cfa373c35546218e3e4144310471f81b6271c16c90511f1e3edc11585d3051a1c7a7dbd05711fd1c7e2ca861f0e4e28f47e3462181b625ac4b8822b11c212d42e9828d1f6e3e1c4c285ed0e3e188422b845f01f213ac4bb4e5985de17bc72c8cd491670a4414688b2a0a3036c4e38289054a0a647db905712213ede06d88e112e225ac44b82d30d5603ec11585d320a53e3e2e98fb69bb341446f146b18cce36f46ec82451ba11aae25a8f8e84e708ac39c873b0d561ac4326824904e605643094f8f99be3e3c44b5059a0421cd475f50578ba61a1a66dc4b519b63492684c125099e09cc68481b0a0ab14ec2ed50539bfe0922828c7310cfa337a80ac5eb20293fb67e58fed017d3ff61fd8333082d3f862c383fa9fbf001c0884fd584ba012412d4fcb8022001c05f4fc583b23f2a661c4d105ea06c255dc2f51575304e0608cc318253ef62d28cb09f630314808442d890210b2763c4d91d8d1a1633986848b6f193c2db4f9d85b216543908e730c3d3dfe2a285a09ccb145c2d04e1b8b523b826e2c13f0272008a665c5eb11fd330e5ce88e1015e25fa609c30516e9036e14f80da973b02b47324ae18b8637cc2ec46e98dd210a23e4c41d094d036e3e48fe101b6130430a82e3031e0be47828f351bce04144abc4dd1bbe3f523e4c94f1fde3f8406d84c11bae1854171818f0f8e1f2480c8997045a0bdc7e282cf1e0a37f479a81050142079401145a78d0a19cc0b3441985c6063c25f8a7d0de2169c20c8f7e81b718f406d492f8b2a16b457047ad98d23e1c2fb46af85e63ec22c4c4d105ea36ec6db8cca87f30f24133438d84b2152412e42fb8bc61152111c2fb0501085e17d8dc481b7036c7f08de90bae39d42a084c11bae18541719029031e26ac11187ab11121eb42d683f90d5e08b4661838d0b1207340d585290022085a357c93b051e1aba1fcc2f712760a3c63542239fde26aa10bc1e720220a042f88e68841b096c16781d1041a085a06dcfe105c640a47f480db13623bac4ab40db9fc20b8c814894f1fc20b8c81480db1a0626ac1798ffd1fd2088c18340db9fc20b8c8148fe907f224bc4ab820f05e60b642ca85ad1f3a1c9c39786a50d42193c11380db1f790fe68288fe105c640a47f485cf1dd60fe2111d02905e60bdc7cd80cb041e06340a982d91fea047c1118b9d182601bc72e8e1b03450fe64d882d909a20bd42ca861f0e4e36ec6db8fdf03623de44cb811b0bc60fe2828cfe105c640a482888a705e63ff2828cfe105c640a40848afd14fa3b7c7738fad057a09642a481d903fa02fc0bf8189002200640a8843f08de176420b8e9107e9413e0558e049a07340c15e8ee6a09b0e7c167504b871a0b3a070cafb01c13e463548f909cdf17ac1478c691cde31927bac73f0d123dd281dcdb71ef140e60608b6e922f3ebc10d426d91c2245c2ca82d9041e3f2417985ad05f209b411386a70d5236f439e9035a072188a136c5ad05b2083c063903b1b6e09b47f188ff206a245281dc5950d3a1c3481d426d85e61a941364fcd82163f320a3c06f028d1abe2f58d370e5234f210fc2eb1b6e1abc10f86b4a08f011c7364fc7841e3f1c17586b49f773eec4d850379cba001c7364fe1a05e0be482388e111da083c17990372046089c354873d20563f8c31988ff122a178c1168fe0a08f40bc4d590371306083c8238f1708fe41262d68dc985e63722823c20f0cea1a94822c2f3208716b4113504185f206f281fc40b01cd40f62bd85bca0771c8406dc0db0b7140e623f8636a06f0be46f8503589b6050c0df50338ade17d26e7c4dd1b9d37c60638df0a063164408c502f935640b67f7894e87f308b41fc4fe992463fbc4b14fc99fde3f227d8cfe912ad1a1e7d88f8e84471a0c34386470d52088a7e4cfc912ad3ede4d888ed1f623eda78cc6db0cca0edc071839b1e3133a620282f30b5a33a27fecffd114d40ae17586a29d2731a47498c64a0530be41834fc59f8a24ba813c56d0b5d409615e83069f8b134417a822d0502)))) (q (q (ReplayFast.packedGroup 6 0xd4c2ba86551c723a04197457582b60d4c0428029144e095c83d456983fa018c0ff85750ad22b745078a3915820d4c068815b0d321964367c0850c1a00a45748257145915d60fe806303fe0b24161827f0aea1b3c1348a350a1a185c30a860d0bb228da367c54d03fe07f40f186970d32098c32c86cf0bee10848438abd146628040ad8003067e0d7c6158aa6a10f07f4197833f13fe0d4c615907893ff0cfc0fe8a09068a30ac4ff50858bd22652841d08313fe0d44553508386860d7450050038c2e400a840c60d15d141fe2fa8a90a0fb186430b81c90622152c294507b8c1a2a3a83ccabd15660d1c504462b85c218aa83bc4f3184d41d60888ee7022d384e20085931c25218e2cb859510c541ce16f81a2a0e316b460a506d881a032c836506f85b21654709506d899612b47b4506b89ae0be41dc41d78a6e075a834c2c7058209fa833c0670131419601580829ca7157c72950638996139c5ca8f7883af075c18e5061880e103442a4fdf80263f7a15ec2dd057a0c1a82fc46709d118ae31d862aa0bb12ec0d5505b882638ba82cc5b90c9e1bea82bcb9509d1414e17a8d068d77083c35d8e30a0a3131c22d84e4885f17a4217504f85e63ce2681c2a11a053d160158f449f330bb47cc4fcd85463f32825c2df205114d601a85349e6f0b4c79b4f8989823e2276cc4b91db13c4e26c8f129e37134478d4e13895a384a5d1c4c917461392821c43f1ff5408e59483571689406612d8c2304b1006600c8110833b0b5c0ce44598fb611643f750058996139437b8db71dc11a0606586809fff01d47344fb581963ed2226c4d908993ff619482b6973b12545ce4ffb80ee0cf27fcc011000e02ea7cecf9b16523e745a24ff58a1a0cf215ec2bd0566096a7f4c019001602fa7e4c3af16d13f1e07881109f7713043174fb9809a0e4a7dbc3131f5f126425183f09f570d7c6a44fa5821a069a7cdcf9b1aaa0d1c6b74fa39f362ca47cec34516653e6e1a9835f1a813e5e25589a29f2312ac42f4f8f9c4a0c84322854704bd3dde2608dfd013e3e027bac53b0a7e096a7b8c4c909cd3d7625784ab120d3d6622d894c9e7313247b84231895e206a117c22f059208c47fd4f27897e0f42466c0af11993c96004800701ad3bae25684af12253ade3338f7c9d5b359c6be835316753a4e194825a9cdf08bc1304e5988ce396210ec4cb043a06c2730c0b1015a233a72cc45b118538fe2a385d89bff0cf428c841e826304c4237844c9bb301bc03890109b3b118c42b4d098a3214342ec4cd188ce2212340c2f10d01332e2ac8670982712b425589ec973b12741fd44658dbe13a2204c46500fa10241b4438d871a3eaa57dc0111f2d2a761ff903c8d3b149428985de844f089c74c412f816a165c097442d885a37ea2dbc5b70e7908ee17a84d104761ce47184227844e1a7254ccded0c4529a6115827282d30a3c0b449f793ee174c4e34037805a00da51ec39d081e0f424dac639136a14a250bc9f11eb909e64f8814681e709e407949f18032004c06b49b59b3a007406b40f381e6172e2e58236936308ac1768d08834b12fc08381a4932f049472c4987853e3ada342ce0501563e720d7c685035d23567cd80cb11a9258e17c8b769247032c7bb48d595f63daa459c2f31f35121e07d8910849f165412741a58172069210fcdb7090e087a323cfcb200d0fe62b78e3e84e7083c1688646849f174c30f423f87163ad2087c3f9049e043c4b18de90b9e08fc1528ff511aa0a34635423f9fea08fc46a901911663fbc491888905a217ac139496385ce24ea3d6c2f51eea341a38fc4d91ffa3d82357c28b0491093e087824f07f114267828f350229093e73a8de905ce18540c782f9205237f47828299049e412a1fcc10f0f5a0fe435789b087f3043c7f4859512c608fc7fa85091ff2136438f8cb11c0a0e7443c83f88a1323541158fe905b216541078a690a121c7a4b1c10f05be24ee17b8299060d235606d89351fde264243ccdf90b0a092a284d04f0a1108ee10782d90d3e191c11d8fb88f5b0b7c17c8a6d0d621c7e2d28cb10e3e27c42cb89868e3f164c7d246b189ba063c6f384bf0de20e746f089568d4f102c3278ffe8d47151c2ef46398036005406b46339bfe337a310c2db20b117562e6841d046d174611a828086ef0ddc04c450b9e4a17da141c333072d09be01d80bc84db164c674424b8a1a16ba119c233050508f625a8dd8842f36dc68341198b8617d2087c1191fd2046408788d51dd623b2087c11901b6043c49a8eeb1321043e08789aa842b17442ea850a836f1594294410f841e02b40c582f3021e06dc10a410f841e0464179823d0d4e1a0c39c80ad05ae062c7cd85ad044a077408782a5042e19d435a8229045624ec17b82810bc618ca087c18b01b6222407d810f03320a6433a8cd11fe908f605686b0842b02b416b818b042a0662113cdb71c610856120823d04de08520dbc2d10c4104be74c8faf1e71046608c89630b5a04bc1828299200a25c2097c9630b5a036c4b5812f12e20a342f58e92825f258c2d680db12d63cac4c285e9025e0a446e78896825f06dc6324119825e408c13682e1044e0a641828ccb023232f46588c13196e166c7564227825e23b410780db11ee0b44136824b11fe08ac1468227173a1a8c7c38a3d0c722452351c4bd11fe) (q (ReplayFast.packedGroup 6 0x2cd21e9c5210a2633cc25c859e862f31c46408347161905f630d863d01ff00cc30d85210a260f4c07f84b70976167c3c68593192210143a340ff8066186c0be83d30a9a03fc2898021001e149418b89ff08e20b2415d80030bb21e440d38115053e096a18bc3d31c5d03fe07f87870976148428d8313062a0c5c26a84a70b5e3eba2a6ca6d02fa0c5418b879109760f62299c4d510650f4e20980ff006605f43c384bb062a0c5c1e983d989aa129a1e9c41301fe186c290851308221f5c2cf854c82fb063c3c840ff86260c4407f403386260c441e9803301ff03fc299817d14a629241a083d88a670c4c52583450ee629620bec17d062a0c5c18e853309de13d4253453386261dcc2fe431d862a0c5c27884f7094d05f607f831319161e941a183d9194503fe38583130622291463e8c6d14860d244ff8c7080670f4c19f831306221f343b9803318da31cc1a9834f160e31c43f984e90df236f46e880ff02fa183462d40ff802e003c04c403387a61f343b9833f002e1f9c1a38343068a326458787ef18c600cc0558f651d6a199c33f8bd50df21ccc2748dd1048a1d7a019c3d30fce0d143e68773067e0d0c64c8347161e1fbc631861b002e003c5b6803313f63ad45cc809917aa306c0a980eb01fe1be427487f281ff1aac07f8dbd1ba214cc18e49fb8a42144c1d383af0b3e32923f7c017001e1fba3f3c3d30ee60cfc1898017001e320c1af835b161232043f38c5d0fdf05f404c47e78c36144c29285d90fcd10e621c8a008fcf0f4c18987731906183464347e59b962eca3d4c31306221ea4636834b18e51ea61a0835719051e96189831118fa0d046454773867e1dbe28d85130b011cd61af90128dbb1cd480d44c385e241b21eac4b50d7a2ac21e9c3d507a61fca1ecc9fb149a293c4ff8c9687a71f6c1e987e50c421d6a1eac7cd0fb612d41ea84e909ce131426584c706260c5c3d487ef02621dca1eac3d90fca1f6c18886f90cce36f47b28ab1015616441ea43d987b2130c37c86671b7a3d941d78ab089871f3425a8f7087b31f341888c6f07b21f3438587f30fb612d47b2867b0cce1b7437c84e7090a0ecc20784e7098a1dba1ecc7cd0e161fcc3ed83d9081e1d5416d84b51c263afc2c984850d790f6605584c3015e0f62261c7db0c3614842898e8487b31f6c20787cd0e160f640cb861b09851dbe189831709d2139c671846709961f9c3b781310f490f6618a831107b21f92385ca090e160c4427884f7148a290c6ef4a09862231ba500c51b0a4a17ca1e9c41507a527fe27a84ef1bbd1f3650087f307fa065c30d85210a26003c00e83d30b3e02f43e687e487a712dc1e947cd93fe28223afc75f01b61f32504c31114120eb61d68c7494130c445b24a01881a1d6a3b9c4670ee527fe1d583a9139d1cd639a8ab093f713e453584f909da13cc5368dde87a70c541888f2f07a6164405589cf9f822ac2385c31118f91c1676589b48dff143428b85a28d9f036403f46b380a603741b280828d2f015434b41778d2638e40bb81e28d2f00ac0ad80848c570b642ca84ad0c45142e673850a8bfb17f464c8c8d069632022fec5fd191e0d3c63f45fd86c20d24641424b8b0a092c2cf45c1897218aa211c499093e112c4fd8a0f1402281c1358423139d15d62a58a6c80bf017c76042938ac60a4a2b8c0590052057c04245698c32409a2aec601195d15362c98a5c8a9713e430a863c8a9301540ad832e8a8b29843068a3e84eb00b413a400383d6000a0fdc6170ae217ca001c1fb00050fe6296835f1d510a4e30b85f30bea108413282928007000c0ff8a5885273bb47294263888217ca0dbc6190c2e0c4c0db41c3808a17ea0b7c0ed02de0532001ca3f0006185c30a86110c0e18347d486170c2a2b4c5748aeb08823b3457285b31ec62b2a031c02701be020a001c2c3059209fc0ff8003152e070c551861704c61ca40318a9a838707f400189fd150a015c51881ff152e1c2c34c865903860cfc1af8c2b1525070e2ff8aa104ae28a40148c2480c716c454f400383fe07f4001806307f22a3451a80571caa056c34a86990cb215245598309005a021403f907906b22b1c14982390a9615740e18f0f03b62b6c29585450b822b5c382858307c62b622a5c045143203641f28a228527395434b86b304d60a4a2a4c1ff0c2e18542a586030bb22b6a1fcc6070005098e30c86151efd018e0ff81fd0c0e2822001c1ff05920b0c13f81fd0c2e000c0319033141d018e18986190946185c1668499092207240318a8d145e2a4402a815b0ade0fe483e85fd0a922a1c21e8a8f065e2a2c131865680c7015c031856f15ba28e4068815b0d3219641978ab70d9e0cfc615432f86be310a031c0570626186430b81c920fa14a42a48063210217f421e86170932127c2fa844e80c7018c30b8a3515ba2acc56d815b0bfa00b4042843d0cae2b44131ce0d1d4d018e30b806315ba2acc2fe835d087a2b42031c61706ce0d7c55b8e1f155d000e0ff82c9058609fc0fe832f20fa000c83c806306a60d7c553406383fa27fc500400380c6185c00185f5141d000e13180030a99098e30b85f51471000e134815b00061bfc0688abc8007185c34b869904c619640018085084200b42fe8ab68a9b185c83f432f83fa018c0ff82c9058609fc2a68569151a27ec5178a891522) (ReplayFast.packedGroup 6 0x3aec13f90028e9b295451f802b0e9a2afc544874f97661a3c7a1474d805601647a286570caa388c71c8bb30ab62a3c1498ae88e9715cc52c4247848e29541a88a4a848f29647558a5506ba2912122c003048e29c454082451449091e5158243048e28a2361cbb10d86018a3a3c05720c91c1627c847c8d770a7c2ee46ab860a29b2351c6170c2a38fa34ec55f00ca3cfa324c5630be5098e30b82c305920a0413f856304c515ce30b86150a7617620b5c573208501a601e806902d6026231fc50d0be5174677f8cef137514960788de10566069a290c3cf0d4618ba28dc00b1cf9144e2e185d0898b165c4704473838214dc01c864888b31034274417582ea40a221cc6f709d1005e17b8016863b1bdc6db8312862b0a546904313899238c20bec40d01ff0bcc83840e998ae32d41108ba8818713243e6401d8a6638ca007c00f0f221d6c07f87f3095e030c1fe8754802f0a545d7400f85be003c2608a27001e282426280ff002e030c1fe87f3003a137426c847508b20c74274876d0f421f7437b82f502423bea00ec40f0185003e00b80c301fe1fcc51187e10d56144c29085a11962003c00e80bf0d56148428985a116de05f43b187bf01621faa019c0e9059d00862f59062802f008401982df054a03fc5248313002e0c5400e84391f42122c1fd80d70c7a412a21cc0210066030c07f87f30c7a1dcc3f0403385be030c007801d1bfa130478380bf07921a74317402180420b8400e8521039a030c1fe863f01fe1fcc28d85250066064417c8f87059e17cc264822908721aec23987828d7712bc3aa44eb88b63c7a239ca4905e641c42d684af196a17a43c944398e9a1d1c3a7818b05ae0f4e17986ba80671dbc38284390e960bc43a7402181fe1fcc06182a507fa0084007863d00660be47c38473063a0f4c83a84ea80671c1421c803288e718f428d85130a4a17cc23983890bb22a1a3b7c705087241c43a7403380661d1a21cc4390eab132427386f70df236dc3338f211c621eca382c4af046210e63c18fef0ef90ebe2648cf8862333b431540c381862924290851b0a260c4c292870507e9030e07f87f301860c4420389fa86230c4464885210a26168a188c3af01861ea418843af81861dba188c7b70b2e1f5a061c31306221f6c3aa8393018607f462240c38a42144c2d187db0f1a030c3aa87db149210e41d78d890f7616b43d947bb801e007410980bf17150ebe21c87db1492003c00e8833075e084c50043af94920c446a7800f003a1eec1d78a01817e2e32419c5b108730c4429085130b461f6c3aa8d870626296c3c6838f0c7e20cc6c786271bbe0c1468f8607087232ba3c6c7550a42144c2d187db0a4a1aac3c68d87106617646c748338c1a0c1468f47558eaa0c4418982070721030e0078311003a39d46c880c314022a4c5c7478d8a42144c2d18a6a8eab115c29085130b461f6c542800f003a02fc29085130b461f6c07f87f3062237f43aa878d14a61eea3c6c8330f1a132478f48338622294a3aac7550e9a1d3c264859719f11f6e07f88330fe518fe52483131f5e185407f863f063a1fcc3ed87e187fa103c3db87e1099241ba3edc61501fe148428985a10d5618f4571463f8932124431f854b0fb52a4e10987ba8c7f29247db40ff94920c4c18a80ff0c7e13bc27c83f08c7f292407f8313062a2a4c279863e952f0d2c1b28b24952713543ed4a8d9bda120a1d5ca991dc10ea61d583a916dd2a1e5438a8d1b56180c6984a8d8bfe183469e4a879a7636bc3038da8950b1aac6484a6b9b221aae35587bf0b2e1faa529cc6f1f923242524c51b0a4216ba521d05909d10ab615682a7043504be16b812e946f19dc0d94833880220ca3d4c7a906260c446378c7f068a323a3b9c3110ee631f2019c0330ec528d6200906094670d4c5934a23867e288a518ceb70df128be23b8ca288cb11943984a2d852a0c1a0b3c0fb02cd248e1788922944f00747c04a2388fa0c720d5c2e70355097616e825c932f08ac1468996943317a46f58f788263136c0984a098c2a063c2608dde9403354c1d78b8e84bb08b414a825c93ff08b414a82f704fd1dce1898c8b0ee60d1465549fb88021f5a419c40d0ea91fbe1798ba28fb729b45358dde8f9b100c2734533972a138a07fc0ff0a36144c29985808f0f12dc2088e2e8a67148420985330a3616ba3a9c0b116dd0f4e3f080330f0d03fe07f850308261d4c07f83d30a051d4e07f87530a0503fe18e8313062203fc1c787da81ff18ec18e80fe8d57164c2ca87ba81ff104c07f87e087a70c7420887d70d5633cc1e98c3109721e1c3f080af0b262dba3a9c31d08261d4a2a6c2f918910c762a68833063a1dcc3e6431d8a9a27ec1a788330fde0c4c1888773154a2acc18e854d08c61fca4fdc31110660c4c63648338a9a0d0c1ad83130ee6320a3f7c54d06260c44645834318f91f9e25d84fe8f9b0c4c18887cd1a860d8469f47cd869e0d246a5454d8a9a081c64c87cd068a0c4463847cd862632023d2cc99068a31c22a6c311062615343b9875f9f360d441b3835d1a851c2e1a1834f1655075e01c81d68a9b144c28d833f0a9a0c441898fa30b022d122a6c5130a360cfc189870b06861532385c31106260cfc28d8513164a2ca41a7858116551aae007801d19e612ec05e45fd86b62cd22a6c35b0b02))) (q (ReplayFast.packedGroup 6 0x32542ac820518d20f04338836312ae307a0f1c207162e00d40e0853d14ca299c185855f05623254384838116e60fa465a8a3f1d0e0d44650820518d2291465785310426074c2c181e30d1a1c0c13485bf183e0f9c1ef83211c42389a522c381078a09f251fc15f0aaf081463443ed840e2c5c015853d000e01bc0398c1f191210946258ca085630ac46548207162e081463483ed067e0d341b18c89194237741f78ea3087e108465a8bdb1996307a1f6c2b1195208146348207162e00ac02b8a3b010a1954755855719110f061038b170056015c51d80850cae388c5d98cb90caa38e4349853d14ca299c2108e5319120dbc61183ef07da2f6c65a82410ab20c840ea8b830a62307c6578445078128ee0b2815f19423a8c5ed42b185622dcc04f8e8f0b6a32ba158c0c714c628a458b836501be16cc1584a2b860a32f2514c20318d218446508a279d1228963068cb89447285465a4a2187de2ea250ac3e3192928361f18cb493873d3c6574957887e32823f9c61119411f8665087c18c2232f41828c688f73080c3088c688d871b0c01b8b730f571db45ed47a185ce3eea3c0c29b0bed11d62538c2709da11d2229c02d06ba114a39ac00b000e0532217c4cd085d1c2e1a8870a892b0d5c39a448d892a123218ac2f70629017e1a5805e8ef340347d3475d8322255a3a3c2e11db10b8e57d8fec858f0b8c3a3422f858e08ba127c2d1049d1236250848c85470a8c7e24749881a194e3b78ce28c730b9c7ca8e74844332dc1108baa862f148c28e85ae85d311c4281421f8b5a32da010c0210ead073e2f5821e81af132c3c6840d0ca500863d080210fc2035c20682e105fe37f42918515141a3e542d140d785fe1d72010c3170f4200843e38fef0f55008618b87a10a4614740e782e905ee16bc010863901ae1de41fe87488c730c5c0e782f7004218e406582ff175500863cd87810f8212bc2068020839f0c5c31c82e10c2a148c28e81cb039e379c3f985af081a297c50789c30f3612bc83185e30f720c141404a0f947628741108a5e8fe718541708de7062e18e43f98307142a080c4fc4a0d9cea1fca504c2d31ecd033623580cc940f11ac82d47b98bd616b43e047898f721e22172c2e50bbd1e8631d87a094032dac5b2835b16d91e8625c87a10a4614542d18ed4862f064430a831693fb10348384749895e41c206bc0150036035c0e5879b0e921eac2068ba118a6088464949fb8f1a032c33b49c38b5a1e022dbc5b71dc126ee219841e8f7302b405787b89367132c715496d969230dc0aa8c08922f132c23384ad09c923860568198835713040d547eb8b261ee218bc2f90fd5088e25b87a0803f072c00a801f039e0524111814c84d709ac18b48638976416a3cacc4f18d60904431477f8f2a16543bf474d8cce36f43a6486384863eca3c4c77f01621e22419c41509f51fce006801b01751fae1708de68fc3063c30a82e71bcd1f76006801b017629ec05f47db81b22c62159c2b304fd1f5e3eb8d270c0234ca3ebc6030c12366a3e7c863106a164c41d47cd8f9a2bfc619815f17851f363e68af502b62f923e6c15702aa2c8205ec70b164900460088007017909ee26c83331ebd00ce17c84d7201a41ac69581910c2a0b8476a863b060e09ec01947bf98d231843028c628f77048422e821c8f6f16a460a47b39d8e0fd408d85a9202d1ea622e84e48f43135420885008f270b7c25d8b1d034e1e46835876d1a551e362658fb48f0702b448b8f208d630be4358477d866611323b9c4e70edf1bdc6db90528b4f169c0d841e38056015c71b81e28ebb043c3ae449b9eaa126a046c093011a008a3b6c09f0086003a3b1c0671d691d6e2c2856b0a51009e02980270d9d1d5664a8ba901ba2c5a3a5c4d10e951d3e33a87270e9b3d9455880ab0b223d5a3a5c2f51b7636dc55d8637018e16a47b7400f801e331a3a3c00f1f490436007810c8d57003c6e24699801e407a20cc00f083115ce0078fd08ac7003c735454b801e3e222a2c00f1e6514a600785288047003c011452f8aa6015c015854503c614bc14780848a5f14bc5bd86568a8b015c297802b0d2a1a64711865903aa0a4404242b180ae0ac43a344238c7a043a149c0dd1c8909ae1358b0906862c1a135c35d06a231b2123ca6d0d56091c13580030c2e0aec30a82c90526096c2a585d90a82293c2da8a5c85271aac12386150bba1512135c2470d5629543088a3e848f2964103824684c7098c2ca859312cd098e4e1859712d9091e52c86ab048e098c50389fd0006185c15d82c30c2a0b240f9826b141a41545da82590ac6159461182812106108a135ca070c1e27f2131c9fd0ae607cc50682632006180c507424794b21aac0f9824704c615cc8018a6114ce180c51f424794b21aac0f98003048e29e4135874b05262a02135c00314de29c416182c906c60d741a88c4514e629dc1f283e30a7a1d540db8a2114fe0a04541822104d61f02149c00314de015c53884a30932124424f8cbf14e614f43a68a751d360a4c541474d800629bc53882c305921d540db8281150609ac3e7424794b21aac0f9802b048e1d2c3a687550eb61d8c56a8aa30e9e2a423b1c02b0e9a1d543ad82c905860a0400182bb04b61d8c54a8a8b048609ac4d947638c1228fa3adcaa115a62a3c5748f431c9a39523aac2c30592) (q (ReplayFast.packedGroup 6 0x7e0008c7b005232a40288b17005a014c64a805718d2007c32b8e0d063209d41d38caf197a16943128a24803f00a40008051006a014c1c98c95162e32a400f807100c1007e014803500020144029839307322c5c02b8c6918f632a42a48c1f087e00b464a86b317520214031815302be2dcc00f87aa80af014458b80290002014c02b8c9518f632a42d98cb5010200a401a800100a2014c1c98c7b162e00b404183ef0ea9014e0288b17000231ec0148ca900a60206040865680a7014458b8035005232a40008c7b010e0dcc1f28333066a32845d4805306360cbc5ed815302ba3b5c60f408780a22c5c0148ca91912016476086cb00a22c5c0148ca90002020463d407180a62882028c0291952014465781e3006a00a40438ca880a307f462680d1196a07c462b8071005232a401a80df1972182c650837b00a1037e2a08cbd0c4a37e2068c029195200d42d98c95010f0e2c3f04055805232a42a78a0c806b00d458b80291952000463d8055010338341fc4055805232a402a87e080af015c04040558cae000463d8035162e00b465e808702a6021402b805500b2315c60f816b1911021e32b8029195215e40688c8901be32d42d9808681bf000463d8035162e00b40148ca907de2ea43598a1481a31b2c0008c7b006a0cb458b40878e0a325201ac03500ff07c462b4035806a00de0fe8c4c806b00a46548035191200dc65785b50b62288a01bc029195200d4644803700fe32e42a080010d2a080c3dc8c691942034460f8cbd087e05cc8218b990c4a11ec28b803b1c2e167a03fc029195218341018c6880e3000463d805f8d9638347614035800231ec01c8029195214b41018c69006a1b2c3688e230d3607541468e4a806b00a465480651d8100a61e0855707ce00a401a8657006f383401b40519a72322201bc0011d8631ea01ac1f318ae015c0008c7b005200dc5ed8289005a01ec7a18697010a020c6508c1f02a603b41bc8c89006a32543aa86c3001a007c35f84210d96394a01ac1f318ae000463d853707122e040ea8bb3047232e47948bb4805307cc62b8057000231ec016833f068e0d741ac8c89194232542b2837907ca307c5da826919722ecc346869303be0f8c0744001805232a400083c0805300045148b16800300a4626800103fe32a2014c029000232a429e804b006a2f7c6444035806a315c00081f3195100d60148001195214f40258035192a0e047594035805600a40008ca91d463284212855f183e0a4c5d4806f05610006014803500020ca465c805106fe01fa028c001192a04440268c4c8003037c62b8177191200d419f807b00a232540888c4d010e07b4038807518d22ea43aa8c1f00be390c000411181be315c0bb8c890aa200ac1498ba900e2021a028c035067e00a41bf83c7078a32845b98caf02223134028815302ba05ec60f411187860f1c01a837f01be315c03d80290096021c0f6801300ea061c39b811081bf28ac06f417b81da012c1e383c30e6e031206fc035067e00a4634852f189a183412b8cb8810f05dc6448551039600d419f802914ca021c65a856d03de07ac6348c4d0c2200ac650837f192a0a4c5d4817b01be2dcc3b681bb03d239720bdc02b1e75021e0438ca10c2205ea043c087006905de0bb817b83de31a20bbc03506da1fca01ac029184632e430681e118d200d4040c1ef18ad00d66348029184632e403f8203162e015c2a980810052012c5328a6702f619146f78caf03c600d41e383bb078603c40768b7308ea307c0e98051191205dc3464081805229945338203162e0d9c1a983651942322464a817b006a191407883bb078611d203fc60b194100d60258d1d0c8a044412883c7078606a2014ca2b18d200a46548a25010200d46448a2b18d201fc0148ca917b63a2458b8c2b06a615c44258c4c810300d46448a2b18d201fc0148ca917b60cfc1c28b1700b2020201ac07f06da00d40f0cc2b189900d603f8a2b18d200a46548035144e2c5a030c5b3196900d60f08a2b18d200a4654806118ae00d42974061945631a45ed807b005232a438c86910cb201fc1b68a6514ce30b47e98079183e10cc34b8f3d00c21d541f183dd20ee0f2c20b41e1945631a403f802919522f6c2a885531912315c1b681eb185a01e40f88c4d183e108458b8e030e3201540aa80eb04ca19b2043c37f010d00d619f80291952077402b835306ca322464a8035008e0f8c5b982130d1a1a4c12081e0842701fc0e989c2806b0dac657803504261b045b94035805232a45ed803503ba1bd4346869303c20f8c120c3e501d1078e2da8c94810f16cc64a40818d9215c203fcca100521f04654406186ca0f9464a402987822f6c0f18081010e32545d480dd0052014c10281ff03e631a46268c571476090403f865700c2388c60f81d506f2141c6448293869a0a4a043c709040a2dcc634802f040e2c5c51d81ff03e631341208086810302041e0c207162d020665081e317522f6c03d802902c208140ff81f318d206246268241010e32543aa8363010232241b78804810f315c5d480530e122dcc36786570caa388c34981d503a6141c65781e1010e03a2040c0530102195471c8d390781078e0f1807118ae0fb41f341e383c60f9e0ff8c4c83c72f6c0f183c183e6315a0f1c207162e078c644836f1bba0fbc1f28421196a) (ReplayFast.packedGroup 6 0xaae3f8801f803e1fb415583190fb21e9c17a841885570aac1e1431b8522184a161c4d508610aae18d832f0766062c18583b108be0aac1b482c30f450da618c832f06360ea41b7836887630c64197831b07520ecc3ea836f0fbd0ea6266818b061e0c3425a82ab0d6e117c39c83b086df18ec1114369865e062c18c830b0fbe1ebc22f82c305550c6e19785e9099a065c0c5801f063241ac08d83a9063612d437386d706de115c1e080330fbe1ddc3b0840b06d10f0617c850b00010dbe25484d71cae10441b743b38316007c25987ed06320c3c18684cd05560ea435b845f02361ce483583b1a0a61e7a1d4c30f061a1334372831a865f007c3f642ab861e0c2c18684cd0bd21bba00fc75906321f64205801e81cf1d2c3a7401f803e11b43b883190fb2115c1b486d50e2215ec07387f71fca3b52073c01f06321f6422b846d0ee20da4369866700fa0aac3c78c310156039a155c61b07663c5c3de401f8556007c1f342ab8556078426984310a0e0c64197879f0f5e12c424483f9085d0cbe26982ab097613f4283831908620ff461880ab061e0c340c684d1003e0cbc258859318210cbe3ef83f90eed007e26982ab086212ec27e82df031e0c641238507074e0c241858f09084a17746388c6d18f20f74223801e85570c6428383a70a3a134c1b784310a2a0aac197876107520fe426884808557141c28a84d308620e9c1b7830906321474187830d0e8a1e5c23a83c107f20ec415587650db23e1c35c84d10795147626984310a2a141c18c8785065e1f7a28ac50706320ffc3ec43a986120c3c186818b015e0ea21fcc3090616054c23483f88a0f1e1c3f1448985aa0f02240c7771f0e1eba23ac5910b263b543cb4431897218ec27f436f895213fc31d836f0f2e12cc3f4442f8ece3c243ce442b896e3bc2214c247094d10963228c4720b9106622f83c487f301f45868c7107aa32021b4c309061601f41b4408784ca021a1f8c5f700010fb61918321000e3fd2073c3090616039c1b486d50cc50f9e18c830906161d443a1857b08d231c464c8eab19010f56020806d01310cbe184830d065d0f2e184830d0f3e1e8c3bd83ff065d021e2fb8086878b0c3c18585e91a0e133437443c186120c3420285930d7a3afa18cc3190eb10ece25a87f68633104c1d987f7078a0c6426b906b023612d40c583cb07821f8a1e5c30b096e0dcc01484570fda10bc26682e50dc50c6618c87a6878b0c643d383c383c21e3a1e0c309061a101419743b388260eb625c863b1cf10c6e187830b0bd210c218cc31909720c6a1d4c6eb07650e2e0c6830f061a122434581b0870f0cb406381b319c21a242f1873f1c36104c1bfc3331d62402a1bcc4b710650c663fb83190f0e0c6482d84a9097613440c68309061e0c3435c86d90e4e1f8c1b58745080a342a1b9c4b71c310dbe25a84b10f150dae2c98ab0865f164c1ea432d86661eca18dc31920b50b0e18d82c28633115c235847106321dd4267830f061617a418d8428863311ac3f68457099e0c6418dce070e76414a18cc30f06160484215431785ba394217dc0c31c162822172c30d061e1ada163c4111c790b0e240847f0bd210a2158c59b02210a4e2dd87131dc101fe0398ddc80c7018c03f405f80ca0d0c02f855a851301041c38f00834f13741ce84bf02f20a2416182bb0772003c0d34289831e1494253427585be1ac2061c4ab018509a61738f7684a31c343878db71b7a40d2120c4d508223b22109c40d0e0107be4dc88b501f6240a0f6c5851fc10036006876c811b003404641e9801a1d6a0f1c00d0f2107860068792801f003400741b7801a06da0efc00d058d0436006810c83ab003435541d3801a1a620e5c00d08310726006857282f700343ae4179801a158a0bbc00d0a9505ae0068544822300342944023801a008a074c68f0a69037e2088cfa81a312ec67d409d85ca18a2043c5ed0001020e2fa80008103083c822407f87522d92038cebf0e4e36dc772406394a60ea41d640618992014202ac2f3095a27f2028c40d20dd00862f58000803717a4000401582360bea006c00d00421fd2006c021001a0b7c16e83030602145429185a1039232c42ca877f0f2a1ed2006c0210a46147428a805100aa01846f385af048e1684006879b125e1e62006c4a3093212443ab800d037a0ee400a85fb1f3e1e2450d85950fd500560e5800d002a072400d8f93081e02ec3ee900b07e23c9c1b8836f04160a6471440618042148c28a80610b42296a030c19100aa16543cc4055835a01443ab80210a46147428a8527136a01540658a1d143e379a02bc47120b5015602a87c7081a132c83787b080ab148c28e85150b5e3dbc2cf87c30b26297452d8de680a71264251824708260fda028c5270a2a148c17c851d136a0c5c17f875700421684028879b0f3216b42ca8dac80a301447c587b080a3032c2d68bbe806f2eac3ed8b74806b12f4317402988d639ea00fc6010001001602d809d000900060148ca9000231ec00f835f162e00dc5158c69003e000463d802919520d5c64a8345191201541ad8ca106be2c5c01a817302f2307c5ed87190d1a1a4c5c1807e806b28ac634801f067e000463d802919520d5c64a8345191201541af8b1700da0d6c65081f118ae3ad404c8bdb00161c6434686931706307c21f83e51c75))))) (q (q (q (ReplayFast.packedGroup 6 0xec419f81c90196101451b847f01c5120624088c88953132428383c1095236ec37b847a89531e3425488a48a4b2294148898e8783252425583c08a470c3c012450b85f230bc79a817a89c33c3c2e387a0896b39644f9417b89ba2eb40bd448980260cf2240c88713f6229223dc0c309d2119c45e42a9881a18e2149c4af09562422136c57b0525009601289f4825714447524025855209b4012812b09c107562fb833f000104ae01282a9096e07540c884d705f241ac806812b08f6091c1ce84a7083e37fc748824088f711c41b94055818201545ba42a984da219423d82a9080a26947f7894888f7009417c81d504da065c2858ce7096a219402a85a5091232bc19f8ce903910aa616d82a91fde1202154c92d1c8e2522136c02503aa219413682a908f623ac46984b700ae149448245218af614762d6829288f7075466b810118623c2425b84d508220e7402b8267048e3a4467a42a983c234ac67388eb018e23f4815873d0d52020446f426d804a219423d826d11d6242446980cb055109b601281d510ca30c40558f090a3a148425d826d00ae134429189a513ba14962d6857b08160a4a291c593080a33e430e857b133d11ee0f0847b1211148625889ea8a3b174c4e245159ce61c82245c2a5209511ce05c8e0487970a9410543c3881640f213ac4ad09ce38242414025804a09d443283c301b626bc4e585d3130a3e34107868512290f0e43283c3125a24841078f8d0c56234c3978e050d4202ac390427590ca108c43284ad0c7a29b413a84731f1a0f2a19fc5eb210907262f589d28127122c7cf405580aa02c405788de80ab25f40568908804b2194012842307860152012c8650a0e07540a982f90c7a325c26e8dcf0392105c0de85f7004a0cfc04983e907ca000458c8cb7191615547a680590da2196c042405580aa254a283c40d13dd12262c9859512f911ce48a817d11d507560ea89f4803f185c6c54005803e0012204c01f08e5085600f821483ab230c20481d4879f3b740a441d5879e243c24481d509c31d3c3a5894c81cb01f407241d5a0d634ac17c84b70822034c0ea80ab139e1644130d0470dd907563c3839d09ae12dc25a8f571c2e164455887310cfa337c80d80f904c21de40ea831f08f1098616482bb00061a8c13089c489873d5c6f78e1689533ed4715899480c7018c5294489921e27ac3108864890318844d2441b9eae106c70b447b9a56031c47582a98b5a164c202862d0b720aa41538dc688eb1d2c33a442f80fa40fa204c409079e219461880ab085e3fbc4d4442f925a248416c85951d32089c350847f0e5e188a212c677157509b64a4826d1259106e7928dee883331f427c8c7081c7032c071865f0cc236ec36d8cd91f6910260f083ce84db12c413642bf857e27621e7c3cf13e50f9e2ee8c9e879f230c31e8467145d0f2e20680ff12c10f164d78fef12a501564aa805512590c2614a83088787132c261805112c10f060be892c876317ac49c438b802e3ffc18a43378b2a089a006cf05001a37f20bac40f08f500ce26b82f905c218ec019817508610cbe6de824e861f0be4134c61509ba09d413481bc861b088c7de430b853209fa184c2dd045a340415542e58e7e031c3448aba80b7330c02d8aba857f17dc010412994623e1207ec2bf0b11016e00f85d300b608f46f18fb30e6203ac07e867d02523d94321866e85571a0c39c8f79198607d62f1811b002d06fe2a38320803f0b9415584c9003e12bc187830d1e621be427383fd031607d422b86830e720f9c7c387a71dc22aec6618f790b5206fa172c30905ca0bcc3b442e58612007c15584af061e0c340c584c903ea118c3b58f310df24144172877486130aac264801f095e0c3c186818b08ce07d2172c4e707fa115c1e241bf818e046c2f183c283730ccc1ce840f2011007e00f82aa82d70be426d83b10a9904c626d816b037d007e3c7832f07960cbc1f3832f079e1fdc098801f09c206e4184830b1e0a37f408080b9066e31b41e38c7e83730c2418583c11e0a37f46368101067602e2098c32f079e1fdc09883c106120c2c7828dfd1e6a040417281b9013e008c0398c6c85cb132422b87a7031a0bd41c582e502361ce434186f91ef23b8455d8f710bc616a406383fd0787125c7b04131865e0f3c3fb82e70982115c184830b1bfa3c1c19983c30f4e04c420d852118d90f0e264818d05ea0e2c172811b0e723f5c22843c185ce0f0c78e83c1035505de09a80b91bf9042630a818f09820e74253841d08360b9c1998339067605dc78e80b90356380408485410bbd02e605b80b900450fe629d85390f410f3e19783cf07cf116c3f643cf879e1324256830f061a3e1c3d3818d05ea0e2c35c86b702361c9c39c8dfb0c6a34943e585e3002e1f421e7c32f0797119c3b843c58e720dfe31a86370bc616a41bf4369841e37220d3c0d3034d0cbe19782ab078a1fb41e5877106d23e1c3d343cb895a1324187830d03ea12b427286fb0dae0c241858a4114a2291c1b6875908121f621e2c32f0fda1e3c3fb83b30f4e1d647f787c48787012c6118def0f410f061e787a08767136c2a682f91bfa3c141d8c00d07710ea6063827a86d3132c1b4401f803e1fc425587e286d306341b4436f85f207221b4c30d061e12b40fa432f878a0bcc3e2431b8bd20c6a18cc40d20bd) (q (ReplayFast.packedGroup 6 0x2bc7b58db31411142e0558c3085271034420421d920e03ec4de41f5843a07d417c850b04d2015422e84c9120e217c78f897a843b012402a809b0526132423384e50dee36dc18989a483eb08740fa4533881a20a210ec5330aa507d60fa8049013507d602a81f5043a151a0fac0550992012414981f48b4f37b4315450b9826015402480250a161bdc6db85a70626269a2d3c0550092009428586f91b7a1bdc6db83130c5625722a9c55300aa251a2a3c5530a161bdc6db8313125107d648481f5129114ce3d68174843b12bc3d688ce83eb0bd42338f2d1f063ce410e89d303ea26fa285c4c70f510ab614a8170854f0a545b04233854e3d9a061ce5f0466045202ac0550b4e1854260850b0a8e012404d84ab0aa6030c37b8db70df21a7c15685328a8f169c18780490956026c2a984010a8d169e024809b08ba012426f863d145d015620080550b56169c2d584ab0992117427285b10df21a7c37b8db7055b0ab468345b1895603fc46b45ab8956132422e84e50df216ac2d7c6671efa20da2d3c4ab099211742d384e48b5703fc40945a78dee36dc37c86670b4d015602480548b4f3d9c1538d0680ab219407180548b3f17dc00d455385ea1eea299cfe3123114262f4904e892f245c704862a80b7378c3938dbb00b512161bf850884eb100c13a447b901e02d441043b7880213242998630851f047c14785a683b70bcc5344049876e3e5c02483b7108210344ae84df099201442738701134e1bdc47383b31b7636dc23d8abb19863de477080c70236178c2d4871f03b63a2c24b43b7809222ec1db80c91f210ede02483b71175119620684650c550ede024885f08ce132427286f71b763ed44a38f2b1e5a27421cdc2f30aa9012620080490aa616ac2cf80b1090a22a42cb84ab09be119c82f86690df2290c06386db0b520edc1cd871e890b12ac242459f8b56154c024859f108d16ae2a9895e8b43119c449459f89061cc436f82bf09d1166e05888cc8b330ccc00a45798b26165c44c45738b26165c492433f818215c45ba40498092118c19f451788ce228a19fc04909be0cfa24ece6716fd059e14881668093100419984ab0992139c37b80150092334425583330992139c37b80150a8e154c24e4049876601242338516802b36dc6dd84d91e36330c00a8f78893b12ac26484e709b2076c2b9891883b7132427386f71b76136478d90631986005624e8014809312ac26484e70df2199c19984d90766154c024857112be165c0ed45738b2e02c40edc1db14850ab62cb80b10559076e2d481da8093012440945718ae202bc05888d68ae33d44409446388ce118c45a4517914621dc097889283d33a440f4425585a6145a126c255049905de0968176862f0bdc18b40878842021a2b6c4bb00ad0dc61b88ef687ab0dc41ea448d893e12320e7c2eb039d158e16b87828aaf031c6e445558b5a119c5d14553895603fa2a8c0eb0009121613a84830b321214667454f911a3df4438401d899200720edc6f91e321bea0d5c5ad108101267be882e808b076c0248045035507a673381e888971594225454d9a523652110c22118b1152e17b8a2c895312ac25445498b5a1fba2a3c0ff104511f6772882c867f11f419f45459d2a331229bcb43186a055460043318abe0cc2298c04d1ff914be2888df28a5b181c00045239ef221fa09dc4d9077204ec0bc444f859e148c2e5844e829f053c5798b0502c62c32294c50d0c81128625085228a4f1e946404525895a12ac4604523893e17541674517845603ec357450786ce0d6c59344e1827608da1e2c3c5195512a620080fe890339fc062447b82fa24a2228c56508a10ebe20683ae88df10347b8444d8806241a204c463127d0f161a28c8a878331fc647834506a631bc0208b0a876b101c274433f89be0cfa1bfc1930f910dde40d880901f6213219fc417146a3232196c4cb1ed10b96063832c857f119c404424d80060932154cf15092a28cc69f4235973a113208ec1350239077e172837e839301b41bb41758956251a08ec12d004502362378023011a3c2a071c02510ca18ec071811d057e373c1e2411d90ca009431d80e3130a026c48a80ad05ae232406d89cb01f6066433a86a5057e0f1417b8985023a26ba071c09b01c6219208ecdf10101038e487840d09921c044c040c9862610345ca905e813700940648de909823bbc04d8dd710ca038c1118b9a81c737a42608eef1bae043c1548b9a8193026c064829b05ee0094260866b1e6a375c270863b1e0a0404055852310ca047405c80e2823b022c09981e504fe0a1410582350c91038e1e2894d0a0e27ec4d440c9804a18ec260866b0156148c43280c90789026e01284c101363bbc2c8866b0156148c17088651276032408785f700020ec419f82f10446038a04dc0250c76130433580ab0a46185443283c5013602dc0648299023a10341e28481039227ec292846718c205d462f41c9925a0c7482f411d85320bdc0c781df062e07940e68ee30a3e145c2f940c98bee00041d8833f081a27ea04dc8650a46009431d83c5098219ac0558f35031e0b8430a8fa10392026c05082f705320c5c270850708f60f0424086f70df227ec2338dbb1b6e1b6c4b089a50a4a19a46618f790956165c80285e70bca30fc064811d076a16ac20441c989520afa071c5f70002) (ReplayFast.packedGroup 6 0x35c0d58835200a083c07f84571b920ff41728a3484db113415f800903960ebc136840f9fde08c2136c26d0996035c41b8d9d0b5a083c2ab827a875f137c6eb8a7d091e3b7c7d6871f1d22399c783863d0bb2340a15fc44d0396012415f826d85e209b20efcd9d04f6103c0ef42bf8092132c15f84630b42032c0dc820f0c7109b61d7845910ae16b4203826c88b3132c7da8dbb0dee11621d7c4cb075d11360e5800908ba1132232c64b0c5511764a38a7d063205f4415444d839600241db4403841e145431543b79056032444243af84f606e406385a90ba90c7604f8022863312bc468429389ce3e142994275895a2542119c5ad0b6d08be6848bb48397002c4c641c38ede41420b5c4010525015611689928017002400580551256257c265884304ea268c53e88e91e421a1c78f86750c0240ea02ac00b001224ac4d684cb1e0e23a4421821312bd002e005898c803b0e7426c848480170024005801d099605ac23385c500aa0bdc11682950b121bdc48b84e9081a211a0b5c7ff111a0144454410b895a26b202ac999092e256a00ec93110fe208c18e8918801724ac00e84cb0a2e002c02a84e501fb12bc474405585ea132c37b86f91b7636dc33389b30c6a330c2f1811b002e23944ad8f21107d00764518517003a13a42068842803b24ac0c786150dee36ec4d98993052a03f418b4009801200747c38dcf03a90076004801d1136042c02a898a8217002400e889b107a119c26481a711c63c7c4ac401d80120072030c8d700c223ba00ec10b009207d445088a50ffe12ac20084c708b60074271889d0dee1be414a8db70cce070c683823310e1042e08587ff099210340d388710e022232085c10b08ba210c08581cb08b21be4333822f11d1042e421846702160b740b588e8845f3c844af41cb8396169c0ea410b89923c7c4af400b8ffe21c478f888c80130024085884c801308bc0858f87075e0c6417082a52052038c1708f8705f2042c0c8836f09ba373c004800b080614241db44038c2a0e7425e84a708060b3c0e6851f083d100e2e68236863300942848318875f08bc187c4df09160c3c31e431991b20ebc47c42a3815e02b44b3422f821608bc17982a3100208c42aa42a389920324447821310e508be187810b054608bc18c839b84620e6a18cc22f0cae0c6218ec46708c90a8e08582df0cbe026c15188af08b617a4256904e8547069c0fa422f9002223c4578f8d10e5069e26e82df0de2069c820410b863a042c17c8ee71f0e1424071410b88060be47738f8701c6131c15082dd0cc23f8c39f86df06de137408582a31f9a02443138189045e115c1ce8f5d09c6113440d466185f23b9c26f863c88070be477384df1e0e18f218ec4030cc20c7418788768cc30be433080c906261cf435484dd037a031c04088108cc30c3c18e41c385f20b7426e904107724034069810d20e6070c0b88fda875f16541d7465f82d601222d3c2f9052a3764791431d89be18f432f4319863a0c6440f88110b4e0c4a0b5c4bf185e05ac0d4465f85f2261a32dc4a32099100e32d81f5101213240248509117a225420187008cb7196c17984af1cb2197a32dc4af0cb605f441b465b85e612bc32d865f8b5a2e8a32dc657041e13246ce827b0cb316b42ab4657895e05f2284c45b095e14221dbc8f1095623d422d85e9076d192622d85088c8713242d6859719d51176451845d1351190622d890e876f16b41db46398b52372201dc03b1cd9085e82882170ded158e10785628c273354429427184e21622216c5d30c261c6c38e86e11b7a10b2316c62d0a0f18e428385228c730d541b08363165518de64d8b1102c22f5a318cbd317820574579462f967a3ab41a78b308c5b408c59d432580960c92314c077029118960768e4e896b054c25a42b3856a0aca0edc1db0e7112d623084b48c3b13641bf42e787fa16e2098c3a50261011617384c11d3a0112308c5f7202a00020e3c2d7044d03f616280fc8207040c0858022838b07140e386b48beb104c2fa454f89a6185425c85fb0a9e10c22e5cc310b823b542a0863b09720b8430a8fa10b46028c28f85850b9517ee25c863b0a0117d61998741005117b616d82d910dd179e6dc8f988bcb2a34683438f88d60e3a2e3ce91083d101620285c680ff01fc1fb45df9e5600ca2eacfe7036516fe2f48894843f087c40580db115a22fc44b82d1114e12c605885970b7e089a10fc21f096115e673c84ff0a9f0f7c21d421f9daa17042a085a30b0a18ec2a7821f1141153e30a84b90c763b542e085410b46147c2c285870b9616440608579172616b42a787ff0cf610143278b8f153a104c44f45cb83c230c40c784d5094e1f9c7f48fad1da6107a2e3ccf90b7f11fc67445b5840e16ce209846b1f9d16c625c8e2e8b571274649455384fa09aa291cd4b1afa0d7459e40bd9f3a1d7c05e44b18a4612c431e4523896222fc46585931f7912c62a984b1112216544038acf10ea07844418fef114112c62a984b10b4a164c52d85ab097630c416f81e11f4202ac52e80a30b620b6424187270e5e36dc3508e990ffe21fc29184051b7e414c30284d51e3632440128c29193516c63fe8ce9111916ae2c980c116de15e62bc80b1015e21ba2bcc7f9016a1ff22a9c8c10b4a22642bc880d0162154c4458fef1151154e0f090388a8f))) (q (ReplayFast.packedGroup 6 0x18246d341298b9e1bf46948d970c1e34ba085c5eb10a503f60c781a11f96397405f82350146111a046c62d011a03f429183591aa903f61b28faa81af028422740c9800a184202dc00513050126024805b1e122634064842100b6339c2cf40c98192016c7848049081e24ca064c05b1e120124426405b800a0124064805b01b62112064c0d7000a032206bc00505e6035c433894f13aa341c06585e681af012406b861b05be18f457e40d7800a035c002884f081e24d206bc0d701b7001406d40d79e0e21aa05bc005138d012602480b7000a0124064c4211b9e184205bcce705c9012605b892b016e012417a895f1a0e37b412740b7816e01242668e310e720cbc48f40b79fde20ac42180b7009230c405584cf05aa0cdc41b40b7800a012430d842300a1012605b80c9009226b405b80c90092254406480b700923fbc4344049897e30bc0808e050842063c30a8048819300144d58005129e103c02840b7810e02dc4d68087016e25447f7808710d202de11c8746810f0014817805080c300148164051800a219a024c39d09aa104425385c704cd002e23b8bd280130e7472d40058992001402880610092002c00480fd016e1be43338f37010d02de20684e6810f012447440618092210a028c00b000a069c02840058092001445140498092032402480510016069c1cd4049800a0184024817d095e21da030c00510110126005804901360be41798005034e09a4043821680933e1c05b401d9d72006a005c049003a002c030892b081a0c4c17985ad0e7a1cfc4a6891f0d521b7c73884e9018e09ec204406180160074002892b081a0c4c39f88850dbe3dca024c4c9001605d414986f71b6e38c4495401d9056002e005816b01ae01240bb801d004a1034265810b09ce1be4333818d00c2132c17a810b05be12fc20684e70dee30542d4832d018e0e7426c85991e1a091c1bf8128831b00140cd81ca803b012425e861502ee001406b816b031a03f400e89a8831b001420681cb0996139c37c8667031a23a40cdcf37042622320c6c005013612f430a801c82ef1d2406b416b9fde035e421884d0092035c17884cb1c621cfc34486df0366031c432827b1b3a0ed442b40d79fee0bc4265818d1c6216b439c873d202e1aa408d8121000a200c3fe820f04e6089411481dd05ee0c2a024c1771fde05ac02480d70ca6269206bc1cb00920bec06b809b11d505de024886502ee05ac32941779f220bc4024821710c904ce4618143116101260028048825b159c1424129817206a2084cff9200d035e25581c2816f0b7c32f408d88ae141a043c525043d016e0e5899080a3054c0fa404599b6016a00ac7d7195d00160028087123e20dc7f7895e800b002c0468015010e001416f80450996103402889ad01ae3abc4fd4045926609d44a882d1081a02dc2ca8dc108ca24ac2d4857b0e5624fc0dc8946802b02342068005011a37f402280ab13f6130416f84df05ea109432980c7013600547d08f970f6e04b200ac4d91e0a04046fe80b902ee0424682801508ae10e2022c0051e0a04046fe800b008a0234043893305a224ac107840d09920bcc71885ad09621cf44a386a90c9e02e411285bb011607742bb83ca811b021c415818d00162134002808d0bba21a47248595054a210c201823b015634cc70285a4811b002c002884d05a2021c41584cb031a04a47c8808d080e215c09988530bd6265c67083a90135023678281010ca6026c152808d1086148442b4129800a002c42682d1010e20ac265818d0252100442f813310a608ac1e9884282673c140808dfd01720a6c17b813310860f4c0f28ef482530014043882b05ea132c094809b03363674421820f0c8641241d4885e8337138c37b8db70626210a094c4cb0ee50016043819b000a04a42578fef11d104a6265821301ae23a2002c0870336206c11884cb0252217c17a8217000a219422b81de833720ac18c88d11e42199c37c846e825b0e9438f40b7804a3d6426381aa811b069470280b7011903ae0968137046d02ce09b8dd2800b132c25784e50a921bdc6dd8cc30df2199c25782d70336067405980eb1b76063417a81c50009021e1878f87041a076c26480871302116c78f40879b9e0c44043896e8623132427541db801208340c5884310ca076c41b420d8992237417c88e9041e137432c81bc83b7373c42981db0c2506ae206831081ff0edc106400b8472002407f84c7001606ac13a84211eb2119c27241ab801606ac22e8fbf1dd5002e11c80090016118c0d58f0711a1103e065901c801708e40d58f070016103c11c800b01fe118c0d58f0708421904340881a890b129432d44678dee36dc7f1800a88c712bc11c80ff0c92002a22ec23901fe002c1788216800b330c0028aba88b7116c3208213130111662cd8e611239109e0008c17084e31fa226c0c51bed0ede001825a817b3e7405e875f0e1617f21d7c34d1add07660ec8fea85cb10842cf42bf986a348c0ab8c0083370b5c257819a822315f42bf8110835708e40d580ff0396002415f8fef10110afe3fd840d08b6415c7f1426d85ba152a0d5c0ff039600243d683b681ff00240e580ff035609b425780d710c909b604d890e83570b7404d8865004a038c4698921025e158c818894881ff03fc25481ca81ff0afc22681cb00120ebc1368f5d0996) (q (ReplayFast.packedGroup 6 0x5f20cfc0bd014a143c190412f80c6136c1fa8db1014903f62f588fa80c7018c7d7805b01e7104c123406380b6136c1dc8191059e018c247874109ee07d418381df053e03ca031c05b1d42136c1dc812f03220b3c03183050103016c26d81910af1018e02d82411d42136c1dc80d3044a030409d85f51f0e087c18380eb00c60ff427c8081046a03f415485ad16e103f62d280c1012608dc07e883b05b6391a07ec4b3041e02d407e819e846f207c40882d91c8d08d60cc823480c7016c2fa8f870482087c040823700c6217c205807d0782081c58540638b4a030403142378b4a0304031823593c221544808f8d12e5089625d8fa081030c847c78511010108361a28bee83eb13cc21d41df9da213fa0ccc4690af63264103826a825f06ac02d40818286138202dc00d03ea014404080ad00b5020602d812f00a2036c7c3810f0102087c11a80c105220832040c1df01b602dc02882d701f6066433a867b0d4a1994217817504f6031c040826883bf3e1c137412f80a20e9c06082a903be3e1c1d3821f00a2043c06d8f2b025e089411b828b041b0c145b1412f825e09a20efc05105520e9c06088dd0616036c10682d11e56284c0ef827505d608ac75e42a9815e02c446e41858b3a0ac2038c645064601040c2402f85b601c4268802e84c330ec5a68155181d095e122834b16890916114823f06c20d2459a423f86ca0d8c1d742298c5e3ab41b383511ad1059664e8c6502ca2c4a014c0291d6507a60f482a9092a2a5a0f6cc1d03da2c4210dc33b066a11e20f6c15517ad0566318815902aa058460c4159961a056457c41e9855207a41ac8341166907a6595834d1a8506ee14881ba83c7107408a41e189a611b421841c588820082017c18b0b2600ba0ddc4cd0bd2118421641a988d6104c0d441b38ba625a20d8c0010bd2038a0cfc2d7033e086a0b1c10f00a1036e06d805081d709a40d980eb02c606ac0d88c310c76104419f892883670eb40b141b182c618ec0d9850302c63b542e0854107923d6c0d885a28367058c25c8ed50b8218ec1708e7907923d6c37f8fe91f96335c79a893b047e095c3838e1d1e82082a0b1c053135903ae02989ad0c76088c0754111873a104426a811081d7058c0d98ed50b8215042d183a30b0a135425c863b1cf20ff40d881bb07f6031c0758424837718ec170893b03aa1354218863b097239e430a8c290e8e0b044c341b189aa10c41d1851f09723b541708615036106ce76a85c10a82168c1d1851f09aa12e431d82e10c2a2104218833f0363063c6188f9f094e3fa44dd81ec82c7014c4b2863b05c213540d58919086224ec4ad85c5111a11b40ea4111858e07a41fb4107882212dc1308f5680a7014c4af40fd970a058c5c840eb8ae202b4473405380a6165430d830c81473e7c239807304810156230831a80a7210c2ca861b00aa16940298c310ea63e34473405380aa0bfc18283030c3616940888053043e13542ca8a5b05b203047f48cd709763e840248dd70ada041c05180a1004a091c23682cf199217341ed80eb016607c414280fd0b5233c44d140538b2a296c16c8153036203047f48fcb1f5a335c25d8fa10086028c0508115049a268c26a8cf11b7e16a42bb805307f60fdc18b8e030826401c10541b19f1a1654618875311cd04460068f8d11d103fe5888b6f01b22e9a07bc50d1cc90156181830505fe186c208805501ee0f5c43c82411ede01cc7aa40f78c3612dc1ce878708221354181830505fe03dc16486170c32000c08880ff04820db41e88e171d1a099c12d81e3048a263207fc00310f2399c2b486ed1c82082a07bc4b7140e0e7426a84a701fe21e47488f93083e163407b82ce81ff0e743c38411096e09047b7807306da0f4470b812b1c4206ea02ac2d90b2a26741e1870d0e1e36dc34f8dbd1bb6188c30f824f11d211fc2e7898d031e334c02a80fe834f12dc37641a391b61654486413f8ae624742ca894a81271f3c76a82930b2e08a2007c2c900060962006c00d03c20142006c00d03c2003c1d9863c801f0784087400d81360124006896315f6024c16f81a709ba0b8c00781a28127003404d804905f20b7c39a86f11dd2024c1dc400d85f200345bb410d85aa0da4172400d8136012409c813f1c76026c0248139027e11cc10f81e1001a04348398e2d08ee053c14a81b0821b04fc006809b009204e4239821f03c2034c08681b0801f0be4820800f077106c623b84b505f60f9a017c2db06d61b744e78727005e36ec0e281b10aa206ca0f3c22d05ee0a542f881e7050100160028486843f001410f430b800a1312087c005021d0bee00289f685e3001444442e5800a225a16ac005114d0a4e002886084eb001447f4273800a253a137c005118909a600289aa847700144a14237800a25aa11ac005138108c600288c88453001441c4225800a25c210bc00512fd084e002890a841b001447b41f5800a24420f2c0051039077e00288ec83bb00144ef41db800a216a0e5c00512ed070e16b88e0837314bc6fa41ab832200cc835854f1a5506a62688386834b0e4c27c839483432c640aa8bdc80bf000413581ef17922f3c5e88bd300be2f2a0cec09f04dd066e322804b0985063623584d306e505f66038bf7069e30320bbc06d067905d600289e482d724cc2e98950825304a42a68d291a5a) (ReplayFast.packedGroup 6 0xe743c38c3119ae010c25d82df031e091c05880f108f23c4c05188791cce00a437640e5843e04bc107880301ca2272097c8b11862087c25d8a070136135410080ab001a0b7c4638893110a0b642ca90530e721a7c6de8219049e187c0e888ab0b9e0a9a072c021081615ec28e89370b5a400438b8651025e41ac69580c701ca04ca097cfe30b5a1a9c39e41218a0a00a2087c19f037103e60c4814f043d039e0c08158811b02341cc802081bf0ffc01040d380420f1463e40c98a86390205ec0fb12d1018e2f4886480a70e5c0698020808b0e4c0f48020806702f4010c1750066135c010804500a6240c03180c908f210ac06f40c980c6008402989030192037e4ed902110ad032601981751e56273483584d7038a10aa031c175006606ac4f3403390ae05d40198021008a014c48181df038625d2019c93f008a00cc45a802100a6240c03189db1efa25d2031c1750b82175c76a81850b8a1eb44e681e713c500ce49f80531206279c0198309139900ce02285c5116900860ba8021006606ac49f4033806619d46dd8063109222cc4c440638cce0114031821d043d018e23a81748043008406480330cce24fc10e89b8804305d426b8053004210ac031402182ea41ac02284791e56110401089cc8193011445a403381be19e432686ad0ce605d402280531206032407385c10b9e043c01989cd027603e41468255136222da087c1750cf219cc06f80c901ce17042e7864d0cea36dc02285df01f2043c82988b6821f037c0ba86790ce6032407380450c9a17042e785df01f20bd417b805312060b4c3568675031603ec1488249055e0a6413840f9910201544a040e782ea01140298903117227a4230816702360484835894481bf19fc39986751b6e05d4029890301be18ec6f180e7139a3cac4a28ee51341039e02288b90522014c48182d30456073c4d040df84720114029811302ea077c5ee40c98cfe1ccc0298de312050116064804501be078423680f9139a039c150810f15c20082087c2bd03fe1c52073c0df0192078402280e681f30bdc14d8afd04da04dc15a85dd030e09fc0fc871481bf03240a080451de6037c11c80e78bba174465d40df808a26e413681408193011408781da808b0114064863b00b503264f380c91f0e009402289cd05de25d402989031a0e1ce46de8dda8193032431e80450282134c236842b13b503260648053120603e43108826819301144e689450bd63de439c866700a6240c7be8978808b032406f863b19ce039c02240f980a6240c17a8621005d011602989030fa6278449e8045061226da073c14300a604ba06fc0531206072c16b80c903ba01442588268819305d4673863b00a6240c06480df104e3e3448d40df80a6039a064c94510ba3fbc4d0405380a612fc06480f90426012477980df0049084e07c80c900a6083e123878708f2083626982f705be1bc466b84bf031e10441ce80b106fe3c4c0f18473052a376207cc00d127e2734176805301920504269842b08da115c66b80f909a20a3c45a42018c763c0c2fd40c9801a076c064823a80a705d410680530402083a106c9db042612ec6eb821f041a003410b8dbd104e08762e282ab1399085e24189748427014c4f3420f8bba17442d28cac841b08040068c310156083449e8fef13350836202899c8403050c029c63b0b9612ec0068c310156014c493820110ba251446a89e0840316b465b824b1cf232c41f4859317562154065893c80a7014c4d041438286164c2ca897283df088c10f41e583de36a40f28dae83df07bc2ff860b1b4107be6d586011b3107963028d9e83bf03e466b81ee81cf039c48141b9902a0aa4478419f854620c20ccc45908f620a20acc159043d0016002826e82fb30ac80c412f818216940978b6e82830fc409dc5e919fd016e02d808681933fbc13440459432011205bc2dd0559001600280b6815302a4167405b80b60322040c2a90102085a098c63304a9034e1148245047e095c59940b58a2218fa058c4b7073a0f62040c081052602d40f24081816202b4109405f8ab23b12027c2f9009e04ec02784db02620fea027c05f00b6013c3a083031cf1013e02d81ab00b6017c2fa8f870482013c00682dd022607bc2d280c101022d640978f4681030304049881716b9013e040819100b6017c15d84db07723a841ef81f50bea3e1c120821f001a0b74089804f00820c040a7404f8182044c2ee80d30b0214fc103804e8103064402d805f0576136c1dc8ea107be07d47c38141060602020a1c9e10b2e25e20a0c5f50482143419084bb09720502069c0c10226087c0698a0102fa0aa410e4141843e066403140d381a62fac5fa835b17e504be154881681a7034c601834317e1034e1a7820c80c7215c48189db0c42279a02fc19100b6018c165812f1d420f7c66081f5027609040698225082605040a182c51f0e06ac0cf805f03be01a401f81f703de17740dc41f7853e09620efc1df0d7617746848e1d1b85077e0ef8113053e3f520efc21f029e0a7c0f781b997aa2f4c3058bd880bf087c103827d03be07dc100829f022606e402f41df829e044c1178fd4833f016c09782410322018c1658ea107be33040fa8413033e081c2a9419f80b604bc120819100c60b2c6608ea107be07d409d84131f0e087c0cf804108d2149a0bec3771c92)))) (q (q (ReplayFast.packedGroup 6 0xaac64b40359c92032c0b54015855615fc00a803505d5005629c82ab00b2324426a853900b2296c2bf853d0a2213e4208808119ae30c416f8043077e02fc7e582c50142005452d8247040e0bfc13d82cf1bba0f6c05981e2802b14e429f820509f2016452d857f048e14ec15b80148103104427c853b0b82135402c82ab0a7a14e42bf85770182081c075827b07ca410407f85bd0e1a1c3c6db8dbd08fa083c5588ebf10310056297801480b314e429d857f055601640da80eb0b5a16aa01ac53b0a7206d431e83f905c2014401a80c101022da20dac4f90c7a0b84168405985d618ec17581d70822081402c820701f101660eb857f040a06d401e80eb0b5a127402c41b585d6075c20884f70afe091c1558577048505ee0e98d2b036a05ea121c0eb05fe05ec17941d78a7e0aac62282e70a7615fc29e82eb0a72069c17882050592087c0ed8d8104863524561824703ae180c6c1852f13920ade15b831683af16542c981d6859314ec29c853d05560b9c17582f1034e15dc16482631f9a03ac1b782f38a3a04fa164c53f0556311429e853b0afe090c6a8820705910bc62d882eb855614f429c853b0afe18f41fc82e100a20b4401a80c10102081c5c48aed00422e1a173c57f040a14f410382e6855f0abc637429385b20a4c20c42e585ca2d52174cd1102ce2c7a127c24f0042067c63642e798c22c140108c5a80b3016464e42e59ac6059c6bd42e396462d4c5aa8b2f1636017401c87e485b30b640cf80211a8d0b6659c8159165d0b5e0b38d7285ab019419842b185623532169c4371df90b4601a8416859730a423c42c9968200846c042c589ee10a2158cd6b02ce2cfa157cb0b02ce31fa156cb07030a31b2155c57f0556037e06f81d110bd0aae2bf81d100a20ff429e8539034d0aa61548143030a2cb2154cd45039e2cda135c10d09f2079a11fc26b047e2c1c0e58b0e847f04ec63981cf047d0a9e23680b285470a8c153818b03722d1a153cb37028235c2151cb4b1b26067c6ba4297963231f4149c16719150a3e5a88d7902ce357a146c28b168e2cb40ee8b4a85170a2c6ab81411ab50a2e0ef80211b2502a605484a684f709ec59b8b4702b22cb213dc27b1aae067c6a2427b8042059c6b8427581f2191404642738256356a04ec5190a1a1bfc04e427183722c2a0d1c8dd0b2e068a135c23f161503ee48980fb139109666cc813b1b09095612a8d591b0a073c5a4425584aa354c0e28b2e84ab03940108b4284632c3c12a8b0c845f076c651422b852a0b741168f751bea07cc18a4227992e073c58c41f998fa325c0a18c8a83ef31f465581cb192d06f60de80da838f07a427b81f903ed06f609b846d052e27fc0f8818682f327fc75d8314821b04340bc8c730286320a0bcc1cb030231b20a4c4dd0ef104ae0ee81591ae9043663f8c6f02ca323a07bc26f043e088c07180f70c76087c01485e9021a3de439c88c70e9a21da086d06b0c7600a443687fb11163e3443e40f781ee08c4266812b05f2137416a81bd0b5a031c086412b8462133408d82f105ea3f0c82940f7843e12dc20884d50bf638bc0148025099a05e469581070b2204ac43c80f70be609047fd814906da385c055822710f622640e388a8844f13342f688a3044e16b42df8ae682f3104425b822b1eae08bc088824113e218a20a4c411096e38bc12c806f1eaa02c407a826b02f20522135c4b7063e107c0958a3c84b3104426a84b70bc204441b686ec84af2d340ee8b2e84ab0774583425196922d340c58b38849f2c240ac8b0684973424094424980021efc304860719310126024809a847f323c0ef8c6e847708ec11f4245973e06e45d2423f960e2c3c0b28b08846f3b6c11b423b847631cc0b38c82847706e40ef8c6c842b2d9c0dc8b6c838307042ac805d0b061a5434d821516f108de03c828483ef31cc0fb8c98846b17d4109422f90f23b3a0ddc1bb107908ae28d8ff9079d08a681b841a844b12ec0248cfd0135087648f882b04e603ac10e895105b2089439589470f0e0bcc2d682510b720744235894d1f1a1334468850b044d089610e859512a108761398ed50b2218ec17084b901d624ec49b85ad20561cf473c864f05cd08662098333071d085e28f80a48427037c09785bc841f0b6c16c88dc8403104c17441e783ce320c64c815918e507e60fc81cb03ba32320fccc71026631ba0fbc0e5191d07a66518c7d03ba32aa0f3c1e70316077463641e799020594638402186ba00820efc35f004107761ad802083b711a401041d1881600820e7c3590041072e1ab8020838b0d8c01041c388be00820dcc3530041067e1a8802083170d3c0104185869a00820c0c34b004105d61a4802082cf0d1c0104165868a00820acc3430041050e1a0802082830d9c010413b86ca0082099c361004104be2bd8020812716440494085870609f202fc2dd03ed017602e805e801f0aec007405980b22c4c1a8835d190a3aac63b4059962600841c48375070215f464e8165190a31dc02c8453005a32cc04286550d2638e42ad80010b8631440f98c54824b14f419240e586aa008206ecb0f191e03745d2409d813a383a03ec07d0041028e11185ca8053087c20880e504ca087c00684bb031e1e1c22b8029140e026c0a585f719aa1cec70388850bde13440928a39074202c2014c4d50402) (q (ReplayFast.packedGroup 6 0xa1c125833c813f027c6a48d410302355204fc09f1ace05946be409f8286072c6b74005813e00120d3c1a7000909961628004838f071c002422984520012100c20100090976161800483df07bc002420d841a00120c6c18d0009095e3668004849f0de400241f583ea0012058c0b1000906ae0d58004820f041c00241a9835200120f0c1e100090486090800482230444002424d99fa00120cdc19b0009090e5038004848316cc00242358bf60012119c419000908962618004844710c4002421984820012108c2c70009083e1b98004819b033400241ff844600120fdd05b000907ce66b800483c7170400241d7a0ee00120e9cf6f000907367b68004838333ec00241bd9daa00120ddcc31000906d674b8004834b375400241938a0a00120c1ce2f000905ee73b800482f3385c002416d89a600120b4c4ef0009058e276800482c311b4002413788d60012096c4d5000904ae2388004823b18ec0024115882a0012082c41300090406208800481ff140c00240f38a020012077c4ff0009038627e800481b713ec00240d789f20012068c4f70009030e2798004817f12ec00240b389720012054c4b70009029e0e28d9281431e1c00240879eae0012038c0f3000901860028499059a128c24f849109fe416c162405d92da017457b8b0080bb05840ae8bc680b739e40024033872a00ca00ac0150b0101461278b0d1902059c63840079bba001c42c400580a2016c002806080af021c61880ab003603ac02b80cb0151015e006821c8053021c66b8c31008612ec16f818f044a3c240248cfb02020efc2b684d3060a0bfc23682c500e21b0425080a1023a008c0c3806d040e09aa00dc08700f6335c25d801b005208940248cfb09f2029c02e82fd02da012425d8cfb044a13c427c8cd702023c2461882df031e1e1c02b8fa1048e035a02ec01b005201ec02484bb19f6089427c80a709e230c466b8043077e3c2416f818f030e04740508057058a0bfc250401b897601f4503805d0bee028c00d802480bb01f40a98c3119ae12ec05182df001a063c17b80b308d60a6418384ef017e08b4082838b016a1724708825b00060934253839f00b902fe02181150186397c07880ef04fe07ec13b84a70b1e1972059c86300f9029e05980488147029c0518162814f18ec043c00d010d01860308268813f029c04f86c48153038455d40a5832a024e0c9802280e304dc14e80a5054e02440688247017e13dc2368787012601c40f882850152079a068cafd03e20aca05fc0a508da04dc17b82a701220a740c180d1037a045c07781f104fd02a61ee84471e2241a2052c05104d23e1c0304093853a015600a8054811305040108d5c80c7095c5a44055805a04b42c0402f9d4605fa016c0151be900ae16d885f0966164c75f87271b6e00ac1d5802d005e3cac10e402f90be0b6c75f87271b6e00bc8158852805f20fc1778fdc805b1bcc432402b805600bc03185f7005900be2d4885f05b63afc397864f10be164c11a8050805700bc2d685a910be0b6c75f872f0c9e1cb4326859300a208d443280510056022410f805520d6046c0dd4055904a174c02a408980a2339c411402f90be0bd4017408187d20f9402740018bee018c000404d823e076c0b4400b84a22d2413e82d8800b373c06d800d02260014795804d001501ce0e680a51df101960398044809b12d4137402d81261694657402b80560134116829505ba3a4c05b402b8056014401685b500a200b410c802b805a0144136863b045616943e7802b02f207c4146843f087a005a016c02d04ba0a5416e817100a209b431d822d05ee0e340f58512805700ac028402d80a209b431d822d052a0b74032822b00ea00b4015c5a50f9e00aa016ce25203100ae01584f9005901d603c817880cb014402c826d0c7608b417b829505ba019403a849309ea13dc1678531011202040ff82b681130bdc14a808d007a025c0f88fb080eb0b7414a82f7045a0144136863b00ca16943e78a5b00ea3f5415b81ff03fa07ac808808908263ee2044c0ed00ae05ec3144075845a0b7417b82cf0652020403a850f016a005c24681cd09aa02a2040c1f310a20c5203ac22d05ee09b431d82951c22005c140848d00ea07c40d283eb00ae3b5a032c0250c2e000c12d85a50f9e17a465780b50bb101760c782dd062e02847d0405980a2172c00684bb1056217c43482f500b2281c04d85e5106d0166028800d1056172c434885f0b2604bc119884280730aa4158402d805a00e46ba81431b0d00e60e581651ad500b66ad8d4503023532015c02b025609cc0c58d448057355c6c981651ae100560408059002a081429f853d0a7615fc10381f3005a2cbc6b18d0f19ca00ac5d9868d0d2638e472a8d650072351c1f283e31d7602fc6b040398a1a14447258e9f05a900b629d853f0a7a00b417482e501122c6c59c80391766019402e40898526058a02ec68d0d2638e40448e4b05aa2d5c13284210bf100b629d853f0a7a0f941f181c1005a008465b83e50a7614fc28680ff00ba316207fcbbd176e08440da405d80ba03fc62741c195e20b8c58f41b581fe02fc62c40ff8d2a388c5d98cba817f156402e8b83172d02062bf8059002a081429f853d0a7214ec2958d3b19ba345c69a8039040e07cc5918d0d02ce34641f283e31772070469b4059802a) (ReplayFast.packedGroup 6 0x24404b80df005e0984720402f80c2007c09582a501ae025c06f802f0519037e6158eab00f20dc410540978122007c0b480d70256018403b817312c6025c0bb839d02f215ac1334097803e04ac06b828f01230184071801f01ae0a94095815301be01cc03b81730122109c016810c8123035c62f837d050e14b4647407781d2056411f4073810a05d4124828c80a717a41d8404982c60ef40ee4039994e321c0dc8b18803f007c0508039012e037a01cc03900c2007c1528053036a06941be80491a35014e01c80a101ca018400f82a5012e019c5be820704d2024201cc25d020a00e2028c2b5204900e602880a100710146103801e807300e403080250b4a070c7f94039803e0f8c103803880930184392403996fa079a00fc0610092007c050803903f604141008491092602340298305066a06240c380ed00960dbc08b81510a620c5a01cc12d0446018400f803900f2014407080ef07ca0c142c58189030e03b475d80771ff6054428c850d062a176c094405180c204b411180a1003e0fb404680d100a2061c1258ffa80a3007c096822300c20a843c085dd03c900e603080a1003e014c019803901a20f340df83210336062414d85f903c900e6050801f006604b403080ef060a06241928c230525007e00f8061007206c407f810500a100e601c8105005900e6030802d016a1e041c88189009600e200fc0610aca05641ba80ff024217dc2f982f70a3e04b40fd84930606007c3928072824305641ba8061036203fa08cc30501fd01860b08061024209cc1378015088a0462090c2a5012e05840c4810386660414090406180c20a9408141359226174c479410383c2040c054829d0499040e0b08189030e04d40f08103032a07041418f8f04ea018a0f0c161030e06240f0827f0bba0a0c322826b00650a760b080a102c206240c38135020606540e0828304eb3e3c13a803301a20f82141c161020a018414141c1892201c40e04293816a04a2090c0530722012c090428d82860a32138c185042208640a18c8f04e23852074c0e9055d0a3e0868185893a08620a1c143030a04ec641428d98fe09c4647428b965e04ec6ae41cb992e32ac0e5813b18fa0dc458c42819e96029a03fc39d025a01fc10c427ba00e05e20aac57507be0552130ce67043107b6833821083d30acc49d41a78056206a0c9c0d71631050e5878181161103c60a181e901e206145a641439b1a35b40dc8b4281e306040f440e9855a050c0e78b088073064c0c1402781e2069c01380e90071069e0788027034e2cdc59f81811695069e0d3813b030a35d20d3cd87037235aa078c0271622069c15180d71b4a06e46bc40a78186058c322804b078e0eec61e81dd0a22029c0788161083d069e0d3802704f6035c14741b78202087a0d3c1a7004e01460288014834f040404241558186058c2538e210a220c82053c04b01e21cdc7e34027804e056458881df1949021e05481010dd9009e52d802703da06dc0aa8101010e069c02381d71e02029a0ebc101034e0e740548c2704c105560138155036f2b5c55a853d036d05560138a5b02aa0f7414081bf07da075c13e8d9301ce15746d14281804e05646ad415598ea05541f642659b9614d20aac1ed004e0ce413290430c8a092413e8c0b02aa30e2132c27d014f029c6c341ed804e2cb45a580e98a7a0c8429e8327010d009e0138b2d01d22d1c0998b3f03da2d3c102c101037d039e0808ebb0c8a039a0f6c0e90c162d1a074c0e9087e081432281ed0491081607484331416296c05840e99416296c13083ec804f04ec10280e9004e0fb452d8264804f009c09d843f050208c464842818c8a07b2074c205004e04ec0a08d7f0202191431b4027828204ec1408d7f185633dc3608b9107ca04040cd8bbb037e301401380e91b350a0609d8a5b049208c45648281050b10cc058428194b60924132c2311592098604380b1008e3acc288850d0912107a124c21f02c20fb2118c0d703fd08162bb828b0276353406b8d5e8317030c0b18e8307ba38840ee4175870a2df2018c32b040e07c40fe820317c22ff45f18be702ea08142af8c031d1201045cc8c0d20ce2f145c186951c462ecc0188b5b0422191a0b2c18b02ca06045f68bfb1d12080c5ff860d17c90816102818103962faa102cbf502862fc20f4cd7702762ce2044c08903d22ce40ba8b4283d307140cf8d6c811336145a481851ae5018e03180891b32077c6ac41679916059c0b281b9165d077613284a70aea03ba0b3cb4d02ce35720e3c2d91ab20b5c5a4407b80f614dc09d8260824b04742d240e58166060a04fc51b1c690086118812f19320084639409181ca027a028c2070ac208640488050823304641038050823315842868205040e062410c832481f324ec17b8db481233104092820501f10186030809701220584050832280c3081c0e3806103b9022e12481190e290186101816100c2025c0458091050203440f4428187ba05b41bf8023032a111c124427f82c202820eec207012e05840f341c782c2025c0b680e1040e071a0acc56500290396072813303b903960ac817501ca350a0acc1591a95024e0b68277012600220acc1591ad1077604f818b03ba34fa090c53d024109de05481951bc909ce0b68015005a112a137c015005a1142135c4490251092e2b7824a84d3))) (q (ReplayFast.packedGroup 6 0x25a02dc11500b501ce0ac818480cb0e740548137003e05e4032810901460232032c179073a02a430e818f01720194789406d82b212741fa4047803e0e74043808304223c4c023821b014900d603683d5006901b610880d500e6419a01ac06d02f1000601a80008037006c000405780ae0002051c1d10001025e06e800080fb01f400040939246000203dc12d0469018e7c6800080c32ae40004059825a05ea02ac0ad000101460658000808b02bc000403181ae3202015c1251922035c64d4023832601da00bc243048e063c1ce81010142309c78981f30ec6018a000c0010356005c0518001800221a401580591035005e10e80170046000400f821f0f5a00f44324023823a000442f80070236330c2d78682802f005c000801f043e217c40f880f023a06f43d6859110ca008c386803d0425008e26882f51b7636dc66186350236178c0668006802f000430d81a6802704b410740018002028400b801310ca20dc26680eb0b5a0da40638050802f00dc009c0a1026e091c0978013023a035c011807b026e0a6402a8299026e00c416e822d002e27fc0be843d03e20112018c01f06ee00c2011c12d01ae04dc09e8145087e10d423982770046047400f806106ee0614018406185320bdc16e822d1faa05f42428e8d04ad00c600f8e490bba044c6064013826e007c1368007027a0514220847302260ddc60780150ace02ea004c9630322033a000c0d30002007c0498009043200c403040098002007c1998159048e04bc085801314ae0022009c12f0866004c40481db1b2d024e73f809706660cec22282470125025e13c8210805f04b4080839d003e02a430a811d06fe025c0e68147005e0fca04bc097000d034e0c889630002033e0c6824701520e7421d80a080c304b40c6839d020202840678f2520ce089413383ef00c1033e080839d015204441eb8f12806700cc06b8044811b011404680cf158e2b1461340cf819e309c50181df1551033e50281df1555012608a804881870404138409d81660272049c0a9012502ee14c80f88133007c1c5407f820201fa047c57503e9002605480088027110c009402f803e00ba044c1370ef9020e0808ece80f7007c106406d80da401a03cc16b162900d611c807901f6177400f811313da244c14884b3006a04c45f4829913ad00d611c89ed1226151c06380eb0b1600d203cc23d0472177448381350522164c03c89070b2608e409a85dd195a14a466680fd010501e614c85a51a6501ae01b80a080c70284030c101026e09c2028c12d02223d7c1b680868087011c18e4041812a023c011403d85ea06a201cc54505a900c60b6849f0c2e1ca422a400780a2001c1018153008601040188007007200f40e480d2807300e461040518082007c0db4043840e001a020c01f03de001c0188c2101fe07e40fb806d04123ad401ccc6b02ae2f72018c01f000e080c0038041013201ac1ea80431842014401c8421051237340308063006234545568d3080c7001c610818102ca348c5568d1280c334646bd860d1aed00e6028800700820264035906707aa018c0218c21019e01ec744806100f20afc091803917f20604018403982ae346469d80391a1901e6833807880f7010c07f40518c8a001c020805080c7001c7128041003e01461ea81ec8087001c02081010645001e003801f0086018c03d8051195501ee00380430186007c22b82470aee01ec0b38a11059501ee0ef823280c70a0402e8231043d01760d08c208087001c021857701e22c6400f8577048e077c09d8d53159a018c00f805c80c70a1423c404380862d34031827d044e2cba031c043169a061400380a9003e018a021cc97008601ec0e78c7c80f7001c13e8185003e09f4054806385a603ca021c1cf003e0a2c021805d843e191403d4043800e007c23c8adf01e2091c14240078086022412a800700ba018c6c681c51699018e0a08133168501760448255000e09645a44007800e05b406d80a904f9001e0e680068087010c03180bb1b3201745a481b901ce35ca05dc043017603641288141033e35da06cc0e700c502ee021806300bb08140f2404380860cac0e380bb024e0172021cc210086056459c815d017709bc033c01f01ed010e0ac8d728033010c00c80ba80cb019c03240a7893a013a04bc16d026e093a048c207010b00dc0f340798422087a039c04104f501860f18024807309947254037803e11e2017c43f029500a6040858a80273dec00985c8803f018400f812b005e00e40148077040e072c0864029807200bc00f812b0052081c06982a5005e007c01481730256018403c83e307ca08dc11081d48053007c095803900e608ec1f1802f03fe01841f28079054a00a407580c1141e062c0f48037000101ce00f8039005e04ac028c0150aca0a5a01cc01f025600e40428eab030900e600f812b00e600e40c889630b1604040aa4039803e04ac0398f49037a0a940178051012e177404886c1185600a406c82b9014e05fc0c58039020e055206cc01f025601cc7a481bd054a00bc02880970bba02443608c2b00c20c1c57e82c1014e05fc50b818b0071025e16e817c80732c6401c82bd042a091406c8e488123007c039810102e901ce00f812b005e054c0ff8072805f0a9400f812b00c2035c048809701be00bc0b98270805f018400f812b054a) (q (ReplayFast.packedGroup 5 0x140008153002a189400b8039006610fc010401782a6053403a822b01090056006800782a6044a002c153000a044c0008006800b0004002800780362c62002c005000e0a540a98fdf1c52258c0014007805a0b74814800502a63f7c7348019000e005404e80031d720262003c005002e001a016c2dd20520014003815303c63f7c00c8e69002e00560088001033204fc2d28b5f15de056c5c24007806e08ba002c2dd002a094c8148005184608bc0008153000e120421f822b02cd0056002822f05ba054c14f9029006a00b400a8567062a12040034035950e110400340058002054c002862504810016000800500960902002c1531f8e0222000c01100020872001c3f10022014a000c003035600340008043000a004c1c2858b001a00ec0bc4005801a000c0d58000800700fc0a98035007e001405482f9201e258c0d5800d0322054c0098059031a0dec1c2816f1fe203d405881790432021c15d8003015616443918e6f139229844e78134800b258c2c581390086004c02083850009010e0a98034807f162c006819d008e028c021858b02a6419c01f896300d206ac14f805f016e081c0ec86c70e6a00a45708e67009e10fc68d4047801a0be480789630356054c04a80c5008e0b7414f81fd040e3f640b8825f029a342409b808a808f162c006819d008706ac00685a504c6043c5b7403d845a3f54226403982b2029a018c011043900ae0188b18802f02a402d40118022005c02387ad017e090c04d40178022007c015821f017e005c035402b8146007c0d681db00fa010c0ac849d043200ac2108039006231040484039800e027c58c40319616035c586402b83b6010c00a856702b2127410c807d01460044018802b00fa1a7401c811f05da013402881ae806305646458159006231fa015c01f0376191c5814011808e004401581db0086127403f87ad004a3d4c0de402b820a01ec04b4011807a011c00881db00fa010c0ac849d043200ac1038b188057076c051802b023a068a021c12f195604bc64c80d70085011e033801f043e00f40808073008501162c385a2808704bc0518c8e8023065c0528011008600dc050801080870284123839d01521874080801f008a01dc06181590676309c04689f9149a010c03040458152042404180c902f100be0178247020202a411481d3008e01b47318064805f091c1ce8101015204740e68007008a00bc21d843f028a126a022c037039900460cb80c10146007c10f807d0022011402a84d101262572008c0a316ea00445b440a5820a01ec04b803d00cd025e01e87ad0049004610f807d03b6035c5b58b0d0022401a046c101025e) (ReplayFast.packedGroup 4 0x1003e019c10f80090061000600181ab0016000409b8025000e167a000c00b006e000c4b1800b087e01f42c58001025e028c040804f093a2cf2001c00d0016001c0028001001e0c1406b80030f9a04dc051400f801a0014000805c801b002c0038153029604dc03e84350002003405981bd03c601ec2a089f9011e0124022400d800e054c0a58137000a07cc000802f0022169409f80268017004410e80010016004c0ed807d1619002e0008005029e0464006858b000204141f280d100fa002a006c2f90b16001c0a9818300e200a41ef8148800f00c40d580070bba00140008299001a0a444e4800f162a057c5ec400f800a07cc09a8063036500362ee800503e6319c09a8bcd017a018c07d40078062162c0d58191000a0b7414a822d001e0c5c10b838c800b001403e81db0002001c1238023005627e4751804b1bde19140eb8142800f001403e81db00022c32002c001002e001400680070006026405a822d052a015c16e811d02a63f7c7088e6904b607ac4ff4007800e006c008800d000a047400085dd00f100360a9800d0226001408e896302a603b42c5806f002a053414a80e305ba003401e8d090039005600a8001002f04dc081401592c603b42c5806f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22326 : (runProg 6 (evenMask 217) (s22326,get4 s22326 0) p22326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h84 h88 h96 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u84 Z1232 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4738 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),Z5996,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u56 Z2044 56),(R Z7271 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3055 60)⟩,⟨⟨Z163,Z4927,Z163,Z163⟩,⟨Z1408,Z6392,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩,⟨⟨Z486,Z5148,Z486,Z486⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6778 u64 64),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2485 u80 80),Z7554,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3764⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5488 u42 42) u86 86) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1856,Z6955,Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),Z7800,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4134 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4769 u72 72) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z6116,Z1167,Z1167⟩,⟨Z2189,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2189,Z2189⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4970 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1451 96),Z6524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2324 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨Z519,(R Z5216 u86 86),Z519,Z519⟩,⟨(R Z1759 u106 106),Z6831,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),Z7710,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩,⟨⟨Z715,(R Z5549 u87 87),Z715,Z715⟩,⟨(R u109 Z1906 109),(R (R Z7074 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7832 u64 64),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4817 u72 72) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,(R (R Z6309 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2225,(R (R Z7401 u16 16) u80 80),Z2225,Z2225⟩,Z3318⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z5027,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u93 Z1491 93),Z6596,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z7491,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3632⟩,⟨⟨Z556,Z5271,Z556,Z556⟩,⟨Z1819,Z6860,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z7734,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1956,(R (R Z7173 u16 16) u80 80),Z1956,Z1956⟩,(R u49 Z2895 49),(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4871 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,(R (R Z6340 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u60 Z2252 60),(R (R Z7437 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3393⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5097 u86 86),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6676,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2446,Z7524,Z2446,Z2446⟩,Z3716⟩,⟨⟨Z580,(R (R Z5425 u86 86) u87 87),Z580,Z580⟩,⟨Z1835,(R (R Z6932 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2602 113),(R Z7765 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4043 u72 72)⟩,⟨⟨(R Z959 u20 20),Z5759,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z2008 103),Z7209,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R Z2998 u106 106) u124 124),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z6008,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2048,(R Z7277 u64 64),Z2048,Z2048⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z167 u20 20),Z4932,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1413,Z6416,Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7459 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3465⟩,⟨⟨Z497,Z5159,Z497,Z497⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6784 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z7564,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3774⟩,⟨⟨(R Z617 u80 80),(R Z5511 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1861,Z7009,Z1861,Z1861⟩,⟨(R u113 Z2714 113),Z7804,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4775 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z6192,Z1254,Z1254⟩,⟨Z2210,Z7313,Z2210,Z2210⟩,Z3205⟩,⟨⟨(R u65 Z239 65),(R Z4977 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1470 29),Z6538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R Z7477 u16 16) u80 80),Z2329,Z2329⟩,Z3540⟩,⟨⟨Z536,(R Z5226 u87 87),Z536,Z536⟩,⟨(R Z1763 u106 106),Z6841,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),Z7715,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3874⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5566 u42 42) u87 87) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1936,(R (R Z7080 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2787,(R Z7841 u64 64),Z2787,Z2787⟩,(R (R Z4228 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4828 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R (R Z6314 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2235,(R (R Z7405 u16 16) u80 80),Z2235,Z2235⟩,Z3325⟩,⟨⟨Z305,Z5042,Z305,Z305⟩,⟨(R u93 Z1495 93),Z6612,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7497,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3642⟩,⟨⟨Z560,Z5279,Z560,Z560⟩,⟨Z1823,(R Z6868 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z7741,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5636 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1966,(R (R Z7188 u16 16) u80 80),Z1966,Z1966⟩,(R u113 Z2933 113),(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1368,Z1368⟩,⟨(R u60 Z2262 60),(R (R Z7442 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3399⟩,⟨⟨Z406,(R (R (R Z5108 u42 42) u87 87) u106 106),Z406,Z406⟩,⟨Z1553,Z6704,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z7533,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3722⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5436 u42 42) u86 86) u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1840,(R (R Z6938 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z7770,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4067 u87 87)⟩,⟨⟨(R Z988 u87 87),Z5777,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u103 Z2013 103),Z7245,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u63 (R u60 Z3005 60) 63),Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4753 u72 72) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z6026 u64 64),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u103 Z2058 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u84 Z181 84),(R Z4957 u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u60 Z1429 60),Z6444,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨(R Z507 u106 106),(R (R Z5173 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6788 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7604 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3828⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5516 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1866,Z7017,Z1866,Z1866⟩,⟨Z2734,(R Z7811 u64 64),Z2734,Z2734⟩,(R (R Z4164 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u72 72) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z6252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z7323,Z2215,Z2215⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z263,(R (R Z4995 u42 42) u106 106),Z263,Z263⟩,⟨(R (R u29 Z1483 29) u61 61),Z6546,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2337 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3575⟩,⟨⟨Z545,(R Z5233 u87 87),Z545,Z545⟩,⟨(R Z1791 u39 39),Z6848,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),(R Z7722 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3878⟩,⟨⟨(R Z747 u16 16),(R Z5579 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1945,Z7086,Z1945,Z1945⟩,(R u56 Z2841 56),(R (R Z4314 u86 86) u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4839 u72 72),Z88,Z88⟩,⟨Z1345,(R (R Z6321 u16 16) u80 80),Z1345,Z1345⟩,⟨Z2239,(R (R Z7414 u16 16) u80 80),Z2239,Z2239⟩,Z3337⟩,⟨⟨(R Z323 u39 39),(R (R Z5066 u42 42) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1505 29),Z6632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7513,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3651⟩,⟨⟨Z564,(R (R Z5296 u42 42) u106 106),Z564,Z564⟩,⟨Z1827,(R Z6877 u64 64),Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z7745,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4011 u72 72)⟩,⟨⟨Z883,(R (R Z5673 u42 42) u106 106),Z883,Z883⟩,⟨Z1971,(R (R Z7193 u16 16) u80 80),Z1971,Z1971⟩,(R u60 Z2950 60),(R (R Z4487 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4907 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,Z6360,Z1382,Z1382⟩,⟨Z2286,(R (R Z7446 u16 16) u80 80),Z2286,Z2286⟩,Z3427⟩,⟨⟨(R u65 Z441 65),Z5118,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1567 29),(R Z6747 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z7537,Z2469,Z2469⟩,Z3738⟩,⟨⟨Z599,(R Z5449 u86 86),Z599,Z599⟩,⟨Z1848,(R (R Z6942 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z7777,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4095 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5809,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z2024 103),Z7251,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3045,(R (R Z4655 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4759 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),Z6080,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2083,(R (R Z7300 u16 16) u80 80),Z2083,Z2083⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z189 u72 72),(R Z4964 u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u96 (R u84 Z1444 84) 96),Z6513,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u109 Z2320 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨(R Z511 u106 106),(R (R Z5208 u86 86) u87 87),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1735,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z7704 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩,⟨⟨(R Z692 u16 16),(R Z5530 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1870,(R (R Z7068 u16 16) u80 80),Z1870,Z1870⟩,⟨Z2754,(R Z7822 u64 64),Z2754,Z2754⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4808 u72 72) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z6288,Z1307,Z1307⟩,⟨Z2221,Z7383,Z2221,Z2221⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z291,Z5019,Z291,Z291⟩,⟨(R u93 Z1487 93),Z6574,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3594⟩,⟨⟨Z550,Z5252,Z550,Z550⟩,⟨(R u103 Z1808 103),(R Z6855 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z7730,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3882⟩,⟨⟨(R Z772 u80 80),(R (R Z5610 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1950,(R Z7127 u64 64),Z1950,Z1950⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4862 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,(R (R Z6328 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2247,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3357⟩,⟨⟨Z354,(R Z5089 u86 86),Z354,Z354⟩,⟨(R u29 Z1509 29),Z6660,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7519,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3671⟩,⟨⟨Z569,(R (R Z5418 u86 86) u87 87),Z569,Z569⟩,⟨Z1831,(R (R Z6902 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z7753 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R (R Z4023 u42 42) u72 72) u106 106)⟩,⟨⟨(R u84 Z923 84),Z5693,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1975,(R (R Z7199 u16 16) u80 80),Z1975,Z1975⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4563 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4916,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1402,Z6376,Z1402,Z1402⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7450 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3454⟩,⟨⟨Z459,Z5125,Z459,Z459⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6764 u16 16) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2478,Z7548,Z2478,Z2478⟩,Z3759⟩,⟨⟨Z606,(R Z5471 u86 86),Z606,Z606⟩,⟨Z1852,Z6948,Z1852,Z1852⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7790 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z4122⟩,⟨⟨(R u84 Z1025 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2028 103),(R Z7264 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z3049 u124 124),(R Z4733 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4739 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5998,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2045,Z7272,Z2045,Z2045⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z164 u20 20),Z4928,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1409,Z6396,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3462⟩,⟨⟨Z488,(R (R Z5150 u42 42) u106 106),Z488,Z488⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z6780 u16 16) u80 80),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2486 u80 80),Z7555,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3765⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5489 u42 42) u86 86) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1858,Z6957,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z7801,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4136 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4770 u72 72) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),Z6148,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2197,Z7307,Z2197,Z2197⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4972 u42 42) u87 87) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1453 84),Z6528,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2325 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3533⟩,⟨⟨Z522,(R Z5217 u86 86),Z522,Z522⟩,⟨(R Z1760 u106 106),(R Z6838 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),(R Z7711 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3866⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5552 u42 42) u87 87) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2783 u86 86) u120 120),Z7834,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4819 u42 42) u72 72) u87 87) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,(R (R Z6310 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2229,(R (R Z7402 u16 16) u80 80),Z2229,Z2229⟩,Z3319⟩,⟨⟨(R Z298 u86 86),(R (R Z5036 u42 42) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u93 Z1492 93),Z6602,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u106 106),Z7492,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3633⟩,⟨⟨Z557,Z5272,Z557,Z557⟩,⟨Z1820,(R Z6862 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z7735,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3975 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5623,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1961,Z7180,Z1961,Z1961⟩,(R u113 Z2921 113),(R Z4386 u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4874 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,(R (R Z6341 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u60 Z2259 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3394⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5102 u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1532 93),(R Z6688 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u64 64),Z7525,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3718⟩,⟨⟨Z581,(R (R Z5426 u86 86) u87 87),Z581,Z581⟩,⟨Z1836,(R (R Z6935 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R Z7767 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4044 u72 72)⟩,⟨⟨(R Z960 u20 20),(R (R Z5768 u42 42) u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z2009 103),Z7221,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2999,(R (R Z4595 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z6012,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u56 Z2049 56),Z7278,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u84 Z175 84),Z4935,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1416,Z6424,Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨Z499,Z5160,Z499,Z499⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7566 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3823⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5512 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1862,Z7010,Z1862,Z1862⟩,⟨(R u113 Z2719 113),Z7806,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4777 u42 42) u72 72) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z6224,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z7314,Z2211,Z2211⟩,Z3207⟩,⟨⟨Z247,(R (R Z4984 u42 42) u106 106),Z247,Z247⟩,⟨(R u29 Z1471 29),Z6540,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨Z539,(R (R (R Z5228 u42 42) u87 87) u106 106),Z539,Z539⟩,⟨Z1765,Z6842,Z1765,Z1765⟩,⟨Z2522,Z7716,Z2522,Z2522⟩,Z3875⟩,⟨⟨Z722,(R (R (R Z5567 u42 42) u87 87) u106 106),Z722,Z722⟩,⟨Z1937,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1937,Z1937⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7842 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4829 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,(R (R Z6316 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2236,(R (R Z7408 u16 16) u80 80),Z2236,Z2236⟩,Z3331⟩,⟨⟨Z308,Z5049,Z308,Z308⟩,⟨(R u93 Z1497 93),Z6620,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z7498,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3644⟩,⟨⟨Z561,Z5283,Z561,Z561⟩,⟨Z1824,Z6869,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7742,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5638,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1967,(R (R Z7189 u16 16) u80 80),Z1967,Z1967⟩,(R u113 Z2934 113),(R (R Z4443 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4896 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1369,Z1369⟩,⟨Z2273,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3417⟩,⟨⟨(R u1 Z408 1),(R Z5109 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1564 29),(R Z6708 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7534,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z593,(R Z5438 u86 86),Z593,Z593⟩,⟨Z1845,(R (R Z6939 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z7771,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4083⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5796 u42 42) u106 106),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u103 Z2016 103),Z7248,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R u60 Z3006 60) 63),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4754 u72 72) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z6041 u16 16) u80 80),Z1114,Z1114⟩,⟨(R u103 Z2061 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z182,(R (R (R Z4959 u42 42) u86 86) u106 106),Z182,Z182⟩,⟨(R (R Z1434 u20 20) u32 32),Z6496,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u109 Z2317 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩,⟨⟨(R Z508 u106 106),(R (R Z5176 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6789 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7611 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3829⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5525 u42 42) u87 87) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1867,(R Z7033 u64 64),Z1867,Z1867⟩,⟨(R u56 Z2748 56),Z7818,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4803 u72 72) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),Z6260,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,Z7345,Z2217,Z2217⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z264,Z4997,Z264,Z264⟩,⟨(R u93 Z1484 93),Z6548,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R (R Z7483 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3585⟩,⟨⟨Z546,(R (R Z5240 u42 42) u106 106),Z546,Z546⟩,⟨(R u103 Z1796 103),Z6849,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),Z7724,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3879⟩,⟨⟨(R Z748 u16 16),Z5588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1946,Z7088,Z1946,Z1946⟩,(R u56 Z2846 56),(R (R Z4316 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1349,(R (R Z6322 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2240,(R (R Z7415 u16 16) u80 80),Z2240,Z2240⟩,Z3339⟩,⟨⟨(R u103 Z341 103),Z5067,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1506 29),Z6644,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z7515,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3653⟩,⟨⟨Z565,Z5298,Z565,Z565⟩,⟨Z1828,(R Z6880 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R Z7747 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4012 u72 72)⟩,⟨⟨(R Z906 u20 20),Z5674,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1972,(R (R Z7195 u16 16) u80 80),Z1972,Z1972⟩,(R u60 Z2959 60),Z4553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4908,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z6364,Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),(R (R Z5120 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2472,(R Z7538 u64 64),Z2472,Z2472⟩,Z3741⟩,⟨⟨Z600,(R Z5464 u86 86),Z600,Z600⟩,⟨Z1849,(R (R Z6944 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7781 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5838 u42 42) u106 106),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z2025 103),Z7258,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4656 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),Z6084,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩,⟨⟨Z194,(R Z4966 u87 87),Z194,Z194⟩,⟨(R u96 Z1445 96),Z6516,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2321 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨Z512,(R Z5212 u86 86),Z512,Z512⟩,⟨(R Z1736 u42 42),(R Z6805 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2513 113),Z7705,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3858⟩,⟨⟨(R Z694 u16 16),(R Z5542 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1871,(R (R Z7069 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2768,Z7824,Z2768,Z2768⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4811 u72 72) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R (R Z6298 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2222,(R Z7387 u64 64),Z2222,Z2222⟩,(R u96 Z3306 96)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5022 u42 42) u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u93 Z1488 93),Z6578,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3596⟩,⟨⟨Z551,Z5253,Z551,Z551⟩,⟨(R u103 Z1809 103),Z6856,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R Z7731 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3883⟩,⟨⟨(R Z773 u80 80),Z5615,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1951,Z7153,Z1951,Z1951⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4863 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z6330 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u60 Z2248 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩,⟨⟨Z357,(R Z5093 u86 86),Z357,Z357⟩,⟨(R u29 Z1510 29),Z6664,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z7520,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨Z573,(R (R Z5419 u86 86) u87 87),Z573,Z573⟩,⟨Z1832,Z6911,Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z7754,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z934 u86 86),(R (R Z5754 u42 42) u106 106),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1976,(R (R Z7200 u16 16) u80 80),Z1976,Z1976⟩,(R Z2994 u124 124),(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,Z4919,Z141,Z141⟩,⟨Z1404,Z6378,Z1404,Z1404⟩,⟨(R Z2293 u124 124),(R (R Z7451 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3455⟩,⟨⟨Z471,(R (R Z5131 u42 42) u106 106),Z471,Z471⟩,⟨(R u93 Z1591 93),Z6766,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2482,Z7549,Z2482,Z2482⟩,Z3761⟩,⟨⟨Z607,(R (R (R Z5474 u42 42) u86 86) u106 106),Z607,Z607⟩,⟨Z1853,Z6950,Z1853,Z1853⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7795 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z4123⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5980,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z2029 103),Z7265,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3050 u124 124) u127 127),(R Z4734 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4741 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6000,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u56 Z2046 56),Z7273,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z165 u20 20),(R (R Z4930 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1410,Z6408,Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3463⟩,⟨⟨Z491,Z5151,Z491,Z491⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z6782 u16 16) u80 80),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2487 u80 80),Z7559,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3767⟩,⟨⟨Z615,(R Z5494 u86 86),Z615,Z615⟩,⟨Z1859,Z6987,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7802 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4151⟩⟩,⟨⟨⟨Z35,(R Z4771 u72 72),Z35,Z35⟩,⟨(R Z1170 u24 24),Z6180,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2198,Z7309,Z2198,Z2198⟩,Z3195⟩,⟨⟨(R u65 Z232 65),(R Z4973 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u84 Z1456 84) 96),Z6534,(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u109 Z2326 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩,⟨⟨Z531,(R Z5220 u86 86),Z531,Z531⟩,⟨Z1761,Z6839,Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z7712,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3868⟩,⟨⟨(R Z719 u80 80),(R Z5553 u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7836 u64 64),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4821 u72 72) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,(R (R Z6312 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2230,(R (R Z7403 u16 16) u80 80),Z2230,Z2230⟩,Z3320⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z5037 u42 42) u106 106),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u93 Z1493 93),Z6606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7494,Z2382,Z2382⟩,Z3637⟩,⟨⟨Z558,Z5275,Z558,Z558⟩,⟨Z1821,Z6863,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z7736,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5632 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1962,Z7182,Z1962,Z1962⟩,(R u113 Z2927 113),(R (R (R Z4395 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R (R Z6342 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2260,(R (R Z7440 u16 16) u80 80),Z2260,Z2260⟩,Z3395⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5103 u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),Z6692,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7530 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3719⟩,⟨⟨Z585,(R (R Z5429 u86 86) u87 87),Z585,Z585⟩,⟨Z1837,(R (R Z6936 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7768 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4051⟩,⟨⟨(R u84 Z970 84),(R (R Z5769 u42 42) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z2010 103),Z7240,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u63 (R u60 Z3000 60) 63),(R (R Z4596 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z6020,Z1042,Z1042⟩,⟨(R u56 Z2050 56),Z7280,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u60 Z3067 60)⟩,⟨⟨Z176,(R (R Z4952 u86 86) u87 87),Z176,Z176⟩,⟨(R u60 Z1417 60),Z6428,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨Z502,Z5163,Z502,Z502⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6786 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7587 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3826⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5514 u42 42) u87 87) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1864,Z7012,Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z7807 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4782 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z6228,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z7316,Z2212,Z2212⟩,Z3208⟩,⟨⟨Z261,Z4986,Z261,Z261⟩,⟨(R u29 Z1474 29),Z6542,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨Z542,(R Z5229 u87 87),Z542,Z542⟩,⟨(R Z1788 u39 39),Z6843,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),Z7720,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3876⟩,⟨⟨Z724,(R (R (R Z5570 u42 42) u87 87) u106 106),Z724,Z724⟩,⟨Z1940,Z7082,Z1940,Z1940⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7845 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R (R Z6318 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2237,(R (R Z7409 u16 16) u80 80),Z2237,Z2237⟩,Z3333⟩,⟨⟨Z314,(R Z5058 u86 86),Z314,Z314⟩,⟨(R u93 Z1498 93),(R Z6626 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7499,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3645⟩,⟨⟨Z562,(R (R Z5292 u42 42) u106 106),Z562,Z562⟩,⟨Z1825,(R Z6873 u64 64),Z1825,Z1825⟩,⟨Z2575,Z7743,Z2575,Z2575⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5665 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1968,(R (R Z7191 u16 16) u80 80),Z1968,Z1968⟩,(R u113 Z2939 113),Z4452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4904,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1375,Z1375⟩,⟨Z2275,(R (R Z7444 u16 16) u80 80),Z2275,Z2275⟩,Z3422⟩,⟨⟨(R u65 Z434 65),(R Z5110 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1565 29),Z6723,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z7535,Z2466,Z2466⟩,Z3735⟩,⟨⟨Z594,(R Z5441 u86 86),Z594,Z594⟩,⟨Z1846,(R (R Z6940 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z7775 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4084⟩,⟨⟨(R u84 Z1017 84),(R (R Z5800 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z2021 103),Z7249,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3009 60),(R (R Z4651 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4755 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1116 u24 24),(R (R Z6042 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2067,(R (R Z7298 u16 16) u80 80),Z2067,Z2067⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z183 84),(R Z4960 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u96 Z1440 96),Z6508,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2318 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3500⟩,⟨⟨(R Z509 u106 106),Z5178,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6790 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7622 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5526 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1868,(R (R Z7053 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u56 Z2749 56),Z7820,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4804 u72 72) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),Z6272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,(R Z7376 u64 64),Z2219,Z2219⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z267,(R (R Z5014 u42 42) u106 106),Z267,Z267⟩,⟨(R u93 Z1485 93),Z6552,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3589⟩,⟨⟨Z547,Z5242,Z547,Z547⟩,⟨(R u103 Z1798 103),Z6850,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2531 49),(R Z7726 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3880⟩,⟨⟨Z767,Z5593,Z767,Z767⟩,⟨Z1947,Z7089,Z1947,Z1947⟩,(R u56 Z2852 56),(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4859 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1350,(R (R Z6324 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2241,(R (R Z7419 u16 16) u80 80),Z2241,Z2241⟩,Z3351⟩,⟨⟨(R u103 Z344 103),Z5068,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1507 29),Z6648,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7516,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3654⟩,⟨⟨Z567,Z5301,Z567,Z567⟩,⟨Z1829,(R Z6882 u64 64),Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z7748,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4016 u72 72)⟩,⟨⟨(R Z907 u20 20),(R (R Z5688 u42 42) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1973,(R (R Z7196 u16 16) u80 80),Z1973,Z1973⟩,(R u60 Z2961 60),Z4555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4912,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,Z6366,Z1389,Z1389⟩,⟨(R Z2290 u106 106),(R (R Z7448 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3451⟩,⟨⟨(R u65 Z447 65),Z5121,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6756,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2473,Z7546,Z2473,Z2473⟩,Z3756⟩,⟨⟨Z601,(R (R (R Z5466 u42 42) u86 86) u106 106),Z601,Z601⟩,⟨Z1850,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1850,Z1850⟩,⟨Z2626,Z7782,Z2626,Z2626⟩,Z4099⟩,⟨⟨(R u84 Z1023 84),(R (R Z5841 u42 42) u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z2026 103),Z7259,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4666 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4763 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),(R (R Z6110 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z4967 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1447 84),Z6517,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3527⟩,⟨⟨Z513,(R Z5213 u86 86),Z513,Z513⟩,⟨(R Z1737 u42 42),Z6809,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2514 113),Z7706,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3859⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5544 u42 42) u87 87) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,Z7830,Z2777,Z2777⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4813 u72 72) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1310,(R (R Z6305 u16 16) u80 80),Z1310,Z1310⟩,⟨Z2223,(R (R Z7398 u16 16) u80 80),Z2223,Z2223⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z295 u72 72),Z5023,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1489 93),Z6580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3613⟩,⟨⟨Z554,Z5268,Z554,Z554⟩,⟨Z1815,Z6857,Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z7732 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3884⟩,⟨⟨(R Z774 u80 80),(R (R Z5618 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1953,(R Z7157 u64 64),Z1953,Z1953⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z4343 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4866 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,(R (R Z6332 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2249,(R (R Z7435 u16 16) u80 80),Z2249,Z2249⟩,Z3385⟩,⟨⟨Z360,(R (R (R Z5095 u42 42) u86 86) u106 106),Z360,Z360⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6668,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7521 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3675⟩,⟨⟨Z574,(R (R Z5422 u86 86) u87 87),Z574,Z574⟩,⟨Z1833,Z6912,Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R Z7758 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4030 u72 72)⟩,⟨⟨Z936,Z5755,Z936,Z936⟩,⟨(R u103 Z2004 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R Z2995 u106 106) u124 124),Z4568⟩⟩,⟨⟨⟨Z159,(R Z4922 u86 86),Z159,Z159⟩,⟨Z1406,Z6380,Z1406,Z1406⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3456⟩,⟨⟨Z476,Z5132,Z476,Z476⟩,⟨(R u96 Z1639 96),Z6770,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2483 u80 80),Z7550,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3762⟩,⟨⟨Z611,(R Z5475 u86 86),Z611,Z611⟩,⟨Z1854,Z6952,Z1854,Z1854⟩,⟨(R u84 Z2664 84),Z7797,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4124⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5988,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2030,Z7266,Z2030,Z2030⟩,(R Z3051 u127 127),(R (R Z4736 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4742 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6004,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u56 Z2047 56),Z7275,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z166 u20 20),Z4931,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1411,Z6412,Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3464⟩,⟨⟨Z496,(R (R Z5158 u42 42) u106 106),Z496,Z496⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z6783 u16 16) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2490 49),Z7562,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3773⟩,⟨⟨(R Z616 u80 80),(R Z5501 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1860,Z6993,Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z7803,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4774 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z6184,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2209,Z7311,Z2209,Z2209⟩,Z3196⟩,⟨⟨(R u65 Z233 65),(R Z4974 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z6536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3538⟩,⟨⟨Z533,(R Z5225 u87 87),Z533,Z533⟩,⟨(R Z1762 u106 106),Z6840,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),Z7713,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3873⟩,⟨⟨(R Z720 u80 80),(R Z5557 u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1924,(R (R Z7077 u16 16) u80 80),Z1924,Z1924⟩,⟨(R (R Z2786 u86 86) u120 120),Z7840,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(R (R Z4227 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4824 u72 72) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R (R Z6313 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2232,(R (R Z7404 u16 16) u80 80),Z2232,Z2232⟩,Z3321⟩,⟨⟨Z300,(R (R Z5040 u42 42) u106 106),Z300,Z300⟩,⟨(R u93 Z1494 93),Z6608,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z7495,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3639⟩,⟨⟨Z559,(R (R Z5278 u42 42) u106 106),Z559,Z559⟩,⟨Z1822,Z6864,Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z7740 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5633 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1963,(R Z7187 u64 64),Z1963,Z1963⟩,(R u113 Z2928 113),(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R (R Z6344 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u60 Z2261 60),(R (R Z7441 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3397⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5106 u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1536 93),Z6696,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7532,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3721⟩,⟨⟨(R Z588 u16 16),(R Z5434 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1838,(R (R Z6937 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z7769,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4055⟩,⟨⟨(R u84 Z971 84),(R (R Z5772 u42 42) u106 106),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z2012 103),Z7242,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u63 (R u60 Z3004 60) 63),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4751 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z6024,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2057 103),(R Z7282 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u84 Z177 84),(R Z4953 u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u60 Z1423 60),Z6440,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2315 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨Z506,(R (R Z5172 u42 42) u106 106),Z506,Z506⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7596 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3827⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5515 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1865,(R Z7015 u64 64),Z1865,Z1865⟩,⟨(R u113 Z2726 113),Z7809,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4163 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4799 u72 72) u86 86) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),Z6244,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,Z7318,Z2214,Z2214⟩,Z3209⟩,⟨⟨Z262,Z4989,Z262,Z262⟩,⟨(R u29 Z1477 29),Z6544,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩,⟨⟨Z544,(R Z5230 u87 87),Z544,Z544⟩,⟨Z1789,(R Z6847 u64 64),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z7721,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3877⟩,⟨⟨(R Z745 u16 16),(R Z5572 u87 87),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1943,Z7084,Z1943,Z1943⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7852 u64 64),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,Z4247⟩⟩,⟨⟨⟨Z87,(R Z4833 u72 72),Z87,Z87⟩,⟨Z1343,(R (R Z6320 u16 16) u80 80),Z1343,Z1343⟩,⟨Z2238,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3335⟩,⟨⟨(R Z322 u39 39),Z5064,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1499 93),Z6630,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z7512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨Z563,(R (R Z5293 u42 42) u106 106),Z563,Z563⟩,⟨Z1826,Z6875,Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z7744,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,(R (R Z7192 u16 16) u80 80),Z1969,Z1969⟩,Z2946,Z4474⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4906 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z6352,Z1380,Z1380⟩,⟨Z2277,(R (R Z7445 u16 16) u80 80),Z2277,Z2277⟩,Z3424⟩,⟨⟨(R u65 Z440 65),(R Z5113 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6726,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2467,Z7536,Z2467,Z2467⟩,Z3737⟩,⟨⟨Z595,(R (R (R Z5447 u42 42) u86 86) u106 106),Z595,Z595⟩,⟨Z1847,(R (R Z6941 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z7776,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4088⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5802,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u103 Z2022 103),Z7250,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 Z3018 63),(R (R Z4652 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4758 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1117 u24 24),Z6057,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7299 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z187 84),(R Z4961 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1442,Z6512,Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503⟩,⟨⟨(R Z510 u106 106),Z5185,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6791 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7696 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3831⟩,⟨⟨Z671,(R Z5527 u87 87),Z671,Z671⟩,⟨Z1869,(R Z7067 u64 64),Z1869,Z1869⟩,⟨(R u56 Z2750 56),Z7821,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4183⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4806 u42 42) u72 72) u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,Z6284,Z1304,Z1304⟩,⟨Z2220,(R Z7382 u64 64),Z2220,Z2220⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z282,Z5015,Z282,Z282⟩,⟨(R u93 Z1486 93),Z6564,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩,⟨⟨Z548,(R (R Z5251 u42 42) u106 106),Z548,Z548⟩,⟨Z1800,Z6851,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z7729 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3881⟩,⟨⟨(R Z771 u80 80),Z5608,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1948,(R Z7094 u64 64),Z1948,Z1948⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R (R Z6326 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2242,(R (R Z7421 u16 16) u80 80),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5088 u86 86) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1508 29),Z6656,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z7517,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3656⟩,⟨⟨Z568,Z5305,Z568,Z568⟩,⟨Z1830,(R Z6883 u64 64),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z7749,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨Z908,(R (R Z5691 u42 42) u106 106),Z908,Z908⟩,⟨Z1974,(R (R Z7197 u16 16) u80 80),Z1974,Z1974⟩,Z2979,Z4556⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4914 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1401,Z6368,Z1401,Z1401⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7449 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),Z5122,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6763 u64 64),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2475,Z7547,Z2475,Z2475⟩,Z3758⟩,⟨⟨Z605,(R Z5468 u86 86),Z605,Z605⟩,⟨Z1851,Z6946,Z1851,Z1851⟩,⟨Z2628,(R Z7786 u64 64),Z2628,Z2628⟩,Z4115⟩,⟨⟨(R u84 Z1024 84),(R (R Z5845 u42 42) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z2027 103),Z7262,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4667 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4766 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R (R Z6112 u16 16) u80 80),Z1161,Z1161⟩,⟨(R Z2133 u106 106),(R (R Z7305 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z4969 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z6520,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u109 Z2323 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3528⟩,⟨⟨Z518,(R (R (R Z5215 u42 42) u86 86) u106 106),Z518,Z518⟩,⟨Z1751,(R Z6817 u64 64),Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z7707,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3860⟩,⟨⟨Z696,(R Z5545 u87 87),Z696,Z696⟩,⟨(R u109 Z1905 109),(R (R Z7073 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2781 u120 120),(R Z7831 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4814 u72 72) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R (R Z6308 u16 16) u80 80),Z1315,Z1315⟩,⟨Z2224,(R (R Z7400 u16 16) u80 80),Z2224,Z2224⟩,Z3317⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5024,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u93 Z1490 93),Z6592,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z7490,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3620⟩,⟨⟨Z555,(R (R Z5270 u42 42) u106 106),Z555,Z555⟩,⟨Z1818,Z6858,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7733,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3885⟩,⟨⟨Z776,Z5619,Z776,Z776⟩,⟨Z1954,(R Z7169 u64 64),Z1954,Z1954⟩,Z2893,(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4869 u42 42) u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,(R (R Z6334 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u60 Z2250 60),(R (R Z7436 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3392⟩,⟨⟨Z366,(R Z5096 u86 86),Z366,Z366⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6670 u64 64),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,Z3677⟩,⟨⟨Z579,(R (R (R (R Z5424 u42 42) u86 86) u87 87) u106 106),Z579,Z579⟩,⟨Z1834,Z6927,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z7762 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z957 u20 20),Z5756,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2007 103),Z7204,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R Z2996 u106 106) u124 124),Z4583⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4923 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1407,Z6388,Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3458⟩,⟨⟨(R Z483 u42 42),Z5133,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6771,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R Z2484 u80 80),Z7553,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3763⟩,⟨⟨(R Z612 u80 80),(R Z5476 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1855,Z6953,Z1855,Z1855⟩,⟨(R u84 Z2670 84),Z7798,(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z4130 u86 86)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5992,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u56 Z2042 56),Z7269,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3054 60),(R (R Z4737 u72 72) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22326 ok22326)
