import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9076861048134287851600) (lf 90117)) (node (lf 127005875298439) (lf 109964249792584) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523341871) (lf 819747499614322728) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 118760410406980) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2751602697) (lf 89620666875920) (lf 2751602697) (lf 2751602697)) (node (lf 1062952877763674252) (lf 783720896249823248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 972858892499451912) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 878296495940796446) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025331) (lf 7527028272577902870556) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027382927) (lf 963870384271835190) (lf 14027382927) (lf 14027382927)) (node (lf 8389566579) (lf 7674584203072756809742) (lf 8389566579) (lf 8389566579))) (node (node (lf 85837127663780156267462668) (lf 864786790463569966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 1130517865209397262) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249042624) (lf 8781587017975575740452) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1153056760912593012) (lf 1597587)) (node (lf 57727112241161) (lf 1135024764781297750) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 92367433236520) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 100060054863888) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 95663954444304) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912455598217) (lf 918829987938271278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 7674674271766769500168) (lf 15906726059) (lf 15906726059))) (node (node (lf 3557007381) (lf 107212987695134) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978770662473870) (lf 1135012667670364224) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986798679) (lf 8781478922788425629716) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819095695) (lf 864790095440904244) (lf 12819095695) (lf 12819095695)) (node (lf 417819) (lf 810734800788160542) (lf 417819) (lf 417819)) (node (lf 9076798001593970114710) (lf 140754333892628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 9076861025044543668262) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 774704900767711248) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758963909) (lf 9297969755648862617644) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 138004682965102) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 8456265744) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362444841) (lf 1135007169977434128) (lf 4362444841) (lf 4362444841)) (node (lf 1679563) (lf 864790090944610356) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 1153049057083326472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 963877533915988008) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 819740900531290140) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 1130481580922486792) (lf 1728659) (lf 1728659)) (node (lf 7852597305) (lf 9076545764274534137878) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400995) (lf 107214464335924) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 918821191845249054) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 9076870042139403075640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 864777994168942608) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 9298077842039919706156) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 140754334629998) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 900827138327379996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 117654187327504) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 1135006070600597556) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 8560117989505461846028) (lf 909417) (lf 909417))) (node (node (lf 1261038683465875464) (lf 878307491996762156) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 31339772813353) (lf 963856090620674076) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832672917) (lf 1130537656016338952) (lf 14832672917) (lf 14832672917)) (node (lf 141304224719085) (lf 1153056754604359702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526037914533249156) (lf 918839882200670272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 6715398561528040243240) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1130512370469748792) (lf 1810637) (lf 1810637)) (node (lf 3424565) (lf 9076861041537218084932) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1153056758496673872) (lf 1138821)) (node (lf 8486322021408760414342) (lf 109959619084355) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 7527172394363048755240) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 1130533261996294212) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 79791760605864921497911300) (lf 86865915133968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468879) (lf 900814488306286608) (lf 3154468879) (lf 3154468879)) (node (lf 12101532530700077006856) (lf 819750796135940142) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047028777) (lf 7674521149379438624776) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389073414974177288) (lf 810734798842003486) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 756690507761254428) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681671) (lf 7527172407557188288576) (lf 16040681671) (lf 16040681671)) (node (lf 16443662517) (lf 972891878251429902) (lf 16443662517) (lf 16443662517))) (node (node (lf 14832607389) (lf 963865983540813870) (lf 14832607389) (lf 14832607389)) (node (lf 105565532897460) (lf 9297933719155262193694) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415303) (lf 140754333843470) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 1153049058962374692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 117660831432790) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1130538759688732742) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 107215269134352) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 864790088797028368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128107668971721) (lf 9298122879135705120814) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 86869874860062) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 9297942725255005323292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535388905489) (lf 109959619280968) (lf 44535388905489) (lf 44535388905489)) (node (lf 113039213249465437307715638) (lf 8707800032884510294036) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12886196380) (lf 918833285130903604) (lf 12886196380) (lf 12886196380)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3457297) (lf 972886383511781432) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 864776894657298448) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758931077) (lf 7896026213243641315372) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 532525) (lf 963875879145439248) (lf 532525) (lf 532525)) (node (lf 1663115) (lf 7896107282434980642868) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 7674485122781442850828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 1134999476013858856) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 864776896805077020) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449555) (lf 1130504670667014152) (lf 16443449555) (lf 16443449555)) (node (lf 206715971502136) (lf 8560117995003019984918) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88253503491431971867082756) (lf 918834384642531382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 9298122870339612098590) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1130504672680280102) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 1153056756886061112) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 86867861291024) (lf 3020201997) (lf 3020201997)) (node (lf 15503777927) (lf 963864886713696300) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 85768349966364) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 8456503312) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 864791190456238134) (lf 121509793800333) (lf 121509793800333)) (node (lf 893009) (lf 8707745985290935238668) (lf 893009) (lf 893009))) (node (node (lf 153935386148872) (lf 94568939520044) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543159) (lf 6346436652957855711262) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269854691476) (lf 1130493675819008012) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9445872513899808129212) (lf 1153012775078117412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88858040197222780681601030) (lf 105559559266368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 7895990182247599030312) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1130533261190987832) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 1153035867104346182) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8781713156148537688168) (lf 1138823)) (node (lf 31338833174565) (lf 112156629106755) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 7896125290236420390952) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 140750642249755) (lf 1892581) (lf 1892581))) (node (node (lf 109960357789828) (lf 94562496643088) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 1135001672419213328) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013063) (lf 7896071250339426730030) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108541542568) (lf 8560027915313891016712) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14161191059) (lf 900806791725080606) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966907023) (lf 918839883542921280) (lf 14966907023) (lf 14966907023)) (node (lf 16443547829) (lf 9076861011850404134926) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 107214061436974) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516157) (lf 7527055295275178770462) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 1130511268542185492) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 7046897705) (lf 10939777120) (lf 7046897705) (lf 7046897705)) (node (lf 1630403) (lf 9297942734051098345516) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130531063778312272) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 117653516083216) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 98962489376784) (lf 3154485265) (lf 3154485265)) (node (lf 8560262142083443769540) (lf 1135002772065714222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 7674737322161552801800) (lf 8389500973) (lf 8389500973))) (node (node (lf 810733704834072708) (lf 783718705078321192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 7379508363183486566428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223433) (lf 963882478899740748) (lf 6510223433) (lf 6510223433)) (node (lf 135805928259766) (lf 140751985082388) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1573022) (lf 963877534721294388) (lf 1573022) (lf 1573022)) (node (lf 1564851) (lf 819742002056183838) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 3490073) (lf 1153035866164822072) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 85768349646864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027664485213765386246) (lf 7527136367765052981292) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 140754334580840) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 783715955829489692) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 335889) (lf 918844280247222288) (lf 335889) (lf 335889)) (node (lf 44535388872717) (lf 918833286473154612) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 878297596391964716) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443400341) (lf 1130512367248523272) (lf 16443400341) (lf 16443400341)) (node (lf 2056435) (lf 972886381230080022) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 100066497658934) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 1134993975972691998) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 138003206160422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 972891881875308612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 783718697226534928) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 6715425586424339398702) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 972854494452875272) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 89620667678748) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 6715326497336932417564) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 900819987475267638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 8707800028486463782924) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 1135014320024813612) (lf 1302683) (lf 1302683)) (node (lf 35737953542185) (lf 7527028273677414498334) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902398014) (lf 8781478931584518651940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059377319) (lf 1135014321366990912) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592311) (lf 7379508369780556333096) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1130538758749208632) (lf 8523620447) (lf 8523620447)) (node (lf 3440955) (lf 1153051260267364422) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1153056760107286632) (lf 1204363)) (node (lf 2751782921) (lf 112158642372675) (lf 2751782921) (lf 2751782921)) (node (lf 17248559295) (lf 963862685677174824) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 118760544624710) (lf 1876131) (lf 1876131))) (node (node (lf 109962438189188) (lf 98966985670672) (lf 109962438189188) (lf 109962438189188)) (node (lf 131403384971407) (lf 864786790262095888) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 7527172397661583638574) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108407095464) (lf 7674593206973476683784) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7748434236364146507923) (lf 963857187447791646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 9297933718055750565916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999913480043151502) (lf 9298122889031309770816) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986896983) (lf 7674584206371291693076) (lf 7986896983) (lf 7986896983))) (node (node (lf 86441664369572064459407374) (lf 95668451393582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 783713205037154334) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 1130531059751780372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 138546921832515) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512800755778) (lf 7379508371979579588652) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 1130538760359821392) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 138549404860432) (lf 42334217805837) (lf 42334217805837)) (node (lf 385065) (lf 900819985864507408) (lf 385065) (lf 385065)) (node (lf 8560262142083443769480) (lf 9297978767246163886132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639725) (lf 8560226073697495678984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838659591) (lf 878307491728326696) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669491) (lf 9297969746852769595420) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027423944) (lf 1135024762163822678) (lf 14027423944) (lf 14027423944)) (node (lf 1112522164304265398) (lf 7674584207470803320854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 352291) (lf 1135006073083625524) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 9298023791147809767454) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 9076843020541638803512) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 774706000279355408) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 900814489917128748) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204107) (lf 878301993364799516) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405043) (lf 963882476215304208) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 9298122882434240004148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 7674584201973245181964) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675913) (lf 819749701120606252) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449541) (lf 1044920334828765192) (lf 16443449541) (lf 16443449541)) (node (lf 14020088513050675347516) (lf 1108004265656238102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905424130181) (lf 1135014320695902262) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107741) (lf 7895981175048344272936) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 1153035866970128452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 963862685005709328) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7896017207143898185774) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1152999579059339272) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 756691603313459230) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 6346436651858344083484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730827) (lf 918834385984782390) (lf 16040730827) (lf 16040730827)) (node (lf 16577880243) (lf 9076861010750892507148) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 878300895061114926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825639465) (lf 756691607272882206) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672278) (lf 1130538755796418572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249042624) (lf 7674737337554715590692) (lf 17249042624) (lf 17249042624))) (node (node (lf 127005875314855) (lf 918844288233209928) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 891820488761327684) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 8707908152260916215888) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 1153051260938453072) (lf 90119)) (node (lf 6715398561535624495238) (lf 1135017065582231619) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341855) (lf 864783493874843688) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 138003206406212) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899086345) (lf 85766403489808) (lf 4899086345) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 810742494416699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101424440460528091144) (lf 7379517380278345973806) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 860233) (lf 6124994647185017716744) (lf 860233) (lf 860233))) (node (node (lf 44531361882121) (lf 783715955963707422) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 7895963154052764991516) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845521) (lf 1135007169977778230) (lf 16040845521) (lf 16040845521)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312397) (lf 878307492130979886) (lf 10537312397) (lf 10537312397)) (node (lf 101717107974313) (lf 7527046288075924013086) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 138003205963790) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 9002947946860493013028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1135024762163740739) (lf 3825541157) (lf 3825541157)) (node (lf 1153027620231151800) (lf 1134999473530830888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 107214597963792) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1135002771930857488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128107668906181) (lf 9298077843139431333934) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 1134996726899245086) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7527055294175667142684) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 9076626827968315326484) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579343) (lf 864790088998453300) (lf 14966579343) (lf 14966579343)) (node (lf 1007667) (lf 9297969747952281223198) (lf 1007667) (lf 1007667)) (node (lf 14564384969) (lf 1130494776001740822) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 1153051258119880742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 783712100156669968) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 810742499382820908) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 138005085618292) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 13087260688) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020234769) (lf 100064014286864) (lf 3020234769) (lf 3020234769)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 9076861008551869251592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 92369916264488) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 9297978754052024352796) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 1130484879457419272) (lf 16309215443) (lf 16309215443)) (node (lf 206716105818216) (lf 1153012774138593302) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1466531) (lf 864791188510081078) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130533259848810532) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 1153052358839484472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 900806791724777488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007083520135) (lf 918828890439909420) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1130538762775740532) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879765196810) (lf 918820090991370268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308920467) (lf 1135024762163740688) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 7379562420672666271798) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 8707691942095406694412) (lf 909393) (lf 909393))) (node (node (lf 153933104447496) (lf 900827139401121836) (lf 153933104447496) (lf 153933104447496)) (node (lf 3825655861) (lf 1134992876326617116) (lf 3825655861) (lf 3825655861)) (node (lf 16443285653) (lf 1130538755527983112) (lf 16443285653) (lf 16443285653)) (node (lf 141304224719069) (lf 6789149506826970382372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 963875879145463872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7084333443002902364200) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1130517868027969592) (lf 2072797) (lf 2072797)) (node (lf 3506485) (lf 1153051260133146692) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 140753059381352) (lf 1204357)) (node (lf 8486322024707295297670) (lf 109964250038344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802128) (lf 1130534361507938372) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110512261111943) (lf 107212987154448) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154436111) (lf 918828887084204048) (lf 3154436111) (lf 3154436111)) (node (lf 114912455614661) (lf 9297978763947629002798) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 6125057697579801018376) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1543675923) (lf 819741998096760862) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 900825485033406528) (lf 13624729743) (lf 13624729743)) (node (lf 16980549861) (lf 8560226076996030562318) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717040857256) (lf 774706005782396958) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311441649815) (lf 1130485979774369812) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 138549404860512) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 140754334302278) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 109964249595920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 900818886352863248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013001) (lf 963865986225324078) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389501035) (lf 972885280778911752) (lf 8389501035) (lf 8389501035))) (node (node (lf 10537312389) (lf 107212987940894) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 783712105525526556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223437) (lf 1135017065716875336) (lf 6510223437) (lf 6510223437)) (node (lf 135805995245751) (lf 8781587009179482718228) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1294492) (lf 918841538447507508) (lf 1294492) (lf 1294492)) (node (lf 1548459) (lf 7896026205547059920926) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1130517865746268182) (lf 761931) (lf 761931)) (node (lf 3277079) (lf 8560226100085774745656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 900805692213133328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412634141899923931268) (lf 819749696624312364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 756694358065217564) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 368657) (lf 105559559241744) (lf 368657) (lf 368657)) (node (lf 15772246155) (lf 900818887963639860) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 972855594232954892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782210711) (lf 92369916510248) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 9298023790048298139676) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352149) (lf 882790748243132424) (lf 14564352149) (lf 14564352149)) (node (lf 1024123) (lf 9076626829067826954262) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 963857190132301854) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 7674737355146901635140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 1134993975837704208) (lf 7315234853) (lf 7315234853)) (node (lf 8486466154191170060422) (lf 1135001672419639340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 107212853477404) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 138546921832464) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886822541) (lf 9298023804341949300790) (lf 130305886822541) (lf 130305886822541)) (node (lf 860241) (lf 7674737324360576057356) (lf 860241) (lf 860241))) (node (node (lf 237595) (lf 94564442988588) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 6420223629252828135454) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070428668052) (lf 1130494775330652172) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9335178535360133824700) (lf 7674674287159932289060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811084653856798556166) (lf 107215269396544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091053) (lf 783718700582027304) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 1130534360702631992) (lf 16980353181) (lf 16980353181)) (node (lf 3506487) (lf 1044953874094161990) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 9076861061328427384936) (lf 1204359)) (node (lf 22542605918217) (lf 112163273048140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 918826689403387944) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 140750642700356) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 107213926793232) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 94566456066064) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 864786792409727022) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 1153011673687425032) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040648847) (lf 9298077853035035983936) (lf 16040648847) (lf 16040648847)) (node (lf 1135041812513980596) (lf 1153052356020912142) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 1135002774548742190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 1130512368053829652) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 8456503363) (lf 7046766601) (lf 7046766601)) (node (lf 1663171) (lf 783720901618548780) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130533262801600592) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 117660831105040) (lf 42333143965709) (lf 42333143965709)) (node (lf 385069) (lf 1135006070465789968) (lf 385069) (lf 385069)) (node (lf 7969930299079227113608) (lf 7084369478396991160372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 972886380290555912) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 878297596123529256) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 7527082315773431414812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750363153) (lf 1135019264605683788) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805928128694) (lf 9076861015148939018260) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1573020) (lf 98966986031156) (lf 1573020) (lf 1573020)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1130538756467507222) (lf 680011) (lf 680011)) (node (lf 3522841) (lf 1044953873154637880) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 1134992876326060048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736542807803314182) (lf 7896071249239915102252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 783712101566103580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 532497) (lf 963880277192015888) (lf 532497) (lf 532497)) (node (lf 59928820162573) (lf 9298077846437966217268) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 8707529812508821061644) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870386419851410) (lf 810742501865848876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 900805695837372444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836805) (lf 936833943771676680) (lf 14832836805) (lf 14832836805)) (node (lf 2056427) (lf 9076734915458884042774) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 100062001127478) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107765) (lf 6420241649148895789096) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 864783491727163408) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1152998479547695112) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 85770363232284) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 9298059833138968330294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 8781587004781436207116) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 94568939765804) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 7895963155152276619294) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 1130533258238197772) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544365527102) (lf 9076626836764408348708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96218610196615) (lf 105561572532288) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592303) (lf 7896017203845363302440) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 140749836845083) (lf 6510338079) (lf 6510338079)) (node (lf 3522875) (lf 1044953874765250640) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 9076870070726705397868) (lf 1335435)) (node (lf 7046766631) (lf 112163273293900) (lf 7046766631) (lf 7046766631)) (node (lf 12953559225) (lf 9298122875837170237480) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 118760544362566) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 98960543219728) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 900815587817930768) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 7896107279136445759534) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 774704906270769180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071971074081079438) (lf 963875881829974080) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986896951) (lf 7674674278363839266836) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671546511) (lf 107214061682734) (lf 10671546511) (lf 10671546511)) (node (lf 516123) (lf 6715425577628246376478) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 1130533258775068692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 1153035864956862502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 138551552360572) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 140751448268880) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 138546787147792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461201) (lf 918834384642424848) (lf 4362461201) (lf 4362461201)) (node (lf 8560262142083443753096) (lf 819754096684089396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307900154029) (lf 1153035862943596552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838921751) (lf 900812295390167080) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 810733703289798684) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 117656200675414) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 9076536757075279380502) (lf 7986913385) (lf 7986913385))) (node (node (lf 417827) (lf 1135006070465912884) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 864777998329970718) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130512369127571492) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1153049060304551992) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 783713199668314128) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 900814491930394668) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 140754334613612) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 864780749122306076) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170899) (lf 112156629106704) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 963869284760207412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976937) (lf 8707601870102859120652) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825393685) (lf 878301994438541356) (lf 3825393685) (lf 3825393685)) (node (lf 9076653868811560468630) (lf 918820094346887196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564237461) (lf 1130531058946473992) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675216444) (lf 140751985098774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 100064014393398) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 774711501327269928) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 1044953873959944260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 92365419511824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 810743596881182766) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 878294296917508126) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025196665124454420) (lf 6420223628153316507676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027415695) (lf 9298077847537477845046) (lf 14027415695) (lf 14027415695)) (node (lf 16309182643) (lf 1153051256375050252) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164980977407000588) (lf 819750800632234030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 466997) (lf 6420241643651337650206) (lf 466997) (lf 466997)) (node (lf 12618104422856248573974) (lf 140754333827084) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249042624) (lf 972891879727824932) (lf 17249042624) (lf 17249042624))) (node (node (lf 100617059360903) (lf 963880277192015939) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 7527091329569755938856) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031)) (node (lf 3440961) (lf 8781695128555888640080) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 1153052360450097232) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1135017070347386952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575607) (lf 9298023796645367906344) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818524) (lf 1044942876092203076) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 40134926016521) (lf 107212852920336) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 819749693805658128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12101532526851584983048) (lf 7527091332868290822190) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 860201) (lf 6789077433839769534472) (lf 860201) (lf 860201))) (node (node (lf 5435957261) (lf 878297595452440606) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 756690505747988508) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966988943) (lf 100064014630966) (lf 14966988943) (lf 14966988943)) (node (lf 16980549875) (lf 7674674275065304383502) (lf 16980549875) (lf 16980549875))) (node (node (lf 12684861581) (lf 900827139535339566) (lf 12684861581) (lf 12684861581)) (node (lf 106115288719529) (lf 7895981169550786134046) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653084887) (lf 1130531059349127182) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 9076734923155465437220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 1135024766928781398) (lf 2751766537) (lf 2751766537)) (node (lf 1597507) (lf 6641611587432091074604) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 105564055535632) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 95665967710224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119310502109321) (lf 918829989951537198) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 1153022668803866632) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 1134993975838007326) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508503) (lf 7895990175650529263644) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 918844283602698312) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260727) (lf 7305793440084505690132) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8191210140077751713934) (lf 878307492533633076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 810734802801426462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564376776) (lf 1130504671606538262) (lf 14564376776) (lf 14564376776)) (node (lf 3162383) (lf 1153052357631524902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 810733698323546128) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495621) (lf 7084369473998944649260) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 138005219836022) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 734173611149213724) (lf 112710479093893) (lf 112710479093893)) (node (lf 368681) (lf 900825483422728208) (lf 368681) (lf 368681)) (node (lf 13758980235) (lf 864790092957876276) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1153051256106614792) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118209782145171) (lf 92365419733032) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 819740902544556060) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 206716105818168) (lf 7674674279463350894614) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 918821193858514974) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 9076897063737167347768) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 918821190502694928) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 963864884700430380) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 140753864188020) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879765196806) (lf 918841536836894748) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8929043885775664726162) (lf 117656200593424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 8781478918390379118604) (lf 7315726417) (lf 7315726417))) (node (node (lf 153935386165268) (lf 918841537910636588) (lf 153935386165268) (lf 153935386165268)) (node (lf 3825655861) (lf 85770363469852) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854691524) (lf 140754333794312) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141304224653533) (lf 7674593222366639472676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 138003206307896) (lf 1810589) (lf 1810589)) (node (lf 3359031) (lf 1153055658179723332) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1108015265201700972) (lf 1335429)) (node (lf 1384489) (lf 963882476215304259) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 900812290893873192) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 107213658325008) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468967) (lf 963864884028997648) (lf 7449468967) (lf 7449468967)) (node (lf 119310502125765) (lf 819750798149206062) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 6789140484234552836104) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 9298059838636526469184) (lf 16040681615) (lf 16040681615)) (node (lf 139104664461493) (lf 1153035863346249742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 95668451147822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532897448) (lf 6641611579735509680158) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804250415255) (lf 1130493676355878932) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 1153055656032239652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 138546787385411) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 7895990184446622285868) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 118761215713360) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 112155286855696) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 918833285130780688) (lf 3154485289) (lf 3154485289)) (node (lf 128107132035209) (lf 1135002771931267118) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 8560172030501967134728) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147990677) (lf 774711505823563816) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855638) (lf 6715425576528734748700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395921) (lf 963882476886474828) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805189939383) (lf 9002947938064399990804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12886196380) (lf 963869287243235380) (lf 12886196380) (lf 12886196380)) (node (lf 1548443) (lf 819742000042917918) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 1130531059885998102) (lf 1007709) (lf 1007709)) (node (lf 3375385) (lf 8781587028970692018232) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 918820090991050768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 9297978762848117375020) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130537662458789992) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 774708756574732316) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362412049) (lf 1135012667535654928) (lf 4362412049) (lf 4362412049)) (node (lf 1679437) (lf 900818889976905780) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1152999579327774732) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 107213659029544) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 864776898818342940) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443400389) (lf 1130511267736879112) (lf 16443400389) (lf 16443400389)) (node (lf 1040507) (lf 1153022669743390742) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 963870381587324982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 1134993975838244894) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 972886384317087812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 86869874556944) (lf 7315234829) (lf 7315234829)) (node (lf 1646665) (lf 94566456492076) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6789032397843495747592) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 1134992876326379548) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 6420178592157042720796) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 864791192469504054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 972891878117212172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 253979) (lf 107213927219244) (lf 253979) (lf 253979)) (node (lf 3825655849) (lf 6715371534432717832222) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 1130504670935449612) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14093884496544902529118) (lf 8560118002699601379364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 1135012670153392192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091037) (lf 9297942731852075089960) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 140751985492038) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1153051262549065832) (lf 1335431)) (node (lf 57727112241189) (lf 1135019264605519939) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 9298077839840896450600) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 140754334285892) (lf 1990885) (lf 1990885))) (node (node (lf 900812293645844612) (lf 95668450738192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 810743593928343568) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 9298023799943902789678) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 6789149491433807593480) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 918821190502998046) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040845455) (lf 918839885556187200) (lf 16040845455) (lf 16040845455)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 1135014320159031342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499739) (lf 783713203023888414) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 1130517865612050452) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 9076626837863919976486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 13087260768) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 6715425585324827770924) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130534362313244752) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 6442999824) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461225) (lf 98964502642704) (lf 4362461225) (lf 4362461225)) (node (lf 8560226109437932765320) (lf 7896026217641687826484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 8560181037701221892104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691241495) (lf 810740302842593320) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 7896017197248293535772) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223377) (lf 112158642536524) (lf 6510223377) (lf 6510223377)) (node (lf 1112522164304265398) (lf 1153052356423565332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 98962489499700) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 140754333909014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375389) (lf 1108004267937939512) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 85770362912784) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 864785692898099244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 878297595318222876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 109957605818384) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 918833288486420532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 972859992279531532) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 810742495423397932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482329) (lf 1130517864806744072) (lf 16443482329) (lf 16443482329)) (node (lf 2072701) (lf 1153035863883120662) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 107214598307894) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 6641602578033813061672) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 8781587035567761784900) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 900812289282998288) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 7379508373079091216430) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 7674485120582419595272) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 107212853723164) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 9297870667660967264284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 900819989488533558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1153035863212032012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 107213927465004) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 756691605259616286) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672326) (lf 1130534357749841932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 115457101795695841518534718) (lf 1153022670682914852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005338443943) (lf 107215269642304) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592287) (lf 810740298346299432) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 140754334187576) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1108004269548552272) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 9076897092324469669996) (lf 1597579)) (node (lf 31338833174537) (lf 117654187327555) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728441) (lf 963862687690440744) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 138003206422598) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 107214463729680) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 918829986595848208) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013061) (lf 900815589428756526) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329107) (lf 89620801650718) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424645268) (lf 6641611578635998052380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065159822) (lf 1135012667535917120) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523800663) (lf 8560117993903508357140) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095703) (lf 819754099167117364) (lf 12819095703) (lf 12819095703)) (node (lf 1007679) (lf 7527082316872943042590) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 1130537656821645332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 140751985229862) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 711654505045000208) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940559313576148996) (lf 7896017206044386557996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 140754334384208) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 138551552344080) (lf 95118293049483) (lf 95118293049483)) (node (lf 532527) (lf 963870381587218448) (lf 532527) (lf 532527)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 1044953869933412360) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 918826688060915747) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 7527091322972686172188) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761491) (lf 1135024762298269782) (lf 1761491) (lf 1761491)) (node (lf 7986913337) (lf 7305658333195195957270) (lf 7986913337) (lf 7986913337))) (node (node (lf 1351843) (lf 98966986276916) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 900806793335734302) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 936838892849070116) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 9076861034940148318264) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 810734797835190288) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 7896125292435443646508) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1130537662861443182) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603766799) (lf 878307490923020316) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 1135019264605519888) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 1135006070466150452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 1153011673955860492) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825393673) (lf 864785697394393132) (lf 3825393673) (lf 3825393673)) (node (lf 1515577) (lf 963856088607408156) (lf 1515577) (lf 1515577)) (node (lf 16443449493) (lf 1130533257969762312) (lf 16443449493) (lf 16443449493)) (node (lf 14020088513050138345532) (lf 9076861016248450646038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 107214598553654) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 774711503340535848) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 140754334040102) (lf 6241755165) (lf 6241755165)) (node (lf 3375413) (lf 140751985475652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1140924423) (lf 3539327) (lf 1140924423) (lf 1140924423)) (node (lf 1062952877763674276) (lf 1134999473395925008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 9297969756748374245422) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 6641584557038233780252) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966988999) (lf 918834387998048310) (lf 14966988999) (lf 14966988999)) (node (lf 9224480056519836713138) (lf 972859992413749262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 878301994572759086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532537) (lf 6641602572536254922782) (lf 532537) (lf 532537)) (node (lf 103367511432038389123694614) (lf 1130504671069667342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249042624) (lf 8560226089090658467876) (lf 17249042624) (lf 17249042624))) (node (node (lf 127005875364007) (lf 963880284506996808) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 7896026211044618059816) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 936856485035114564) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 1153049061915164752) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1153055658985029712) (lf 1106053)) (node (lf 8486285992611741450374) (lf 109962102554696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 864783495888109608) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899282953) (lf 89620801110032) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 864785690750451728) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023240) (lf 7896026214343152943150) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047028777) (lf 7305586267904576503816) (lf 7047028777) (lf 7047028777))) (node (node (lf 5435957257) (lf 810737553727979550) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447589) (lf 9297915703657241051164) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730767) (lf 1135007170112225334) (lf 16040730767) (lf 16040730767)) (node (lf 139104664576181) (lf 1153022669206519822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 918841538044854318) (lf 14832345229) (lf 14832345229)) (node (lf 106115288703145) (lf 774706003769131038) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881943) (lf 1130537656418992142) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 1153035864822644772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 7046766629) (lf 117656200593475) (lf 7046766629) (lf 7046766629)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 105557613084688) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 819754091852234768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128106595131529) (lf 963865984212058158) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 7305793433487435923464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925139) (lf 1135014319085289502) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 783712103512260636) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448841) (lf 963880277863219272) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 9002893894868871446548) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12953313437) (lf 900827139937992756) (lf 12953313437) (lf 12953313437)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1130511268676403222) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 7305793459875714990136) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 819740897712504848) (lf 128104447385737) (lf 128104447385737)) (node (lf 15369609413) (lf 7527091331768779194412) (lf 15369609413) (lf 15369609413)) (node (lf 16443580645) (lf 17181925592) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362444817) (lf 918839882200645648) (lf 4362444817) (lf 4362444817)) (node (lf 1925323) (lf 7527172400960118521908) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 6789041407241773760524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985488007) (lf 107213658783784) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 7527136358968959959068) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564352197) (lf 1130494775062216712) (lf 14564352197) (lf 14564352197)) (node (lf 206716105719864) (lf 972878684648570902) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 29140078370853) (lf 900827140072210486) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 963857188119035934) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 140754334023716) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1153055657374416952) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 963857187447488528) (lf 3020251173) (lf 3020251173)) (node (lf 14430036103) (lf 9298122878036193493036) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 140754334679156) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 963856087936163868) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 138546787385360) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 7896071254737473241142) (lf 130306155323533) (lf 130306155323533)) (node (lf 893033) (lf 9076626823570268815372) (lf 893033) (lf 893033))) (node (node (lf 153935386165256) (lf 963877534184423468) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543159) (lf 1134992876461064220) (lf 4362543159) (lf 4362543159)) (node (lf 990910679371776148) (lf 1130484879725854732) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9445872513900345000124) (lf 8560036937906308562980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 105564055797824) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 7527055300772736909352) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 3408183) (lf 8560226107782356140102) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 140753327816812) (lf 1597573)) (node (lf 2751782949) (lf 963882483530252364) (lf 2751782949) (lf 2751782949)) (node (lf 12819226783) (lf 900812292907139112) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92368171745412) (lf 94568939094032) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449468943) (lf 94564442800144) (lf 7449468943) (lf 7449468943)) (node (lf 110514274869385) (lf 7527136368864564609070) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 7674584199774221926408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040845511) (lf 7896125303430559924288) (lf 16040845511) (lf 16040845511)) (node (lf 16980549813) (lf 140751985033230) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 95663954616366) (lf 1302559) (lf 1302559)) (node (lf 105565532881064) (lf 6715398556030482104350) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804116164807) (lf 1130504671472320532) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 1153056755543883812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 138551552344160) (lf 3825541129) (lf 3825541129)) (node (lf 1614019) (lf 783720899605282860) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 138003206504528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 112163272884240) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362461229) (lf 963869282075574288) (lf 4362461229) (lf 4362461229)) (node (lf 128107668906121) (lf 95665968119854) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389501005) (lf 1153029265873731592) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925125) (lf 878296496611885096) (lf 12147925125) (lf 12147925125)) (node (lf 93696104703966975552176150) (lf 7084360458003596869660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436448785) (lf 9298122895628379537484) (lf 5436448785) (lf 5436448785)) (node (lf 135805928259798) (lf 1153035863748902932) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12886196380) (lf 963869282075697204) (lf 12886196380) (lf 12886196380)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1130534358420930582) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 9076734934150581715000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 963856087935844368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027736550504451858498) (lf 819749698637578284) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 878296495806578716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532521) (lf 105561572507664) (lf 532521) (lf 532521)) (node (lf 59928820162629) (lf 7896125296833490157620) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 6051198665889813790732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 819742003734659206) (lf 783720904101576748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 900805693824106524) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161584277) (lf 891797947497889800) (lf 14161584277) (lf 14161584277)) (node (lf 2072827) (lf 7674728322658879438870) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 963877534855512118) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 86869875097630) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1130517866820010022) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 774711497837576208) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 1135001672554086444) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 1135014318951071772) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 6641539521041959993372) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 7527172402059630149686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 8560226075896518934540) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 1135001675037114412) (lf 1286299) (lf 1286299)) (node (lf 466999) (lf 7379454321087469649950) (lf 466999) (lf 466999)) (node (lf 1098999269854576788) (lf 1130512367516958732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 14093884496544902529086) (lf 8707691955289546227748) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 783718702595293224) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1107986671322202139) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 9076861042636729712710) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1153055660595642472) (lf 1597575)) (node (lf 3825541159) (lf 1135019269370642508) (lf 3825541159) (lf 3825541159)) (node (lf 141300197744825) (lf 918826691416653864) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130517868967493702) (lf 1876163) (lf 1876163))) (node (node (lf 109962438189190) (lf 107214061027344) (lf 109962438189190) (lf 109962438189190)) (node (lf 131403384971431) (lf 819750793317302288) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906183) (lf 864786794422992942) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541313192) (lf 7305658325498614562824) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14161436819) (lf 918841536971112478) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 774704904257503260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159878) (lf 963875879816708160) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523800691) (lf 6789140490831622602772) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399822) (lf 95665967710243) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007677) (lf 9297942726354516951070) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 138003206012948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 1153022670817132582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 138549404876924) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 7084360466799689891884) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130537660848177232) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 13087014928) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154452497) (lf 864791188308672528) (lf 3154452497) (lf 3154452497)) (node (lf 8560262138234951729288) (lf 819754094670823476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 972891877848776712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838725143) (lf 819747502097350696) (lf 5838725143) (lf 5838725143)) (node (lf 101717107957911) (lf 810733701276532764) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 1135019264740130892) (lf 14027432137) (lf 14027432137)) (node (lf 135805122822326) (lf 1153055654958497812) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 319523) (lf 107214464090164) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 864777996316704798) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 140751985377336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3309943) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 756691601501437968) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 864785694911365164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 109959619084304) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 963869282746941492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 878300894926897196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 918820092333621276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836757) (lf 138003205914632) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347548) (lf 1071975468637208598) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 1135007172595253302) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107757) (lf 7084324435803647606824) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 3227943) (lf 9076734940747651481668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 918826688060915728) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 7527082325669036064814) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 972855593964519432) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 711654511487467548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027415751) (lf 7896125297933001785398) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 140751985016844) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 12617996332616565440534) (lf 1130537656284774412) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105596) (lf 7674728330355460833316) (lf 2105596) (lf 2105596))) (node (node (lf 100616656707719) (lf 918844280247222339) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 810740300359565352) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 891820483057057819) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 140751985573968) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1153056760375722092) (lf 1335443)) (node (lf 57728185999399) (lf 117660831187030) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 1134999473396383784) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 100066497314832) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 963865983540641808) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 7896125293534955274286) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 3556941843) (lf 86867861594142) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 1071978771065127054) (lf 105561572769856) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523800631) (lf 8707691946493453205524) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 819754092724666420) (lf 14966579351) (lf 14966579351)) (node (lf 417835) (lf 7896017198347805163550) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 1130538756333289492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 1153049059096592422) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 756690501989793808) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940561512599404548) (lf 810742497369554988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 138004280311912) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 10939777040) (lf 112710479093899) (lf 112710479093899)) (node (lf 385041) (lf 100062001020944) (lf 385041) (lf 385041)) (node (lf 12175328511995280900106) (lf 7896071253637961613364) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127590573) (lf 140751984984072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546408279781031942) (lf 918841537642201128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 7896026204447548293148) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 138546921832544) (lf 1990867) (lf 1990867)) (node (lf 7986815033) (lf 972868789043773462) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368227) (lf 98964502765620) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130517866685792292) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 1153051259327840312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 819741997224149008) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 918828888426643500) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1130538762373087342) (lf 7047274535) (lf 7047274535))) (node (node (lf 81604190059559036492267526) (lf 900805692213452828) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 112158642372624) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 98964503003188) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909421) (lf 7674674273965792755724) (lf 909421) (lf 909421))) (node (node (lf 3825377289) (lf 864785690951942188) (lf 3825377289) (lf 3825377289)) (node (lf 35737953558581) (lf 9298122869240100470812) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482309) (lf 1130534357481406472) (lf 16443482309) (lf 16443482309)) (node (lf 114852565098911132447113276) (lf 1153052356557783062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412490009117514285188) (lf 900825483422752832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559197) (lf 6641611585233067819048) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1130511270958104632) (lf 8389369885) (lf 8389369885)) (node (lf 3391797) (lf 1153049061109858372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1140924421) (lf 112163272884259) (lf 1140924421) (lf 1140924421)) (node (lf 1062944631225090188) (lf 92367432777744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259970569) (lf 810743598894448686) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957263) (lf 774706001822973982) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 6715371533333206204444) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730823) (lf 963870382258569270) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 1153003977508569102) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 864786796906020910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 466985) (lf 6715389548831227346974) (lf 466985) (lf 466985)) (node (lf 119311441748167) (lf 1130512367651176462) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105536) (lf 8707800041680603316260) (lf 2105536) (lf 2105536))) (node (node (lf 127005338427527) (lf 109957605818435) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 819747497601056808) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 1130517868833275972) (lf 1826975) (lf 1826975)) (node (lf 3522881) (lf 8781713142954398154832) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd440a91af1e7211441a091b582ba3daa8d9d1ab2219114621487330ae211428d8c5710e6546be1a7858d0e65468602b91ab234202228d5c02d005246aa8d6c08902b200b48d5cf192353156c7bb51a7805244328d2c28b03d5468e409918703d546863cf919f8fea20548835137881a44da8cec53d0b41466e2c485a4a3333e1439d85591f05465e2ad8f18a32b16342d25193a13a3e0a8c8c13b08a9463e0c181b2a31b41dc406518b80ea46228b7c86322dd46260ae8f38a30f20e43ec514d836e07b48a681eb063e3e1414391858ce621448c1c6230db14606016843aa2ff161c2c085d0a2fb0a340f5517b884e18fc21e51798f3e45de3fa881508a5167e2148450835f03ec7809115052a44f4275827d07ba06ba2cec59d0b7e167a8bac53d0b3545ce029802d08760224266815901f6040478c8f0122d63b628b8c42710c600b48b7c805087945b6021916b830644528a6c327229945a601580271db1459e332857308a9459641c879ca2c7019c04a43598cf201ac235435786ae0ec41ac51618c8e1a528afc06b0cea160c235514d836e45328aec7610d8a13042aa84eea2b700fc0358094a2b305540058090a2af1f5c8aac8550f4d454e2c5846aa2a3002c003814ea29f001c0a8514d8cbe017c0f6514b84920c76257809686330c741d48318a29305b43a685f108061dc48178194a28f17ec22c8596a0eb01dc83a5145893e055e324868e82a7055c00981528d9f130428c46cb821a04c2309c6cf0c261b2a8a1c51f0a2e02a407a51419016441a89fc65703c5153e2a785d0a27b0284065513b8de21c4a89cc6f10ca61c4a89bc31b07110cf619e8339078544d62058350a26704340a851318c2244be30986d8a25b02d45ab426f90c2202c22941cb836a00c413781caa25704b418b5129814203d2893c0a1019d1cde3a7877a8e671ccc30e8736a24b06fc891c67b0415448620390828fe721f41d288010fe5447e196911d90f21fa642d87e8a23709f4142825b01994466398872f069e166288bc3430b31445605080cca22705d40b780cca22314fc37e510f8382096c011510d80ae43e2885c32303d9442600a862ea20f19a4229c42908a54416214806308a9440e16c83c2a20306fc33b862ea1f711dc87d50ff80ca029a3e6c0890f9a43f6431879aa1f743ac87b8088a1f310a42298089101643de4308798a1eb1cec71c50f3890211d46a850f184b20a82877cded05da3672876c62f0ea21bdc2e850eb885206dc3e9880b03da1c8c22a50e98cd61a42433c36f06fa338a3c6c8670f1a21ae41e860490b321ac3a2878f8f1e2162873c5d70ead4396213843a889f10a422750e38f964386430880aa1bf06d40e547598e961d6286ec06701211d5e3a58756a1b71d2c1e987588de71d4437985d0814f096405380f481ab1c3c3b340d181a2002406a50d98bc2110427750d782da0fec09a8194a1ab1c2c382862ea1a71d3438e876c8b570f5c35a875c89bf210c42287fc89b7136c2d584dea1a315e483787c48ed3179c3b450cf8e9e1d9c3b486f10c9a18ba04cc1bd007e1954186824303c1025e04c8007012d43360338096a197164c2e850c98c0e1dcc863d02d1075431641f87af90b61eba85ac58b2169430e325823b0d2543060df833f047e082285fc6390395426e218909aa17b1624235455f8a9a157c2e850bb869e427285cc0a7052a03d285bc6470d2142d624885a4a1670b841e150b18bc213c2857c2d906a542b60cd80f500320542855c10d02a942a621781bd009a008a853c53d0ba142962f085d08b23096413d44fd89ee13f42c885d0a147195c026844a900f20e440350a18336053c00c80f4a13f218c3e6509d8de21cd284dc58b092211aa3e8c10f07851e2e3c587d0815705d405547818ec21e0284ac1d10045422e28090948f83422c3e050998da20a9a3cbc7c10f2e20ec30350978ca21b2284ac4ff054d424e33d8208a12306fc105508f8226053a846c10d029d41f6260907ca11721d441d50898256049401150878c461c4a842c0f32107096415350818bc2159a83fd0710c0d41f629b851ca0f706fc33e820a8f4721543d150798e9e1da283bc863100941d633e8208904f21d441350738f6e20f2838d035107920b6422882ca0df1e3c41547eb905a21143f5506d900e20e43e7506b8bce13ca834c3dd20ad419e3f0885b0f71419638183d30eb521ce43988750fb9418e12c82a2a0c319b4347469984b21b040e9827c8d2f1a5c3088698a0bf1e4c437505d815a1aa482b48518ce61cc23c8c79110a1411e1ea9046a0a70f44829505b86b60edc15550598382070c1e1505784b20a0282ac74f07d61b0c3b550398e9640e2829c74b0bbe1c0c3ad503da07a104a828c7f90f6f21a43db504f839e41361f1827a8fbf21a43ef504b886610d42e8504985fa410a823c5df0d621d72822c2d9208709641f183c2a08305ac2ef817ca07f046c0b2503da06a1fe281dc797104e15e281cc5df0eb521263e587ff90c21f4a3cac7950ffd1e163c288490c1d40de0868022a06b21a443350338fee40c643a87c0a05f21ec3e3c8450f8d40b643a8872a05702b4140502987c609f23dec87310ea1fda3c9c7930f793bc677886df1de5409e0b585d9079605f2812c16d0be60fd40ca460b898613b2304c60b0b4e1822811c4c70a2d) (ReplayFast.packedGroup 6 0xbfc0388f0100d63a3c03a8f3900ee3d940278f7b092e06dc337821901f60a2c8d6879d10721f648b781e90cce0c7c7c284398b121cd430a868e85ff06bc7be8439241a0bfa8a0c31f071a1f4e2108f8685ff3df40d78f7905fe3d943348e8f228201b4780804f043203ec8b787d310c21e648e18088a2df06dc10c91a4a2830bfc7b2804f1e723de47479141010247447c28f7b2356056478c80790cd210e421481011db248042ad8f77230e200c8b78861236e202c8c851419d1e3ce47bd91ab05fe3de47b2804f0432022433484290f3e1e743fa8839102a1f6422a813b236d0c26378872e85ff3a3c7bd80731e7210e411f86711ef2013c00a91ab02b23c6417f842906823e142a3916685ff10a46df8dbd07160e3410282ff0612101c1e182971f02475c2a3d1cb101910e67bc8439231113a6106809688733dec0348f6500ca3c040338f391ed610a40278007002236fc6de84af02b63c6404b820d240a47448a08f8510c203e44018ed90a8e060c7bb80cd09d2133421c520580d23d947b580671e720c840328f0115720a2c1bd8a9b15560b6489a51899ef23a3c7bd8f6b009e46240398f65235610a40af8f19228221844019186a397218c4029186a34319148e5518789d24682562c321236d06be7be81af1d1e482c0d78e8f1efa2b149068f7924123dac90d8f3904823d948c392050121461e3348063036e0024005803b1db203e4780819b01ea053c8838287063e461c409521b9ef612bc908d211012148660df9074a42f484c79c5215807a0242907c095007a15aa905d1e90936482c7bd90bd241d484e04a9211807a056c78c520f9e723dac7c2815b0e7a3c642b7c55d1f0515ae2b585b90add467e031919f22152b160d78e8f1efa2b14906d2052417092404b5209a40a025a903c03d011d2b165629205895e3dea562cf6b01220dbc1be837b007a2b1455c480f81c245544075187a30e07ba901c64723ff19b434851eb8b8e17042cb4ac595562b1416c83db06254756402886300c647528f3c03b011d4766334806322ed45ae01d809088a319c412084a723b106be7be845123ce06bc8f581af01f645ac78051df8b8e165a8e4c42f008e47220d7c1af1ef143067b29177236d13a62ad855d23be3dda0d7cf7b2406040476c80fb1e0202040d78dbf1b7a47fc7b592011f0a13a47b281bf0ce2430410382091e720a6c14a833502b20f0c78c841b06120e3a900cdbf1b7a4802901cf7b02023b6407d8f01010206bc6df8dbd23fe3dac11f8f6509d23e14900c5471eee18fc7c1855d1e32056479c819b0b1a0d0c0a951ff82ba057c79c8f1923fb066c8fdc183035547e61a1838ca3ef0c2417f83c2a3eb473c88551f389821472885c1b7221547c60ae91eaa3df060c06651ed8df21cc20d7c081035e479e0808ed8835f479c0d78f7922d647ae79c91e99ef6454e337843122a545ae33784311b7e36f40ac8f7b1e32125c8b5846b098214442bf85570ba1454e24b9152a3cf03ec78051738c3e188401141af835e45cc7b251d188520c9c8b391b7239f461c4095173a2e63e14274c1b70cca015c07d8f0123c6204c41c87d9236e07ac18f8327050e428479c41afa2e63e140df80571b7e36f407d81011e023b6405091e3101a218c40291cf004a00b40148f771e3210bc8b58183004613a427081110ba2068c0d79128a39f10a47bd8671239e3dac86091d11e71478e3328452a39313ac2255173a3ce47247b291731ef5472633681bf239203ec7808f7b02ba3ce41a7858d23c5479e7bc91e5a17a3dea8f1c19b02a547862fd85d0a2e746ac334842900aa06dc07d810122e63c0476c8f6b23c246dc0f58321050e3ce40cd9128a3c31f544318805239f057c8e7519fa33e1f6a8b9c1011db203ec780866900aa06dc6df8dbd2356151c7bb91e122de07ac1439107101621843cc9172a2df10a48b787d4a2e710a402a90a11e72441c0ac880d1e32218c021880522e547862148055063e0d0c8db8f390faa1f4c4318861100a1e648b9815900863c622a3c42f0c92128c023844b09d213842a385d10b0a169221ec427087942f6218866d092e42f28c4d1891ed5475e3308452a2d7010c07d916b1e0146ce0c18043019911467be8451236647848eb5177a2ee1f6a8f0d1b3041a18c43388690a3bf18fc7c151d380ae114a8d9c6312366474c7bd51dd8dea0f0a1a6c347069a0f0a8e9c66f092e1a3a8d9cf791ef618348d944519efa474c228485790c6212c30747298cca10a48b3857310261ca441c8856a3b706fc10451d3a3a63dea8ecc6490d29474e8e9820d092e1a5a8e9cf79041a08bc7b591d323af08647b251d5901a441a8e9c057085206fc33890c104123ce41a08f8522ce203443188051ef610a48d591d182b2473e8d08f18a39b06dc02a910b8cce442a8e5c69d0d9147267b5823f238f0d0410451c58c8a1a3a8e1d1ab1ef54706334910ca377163485544519efa11448dd8f7a82af055c7bb51bf884e00b421e51bd84c20f0a87ed0fd100946ee3378431092e11ac2c585891e723e1402991ad0f3a20e43ec91bb1eca06dc333832703d946ee3378431092e11ac2c58f3902ba3dac8dcc23f0d2d11467bc84511ef546de0db866903d946be33890c088a346ac2288f850cca44328d0c55b087a3dda228d1a11eca015c8d580890f3e)) (q (ReplayFast.packedGroup 6 0xa5c7b2429b8aba466c7c2429782ae08cc39a8297011203ec14d8f00852f055c32f879d10721f6414d82968adf01540298f651e72151e19f90748a1f3dec0ab87410add0a6e0ab851322a5037e06f8f7a852f45bc780420b8202022206fce8f1ef2015c0ab84790cba10a40c2823301be3d941058f6b052e15c422a881310721f648a091b6852f082c7b58157030a1a0414d8f390b4a12d48cc87d323f1082e06f8f651d1e3de402b815708f21974214823302ba3ce4105858d0ae23e148fa845484173a3c0ab8681052e169206fc157030a06fc1058f6b01be3ce4039833f041219dc8a940df9ef23a3c02b80df02b2143c78c44f58cf6471a06fc20b1ed63de474781570d020a6c79c854701be12d214dce8f02ae1a040ac8f19217a1692105c1bf1ef23a3c105815d02be3ce478c80730b460a6a14bc4f50969082e0ab87410e7e3e0c7c286f1035319ec397419d8d3e17420c2c1570d02094c1278e8f04661e0479c8073067e0614218867d0b1641ec2358153050e03cc236848d031e3c047bb805101f600b4072808921ee1e920c2c1570d02094c3c08f39049e3a3c7bc8547096a168c06fc54700ae055c23c833f00e606fc6df8dbd02aa054c00c800b021a044c0c78f1903521e7c3cc819d03361fd44308f01102a1e9407d91d71f0219dc1058287052e037c1e1809d08363b641c4818520861104069458784ea0f0a2a3c05702ae11e432e8429067e01cc0df8ad30ae2115440588610f3206a478c829b821a161c02b8dbf1b7a155c8bf904b0a8e00948b480a5004506a602b815708f20cfc03982331b7e36f4014808901f604047808ed90336428484790b905360f0c0c2841b03512b4e0a9819b1e0203ec5698ab90e463df68ca8f848f03055c3408253049e3a3c0ac8f191efa462c2c48f850e761b9c7c38f831efe10843c0518ba3163e140ab855d23371cec7c1518b86821cca8a9c6e11f013df674781591e32014c0ab86811efa42f62ad84b49efb1694287c73502ae3de432e842908f2143a39ac02d2351151e0ab865d085211e42d2850f8ae2151c22a443982ae1cec37386e11f0e3e0c7bf8f81035f193434e87610d89055e39a81571d1e3df412491ca82af462c10c8f7d02ae06bc79c807523d106be287918b064e3e147bd850f063e3df40ab866f035e11b421c450f82ae3df47bd850f1e72212e03a91528a1f3df48d286491eee3dec21386451efe191c7c18631231601540db81571b7e36f485e80711e020a2c0f487d510c6212c0ac8f190aae466c7c286670dde183c34d8f810a1e14242a5c54b0ba1466e0ab81af1ef611b48cd50bd835e3df48d286491eee3dec21386451efe191c7c18631231601540db81570cde10c42368dbf1b7a11ac85e85fb0afe3e1433386ef03da1f54431815910963c6430785570d3617442848f80a35b14442e851a5835e11b47be81570cde1a3a8cbc43100ea1654235518b9eca3df439a81af08da46e2864c5e10ad11cd67bd8f7d02ae1cd4035915323491cd67b58e8f02ae462c7b58f7d02ae1cd47c1873d23ca3e1239ac157035e11b47be866f0e6a191c125869490ab17c4864473582ae06bc2368f7d0cde01dc39a845104821a54323920f1efa06bc23681571ed6454c90b47359d1e3df40ab807723e23daa0abcf7d02ae3a3c9068f790e6a055c74780691eca19a40338f39009e10a47be8f6b042e2b143ed87f5102a2154336919690ab1cd40ab8e8f00d23d940338f391ed63de4334804f0852085c56287db0fea20548cb8735009e3de40ab8e8f00ce3ce40348f65042e2b143ed87f5102a19a442a8615085246b43974855835e11b43478f7c8f4f061c06541578e6a013c00380171ef206bc2368f7d1b7e36f42398f7b1eee19242ad844b1e3217840ab86590ce219ac7b28f81036e0864146815903d63ce43eb806d10aa3c043d380fb01c2027476c84e12385055e0ab8f78a36b11b4347451f8982174228dc51b0b82147a39acf790e6a46d47bd520980820252902c0e1240321843d251b59efa452c8da51cb835e11b434b8f7ca36b3a3c7be81af08e63ddc2ad8f19240219c47b2821902b23ce432c8057036e19ac7c0828d03d61f5c42a87a70c9211b48e580471db204048da818f03363c0404e80dea36b06bc2368e8f08e63ddc7be8649240219c47b2866b1f02156c78c821902b23ce48e5800b0cb2015c0db828d03d61f6c3fa88152369480674781579efa06bc236847302ad472e2178dbf1b7a112c2f084c1238745fc2d251ab8ab63c648c8c1591e711cd67bd87351ef1462601e80948e6b3df439a86471f0646ac7b581af08da465439e8f84a30f066c0a847358e6a461c7478f651ed6085c3348063036e06bc23691c31e020a2c0f587d710aa1e9c8c880e1013a46228e1c735230e3a3c8d58f651ed6085c03181af08da3df48308f8522161f6c3fa88150122002c0cd866900c646d62148151235b15c422b51aba30e3a3c8d2cf6b035e11b49088f38a32f3e142b98456a32303e48c4d16b1db1461e0d784731eee13d47b547359ef63dac7be9189230e3e1439a86470e7a3e0a8c4cf391efa3dac0d7846d236a3a3c12092128e6b3df43388f6b035e11b439a86948fdb21d43f683a4a30f3df433881bf035e0d3c104873584823a3c2398f7709eb057c8cb42ff8bc213d20d7cf7d035e) (q (ReplayFast.packedGroup 6 0x171c28c4f839e7219a41458f7e9f0303848ab81ea9eff20543ed81ea9efb08c410b8f66958b19dc10348698b6e21a243ac67d08d521a62dd85188ccf199c87d48618cf6446242dc06d22b1143e021850e8ac319cc2b0479d8cc21e72429c4a324111ca60308728909b01b48504285885e0a12422c05522dd210e03191d0907310a48b3483780c62b12419c1b5217d16ae3a585aa81ab1d3c06a48318bea434a0bec16b02f906460b68190832f05b40cb475f8e961d7a0e4c1b5039107360da81cc82ff05ac0bf418182d606020bcc16b02f105ee0b5817a887f109c21f419982da06620cac16d0329064e0b6819283df06dc0f741e9836e07a222ac42908a907ae0db81ea8edf1d343b747758e9a1dd23b8c74d0ee11db63a6876c904b1d2c82348018e9641923adc74b0eb5115e21484568ebb1d2c3ae47738e9a1dca3e4c8010f911efe40087be8f6720043d94823908a210a3fac84510491ec642287b08f131fd43c4479f8fea1e7a409c8391025208642988229037214c40d47a990a61ea240cc85b10311f8642d87e08fdf21a43f7478790d21e1a40ec86910411fc643a87f08fcb21d43f244bf90c212fa3c1c8610f05183e426860e8b6b20dc2da47f1906216d23f7c8330b6912fe40e84be874b1fc41d247878fde0e92002c78700091e0e3c180048f131e240024f7b80ba475a7bcc06723cd3dde03191b69ed706f489f4f658ea244420e5c63d03953ce603191068ed31d3c3b44f1980ea426a780c671218536fe03790b8823305cc08c46fd8ea21bf2131c1c104c5081e0df8206840b06fc102418d82de06320f1c1bd03c507860de81e083bf06f40ef4203837e080a353c7530d4d1d9e3a7876688d710c423542e583860b920d2c17103491dae3a7876a9b7b0f6481c444b885e112a405c0731015218e33c9196909f01cc8d747ab80ee41ea2b7c42f21450a6e2f39054850b13942254157876e0ecc1a9413f8046187c10340df81be0a14033813f011e055c427856f0f56037c34080410b4612c209fc56f1ef204fc0318f65050a037c11e829b1ed51eae2b78f79027e017478080df050a019c431819b0f56023a431c56f1ef204fc0318f6500ba3c0406f828500ce066c85681f102a5213e2b78f79027e018c7b280df050a0a6c7b5823d219920d629e85968f57002c0a8456f81be0a147bd84990f490a1606f8f390ade01a43d58f6b02b63c641429214887719348ae42859e723dec06f8499087601847bc427f84fe0eac14248118b7614723d5c0df0ade08f47bd88110f5604fa408c0df1ef615bc11e8f3900c23de43d5c499012d15be79c8f6500be10ec7bd4511813a0382287c18302620064065443b81be04fc0ab8dbf1b7a06bc7c2873b1f06454c20ec49900d610c433a915f08d615fc28483598aaa1742104c23d012d06be24c84310b120d6209fc1571ef204fc0d7846d08e23dec7bb85591f061cec7be41af9ef604fc2878f6b21ee3c642b781571ef2197421485111f0a1cec7c38f830ab23ddc01b82091eca086c37090eb1f022184401843b0dce13340d78f7e841304fc2878f6b01be055c39d8f831f0e019c6df8dbd037e08f419f838d0716080c1048417083a0c0433b88628a23143c7b5813f0b1a0d0c399450f827e055c7bc865d06fe0dbc860829b82ae14447bd413f82ae3de406f8dbd1e720a6c78c815b1ed63dec09f846d08e23ddc02085591f061cec7c28f87084216942c28091036201940d283b1074e44da09fcf3905363c640ad8f6b02163de406f850f1eca20d4891823d10223e1442785730f563e1c210838d063e04fc747c18f03610a6e7bc8157053611c48d48f7a85373ce414d8f650a1f3a3c7bc429b8a1e3dac06f823d22460a6a8a0c64f239141162059044906b037c8918f85047a01a40ab8f790cba10a422a91670ae23ce419f88348adf15bc0ab512380d208f427a4e8f82ae197410d86e11f023a3c8a647db8fea1f6a87bc0df02ae019c2ae8f830e763e141a191ba8a231cfc7c2867b0b1a0d3c28850bd881e06c284ec335078513c626084f0a127019404850758ce61cba811c041094a458a76cc69d20453a3e0ab8ad38cba45da431c3c3052a146a41ac0df10570554005808e901706fc1a79092900b171c2d047d3837e0d0433d82048f4f17fc260851689eb06fc27a47a58b1616922b0d1830e5d153e2b0854e83db06dc0f6456f8c6a15ba3cec1b723ae0a4c8d147818cba45e22b7cf830c6e15647bb454780e606fc1a791228a23055c3a09192800300040444439830604c214bc1bf0a8d06160758022822b06dc8be40df81be3dec7478157022a11fc7bb81850b1646aa0c2cf7b022a11b42d2411581be3dec74782971e3204542c59190822b3a3c7bd818501be0a5c78c815f1ed6144401481570466056479c85a50f0204547c284390111144602a856f037e3d9208ac0751b7e36f407d81011e023b640cd90ad0142054c0a8840b067e002c08a850b0a26144415185d104b21e9a21cc4390f351e0603a867923f20d0c20d838b02aa4274089831a8873218c40284388e6b15d42da882b10b620d214bc0df1ef606142878f6b052e162414dcf8502ae1cec7c18f87061e10841c742979ef6143c7b580df1d1e055c14b8f3900ea04340aa8343053510e60ab848d08723ddc26684270c6e460214bc0532316) (ReplayFast.packedGroup 6 0x130c35351b985b20d5218ec0311d860c7423980471fc146a60af8f3289d319247f041e989d207a28d2c64b0d2913a6274901300623b0c10c822f044a3e847de8f8b109e01248bbc05d1eb943de2548696a18745dc0f74f8380623b0c0ac8f5d109640325f8d2050f312a2603991c890b700c4761815d02b23ef41858f3289d300c41198ec286b319f410341e980623b0c0f482251f150c760188ec308da11dc23991f883d300c4761831d1f7a07a410c8fa0863b00c41178ec283d308340188ec30466404c325884f03c23d74185805d82b23cca018d00d063a13a4806803100ba3fbc035849922d50176018803b201a01747de81e90cba19a48098fa1095e092486041e9a01a01747de81e92296404a0f4c0310076403402e8fbd03d2004403480651f423c4483d87d5213e1bac80084ab012e090c7c5835908e23f8427280cf0ab60994799803510650d6680681e900d23e840328f1120f61bac80084ab0fb2204c027845108a907a6018803b0122403425591a480630d64106805d1f7a08f47d081e91eba017c12490130cbe090c7c58ef9006209a441987cb0ffe43ec78881eb051a47ba1acd00d06b2470c8004359812e403425791f483d340340f4831d895612bc8e541e99df2025c02e8fbd041a090c124823d1f16404c7d086390cbe48d43e587ff20f63c448d2900d0956216c8d4405da01a01742578359200207a477c8105063a091c5f88f8b04fe3d74134884b21ba2a247f7804108de3f825f8c13306b240040f48ef9020a01741ae824704823e2c13f8fa106ae09a41908a8483d3403402e84af007643747ae81e91fc2156c7c141e980ba00ec18e82471f1600e4321900d095e430c7d08bf103d248b43ea909f21be48cc0e682651e660b9c2874bf180ba396472b8223042e3e2c9108fa0863b403418e805c86b30d647d08217201a017425781e91cb2395c5f88f1100b643ec3ec88130b4a15c42fd84571fde212c27b8f5d0a963e0e0ad8f3297e30d647d08217201a017425781e90a02141c7f7901b00c60a340f587d91026115c228c5710b490d66806805d095e43da02ed00d1cb2395c8098741203a15647f086eb200212ac1ac8fef08e22fc402e8f110b4a155427d91e086b311447d0806920264034375900109561d0480e8e591cae21d42bf858309ee0d625f8c4511f4201a4809900d0dd640042558741203a15647f0922b03d248547998037241614e47f784cd08a646348724451a02640343a0901d0ab23f841188451009e01ac0328fef1e2211c47c14451a026403437590010e8240742ac8fe10462114477c8bf11fde11c403186e12036141c7c18f1097e31bac800823103d21404788805b2451114680690130dd64004255916a883b44dc7d041e9a01a396472b81e920261d0432d865d203a406c20e8fee83d3196480684af08a240040f4820d04461a543258f8a88a34034257845121ee3e82228c6690cc646e47f741e9a01a48242288fa10cd2198c7f7901b1096144c7ae8f1100be0c8414581e888a3403425786590c1a0d7472c8e5700d2114412092211fc246248b08f8b00723ccc18c923305da2fc43e78807087e14945fa5209a01a12bc3068e591cae1f543eb909f22aa48247d0806908a209049108fe123123e2c9198f32a413403425786690cc63fbc80d806b1096144c7ae8f1100be0a2c07f80e122d6482291ac03104d2437a919c03705da0732918c4af007e091c8b1485b80c6019c0488025007e00ec7c58ef904d2437c3e587ff21c23ddc18f885b245f15c422b522d80be0c840f6522ba01a18dc31a8fe10ab24072914c09d01f23e02913c55d1e65489632a81e0a4470f8c82b5221848e00fc03491c8a43f192c0ef51af8c7e00dc8d751e18a7a478290ec5e109e1486e01c8643087a0bb490bc8090f160732909c2490129484603186690229483e89b87caa41b213c7de520b8dd61b848dc9000a413027477c51f9a0023f843248284a3eb1bac80951f1a0261b848f7d01b0dd6141c80051e98cd61a3a8f2c03f0121475e01f827ea3a3190c86f906d0879472e8d29012a39319c432591db040e078482281dea38f195c0f051c38956025a8ddc65703bd46e627f901aa36f17ec2cb51afa3aa10f28d5c03f011d46a62808feea34b1bac80051a3807210f28cdc65f044207aa8ccc66900c6465e1468f7ea32b19dc8484ac5853e2b128c9c023028203d22a5c5570a9542ee33d90baa32309d43509168a317101421151818c0a1fbc41e480f80ba3dec147880ea2ff19ec103517d84c218ba072c4111d1d038e26084c923dd000e072800301c545e62e285cf0a3145be2ff81a4a2d3028c13151678cd61914348515f80d6023a8aec4c109d945660c781770355455e033808ea04f1edc813515382ee06ca8a6c33702a944fe21081b2a26f438479c5123824e046288cc6f120e92e9e09d8137174d44460f691cf08a9441e2ff840d034943ee14581eaa1ef090404b4005800a03827c0c28b1f0143ae3368694a1a704dc22b50cd85b60462861c241218301a404950bf8cda0c2285cc2df02313df67be8f6d04363d8a002d155000942b62b385c709dd428e26084eea1431314055505b8816416a84dd077087941ee02d828b0cbe07aa832c67508d5415679c9047a39e3dda81cc05d1f053dfe7bf8f389f0f193c2254f858b7e)))) (q (q (ReplayFast.packedGroup 6 0x8a422c1070111160e036810d215113a604d8025006213a4761450fa3e20092274c0571511107608782e484df009404d85131fde026c01280511f4219a427480311d8609bc7c5802b03d2143c2c19013221a00c4761826f1f1600ac0f4841d0f960b2c41945838136160c27480311d8609bc7c5802b0cd6127c7f0841d100645ec85b901c8a1f3fbc04d802500a23e8433484e900623b0c1378f8b005601540f490010a1e43e22c1cac52026160c800809b0cd600940288fa10cd213a40188ec304de3e2c01581e90d2618c43248fe1221a14bc4224ac584de3e2c31c80311d8600ac0f48ac5083a1f2c16590de958b13a40f48a74883b1074274c025013600c476185131fde11e4809809b0cd613a2137c025013600c4761826f08da144c7f78479202619ac8d2426f813600941378a898a263fba137c26f2026192c874809a90b715c418f9110883b026c0128051083909be0188ec310b63ef40af8f330aa609ba42dc09b004a01447d0866900623b0c02a81e91512216c7ae8ac51eee07ac18f828710992b1604d802500a247647d04a89871e108480f45838136141c012405d8cae1274142405180de2b12012c0311d8600947d0805d00a2084c2c180491f1501465f880311d863c440288a891fc200b47c180890f321ffc0128fa121f62fc40188ec31e2201445448fe1005a3e0c044879b20ee183421e4f839e2200c407d8ec297e32a247f0809b00623b0c23e8473232d2a265f8805c8b0701740128fa100623b0c109821d04423e2c7de9215202501760188ec31e6601742c1448d808a077a02ecf3300ba12348094845a3aa4392246c0251f4200c4761822100523c44028809b01f641ec3ec91650112056424084791eba40348008fef0cea3c6202ec0311d8600a40128fa11e22014404d866b00ba3e2c1098f831fde19a407d90fb0fb24594044847708e640048a28fe080bb0914325809b0cd600c47618029004a3e847888051043203ec7c18fef0cd2211434a87d908da4594044402580623b0c246901315123ef44278f5d00ba12348098a891f7a00c476191a91f1608940129228a353012490a4025891a404c5448fbd047e00940188ec31e2203ec02891a90f9e4594044846d0d2d46a604d848d20262a247de91ad203a190401280311d863c4407d8051246a3be49109208951300c4761822f15123e2c015848d20263c4402880fb23ea1e6c84f91ef203a057c913900ca2ef190c8d14a8980623b0c24690131cb2395c11d9177151201248d45177806245dc76151ad8c8e08fc87451a78dea0b9280dc073067e476a2a9c0490caa0c440f0448d8aa63fbc80d80311d863c44028823301f612349068fe0891b026c2a98fef00ee396472b848c8aa700c476182331e2203ec23c865d201a469c2a98fe0a34f19740188ec308f208cc78880fb2359154e0188ec30ab6469c799448da01a123443a85090aa6478280dc09b0062406c761522b8c7248d2906c02d0c6e4826044909b0f35480613183c289d300c4761846d08e613a43495197a00213fc7f7517782ba3d7280dc48109fe40022c1c15f1f790a5e11b82968aff160c2bf85d09ef7485c21e450f8062041c761431d84e20f0a137c7412039026e04d90130dc2406a04dc0311d8645dc083900102023be48e48fe1005a026c2808fef063a07a413780451f16190c21e80451f160c744018809226e1e2c2878fa084df00c47619177020e40040808ef9013614047f7831d2036198402b81e904de465c7d0426f80623b0c8e48fe10a023fbc18e80571cb2395c0378f7b1f16143c13787ca8a1f190c0188ec3005a073486f82e704ca143c7998159246648347ae51c98c92127c1425177813600c476191771fde472418e8473201a3f842ad8f3300623b0c0ac8f5d033606ac0d8855323f30f7c0c651c9a03645dc7f781e9239246647d051c9a3923f8480d91771fde19840188ec3013607a472c8e5700de47e47c5802b221947e60268f7a850b011c14251c9a03645dc7f7866100623b0c0f491ad805a44328bbd01b013614048fc4f7b84764722249c50b2359045633181148137406c0188ec31e22014414780fb09263ef491587ff21c248049048fa10ce208fc070809b013a3be47bd8fef00ee4864103833b054e09648bb81830086032a8bbcf1109263ef40188ec3203648ac3ff92091f42213c8bb522b89263ef401280311d8603ec02881e920361e643d087cb0112488477c809d24563ccc7c181591fde3d74330884f1f023e82915d2211df211b40188ec31cb2395c9158fe108fa11cc8008fef201a16942c184f70a9548ae0128649009648542258f8b099a09a405d5221804a0c747f78f831e66010c90a8f8b244248a65f88fe0a4430c747f78f831e66190c0e690df05ce0994287402580623b0c012802b00523e2c7999215848a192c905c30b03c1124e0188ec3092600b40148fe11e662fc62ad900c89272fc477c80311d8603ec80d805103d247d43cd8799213e1ffc87092091f4219c47bd8fef09263c047c5920523de40727bdc31d1ef548263318844a3df0bbc8f752058c8e1a3a249d01b092647e6371900097e300c476180fb20360a3c02881e9004e02745f891f580623b0c044815d02be40347ae8f331096156c7f784731fc147be32081cca39711cc22941038cc2009c081910c8987) (q (ReplayFast.packedGroup 6 0x100c818902d0bf24c540ca87150266166a990c1f520c54c7e2ea852b0c0d4a2e2ee928aa63b176498dc3d10c0a41cc94153199c3e19440f093178256063298ac4030ee13e861ec85df0f6e40d40be8fa11b7944d60f891349d0717d474152f58bba4bd2989c40f01e60692988c5f10c094c3e16d8f8aa61b16f40c6530b8bde176430253098296441a868d0d103294c1e2fb813703294c162f9874d0c0e215441d86d12062448406b8196a607130414d86c320d609fc329804d0e1e0782980c60525ff431c3b841e9881607a21d4c3b70752073c13e4f8b85460a9c0508f8a9df30f8c77c8314a5fb177c0bf52fb82fe1efc438875ca5f301bc892407180e214723b4c6c30ed14bde3cb8196a5eb02cc0bf4071a25201c428b52f38626048c88752f1839e094a977c04504f2078a198c64d254d0cbe1988399065d4bb608791a6a33701548cd485380d20904429451f8bc214f428f52eb8bc24ba626091e0a5cf019c85552e58b121cca971c7610eed4b8617981cca13700e484d52df8a6e1b3a96ec4e30d8941b6321906ca5b70d543d552d980ca14627bfc0631efd41b601c906c8f3b018c3ce52d78072190c86f52d58cde4712969c45d0d1d442600b9108a5a314dc362506da1ca41b486f52a3893e4a8a7bfc6691efd4b3e36280c70d8d4b360908178a59718dc87252c98d3a1b62963c48b25854b1683f875ca587138c2b74e1f808a4b0a702ce1f08e63812961c65104f2077a8cbc065232d0eb61de83ad02de05d406680d1008a09f23e6c64300721f3486f52c18bf2065a95fc5df07b21d7295ed03308250d6603b8358a32f01ac28c4d598bf2465c81790d6820711dc0814d4b9a96356295dc64b23fd4ae601c86432572026a7c0c05b1f014a76327804109424a7295cd06d21c94ade2188518a38308648e041ad82de05c40d64f838bf23e0a959d2b3057a4ad61598a86a5674acc5405087a10e1b1a959c2c915314ac62548564a4fb01242b64dfd909207aa6fcc04924f9353e27f8d4b08fe11e46fc4d4b9a9e11c46a54d539aa611fc2408dfc9aa7354c23d8d4aa55f02e4540480f813a03e4407522b844e48aa6fcc4ff1bf14ab602586caa55707ac15f8088a553015c22a52a78d3a4402952c42f086212da951c64f25394a860ed827aa53f193c24e929d89c6112a8b9c17302ea45ca94dc64509521a3a251c4a30d294a6632a856ca52f010401e8566a52b027407c80baa52705bc0b881aaa1fb43f404452698be649a2948c58906a94a3e1fa8412a51b04dc0c940d58bc60f9c06a528b817205fa944c43508621662943c64f0c9a1592942c7530d461742941c5d91eb94a060a18149004549fe29e85a30acd49f618882a8a4f710bc21984eca4f31c1c386862ea4ef17c456290c70c0949d62f785f11a3549ce2ec9262958b0ff456252718bb2498c8398604a4df176493190730c0d49b63e08608a4d703140c65269832e499e3e08604a4cb40b48188403247e065c36880d70a4120162fd88050a41452629e85fb08b2168c8a385990e2a04cc8a4526387aa02c40bf5261898213ca92fcfd31d7211cc7f3525d88fa11ec7604eaf9fb23abc2408fdea4b707c4152525983ee0d5a2bfc57f0a31495e1f68766a45b17ac916525583e2092a154c65503c50a9615483b3054916ae2ea907f0b55494e0f88356a4a307c4927c1570545081633d8204a49b175c400524b8a8a0462924c3e120f1491e0378202a48b486428d524390c621d41a952418da648fe20185f90ee548f626480aa9f43046c7d051838c3a460a91dc5db0eb91fce3a6871f05ae1fcc3b8523983e607ec1c5441d8df2107288ed11d0ee906663ba902f033148de06b9098a46b1b4c3b752338caa19443b54ac58be22b12916c3ed20f148a62ed85aaa44f0e7c13382f6a44307cc011521588d2146a906c1fb226940de2fa9036a4130fdc3b851f5905a15e28f8c82310b947663698772a3ab0b6418b51ad8e2a04cc1ab51a583ee0d428cbc5f917e11fae3f5832c8feb1fd426b517b83ca0caa8a2c3fb0bee04f43918199065a44463f487c4a1f319dc10250b7a05a1dca854c2df0a82046242fc79510bd40de38e8770a03f09ec80ec65103c1404e1ec85df0d521d72806c1cf1fde40063b0827c9fdf073c18a4fe18a7a16627dec4650c5d3e8637f83169f1701bc0114f87904618027c1c4030ee240bc0cb4f5d824205f279ec6450d8a186c3474f3390ee3c4681a88009df30edc13e4ec38b5e137274bc7451d0f1e3c43c45498a921742741c7270ee1396609d832c9caf419c17d4bf187fa2b1638f8770905b20b443d47f58fea21ba436c86d10421372544c27b108b0974362460d80963e1a287c64d0e26188c36244e9810e3af2137c1330e2a0d520f4c1f10541062e1c28696822304440c5806300c23a0a0c5c1111d2e017c743411180a6015402b8f3c8137190c91a403180da40da012c025013600c47618e591cae14542868111005a00a47f0854f1e650446088809b004a144c7f780311d86141c800847709d207a44224111813600942898fef00623b0c283900108ee143428a84e90a1e09bc0f48e591cae1e6c3cc9077213e438479c84531f4218340df806f047608fc7c58fbd246a00ac8f790df039a3be480e826505da028479980430ac63f8487284cd01a6062c82585d10222) (ReplayFast.packedGroup 6 0x4dbe0b8825920364dbc8ed9373034a005ca2493830b86518634e9352a8bf1c7467f545da8221d443a9862ea7074e0c880545b81e64bca824d45127fe0e1c1c0945520924bcaa2cc4711d61412612c82a101e206ac0b7825925424124a2bd44f1841515621093fea893001c00883e303ba09f413d86c101994fc620193f0a0930204a248d6520914ed61ec93b4a5430f8c950545385b20d42a28d2f304b2504aa27cb751ab22ffaa26c08302cd4bce16992f328970afc64953a1876e0b6c9d0537d87b24df2a0dc0ad28354bce9798387287d512674e820f1d254bee1ec85df25f550e613983c2a833359407d8d88a7c740b474152f385a60f8c9ff89eb13ce50e49b681cf27c60b640fb8313036604a497953e3a7fe06c416993ff28724db40e793e3283150e69ff9449039e092c0d893e3a7c60b4c4f389eb036650e4979c1cf07c64bcaa24c2d327fe4db69b68c92a8174e448b752f3a816413c1db92f2a88f0afc593541984a619c4a0c9090a88b16dc2dd85209d0b02041b581351d0950d61f19434a83301bca0c544389821482a20c0a722520a02a1fc2bf05a22faaa1ec71f1f0550ee2fd8516a873019c9f053e3839e0f8c01e803b27c54f669ec8e9ca86f48ec9988d10a86b07743238314a86737d4728822b1b8d081e33d806f040d50c6032942d011d50be3368730a85b002407a5427a84e3222a15c5f908063d340ca83230f8e21ec98a54298bee100c741813d2779509e5d68d05284b0ffc9f9542381023592a10c7e50f69507e1b58f968d4f097435353d587c6019c9ea808ea83b3e5c74e82291ed1506e3c992fca7ab076c9ea541980e645baa0bc3e303b604a4189540b8186502aa04c7e9065d50061698d1d28020e1ca045415807609ea950d2a1011d504e07982a08eeb1c543ba5411a5264112a07c06d014d4fc612c82a120c6035c36893f1258120ae033882aa81b002c0aa5401a8025022950d1e7254150261688c1ea80350043bb9408a7071d449c1540b87c6060c05e938506254e8682780bd274150260e782d31a3a0f8c21183b10766501e18991fb209d500616994011a39501636894038fd221e43b7540188124ffe1f193fd8eee108a9fdc253049a4fe60349124a32b01a48ca53f781e644829fac2bf19594fce369936927e340bc91f51a5828e46929f7d28126254fb62fa91d8a66317a499853eb87c64e04064830b04f54fa68a89156a7cf030c13d53e5826a0cb29f1d04f076e0c4a9a7c5e5269d4f86032916ea6ab11649aa53df8bf2435a269c5db09a61d729eec07310094f6e7c28598a7b33a4c10a8ec0a6770fc499d537da08236f408d937ca7af04ec393832ea7ab00f418953d3879a1d6a9e8c5b10ee148d638f923485230a443b753cf83ea0a8a90ac6d70046061490a53cd8a5e34b29e5c76b24f24f2613086a6a78f412c86753c583aa0c4a6fec7610631017e02f8dfca7872fac06e8b74a783116428d530f87620edc98753bfa62a4ef6817819484df4c541378194a77716e42e384f2a773070c9c253b7a476304a91bd23f246e4b029dad0350f6e177c97e875d015a1aa491153b387620c4a9d8c75304ba0f0a9b4c5f926d14ebe0328092a70303249c0539181de4e421cfc5df0eb90a461cf829106554eb61ff8196830b03c40c253ab82e60b6c82153a78bbe0f649d3817ca71303b49c453a9825249aa9a3c0dd07fe4d1a9d3d05f1b794e965a092f519f14e8e59392f519414e860618022a73f110493f539d8bca412a9cdc1230252008a9ccc6ff0e894d5e2f09356a2570f9489553978d3a09f29cac3e3076e0c0c13d5393825a06ca9c8c0e900454e3e09d8164a71b0edc1d583bd22f94e2e1db83ab06294e260738022a70f0c5418b804903bd25b64b4896d0c5d1a9e26386a6a70b0b6c011538387c6410c82c82dd0c5d4cce2f08441266615929c0c5e903194dfe70f831aa6fb1bfc18d537b84be008a9bcc1f301da0a929bbc5e109d94dd62e38516a6e70a8c9b782a6a6e3097c155517da0b245f41e1536f80de476a9b6c2b718054dae16e83c2a6d303740cb428385060c6a9b3c5e503194d4e1f19352a6cb304c97a8b04a57b4af486b5363a096443a9b0c08f09694d7e00c8154a6bb04cc8b7535b80d2080a9acc25907c64a4c824827aa6af110427653558b463f829a9c27d26a30bf41e1532f8a6e4cba9a7c12d03194d360c1831aa69714dc17f503d87e240f29a4cdbd02361bfc2b553478bee065a9a2c7b725e94d0e29b90d8a68314dc278533f87d24cf60648280a43b032490e533b86d2104a99cc40d07854cde0e783a906254cd61be8412a667171c276533187c604b4064818ca4771abc91d532f815a13c2996c25f03d14cae2ef9262a65320942ef905f24c54c660eb862e85070edc14152e18bf61472946c25904f921563a688549aa7179498c4d4f9a9e354a913c3cf244d476620091d88c83190497051cb80ae472a8e8c5f72519128e32484a29ebb0f447ae4fef87c63fba071c04301c5461e0369186a29b00e48e850fb8226453202dc05b21f512fe21584bea5170f5494553158bf24c52741c3fd1d054bf61ec92fca64f19cc964532580ce44ca85dc58d217541ee10d907a9073018441c53138bfe4c4a977c65125dd4bb618292eca37701348dd52578bd6495a43ac07710e93dae0268f6aa647))) (q (ReplayFast.packedGroup 6 0x1742383d455287a101c3b087630e0e0edc1f3874f20b217fc82593ca8e0f51543b1870d0e0e0f9c3a79485287952b61b78c4aa90b416407985ff209652148be537b8e1e51528a2c0d7030a24844ea914526f552ae0088007019d50a606a9454a5a74b4c49089d528524dea969c023030a07cc03c82a504a219d496954a9a37a0c540eb86c8a94f007400780caa7970f9c3b5870d0e0e520415181f527955216a409484a94b17e42018194a9470f9c38785e30ed54b0620192c0a943178427985c70ad945468a890dca93f104c81993dea6f7287c2fd904aa6e30d4c0cd814b02824dc431586210e5d4dc69b8872f0c524dec9b553718c3e19cc9b880229d3b087c74e549d85b21232a4dc25f017e42829edc4590bf64f6aa4cc6d105495156a2a9490a48b49141525455a8aa525e1c39472a92b168c29e949388824202906c14724195156a2a949183fe315616982cb18a9523e32686c6a91b097c91e548b838206fc1515489898e4782246c3e5269e04b42465487970e312c6ac8c6ca4430614150923d244152160fa82a4a37b1d4c8de54838bea1dcaa40c6d50dae18baa3fc53d0b4617842208564a8fb051c0a08022a8f703cc989946f00e60a8283ec0f30bfe41f2a2ad43d080e0f6c9fe42998e6621442fe862905ba4dac18b831504be0124315829928a94f869f08d02a8f3101c9fe536b8ea24daaa3bc043008a0c62a3acb410e3e2d92a39c1ff28e30b441658bdaa8df0a9c150867723b544b68968b170166317a896c0b122594ea62f483e5275151b690391e7031939663918e58a8d714f42b685690b464502416c82d0ae951a62a285d0a78b0f9409493c4a8cf0b64a32c70f2255518e3e294618f5e05927dec51d0a36131c7de53eb827647d2246d45d091a0c4a9e1d3c327d509be2fc8403206240b4137545d8626195418b545b8e2a1682a2bc07502a9469620691a4a6730b6499c5455a502069298cc12d22560c6416e9318a70f0c543289386a8a3093412980692121513e69a8cf91ab22f02a24c423081206aaa1ec2bf03fe0b2c6175439a06e21ec3e39306a86f1d3c9755435882206caa19c06d029d50ae1bf808102d10a461fc902d0fca0a443f6541f80ca023aa08c37f02cd501e2fe814b0349500633c8730a7ff0fe42008d04a7e719ec39853eb9a7e4fcc5e653e19a7e50f45e653c387fe10045e753bf9d2a3a2c1158e9a8b0f17242de856683ff07fc9df93c324ae161c3bf53d5a47a4a029e1c70f03fd4efe2c381b2a0a3414420950d18bee43429ded129000e44529dac2d305a2300a9b1c19f028e05049b153a18bfa287a9adc06b0a354496032806905413ee62ff904a9df309e40c6458783fe0f8c2c38387039e3be4203825908464034827827d05ba1afc3618761063245b48d982a7054200749534ef983fe161c1c38ef905b21c3c7f74ef983fe0f8c2c3838726b6108c0e7874f2526416477c86bf0d721b0c3b08fef27160c6416e904f008646cc008801d0c5e4e849a691250ce23ee415f8c889f733ee47e0c2bf195d3be60ff8587070e073c3878ef89f730dbc38f8fb90dc23f029d0c24d04961a2c048535b839e0e1c1f183b107661024a034dfd87f248d22c3cdfd08424d6a187c74f07c617ac92b922d061e0c042c3818ca707455c9f0808e85fb0f8c17e94389bfb07fc3a783e3287e101c949904320b2411416a82d118422ffc38f836f07fa513c6fe86d10ede21e43f49373865a4dbe09993129bfb0f8c20384230e9e4eac12c912126e6187c6fe536d87c6076c9f34dfda712076c13d827d018e45b46fe535b81aa07fa9a6c6770db12ede5db8caea5e74ec436c50bd8e2a04cc9df4b49816605ea0ffc1ff1692101c85e52a1817a02aa8c7c3d925e93d0e117823304323e4a77fc71d1f0534461ec90409927116c28d4b4985a62d2468f8c9303fe0fbc1d983b128020f8c77f840d19d23d0c9b681cf209e06cc13e818327d61aa418d8d110dfe176c3ab8865205a48d27a1cb4905a607fc1d983b107c64db40e7904f231e0c4a77fc1b1169307fc20a8b489d0b32bc6448bb79ab22e525a4c1ff08120ecc1d883e3169207fc2028bb7248e080c9ad8073080a10247a184191d0a4f0c5ba81351dfd3a1615b8b951d0a2faa5dbc1ff08120ecc1d883e3169207fc2028bb71e87322415b8bfe976f07fc2048419080a2edc0ff8419283e07fc20c84090762079c5ca836b010204d47a693d51d492ede9e18b7518423e0c09a8bb7109a3c0c1918f06976f50ac7a14b49839e501a0ffcb4903fe06c25a4cb49176e0b4c0ff89e713d64bcc12c83e302e24a8433b946127064c4c30a81dd203601cc0d9827d04f64e84198934ca54342149794b4983fe06c40ff82d3176e279c4f592f316920b640fe81f128225174601873703ba50d4a194b4983fe0b4c68f8ce907fa2edc0f292f304b25004a2d82a70da21c7c3b7887710f240d49da87e9169250dc1c9836f06552ede16981ff25e651445db93f11a3d412620185f9277a48fa0ffd2f320924ffc1c3838126de518c0b7945528ca07fc338945704b20e1c950816f01025122a32c38707025192a30c75328c151968ed801704b24dcc03483e30daa515c9c181dd04fa459c0408ec1044e3a4aa31c1ab26df069c979904927fe0e1c1c0936f0cee4fdaa24cd651d82410c11382fd1d25) (q (ReplayFast.packedGroup 6 0x1bfc05681c505f626dc38642fb87a20beca5d87e285f70f4409082fa873f04a41cf93d519ba33449f7c3d929514f561cf816b080e1d341e893d50f6a542c1bd94f907fa0b5ca6853d587a24bd4a7e8d32873f0f7412c8129073e33744db89b3292240b4a8593ef196e09ec74181d119ae4c4c07993d4a7df030406389b3136e542c65b8e8327de335a1cfc3dd0d3209641cf9513015a09ec0de83d102424104a88551387a24b32a87c6d10ed90e7e1e883dd080e1ddc21187bf10e21a64a8786a9073e28aca88ca2f0e19543e1ee840704b24a3411b94128e1b17840b885ff01e6130489094810ea21c32a86c36305e9542e12c80f303d154261e394ea9d873b0c0d5544785ae53ea974d2e919fd4fd62d38800a7471c743a24fc187a648ea78fc37320a23d7278bc1bd037e0932770c50722dd3b0e0d98ec3057e2faa761d507288e3b849fa837b1d853b960e880c704fd3b0e1e893ff02e20afc6578c8905ae1c7ca678ca7286e4e8c65087b50f761774059852f205a20843b787710dbe3b0a770cfc1288e0dec094816108120f749fa81710e9e41641c2906b07a20afc9d18ca102421ed43dd85dd016614bc8168821194226442ff874f02e209942f18f171dbe14e47708f1f1dc93b862f1874f0dbe1b8477184dd1dc21ae435f84bd0d161c343174f179942540478d853908da3c5c36f8f211e3f20c4a848ca69e2f3c7c26d92ef229a3c5aa84c171280e14348f05501a2da010c365916ea0d705c43a785ff0bce13042e8904b05361b0c2a0854d2a0241aa9fad3f52a0f04a415f8c7aaa0b0744066550380760332a80c0c7018251f4a0554ff8c221b62a67c13b299d4fd63bb93f4a9fb048482042eb90ca1ed41e8904105d636f2a56c3d10bbe52b482053f582c210241ee842329d20d749ff93f516c62c9c5b28b4128ea1d2c1e9870305ae3a5c3b885a70b621d6c1488864a7eb05841ee94e927e953ee3a6871f052153e6a5a8d02a7eb53e443b903520a64fd2a7cd4b51a7e32b46fe8d0282c305840d954eb87ee538e1ba8412a2f71fdc816903682c305840d547b18e3e45ea0b0c129059630fca718bdb0f62312c1b18b17024231b41fe82d7080e1d341e8816b262603cc09994eb0f5a1ed40b0810102f11ec66368129187e2c5c0f894dd170e04841bd931301e604cc0a582a518ca1b4441881650f6221eaa7bc3f107ee3412a7ac13702c94f3e378873110a24f3aa6ac24d29aa09428bdc3fd06ca0b5c0b685f9262a3e0c3f9887901ae09543f4917b054153ce32a804503c553c61b28d048def0e140b885ff09821744079840703e2534ca0382a50dee1b5c39754ef8de21cc2a76c08302c153ae3f287ed065209540f282a0a0cf419c0bc54e9880a539e1c28422a9cb19bc31754e385960afc61752359d2e48d21d2c7e107494ffe9ff8c8907fa32baa70c5e30ecd537e0f8905aa9bb102c0f8838529ba1f1c43d9315247e1c54368924ea9bb0e1420185f92582065406b813329b753640f4419187f61f9481883290322079406b82a0a9b30edc89a5461a8c21ee2a6bc36306e633a2a6ac03f0551534e0f8815724a6066c0f454d18fca1fb412a931301e604cc15081e50651533e1fe8727223e3a0a843c64d210d533616894cb983e2c142ef812929662fd2a64c7bf10e22002a63c345054153163688830a9870114a60c64b03c152fe818902d04de0edc91b54bd8c9609faa5dc793259952e635482fea96f1efc4389052a96b177ca59d42920a552c62ef8f5ca95f0fc4209505d87b2177c3db903520b948de2019236a95b1ee43df87e110e20bd43ae81c50d5209f2a54d18f20be48eaa4bc865100152461ec85df0f6a219482ed2fd20ba1d72a3bc25928e7103ca3d51c78f6e05f2888c04d238d17de3dc87e105e904f609e85f7065a44440ca545fa34e044c98954558c8e1c4aa1ec4070845419e83382f8a85321bc3c98f5ca44b0a0413e80452449503611382251d454f2e21a842f0ac94e1e022804306254dee9b8945f1a094dc638f87231a7504a60949490a5a752aca0680cea443148422c853885331a7c2904129a92e04a20ffc065096904a6a1e945503fe04a416c946505311c1e1f393870ed50a6616c81ab241a0f9c2039293237a1d3c82c8707228a0a6489a81f126e145161f3800f24f23b1e18b804906291c1e16c81fd28a60d4c0cd867305490a661f382d90e1e4e1ca514129a8aa0f9c14c934f02523b1c16d82dd28aa0f9c14c85eb26f6069ca39943d080e1d3c9499059030651dc18c81d7076e0b548a282a1054e07cc11c9481211e00749698a3482533b1c16d83b7053251542f59473287a101c1f3874f2526416438393cb031a04a491053cba8aa0a643838ec705b60b741db83e726f651cca1e84070e9e4a4c82c818328ee3e2c18c81d729013b1ea2a946505311c1e1b789d4853351cca149455252650f420381ff03561c1c9e583b705ba0b6c14c87651d8d44b601e824a8347068c82593889d8f0f9c3a7905901e617fc15082a720964a9c35e81d70c8a034418c8253007a488214cc1ab25260f9c3b585b90bce034489694a901e64c4c15082a71d8e07cc14c80ff01f6055476f8e6d0a7212ac8a354a9859652b29e5c70728aa50f420383e70e9e07fc18a81d729461d949e594a8a90b04040b453cb8bfe5214260870d8a7e) (ReplayFast.packedGroup 6 0x1f8c5348409034e29440b583d10242410457383e127fe5344a7d8aa0a7ff1ed43ee93fea0830f44a5b9040a7ff0f440908f5d05f2174c37f8766a7cf4f9c0738ae915622afc1fe905f0fc629a282fc409034e108c52883c507c20f740908ae7151e410482f8824a7cf039ca7483e107be0f745588ae714a22a3c2ef942910494f961e1833505414f1e0b793c6a7c30f7ca7353c78bd64f1a9eac47122994f4632a8712a6830e141c382e49287250c9a0862ea79f0194a168090a78719440f153b7a46a0f0a9dac01328654e060e893e6a6d317942b35235869248d29b2c03b2229004e00c801301e94d06884801d01e94c5e17283c2a46b044c910c6f905c904f61fd813ca17b178c2b24e879d0e1d1a0b0c3e92701039e0b080e705a230820b0c0e7025205841688bf482c3039c0b093b4983f17941f480c3262d1d662f0934082c342f43ac874f07ba039c094816102de069c91a8259080e0f0c211838b066a4fc41688b748eb342f40739221246a096420381a705a2307c5ba870307a60e7c43293b70eb21aa499f52e980e6423a91bcd5304f548d6073943ea443039ca66416185a205828d3c18d0aa609ea876c40126d1436e2fe9174a17b039ca384e85881652fa073c20d05a6039a6f9c40f29a134fe0b792ea9a3f052c9894291a05a1d349e882909a3b0f343ae45b1a05a511c2d88bf09a07150c2e84ce98bca478262ad4ab22d52f3e33c90ec979b1c543a24bb7807e43723e2c7c513cf1fa41b447e3a7be1f143f4871f06d11c3612b83cf0f0d0da616b836327c90646308865128a1039e0c880e703620584916925707da1d3c3aa812906d21ae4a748e850c9a05bc203825920b2436c1e186f50c5e07d4a40906286d3495c91683ed0bd61d3c1998369080e108c1ae870d02521f8c0948bcd02de2edc4f34bcd8c9a05bc364869d04c246f415392ed234e06340059126976f2edc16b8403026a4f7c3e287e9065a4bac9b84bb786564ba24f3c2cb170d0da619992570dfe0da4386c2cb18d90da6a1393ff2a0e2edc1bd871f24690cce1f694e88657100ca1c40ed8bf6488497040e782c2064492b8129034e347c19580e719d20da438f944b081e09649e783891f91039e0b08191034e0cac4f389eb07da17ac3a7816f081a512c12c83c303d20b7c07380ed27124224061818c865731540b0419182c234740c881b085ef102c0f884030bf244d485e83528323058409483df1be653a40c88d3f278633745e68d03195a17e416b840727e24f840f280d70e3e04d489086d1066506461ef94e9025248dc20384230e1a0d7412c832b179e341438182d7026a064417b432b87a60d7412c832b27e20e7c11b886504f648ec064944e86572eb4381871f07fa0b5c17b8e97065548de1ef94e91d0b0afc7424df382c20f7ca748df28e1b2e843868cde9be70b2ca434d1d8252069c68f8d1d18aa512c6608703081e09641f483d30e9a03cc1bd81e919d20e241fe82d71be6534417b4c55834e31523b4c3eb0ed11bee0e886faa1b728bc91b906787d60f0a761c50709e1300e32886c49287006c00a80f485ef0f4c3ee886505ee4f5486d47e186c60cb22fbc6a904fd0e9609083d102d617dc17a85ad074917de1e881210bee3d723ddc04302611bee063827a82c306cc0b081aa85f71bec2a282e482c30bec761816118420f7420389430e9e04a466f8b6507a2096413281712a160f0ca7882d50242300c69a85dd01664bd429787bb0f7220843f082f905ea1bfc0e2928d04f6178c35484dd09b612f421b914d23c2540423685a50ad5300e1e886c305360a0437f80ad20cd250e0948cdf035634fc1ee8b6504b20484a858d0505ae0d8ca5642fb82c23b0c12c812905f62c145fa83d12976250c5ba94cb1806504c9b287b50f6e1fe41cf840b17fe0d7ca5754cb92862dd40b0812917ea2c141e88259080e504c9b2839f0f69250e207812917ea2c141e8816104b2504c9b2947b06f604844a1541387d61b0c912829a92871d3c20783eb04b205c41e182e105aa0f444a389430f721f8417a81c504fa1ae435f862f03fa504aa5dc2fb29950da6a6b8cc106d232daa4fc403293d52a61708352a92307c420593f0902316dc408511d83e2102c831433387fa447419954759a5a02cc5ae5405a6e604140838e72a74b3c3407d8ebaa6e73bd40808eba85f70bec0d952cd8ea20b8c1e152378c52008417248738032002c06642fb85f606aa3f1cba10e1b356465b439fa06240b491b432b8fca1dbc19586d103ca418a17dc1611d8604a417d8b3706f6542c5a0947505ae0ff498980f302664484a02832c85f73b0c0b083dd02e2101c12c8129073e1d3c1e182d505f6542c3868cb719a20dbc2ee80b30e3e14bca678cd70bfa1f8c40f85e30a7a174425e84dd0d52415c94680a52a091f8e1fe87e526e51c3609481611d860e7c1ee8171080e09643a783c32a160bec16a83d106f61c3496693a50e3e02b41fe81211eba09ec2d381c50ee221cc17a470d82520584761839f07ba05c420382590e9e0f0ca8582fb05aa1ed41ee837b07a205ac203874d0e1a1f8a9eac6a9038a4a323f1c7b90fc21ebc3dd882106f60f441328cf90166048429782f5038a4a3435484db2626453409994ec8e1b0ff4a6842fb87ba05c420382590e9e0f0c16a90590d321b0c14d9057251a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c74716874f29f6169c2e9853714961a0c7fa8f8323b22b1498a8a43148e28f437b8a3f012e16942744f839f06556a7fad51329f638b429b871d0ba60f84aac8f830d2e1a3c336955b0bb2169c8ec8ac5262a290c523948d147938b67c185d92a261d3ca7d85d327d6290414d86c322ba2954220855914961a0c7168ff325d642fc527871d1fe94fae2ec85d329f6544cab38a490b52169c52a874f25264bac1598a4327d655a61628a3ea7d7293c38e9569148e4fac74155698dee06aaab3c5d92acb55941648a40aacb1764a7d8f832a260a6c3878a45078e557c52a556185821ff2aafc60909be53aaaaed23f2ab7431c3044f839f06148c2ec951329f6174c52a955f09821d3c44088850882457435e86b721aa18bc29f856d0aca4a4c2a585a30bfe556c5274f83aaba148c2ec95130e9e53ecab086c30a62292c52a8f83149e558e94992ea9f071c74ab1866b0a361e9c06b8f831479558e26090d9088212d401d913d0d9e0cac2ff8a3caac3148c2ec94fb0ba64574220955eaabb1764aae845b2abd55762ec85232a2653ec2e9955d2abf14c4525555d89821d3c4408885088211648ae8a4f0d7a1adc317853f252617442ff8a552ab70cac51e44c38d6e130aaacc6bd0e161daaaabc403206d538e1e394e2aaab17bc30255538e3a15ea970d2e10a35441e1039106aa4f1004980530d87ca05bc185930d060d0bf60b782fd0b7a549aa46c38529a52d262ee8b48a10b103c8424641806a1902941c3d12505522e075948ca7931b549e4443b8ab210ea982c40326093e2ea458f8a8aff17ec2bf52658bf249923f9c3fd0fe540361f1900ca32701b48c9466780c6199a962c5d72589490e03a9242a0a30f2c82852cd82e64b32aa8c401120942de2f890b70c0911ae2c5846aaa9f0fdc1f983f119195536489832b13f93aae755847b1d79552e81a954987ae1d6aaa3c5d70bb223baaa2c3d502fd4ade21992b6aa8748a4588413f837e04fa828d05102fd55068168ac4a3e319b48f8553f958a2eaaa9ec5f10be617bc5e5553b8b861462a9cc559062d54de2f885f314d954d61fa9306aa6701cc899502b9f424bf41db902aa75b03749d6553198de463c58d552f81f603e407f8e6eaa5b170c2e6851caa5717ec2cc4e6b820e0414735512f8b7e44ba235c07508d554a6008800701951f063e086069d9719f43174e778ad2159c3888047089539c67388e7702023b2a970d2e108d5549e1f1830b1df150b6a168f08a97752ec2b64e7181f203ec7384f879f0e21ea97fd2ff0c0d42de85b883aaa4b17c49045523858e30ca883c80b220e08128efd1df0a41548600c800b019d53f60de94fcaa3f17ac3b5551d9c6238dc3a08de2aa370fdc42a55198862545e2e185cd0a2d54562eb85d51829544e2eb85d914a554462eb85d916a1541e3d58250a69f0f949a7550588062fba16dc54105b553ee2ec85d5149951c616e9470a6eb116c33f4ab9957253ec9ba4ab995ae49dc55c4fd188fe3f4299cc1712671540621a86290c3e1cc42cb543f9f4220f27f5d43f1fb611cc7f554fd838209f2759d43f1d5611c4759543f88f211fc7e6537595be149456b51f1a6ea168253ad43f23e229d29afd35f14b153ee29294f9a4ee2aeaa78c6470c960c52a1cd439158d53b65a68d1501662b3aa73d0710eb539b673681051d41535e3c78746a9a349dc52354cd81e606aaa13c5b7284d4c062f893009e87305c93b8bfa9d2b3d0ca66821b04623a52a66cf431d36085c75154cb8bce13b2a5fc3e527720c5c18a81bd2735448e8918a58a77f06f49df54bb8ade0c62891ca3d2516299216dc2db2245499e2f99267032552de186856ca95b4e1c06654878e220c52a3dc5d70bb217545ac54718e123d92a27c5d70baa2b72a25c009000e03d22a4c5550a9134262968d08a88f1edc0bf53bf837e092a9a8c7b725151f063e081949ecf17cc9338194860f0c1c9a84f639ece511c7b18215045a4efaa23cf67046a087c9df4f639d1a08847b14f679ece511c1088229277d511e7c982131d453d9e7b68f67043a3a42a1fc5330a4a29da2c7c58f092550e654e82af15150ade2eb85d517850ad615a82b6a867175c2ea8d129a4714cc691538587ca05bc82c9385078550b607d80ff1d6d509e2dd8516a7cf40d491453b7922e24049148926a6bf48a45354c998a6614b464c51f18a5a3022897c5c70a410b064118608856b44bc15a8a81058229c2897c2c705760b345e9505f810614cc2414be38bde15d25ebc74514e747c430442b7856e2a6454382ad14e50ade15b8c2905862f8a537c01126bd0ad615782b514dd0ade15882b717ad41061ff9306874b05c49db81a486c3039c55880e715d2039c1d28abf27ce29ec1b09040874b417c20283a507be05bc9f380e714f6069c2118a69225e1a1412c93f106560d0419f833515c20f0c2fd85c91ca2168422c8696a0bf4f9c073905ea80f178c86a8766a7ff07f436b82a4874b0e940d5505f94f60b1454743a5a7ce039c53d8ab106ee10240738a5127ce29ec5588ae920be44bc079931327fe2afca3d83fd05ae095412c83a5038e2a3a9ffc409280e0cfc57082a50d0a17d438e86d11d0e1db2897c0e715420ae453d47e7a1d219ac897436986d20b5c38687e6a7cf4f9c1ae83852083039c5748ab101ce2afc16b83fd0e9a) (ReplayFast.packedGroup 6 0x369c02683bf075e0eec7238e3d0ab6156495191c9062e0a047b5485b9b4e36747154111837a192ca7288132b0e04443a98751190618bc42d8dfb005a46d41068751138e1cbc2c68e1c938f373402a83b507760d4c71491cd06461f644e391650112387408384a91c2d216e42d8473208e376c1dd83b506a60834885922f9b4e3772885c32313ba1c746c84ddb841a376caca91991cbd411e42d8473041a1d4439787310ae2163418f8dd11b23411c882485b9b4e3852409d5932b0e044424781bd1ab6192ca728d511026320c42d48139a8e19a4031820d077e0ed41dd866d0cd60d4c6b182a31abe442c191828d0fb25004409922e90b753946a88d470ea256846b1885b233e364242dc66900c608343a8872f10b61cc2ad0cd511a8e083419191b520a953963a9875108625392acfc6372b3b11fc8df559b82be365aaccc0270052359a6c9c15f1b25565e3378250ab2b1d4c36c82871efd564e247868104a1564626a90e4ab1f38747018e410cea320aac0c4ff1abd1ce621887530ea206f431786552afe563c39c85892b01563e3a08e62ab031d442e185c90e62166aabfc15d1b59434e2ad8d989b4705746ad49fd9c7e11e46ab411187760ed41a8848f041a170c2e48251176e27f432c866b0cde16840888da71cd1044608883b507760d448698da32ae70efc1da82a31b9a3894191957e9b470efc1da82a32ae6368c6eb83250ae650043698d00aae7442c19187d9102655cc6d7957f851a5006643871d1919434e1df83b505460eec1a88dc91b4a37846f583270ae6563a6cece1508e635924fec1bd07760ed41a8848f04a2192c5db87530ea2320c31785c30b9210c42d083bb076a0d446ce89fd21a650046b18e2908e6383aa00cda906460c9c6d250d39a8e37342398dca9b3b10c41dd83b506a208342368d9d1b4e37742e185c90862168473483231b53277438e89ce9b4f1d3c3bb4d9d9b9236946f088431be127f62e185c9086216841dd83b506a2271c4fe8a0b0e4e37c46ed83211b6536466ab8e1d08e6380a5dbc751285d123e3a883b5077608e4121848f176e434c1a89581280236441dd83b506a2170c2e485990e65364601f83af077606bc6c886570ab2156c18b81e31b3a3784ac88da89b3b06bc6c8855b0ab211b41df83af08ea3674abf8de30d52424a6cec7411b3a056c6d84d91ab2611c46d38ddf0e8238340ad855d1b21564e6f08da902b6364c3a0855d1c4d56068698bb7091e11b412182392b025614ac995952b2e1cfc6f0559788e21cfc6ef55959c5211c470755938b8617242d0803f075e0eec32b844b0ab2156c18b81e302c2564c6f88db302b6367aac9c3af07760c5c1da83510e7e37246d28de11b1e0c9c2b98cb502422cfaac8c15b1b25563e1468c86ab1b37d439f8e68a1a700fc869848eab0b56146f250d388da4372849c28505012ede247909308da2eda849c2470472374c1218de71b5a0c841da83bf041a00fc247846d2b0238841dd8351106e424c1508d850516170c0d28b8f0fb2204c334806321a55606035848f08da47928cfc58d0e5d35f66f080631b91123e1218239048e08346be8de71ba6123c710919f048e08e410682431afa374c2478e211efe091c727848f1c4208e46e9820d0ea20a347259055063e2142641c7530ea206f421786570c5d123e123823904861d4c2e683c10b8616f42e481bd0862123c6418e4f179e06bc32a85649907091c11c82430862379c3a98751076a0eec0de871506a6320c31786550e7a3932641cdd306460efc1da86750546392c1468c83093238fa247c4311ba6379c3a983bf0b9a1d441e085c3076a16f41dd81bd0cae123c5e7862f1c9e0d4c33a83230546392c1468c829afb56046be4ded8e7637942ac8decab031d4c1df83b52b021b846f586eb0cea1b648458de2ab0310c43a985cd0ea20f042e185bd037a56045e7862f0cea1b84ac5c73f1cbd560632886550dce1d0472a4d7d877e0ed4ac08d7d050e0a84ac3958b0dd6141c6e7558b8e821b9c7bf8e231c4e4b8c71555878e9e1ddc6fa4d7dab0e37846e486eb1bc6141c81c8d7cab0f1d4cac395898ce61b62ac3c7410dce1cfc0128e6325c639a2ac2c73f1c89560e2ac8e26ab031b846f586e70e82394c72e92e31cc155fe6f4929d1bc5360e6e8907b1b0555f67108e0708e6356a31ac6370c6a3832abdc26b21bd55e629586af258955de35986b115b955d63358677049d55ce030857308ad55c643a84f723c1531e1db94c6a95f137ca574e2d87ee175c716556f8da62152ab6c53501ba5072ab5c3d70d624b12a0ec5f30bae4bda94ac13521ae0d8ca3150a5898242923d1c03d21b9016e02d92950f461f5a749d41d043a08447494f3785da0bbc79b5567863e1ffc7bb420b804e0864105556580aa086404451058cd24412ab0d0e108ad544e0349188a9f717c47c39208a99f17cc30390c7262952e62e385bb0ac94fae098856aa5ff17c497f4ad18a6214d456853d38766108a987c13507f63d9a141c3e3039e0a0a943c5df0c0241c46de4ff5907a1edc81a92fd257e02b4a5c419da50e1b143a9819c9f070b5ca674e2d879a4c44980883d108e40d43ca93d30e7a104a42cc85927a5292e16e9481261d13a62ec84e92aca292237bd561082513a62ec8a552a2613a4a7d874f2ac513a62ec9513149e)) (q (ReplayFast.packedGroup 6 0x392470f8d7101ee1442191c5bd0b9242ac2b6423b80f611b400183bf076a0eec6f38d871b9a01d478c858b1c9e419433e92430a02392c6e982ab1b0a0874191829317c1044690c929110e9000e1df83b50776123c001823b046e1de423681110cfa21d464185890fb2356c23e8e31091638fa3ecc46d10ea19f41df83b5077611fc23d8d57091635522c4c46d10ea19f41df83b50776353470384811bfe380c245d08b08d6162496d41118ef20444001823b091e3544710848108fe385c70e848b1bf51de63bc87d90222216c70b8003047638843a987510e9e1b9c3708e231c4a194436292a70a6e22aa3bcc85b0222000c11d8e21046e3784247877925e21d443a7874127a2389a3bcc85b02221de400181011ade011407d8d7f046e378489e81831b25216e0de80031026195433e885b0fb21de411b823b15a636046c18003047608dc3bc87d9037a204c32a885b0cfa2b4c6c3d57f1bcd360e6c186e109fe37aa6c1c74102ba36c26c0cde302ba36aa569d51d0b7a172478c856490b71f640888003037a195c4098e1709163872409c7530ea210c476547d98dd21bac088800304761d447108e490dc610c432892a71c9504460888779891e198e6d38d648917000c11b83af0776122a0f6c55b2a7104462268003046e08ec24783af077604440f684772afa38fc718848b8ab2156c18b8d8683db000c11d811100ae11340f68663102a1e7c24580291025198e0f68c830cb2474a0f6c0030476044402b844d1c0e00b40f6848b800608ec11b8de710b6040407d815f02ba35c46c28d9923fa36b20f6c0570f3243840f691e31c9d07b602b81a90ae2167a088c003046e561c088800303da390c0ae8db10e7e398c188c58d035107b600181ed0622057c0ae8d971b1642ec39f8d9e83db1d443a793d08223000c11b811083531d440d441118e82561a001c003245d03863a8820a80bb37443758dcf093a4b0c3738dd48007123c088805d000603846b0873b1ac607b46b2420b8cf2162439741ed8ea21d3c3708d5f0ef20e1442840e18b06044202ec00300ba038423c805515a5038602e87d922ca1f5483b8003022208343a8874f03da038410586630cae10bc0de8d808417082c070c0e10b0618d4ace8e0281c31d443a7866301c24b1c70e40e181c2122c3738e2281c3195c1df83af0b7a17241428569050203820f6c003022206f42c181ed085e013432b8d81253e1b9c3a985cd0782170c2de8e551c462f3c39d80249b031bac3a985cd0782170c2de8e171c6e2f3c87a420b8416120423f8dfe8417082c3758dfe8417015401692cb011214bc70b86e101f6360471a41ed8222160c02e87d520ee000c31a959d0e9e37ec706873b1c2a383c97283850ef5017602a8003022208340f6846d090211fc23c820b0b06382c0ea81d71b0601746fd81151bb5017602a805d1b0741ec08a8d8280bb15bc21780550b7a06f494f805d20f6045471484ff1d8635fa714c7530b9a0f042e185bd1cba38945e7873b1cbd382e83d81151b06361c6fd8ddb89fe382a6c3c79b1ed5360e71a8e171b03144c6c0479b809a0efc1d790d284170454ac741ed82221d443a786630006082c31a820d00aa045483d865f03da0c7c3758d830e76361c016919b057e55948b8879a9b0f1d4470788511c15360e72e8e370a0e361a2c1c7510e9e198a105c0550006083408a858304161bac71a47378f3243848d891048417160c0018c8300aa04443a8874f0ce61cdc3c0820b1b061b9c39d8ddb1c524bbc9e88d769c531d443a793d11ca9376e32b87530e9e0c340e78e551aee13ac3664d838dd638e239bcc830ce619d43a8874f1c521cec7138663861a4f422c1c20d00aa0454641804d0006044412286e70b0619cc729929f1c81160e3738055022a41ec64186570ea61d3c33186750b064b740124663990619fc9638e528b071cec641867f0a0e361c2ac8d8281c30c2c7b5405b88421cda001c003022209142478d5b1ba608343a880011c62041c02d86e31c96144c710905523820c7c0168027005221447038d711b32393c05083270b0636b202dc111048a08342478d5b1ba6000c0008e310ea60efc2e687510b860ed42de874f037a0a846c2952d0a324adc1458675190618bc70386510caa075c724915d1c9a133c651870318ed000602a805b1c4213fc2808e4b1b0a198c08a80fb0fb23e048b2800080b7466481c8ddb1c95000e0888245091e356c6e98055041a016c703957d08fa38c471f84ff1c960a3408a87d722aa14046c280fb01c202746b88003216a36b2001c003031e05648fd8d9880b711b40888245091e356c6e9820d0cae320c2b78659099a46d48e68e2108ee38fc718855b050a4b0c6b895991c9209b402d8d850dbe141c72551cd822209142de85c9208e3dac186830b0f4a15a28dac111048a36b4122848f1ab638fc2ad81591b31434e02e929f0501411e64186751c96411c6b882790dbe3922823cc830cea392c1df83af015a0a0496386e31c61376e2838d849b9b11b4431957c90cf1d4439787310ae20c7c6c841118222123c128485b891e0834044957d02be204e8698e3e8223204cac3848f075e0ed41dd81110cda1a2c335835310b6369c2118866938f1c74734485b87760ed41a981bd0c9653942e185c910b6271c71495730b2e1cf4ac149c788ee) (q (ReplayFast.packedGroup 6 0x1b74119830b1a8d1b7610d802c89eb13d42c3c44d043e545a27ac587000613d4703864b0ea21d4c33580511b9644240168219235635322c3c21f089a14462e6953a89eb00b400182310466086c6ef8d4d1b9601a427a8510861701948d5402d843e00b410587530e9e0c2c6018e088a231444707443d8cd6545a185c21f005a1ba46ff402d843e082c214807500061d4c3a8874f037a00b401b830b0c761b94325843d099e305449f893d182e439431788030cb219ac33686dd0d56397c38b8784887b1b94325830b0c7600b401b811b043e01d400186ef0b0e10f42c188031bc643840af8d55007e12bc8b190eb1b5620e471c46ef8236216a372c02d023616f42e49299061618ec0168037043e082c214807500061d4c3a8874f037a1b9471884cf182a24fc49e8c1721ca1aac31788030dba19643ff8e4b0f0a44043398dd31c9e1c947bb46e58dce0c2e10f820b0ea61d3c1858c031c650c2e016811b0b0e00b408d821f041616f42e4856d0dd6000c03a830b0b4630242958c0c8617160c32a844d00061d4c2e687510b860ed41dd830b0e2a1b944a08c1d0e3e2ff41a991010a2d1b9638a87530ea20ed41dd871d0e462534600835306234404a8b430b8caa1d4c3a786c51c9242fc012402d843e082c001865f005a1344609853514ed00b632f80030616154c2e485bd0aca087c105874f005a0c4437287771ca10c46001802d0622204c32886eb1c910c460018553062200b43778e1f1ada1d046b846ef9bd21d0472443118006395470f8d76805b000c2a9844d0dde1de4188802d1c3e18fc72a4779a352192c03a80030b860ed41dd85c9095e48c4607918921d616840328355181606945fc8ba70e4e36ca016c07500060c4470f8d5d00ae00b48df810721f91bbe325807500061d4c3a8874f037a133c604893f182e168c3178c110cda1c743bb8e688cbf087c3a787771c7900ce01995908c6f1d4c3a78c028c67466472943118c961d4c3a786c51ae50c2e10f8d950c66082c03a80030b7a17242b685870caa0c441858d988c67000c26784d11b36387c6b343119812305c2d18c11217e1c746cf430b8ea61d3c37286c51b35087e3a787770622087c18587411be9123e00191c286231bbc32f8e4f1c7e0c2c0018751076a0eec18886110e5e1cc42c68dad06a2123c3ec8d5a891f05746f343118dde197c727830b1bce38fc10f80030ea61d4424780490c6619ec18891091b5a1de46d146339bce01d40018dd30c66470c6ad4633843a219c3398e4b0f3a36140ae8dad0b1a04348c3448f8dfe216a10fc7d7043e18dc319848e8cc719748e5421f8cc60c2c03a800310c2154c10f8da71c2a37d46d08037087a200c3ff815f1aca1e6c6da88370fb2377210fc0030aa6197418586ef00ea087c6f88ddf1b1e00dc21e880321c227f485d81a91b4a15c4030845493fb1974226807500060ed41dd8d7d1b92115411085711a921ccc3cd8350843f000c11a821f13fa470c6a349fd8006154c4fe8d631a8642ec0ad8d4493fb000c3ec48619b4e399a185c6ef0616016c734430b8616218243ac7510cf60d04398430b80b6160c2de85c90ada197c03a800310260c2c308838b0682470c43a8d5b1ba6086443348759aca3774110886690c31bbc226807500061d442e185c91c0639142c18e4310c2365c40986110e5e445c3984861889a1d442e485c310c246bc6e8485b8b7a17242b6479b807e12ac8b146ef8fae1e6c37748138092482a331c6631c851f6601f84ab21811f5e32f8da71ca11e6e2c187151b4e5632377c65f0ddd1de625580948ddf369c34dce510d271cec73346638006154c2c3465f800616f42e4865f25621a5a32fc0030aa643dc2c346358ea61d3c362423b8cd61a4a105c0030b9a16f42778e1f09d901d603a846d00061a5a03ac23b041601d4abe8d5b1c4211dc4fe80771c6108ee03a820b047618d46a884711aae01dc6a6463580ea082c11d847f08f237ec03b8e1c847743cc6aa84791c2d082e2368003012d01de001879b237501d6236807500ee08ea03ac075052e082c7038589852e000c82391ba841701d42408003041646ec2c4873f0e7637b42c18e370f36390a2c4c5c3086206f42de87530b9a0f0432b8bcf000646ec722879b1c71082e3a88e030a22082c70745118e7e1cec6ef85831c19123e31a8e0925c6385211dc1bd00ea353432b85c3086216f43a985cd07822f3c6b182971ab6355c2ac81b78e76358203ac1bd0ea21d4c21880750c5e19d42e185bd0b9a0f045e78813047611ec23f846d00060efc1da80771aaa351c6b18d5f08ca14041558d410526086c5f4871d17dd01de001915a80eb08ec23d847f08da000c03a915b1aa901d632a86510c6e109c280848f009e01d403b806b1a8a351c6ab8d5d1ac2350432f84ff1abe1a6c14981b701c2358a0dbc1b70dde0c9c30787db03dd123e32a84370b7a172493e86630917000c04a423b80060a5c11d8d5b08da456a14bc1bd0c96539211dc47d086e11b40018e311c7e08ec14b848b1b5a038472792191ba60c9c1df83b509fe140472582ab1b0a0a4c0438be08917038400183bf076a0eec1ad8323a1160d6214bc0e11c9e160c72686ef0c7e109c21b800300ea3c642c5829720ca19642808dd31c9636140db805505260c8c18f81ef0faa1f5c42b91550d36) (ReplayFast.packedGroup 6 0x40d421292fd257e02b435482ff010e24fa269c029010e251a212c02908da187c30b8431085e0c2c0578fcb08f204e634a925e8133026409c432588da0a5a04cc523085e0c94304883d0f6e40d468892fd1b7a4afc08d80ad0dfe0262192c02908da14e214bc017001e024210fc3ff2ad907b62ef87f5257d00a60148139a96a0cea08ec3db02070b641c08fa080fb0b5c3f04029852e182403e8029020610bc41e87b7206a4bf495f80ad0d524d2a03ec1ed00fa20f4057c7b7206a4bf426a92be80fb0a5c3044037864a28a2014c2970c1207b408185df085e20f441f87b7206a1ebc68892fd1b7a4afc01b80290dfe1aa410f88030b46200450789ab115e344408e92fd015a046c43f8425265602bc4b28783050601f409c9411127d07b614b84d30aaa02b414b84e309a6040c2c184f508620a5c21784e31f96134c08180210c5218240f6883b107a21a4a13902d206a087c3688dbd0b461c048c38a0f20ea3d3c4188fd702761ca22c1c43321b1138e271829709a6155627292fc89c70a5c269810309c614dc45784f587b2177cabc923b0d5e16bc3fa44e3815a13d405980b109c513d608187550c4a185c96844e3820614dc14b84d303da138c0818177085e2594304883d043e12ac2d18557141e17bc27a8555263a24fc14189aa89eb02041bf913f1d3d07b60f6811b1a2213963db883d0c1107b60f682c1858221ba0f6c42f086a07b46de44e3885e0a5c269810309c612a43048fdf107a40d437392be89c710bc7ee44d38eaa185c31488b7067604a4381871302ee0084007842f024204c479344cf82420cea252c61f0c521cba14bc103052e12942918076894b0a5c1ec843d10de1e4c247d2f5116d10f62ef880106750a5e14b85df091e0c2c21e448f852e177c247843d907a10f2247c7b7206a148c21792fd015a4afc35482ff091714d4457443d8b460c4203bca130bc201da188c3110c090f061fb8412852f0a5c21781770eaa185c010800f0c5222dc094871327d50cee45b8323825226da14bc42f06460a5c1864325a51210c4a80814b12550c8e2f683110be6148c29a8431251210cc445819b0a310c462f7853511650c362ef860486170f643db903509a64bf214bc83d043f1edc81a93491a21082e37f811b274d07b637f856c8207040c4fc93ef1155040e0818a010be2282a0dbc985057e22aa081c1b70a46040c50041b78bbe10bc5008ff50c09040e2178609250e20f437f87b7206a344497e92bf023602b404cc6a9294101de219842f24f613bc3548075815a4bea02ec33b2139016e308861b0d9101361eb86b10bae1d72019d1f9036100b626892b8805318ec01940278d3a53fc36240038d0a1a0c60640018052009c7178003000246ec02d8003005a154c014800122220c346f2804d0add016e1df83af09ca138c140404d8942566c6ab402d80060004014802d0cae204c2de85c90ad100b60148de5000200b424f8029009a00a471f404d8e82390a016c00300020ebc32b91bb077e4b0c84940298052000c0009111075e0eec0f6402980b6009c71e80770001009e0008003009a17342e18523004e00a42529197012900a60008c83005219e429186732a2d00a60149585004e000432b80030b7a172404c820a8053009c0008029094e129471f40298a460004013802d000601342e685c325b20252013c0270002320c37585891c4219ac3718e24804f11342918753000210bc3a88657062201d40008c830052017408386e90cb2000c013866b0ce639246e98e1f0432087c8864027804e1b8c6eb4027820e1ba40008c83000601d410c91991ca6392c70f866d0206397c013866680bb1134291843d1ab500a603a802900ba351c6af821b23310176340844d0002320c33f86e9000601d402b823300ba06dc0838089004e040c70f8632836f1e64ab38736820746646ba405d8dd2000c6ea8dd71c3e040c6b54029800206dc02e8001190619cc374802900ae01d408382972ac900a634080010cae000c014821f1c3e00946cd873f102637a214bc0750f01087e00086570006009cacc8813043d06de0008c830ce6000c8888d630e7e352418681b684775634728421f9ae235e439f8d6c8417204c2b4400184161ba4000420b84160c9414b8e490dd60002105c0010a46082c31b4111a31215b2016c003007e457a000c02d043e0444000823b1c420f046ad423b8006192c14b8d51095a08ec2458e2480030c9414b8111043e01d400183bf076a0c2c19180011ba50c2e14b82190616374a088c6e1043e044401684cf1aa2123c70e44cf87825602088c111064b00b46d38e2a82231b8410f811109fe016c73041118dc2087c27a84ff09221a0403a8003076a0eec6f58235099e3c6408883511b5e2fe4192873889eb1b8410f84ff1c81133e33c958a891700fc36880030b9a170c9d78520878300fc035849509150c2e00183bf076a0c8a10fc02d1c2e0a5c718821f005a385c14b8e3108621d4c2e683c10b8616f40de8655179e160c71c873f1bc5087e71b873b1c720384717402d8cbe13d4016821f0416113400187530b9a1d442e181bd0b0e0c2c325866b221218bc007921f0c6a1b6428c805101e6133c6ea8219011e3572267c3b5099e286c9f889168617087c105863706161ba4724430b8b0e087c22685cd0b861464016800300a2)))) (q (q (ReplayFast.packedGroup 6 0x22aa41cc52b15a12086218842f1042497c238883788f23aa2410c431085e3f2c0e58fe6901f180c404c8211081200e09b8f668fff04b42b647f589be104a3f0d35110791e0e3c188c88fb3235494189788faf3c4441e479d8bae175450b479b8c0641cc9414793834e222a3c5c16f0bd2412a3c2c42f086a17842b647838052249a3c0c12102c918b62ec85d511c90cce0d3840708460e1c1998433085e148c29a853109de227444588a31156060c09e927f11650cce2f68333111618b445143338bda0ccc3afc2cb12010cce93690d70596256a0dbc6cd0bda068c0d38333036e225c482897d0a6a18b693690d6836f06dc3b481a3034e1b342f682b31202224c1ff853501ba49b40cb44e390761822199c1b706661da4316892f059622320dbd22d0bd60fb40b7874f0c4a185c36481a7036e06348c882790c3e185c00b842f086a159c3af8423080a42442719451049612bc34744e38c3e185c00b800f011e1a447b184e28ebf0084314841507864d04271862d85a20ae444b44e3929a24cc47d942511190de69d98422836f046c00b801d034e03d492b86cd07da060c0db846d0aba1c3c1bc920729d2423400b801d01ea189430f84310bf61b6431684e3084a0afc4be462d9eae3d4477e880f1da9138e44e88971116228c46183f90fc50de62f6861f0c2e4a9434894e91ce222744459295114506de92b81b70aba02ba19dc1690f5e1fec20941a3867628d40d188eb0d9a17fc2fd878312410cee45b83238eee039a0d1d15309c60d740d18991067626dc1e8817706460de4316875f070a275416b82f90fba40b46fe8a348ebf0ae44a3462d885e10d437f87030e2e28ba271c61f0c4a068c4c8833b136e05dc1918021001e28d436c86d302620dec79041a3834628d2267ced11d9e0bbc135875e8347068c19d836086f30084007813083470cec4db81770646187c30b8021001e068c4a3842106f21a4434281311e39068e19d81770c5a187c010800f0c5210840148a2f0e9e133ca6e892102e2523439793090bc6068a267c9b70646187c010800f0c52275439883650e3e04c4791433b85ce0cea191c11b09c6179408d86170c5210bc21a88b7025215b419189eb0e261b340d8878527410c8e08d81a7124210bc1918683140228d493f87828647046c0108017001e0c8c45b84cf012223ac19d8779095e168c50f878506f627ac0d387811242054409b8f488647046c27188b702361de419180831402168c50f878513d6069c490832b14691e163c5833a864705bc219843506460dec3c28d5b1d4617942e8878113d606c42fe8a1f0f1728d4380c3f70e011e1630f86170dde069c490868f0b4628d43c1c32b143d1e0621080e68ef310bc21a936889c723ac09084e3136d1ce61f6818c8e6f0e048c544e38e4a138a268c3db09a11ca61f383168e4b10bc21a870f0e2f178c2b64701878e45eca7546ef8efe039a09ec2d706ca1c8c09e41e78e3e0db40f38f948dcb10bc21a86dd8bc6159a366c74f02de17ac82544d185b20e0418b40d391ca23bc3128617001e10bc00e80d30d9a233c91486b510de3f8c77d882309a2182234ac3cd267519fe16c8381080a0d4233cc4e52515199e34287468cbf035c0c94659880242da31fc63f2526412a32bc3f7260118fe9e5842f1c2a00046e380390c7e10c471583af0776187c01080170c5210d42b6865705ce0c54096865908da168c8d1872f1006202473490e10f1620e40e68db50d36055419f84af1bba084c6b246598e9e16242188e2b085e385400b800f08e236749098e508caf195c32c85a30c7a269a32cc9c10c3e18a439789c71361195e0008dc7085e385431f84311c56187c01080170c520bbc6fa865708da168c8d1872f100639a487088391b6a055419f8f391bb9195e3a7863d0e06281231ec4311c5610bc31dc017001e02446ce4637886610d47328e670ba118d62968606821304cc0ac81a501ae0422319c02911e9186e50d922912e91626502802911c1161e49580dd1335160e35786b112c915564428029117913d620390f089c700a451744d38c7a55ea247c26b25ad10f645982cb12cd02be007846d002e02442178431015e04e47f54425826a04ec48d4325885e10d485e40af8c2e187c236842f08623acc3478ebc813310c421a91b6810f17cc1fd87c080ef0d9c1e694af0c1100a6014846d0c3e185c218842500ee11f4237847b064a1a3c75a4077884a026404380af00ee02b497e87bf10e210f20e5c47f28b101de04c80870052189430f8617086218a403b81cb0f7e21c495f92290d5213544b68eeb08e611c413f8e6f048e3bba0e5c09900ee0f6424740af841a10bc304883d0f6e40d40578d1125fa36f495f802f015a18fc35482ff087e20243c581cb01be52c44d581cf12ca4cac4574425813200a4236861f0c2e10c421784251f960a5c75484790d1e3f4a212c02908da10c421784d3084a3f3c24082971d4d134e014847508ee11b42178425052e3ab2212c029027311b430f86170d1d021e014846d002e003c04a80990052021c236861f0c2e10c421784251d523ac42388138884b11b430f861708621094237847b0d2a3ad2212c46d0c3e185c218842f1d4e11d434a8eac810f0264014846d0c3e185c218842f09a6021c41e860908fa11dc24086951f9d021e014842f0f6e) (q (ReplayFast.packedGroup 6 0x53744c346e5806e3bc231fc6250c2e1b2446a81a3006e25d44b28ef10be22b1405991d912b6233c4a894dd034e2402316c8930566225a30dc0370862545c3a7861b015e068c31f85230a6e258c502862d141518fe3a786250c2e1b1c14e87771cb518b62f8956a8c37170c2de861f0c5a18fc2548da7240a186a31fc74f0c4a185c363863f006e1b9c36f8e4a8c7f00dc72986e11c9118de3c6875c8c5b00dca8c461b8c7e18da2e2c225041e089c74d4589a47e55443b945838aba0c4a28ac3db0e6d113e1358edc884b13949414335866a109480c873d1f75109639d87411f910cd67e390210e7e405a14fc6250c2e23ac364429d8b0625c43598a16831344dc3e5848e81a7187c30b8431002e003c2178424806f062401b861f0c4a1b6406989270da2068c14f829d125e0c061658974853f14d4180955d053d0c06219842f1236182441d902d247e24843c1429f925e1d7a14ec433085e246c490863283131b44312861f0db2034c01b8927031107bea23883c831310cc21788c3111648fc43d87c70312532c361891b0d9a17ec19588b28313222c4618431086606242fd851901ae4b020c4c88b1186187c01080170c521cbc45981510e3a04dc3bb8f60827336a438f8723145100de0c480d30c3e189436c86d1006e1ddc0d186250c2e1b14493848b1c7a38ec30489410362096430b800f080e0f74211827d26a609140f040378346122c09c81890346189430f86d901a6249c14380370da210c43bb8fe91ffa19740f7900906020a747cd821b1efd07be2188fe9050e187c21986290e5e1cc42b885fb0b1a0c7c22785191eaa205414f80610fb607bc7cd43019c7638f43ce8617086618a439d873f200e3ec43898549060217b482189410c0104e60c481a301a614c409c8777086210bc7ec8fe908e23ff214bd25d1d5d0626312861f0312068c28a85fb0bda17142db86d901a6249c01b86d1052e06c421083348a07046c056817a866b187c314872f0346185c2188021002e003c217848b02a2169419a9253084b1a449b043358c3e18a439784251e8a3d4c1b78da8852f0a5c3a786250c3e185c01080170c52101c1f092490d9209641e1842305420cd49a091da852f187c314872f052e1754259ca1b122e0cac50742978862181441d9031205a12cc50d82970a563fa2259d0b7247e12ca14bc9f5143624ac51490250a5615cc80441898c3e189436c80d30d9a249c0d540d38a06034c0c4846d052e14e42c4878b0346148c2188433086a182441d863324ca1e0c0b890a48b1311b430f8617086210bc2f3904b0d1e353c7028d4a8313034c0d185030a46062429c878b0b1218242f3883b209605c4316418981a6189430f85030db21b4429b861b031118f6219842f086a152c2a487168c3714dc0d185230c4a185c304883b107a40b481a861b0d8a18f40b781a707be412c4a0818720ad18f631988c90be21dcc47288ef0c770e4491d461ba526266a0c4c0d30346140c291861f0c4a1b643688609107620f4816903503121b340d9418983460c9429186250c2e1b140d9897d02de412c0c3818920ae186c2c185f10ee60e443ae40d38346140c29186250da2185c3a783af077e0004069877d0c7606cc49983250d8a2612069c1a31b4e1d3c31286170c7a18ec2c485370d8a232449f80d28c7710c4715842f08da18ea31ec5230dca14dc31e89328dcb1d3c31286170d8a25b2316c4310866282c932891289670fdc4874325911a1d3c3ce40998e9e266a01bc037132206ca01bc991096602bc01b80990a6e238204cc037096602bc01480990a6e281204cc1a30bb200dc2f3874f0966148c0d180af0da2140c29b904b141605c442a8403122500de4c884b30a46068c368862d0a06026446480370c0e20ec41e902d0f6e0c940be811b0dc90c961c883d10ee627043878324806f068c2f885f30bde00da464c0290c5a148c3198a170be221543038391117a4d1441e40998c3e189436c8407132212cc29180af0da2238447a88c901323b824cdc5e3209502660d1862d0c3e185c0108017001e17c4303883b205a1db438a809902aa52344cac08f0d224a92464c1a30a462322319c63314752646259816f0a064e740d184b30a061b3436880af0c4a24cc3ce86170d8a148c1d783bf000225b43be89859cb625f413e858292fb27c4a8d8a3a92db1e740d3893f1282181c4a3c5f10be624aa4a0c83b107a40b481a93b7247e186c51d493f80020efc1d7827c927b10c4219897524ca2402499c6cd0a4614dc3c58a0514160ebc1df80010be255ac4b18779819209ea259c4b30c3e189449386d88967189430f86170862008400b842f03621de425984b10d220834120824903561b641ef840708461ddc36685fb0a2a12940a894db084a02bc2188f591e7e3d448858f468ef31b440d180af122617cc3bc883b205a48fc5054779815e068c219842f263e27e430285d30bb213bc47081830ef124be219842f0bd203242774927886210cc2ff80f30a31248636194ca9237189430b8433085e529c27782ff11d7179c36348c98c5a17c442a86070722100c41e888b11924d1448b48d58346122e295848a8f3717643cd48b7aa6a40cc9474425884a273c09b890c911b174c316816f20950c46188860890ff2354014899490c3246c4c585f307fe4bda42dc5350a62) (ReplayFast.packedGroup 6 0xd441458321086a39a42d08573190d044672381af091616f42e484b309be214c120811089bf1d441da83bb06a60d44336919e896700043a883af0e9e0eec259448b835e391c00083af0ea21d3c1dd848b0967160ca2a448b976e39a46fa873d1ccd06be6fa8e47047606ba176c6110b0644ea11dc0011b8e0bbc176848b1ccd06be7288e47047606bc71580011b8e18e46fa82230966156470a803908e23dea259ce511bea1d04733448b8aba368221ac0010ea22f84a1793fa8867156c6d04225841a00046e38225041e3594a898ddc88630dcc45b442f831a159c2b480470ca6138422540a1801e0a0413e80a121290eae12c840b06234a4c1e1430188ca20120d1c3b707560c4a06ec00f0ca24a9a01bc00b229d00a637894a880430f1caaf401d87964cea00bc71d2411003e0d18301003a037446e800f0042005c0078021003a03741b789c505b20d7418088dd005227c436681b10c3e18a420685fd0e5e067c1aa40298dfe003c010801d01ba0dbc4e282d9060223741f2837f00520d742eb812d06260c440e7883d2a96258200bc42f086a17943ff400f803a037445485350c1220f481a883b205a0c0446e816f006e005c00789f50efe17c48ec8ac51306271421889f10bae01344008961134a4474822808f284624e2218c83f0f1e007436692570bf61bfc9d189e481bb0b4c180801d110a230c71688bd0d9a037445983c18bfa06c206ece2d117a1c0406e889c864b1dfc06a409986fa0262188c037086210cc30286090bda148c28b40998bb24c4426f8098860300748a9413f8a6a182209cd02710790376096872481a736d42b98e6881330f2c1e04029803a0df449c4021803a0df41bd89a4803b008446181a3004200a445785d5003a026406980370be2181c41d902d23b24fdc44b4029804200740d3888502e200a445e874f0bce3ee200ec0211116034c0d18433085e007409c84e9110a00a445e86c32996148c461840301b904e600e80211116034c0d18433085e17a4064892f09e6148c46186c3080622f42eb80dda60a55bc44b401d8346008445785d50916222c0698017003a037407a9305118503760d18021115e175424580d3006e448444b83ff2ade230a057c40324da4c1a04cc1a3006e10c429187a70915008601080d3034610cc21780990ba6175c2ea81a701ba17ec25980c9125e14dc27985a50d8602bc50240dd8ba605bc06983dd034600dc2188017086614848258325014e00043bc40998042069c06981a3006e02644a38139107640c406e892b24ee243488e82d111f504e630281a281bb068c2f9803701a6448406b819725820fec4ee911d05a2253204cc1a3006e189430f8617086210cc31489430a42146c2f685fb0a460c4441d9031205a026409c858701ba0cac4c54139a3a2218204cc92b23b22412010c1ab0346008401b8431086605c42ff852101e60264aa386332a4e21fa010c61f0c4a186c3148617027e250c38a80370862008400b84330e2e14842fd813902a20a762028300827f068c30d813f0e2a10240b88431086a1c5c39b8139053a17f42cb874f0c791cde1c090ae827f1c54204817101a60f7430f8021002e003c00e9091027e0e14a7487770e9e1c5c16c933906023fbc3b193628e2f068c29a8609107620f481687b70e2e1f64212863511e91c5e4bc89c10c6b17c48ec461b81a600dca6691208b6f14d42c4c4012add13b62039062894b17c431a42ff9f0e2b1214ed5470c6649dc46c802913b1034e14e80d309da2212069c1a3094a17642c4883d0f6e4a0c069889d11260f540be811b0e49034e0d185d90b1220f43db883b2062498c06989750bf617fc4b3843d1201034e0d185d901a6148c2c4883d0f6e498c41d897505fe00dc2188433127a03cc29045898346034c2918608894b0a7406985230346129401488cf0aab0b0402644a58aaa0b2c4b84301870246e214ec5b7060205bc30d85e52096003c00e80cf034e4d3c06981a30f3a17b4291829d0bf6181c41d883d206240d49db84a50eba0f4c1eb8956894b28ec512843d88064c1a180c5b702de186c2f2904b0bda0f7c06985230346189430b8021002e003c00e86c90ed614e406781a7031a17ec28281510aba129438b8609107640b421e85890602230a2c4cac5006e1c742c4931529be24322c4c71d0b121b7c01245b782de186c2f2904b01a6069c39b85fb0b4a02bc2db8a0a8e6f14dc06947178c3e185c00b800f13291b962eb9548845b4f64109822d1f3d18b621082528b6f14dc2fd954c89db0b2c46743339efa088c113820f1f250bfe2f88607107620f481687b724e647644a8429fa0fe01320dbc2d9070244aa069c037086210cc28b862d053e10bc21985b709da246c0c186250c2e1b1c1f082ff0346034c3c28761036e53a419942ff85fe258c16588aa85ff0bfc0d1861f0c2e216c347882085ff18b414f801722d50a7e219842f09de0a7c17f447388e63fa2316c6250c2e003c00e88d50d9218b406786e50dbe00dc779826d006e10bc7ea800f003a259426a80cf1de51b967fc80370dc23ffa31fcfff0dc23fe2316c6170c3e1a44007801d019e23540d18609107620f481687b70c7e22bc46188930c5a2b1494588a3110a53743c9463f8c4a185c36488d5034618fc93986e5016a286c47285f1158a069c8ec89cb122e))) (q (ReplayFast.packedGroup 6 0x4a02176c00f24f10a1600790888477003c8c94229801e443a113c00f2201089600790d48413003c86741eb801e18ba011c00f004507361ed83788393175c2f893010c0a0e44a7341b58bae17c431b41af821a10e20d4c7530e9e1914362418986ce527a088c001022236e46e282f11b19044687782ef05e6363a070c6450d8d00b66d3802c81a70004113821b1b6d026e9f387f8812b089c1078dd280c323dc48182ad11f9014e000806100a6370a030c26b04d235ca029c26d1ad100b60298e5100c200b4112820d0002371c2de85c9041e3774338822880c300b410680531ca200046e38e47094619c41078ddc805b02547238111005a38ac0298e5100c2026c0008dc7077e0ebc06982491aca11dc71e91c91af609ec08082691525034e0298e51022200b47158061013619242e185c921d639a40da8db50b4215cc60e409b9c2a367423782491c7a43dc723409580c2014c728802d1c5604442e185c9012a026c3368875176e034c6ee83430cd216640d781a88137025403080531ca200b471581110b8617247348665013603842cb85a11bba06bc0c481b5a046359423b90f71c7906be0168e2b00c601840298e51022200046e382491aca367401584770c92156c71e82851b4235ec13481af2ac21f2a0d7c0011b8e1d443a786410392399c1738712813739a403080531ca200b47158111013636d472381af049235946ce8159086506be088802d1c56014c7288061012a39a404d8e47076a0eec38f8bfd06b619c40d4c4a30311026e0298e51005a38ac088884f1bba1c7c7bb87d5213e391c03080531ca200b47158111013606268a58d9c813700040c48dc6812b01840298e51005a38ac08880011b8e15c404a8ddd01a639a4393809b1c8e3ddc12487d51b3a427c0c4c5590ab6399c3208da081a71d44336872e8137014c34b8e50812b15c442781a901a501860298e51022201842b880951bba08fc0d489c7181d0256007802d1c56014c72880610ea61d4404a8e610cd6026c3178a070ae21d4439789c6813700046e386490c8a38540c48e5a812b00b48cc8e2a80c3014c728802d1c56044404a809b1cc2198403088150fb603849088ddc81c3170c2e480e080c3441422a8ddd00c2213c6da409b801e02540298e51005a38ac08880011b8e1d4c3a885c30b9219ac04d893b0c5e18c43248e15213620348828ddd01c3213c43a85a0813719ac3a9823f1bba19a40319105102a1f6c0f582870db102560298e51005a38ac08880011b8e302c11f82491bba35943348063220a00ac40a87db0f3e4aaa029ce47005a38ac04a8d6500a611c423a8e151c7a4a743738e5a80a7044402988751bba03840168e2b10ce19cc19040958222014c43a8ddd01c200b4715865d0002371c015847910ce18443398e61012a114495440958002371c3a9874f101a427c41982650db61b1c72d408990660b2c0444053805a38ac0298d6508f200046e3802b1cd2038432e86390d0210a40da874f012a377434d81af063e026c7bb8d911cb61f543ed871d0e32427c3078d2b0d5a20ca0d7c02d1c5611e40008dc70056197431c81af04121c8c0e692a921c6437a104cd910e3a33d20e6c2650d021a6c23c80011b8e00ac32e8639085206d43a787230e364aa4406909f10ae073435682e7210e396a0d7c74f1a561c7c679409b8002371c3a9874f291e09942ac914d1c29025600786810ea21a6c37086e71cc20cc472d40539cd203840888095041200b47158ddd00ce03840008dc7035e014c70a916b1af6483c04d41af805a38ac23881af1c290256734802d1c5600046e383bf075e170c1da83bb0b9236d42d08573012a37741ad8843064e11c423a8e151c7a4a7413e8e5b04d6312204ac02d1c56044411e80691816025423880411c29038600082271b8d00b60008dc7005a03841138e5081c300b4112820d0b7a172433791610ada16f42e484a30ad100b60888e47005a0384728866f1096156c2518db51b4209240ac8d6481c3391c01680e11cd2014e2ac8692805b391c0708e691c2a0bb40168d650476014c72884350f4a36d221ac1591b42157434940538002371c337884b0a0236d494d8d8900a6396c07d826b0f9908ee0168d6505da00046e38e151c8e38f4083823b1ca2212c6da80530f9a09ac96a8e5a84771bac71e402d85da3854035823b1ca210d471e80011b8e00b48b58d7a85db38541768e5108f638f421ac4ff06431b8473042ed8002371c70a86430072391c1df83af0cde212c6da823b1aca11f471e929b1cb609f424787cf100e05646d0843f099a13546bd818301a108ee33781110b7a17240358249231208a68b0856c835f010486e40e181c2391a088c1111bea06bc5db8e690e7a399c2598e46835f37d40008751075e1d3c1dd8e510e8256347238e6705da1cc2088c229035e38ac33e81111aca37d40ae8db508d6391a0d7c00f045206fc0888df50002371c3a983bf0ea20ebc1dd81af1ca219c431786470c921914a788e671b3a396c13e82ef04d630e20d7cdf5022235940d78229069e5632114c31f1bea00046e381111aca08a401583b5077637741a9835110c638ac7bb87d5213e47bc7338e47047616340e690bf0c7239420d7c15d1b6904466fa80011b8e0efc2e183b507761724111811100ca01a403580671b120a846ee8e2b1b6a) (q (ReplayFast.packedGroup 6 0x95e0128053080a0e9c0e181bd12b2095c49b8387062a0c4c387811b0dfe275c09686ce84af101420382ad12f504461eb86b10a624b12012c05308120094203890311fa0ac44434025804a014c20380e181c225ca012c02500a6101c0888053080a0fbc12b89590562227a12bc25705621f8c4a942578e9a05b444c888f0e3e0da2088c94f080a101c4bd89770e9a05b409a81110f865292088c405080e25ec1b182d7079e0fbc3ef92270f0d034e4bb8405080e25ec2048015003e053c09a8363082a3d32047c28f051a3c0a012c053080a10241f7802512e6254c47e895912d21c7c56289e710f10096012862b00a6101431087310dfe0e9ca708409080a101c047841701a60386159899881a7034c159897a81a717c40de871f01c20d946f780d281c30acc4bb40d38e3e0f3c1b287f304ce3dca047ca31123a27444c6808f136500960298407080a102433a80d3004a1aa4202840907ae03840888703137a17e45f88877206a1d742eb873a804b18ac20286210e62101c12b86b10049095e159899282231c0c4ce40e18e06241a012c0250e0626f438f899c81a728dc4dc892313ae264c047c3cf02da17e412b87f280a7023c1d786190e9e189c006801b00a6023c01684cf01a6170c3a785c9034e038439d85d70e0626f448385f1065618144d6883b0b464c8a070c3af01a61864315808f0e9e1c4c31381bf037a37146ec8e6704d2083c13584211aee39540c180e102223c5c49a44cf811e0ebc3a78a37145600b426781a712460cac8a48a20899f18643a78627001a006c029c0cb0d8e014a1d7c0d30c3218ac047874f0e2619d43bb8e6681a7023c1d7874f0c4e18640e181bd01a60e1c18a83130d8e1bfc08d812d0e7e014c4b793a71199034e06986210c321a42069c08f075e1d3c04a8311099e0e0406944cf9292070c0de831506261bfc08d844f825a4e9c4654311870e3c5a069c94b075e188431581c3037a1cc449b871f01a6393c18a83130aba5612069c9370c561884398894b0e3e10847344095837e06f406980951b81023e04781c103860f84188441b894212ac2b5408f811e07040e1841b0621023e267808f07b625bc30c862b0e2619d41ed895307be23340de841f274e3f1c7c6811b1e6d023e267841f07be023c39f81bd04da113a39fc00d0036032a267c1c103860c42047d29320b2023c267466f84363a42332cf6f04d23b8a267c3df07b6220445c8899078b177ca1492be811f4a4c82c83df07b60f14006801f037a006c065808f026219bc39f8665119624d44a4892d25fa177c09087bf10e2106c267473f811e06fc0de841b049519be00f800d026206fc0de82c30cde020473d820f1cf9023e0068015011e1cfc20d8f168e7f1cfc1ef83db037a1d0408280df04d21864006801f0c5604c433787130cea3cb23a0c249041a003400d80cb0c4e186400a801f037a0244098846d094e1b1c7748edb1dc6486c769473f801a005420d8f17095a024239ec1c103860f74188473b93661c0c51547378d860faca7e472588120f8482c44fd89fa477a38dc02d23c11c661fe87c527bd1c5ea49818321b11b3e9d388d68d9b0f4478f46ad82de1d3c1f690588d3743741ab467d810605a233ac9530e0625ba337c95302422332332c92d0162232a320c40b04b20a9c0b783e907860b7c17080dd017a030c011463983e242ba193d52f1cd639d40808ec8860702d40598b1a83df2ba438f8abe83bb55dc54586af1521076e9498639080e09641ed90592086076c18181dc82bf0e440f7415d82ba3a247a2815f1e2905761938e7f02ba3c6a193c15b02b23a82181c40707b6108c18181db04f20c6412c936b0c9a18e4245864127560c9c06194cc8c8309e418c864d0ec241649d5869d259e1b1421984a3819206aa245c2a706420a820eed02903ba011425141db8c724114203904304b20f6c827827b03b6190424580eb28dd197636187768c9304a456a464187b6096413d84070c72488c328936b20b211ac890806f09d90c0e12c863907b6101c181939506210c0e12c864120520f6c203863906060c42320c40707b6190435f93fc8447088c3248231045e3a42324c2231eda08cc746422384465032320c4070c724a4c82183db20b2010c251463d918a4fc4478463987b61d3ca3c40118022001c06646378bf6116496f46338be61e6a318c6c3267d130e13084c28c5f14cc304454d8a7615b222dc5f3275907fe2f395590e9e05c42ff90a50a7e130428e86cf03fe137c2a6876a886b0fb42f5812b24d507fe260851d0d9e137c9bb4071898214dc86c8441214a14fc2a081eb004610d422d807125be19ac0ff462988b254aa06ec2590542415c06e827a8c4b096405e80eb2479187e2b984868c3715a495685648c2f14f48a3460fa8c606522c3c4590a31160e381837510b109de13982770785045610c81148a2f1c3ca3594a2841319cc83c869d0411137e34e867503d51356a0e8391258912ce22180c509dd00c62f987c0801f003c01844a3801e292a247c00f297d122e00793b888f3003c9c24477801e501a23ac00f273511be007947c88d7003ca404455801e4c62228c00f1f7910fe007940a830b003c0c24439801e4e4221ac00f242910ce007938886f3003c8be4331801e4e32193c00f1f150c8600792a685e7003c19842ef801e) (ReplayFast.packedGroup 6 0x11ae00d846a88ab006c22a44518036114221fc01b087d061600d81848873006c21c4433803610ca177c01b05dd0bb600d82ec850b006c142423b803608ea112c01b044907ae00d81ea8047006c0114643a2ee190c90b4199a3ba1d9a00dc19904ca006a043c5d5010d11fe3648724852f3abc14b8ffd08fe3aea109ce931f2e3dd41098ea4845b08b49ec8f6904423e223bec5f10ebd1de62f9875e8ec71c549fa87708e7f40b481885f90e7e06523afc5352ad51d06099945a8e7f46b498a473d881e018239dc1d325191ce60f980f105491a1e38e8e87206d0216343808509110d2e99f86a925890276128803f049901661a583450785001602c809d0009022616f924a805700ac3cc87cb01111cde29f90a48e4b0fb4a8f400b8016001c0aa46cf97ee2c246108c1d0937126c94146c788de4c4a2e0c40b076e0b8424545178bea554a284c5c10a1109de0008276896717a4259447b8bc6145a218c3c70861005e2f88016839711ec0e546ad8762531a08ac3631f05015602a81148ceb00f48ab463d87ba50f20d7c043035d18e62f3955885170ecc14546278002371a310c3651d2d18663a793c68b87102c9f2429187f20a421dec3bd26c5154e206906a899f0fa48d3448794de4b4a228c5fb08a10ebe1fd87e2832319140c8433186de3962187c36f271d00360069144860f05bc187430180020c1a149c40527c10a2e1df833080e311048514015831e06c404a83e1051617642e9955900e214d4304883b206240b422d8afb002a2c0c1958b08802b00543a7853d16124b04a52923f262a035c09986d10e2a4bac26183010772089437e81ea80e30a2c04a843502de0f842e99559002a063c3a792eb0526110429b90a322ba032405f86b700e216fc29a828b012a11042e9853722ba1adc00a85a70c1220ec818902d21ae0ebc1e2c2cb17b90ebe960923f262a0cac06b86d10e2a2ff4649822503d60b8437e42938a6a169434b80970526302c0578c0e8527020c3418ebc8517025400a85d90baa169c2e98b01051629d4304883b206240b422d8be71d1e0a4c2018c168527435c5fd809707da05bc3a78197260e065406b8c11026617ec8f084c70992305c91f93150da21c5482d919d060207ecab8847708420a140ae428b8baa0a2c608832b182d0a2e2ea9149182d070e29e81c18b4618a20dfc74f1a7d06b62a9827e812b175c04a8b77184606b41958c1a837b20ec09f41ad8bae02545bb85d9160e05bca8a8c23034345240f3414f8266201204ac5d714fa175c2ec8b0705a6069c60240258fea181200dc1990c4e18840df81c10386006c0129293012a005403086d9083222540d080d3811e3c4c1458fa4812b0f74a7e81c1037a09ec04a80c90c4e18643624095812a264c15f88b8812b07040de83dd04f602b4a7e86a925f6234415f8880804b006c0cc81c1037a0094a7e827f20520fac1f480ad090e034c4f6809511b5034e24380ad01a60aec1f983af1172177c1ba905081a70ebc4c980958bbe532497e40258036009415e8639112901863a79066804b1aa40cc86270c32018404a89ed004a1b1204ac015114901863548199038206f413d83eb07d20f8c4f688db078a2682012c0ad01924bec46d401b829e06640e081bd004a05dc030801b13da02543df8871257e1aa481494b5134102562ef81c1037a4bf47ae80ad209a268200dc287037e00340e081bd09da006c1ee84f5127e00b413d911508da13342758513012a06fc0de80d31efe36dc8368dca81a736ec8368dfa80c31d3c00d8060804b00940cc81bf038206f4069840700360f7427a893f04f6189c30c81bf01e61b14064863c81a7053c0cc86270c3207040de80d311b5053e0cc814f02ee50d20a7c6270c3207040de8025075e034e1f494fd04f603243624025802a2204356840b081e227c45f8d59110d007e960828f247d006e203873c802b1d3c0cc83eb002a416439e81ac802b06643138621037e005400f801b0cea170c20a8419080e1014012873703421b648d984cf029e034c04782931ebe056c79a40d3880e034c48146758362103c31c45098b8e14242cb463985a60afc4bf41a1802a006c0d080f48c570f4497a4293837e3e5c7e18f071e9a0a4c481813512f50186006801b0c56018439b80cc8c5707040de802500c20fac13d4025838206f41f0827b0049170e0b8874f0e49121e24389a0812b0f7410681bf09da101ca7e873d22ce0252267c1c3037a0f8c189449b8f6e20f49854487936626e471689bc889f020c2434417870618e21ebc49308b200b21d7c2d311010d7e1af83a7879a40f43ad436da0e255521b4c5f321ad0c463918744855b3afc7ad81591e6109a62f982678bae181212bc5d90d99083e058817883cf00b49754199804a0182070c5eb0e71018603082d30592223a030c8a505962572029c3d72af10096029840701c218ac02984050c421cc412b8025080e10241f781bf002a007c0f38387029e01842fc820f12621c7c09a8f4105160a340cc420f837e06f438f81351e76083c7a041e7837a014c1d3802503860c4c18a862b080a18843988257080e06fc13382ad04d2079c49642ad837e06f4498871f06da3e541078f7284d30ab4387811b0dfe113c4a4426780a6009430c93bf0622101c20486270c42005400d86d90d1e126c25680f50a35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59409988930ec645d2449ca2d084e15742ad877b0e063f9240cc87507ee10444498a2d0ef60f3420987f9206a206472385a3005920660b788b5025226d440c880091270fdc29e85e50bfa05bc3a7884310c61bfc4da94e30ff61e3c3a287150e3e274c984814b1123124c2d0426784ce28ca443c04724fd21fe2d19146908703842f5946b0e4920b6096847b01c1099e2248843105a17541338a390e9e05bc43f482d9086112441681a71252230421384290be61fbc30288411036417c50484590b46386a441c5a30ad121fe9758a18908701c451342679466099c49481a7105b230416989f290334bac39a48078b4627fa3f7c42d085605b42f991808fab15140a181232199112603888e711d2109c21487d50baa175c47188ed0e9e220c22485a311be1fae299905f0c12206441f47d5910623a447985f10e9a01c4213842d085210ac8c08605073620ec42090b7260240b440d86d10e2a417c46f87d523b2234a3eac8e702da231c2fe84270852201c079912f0b2e37dc24e851a8de717cc37942678be6099a3d9d06f107e18223ccc5d5084e10ac43f80e08e6b175c2ed8a108de71d2c379426782da10ac216874b0bae1fbc41e82668de710b4215816d230101c63f5807111e610a439a88870f3d1316216842b0c0a131441d8397072a1fc2038c7eb0f6601c409d81330faa210c41689c3056a268c37989ef06db175c1b688008de727844f9879908021bcc4c0482d905a0b4c460488d911a4292445c605108e1e54216842b111646041cd83952669222e1ce839726692206213842d0856384c7089180908717bc2ea882f015a4d3c440880f133e103444d85d5101e02b49a785e5016a210c4aa4881815a17944e188a7081a02d44af8843983e0fa40c68125087d20be2ea87c9114e228415a889b101f0f1c1b984c48fab1fac3d9807103611316216842b004a0e6c1ce918080e304ec09b81330bde109c21583df034e221448585e5101e4d3c0c68909023601c448a85d50a5a1f2430280b5107a1f5447f881d050a096c26b86a9050101c62f283df101e063408d934f1212109c21480710c1221043ea881b050a417c2629343122101c6291853300e22442407c5ef015a1f2448a80c9017e031447f8535080a10b42148609058620ec47c8827070a2f8c38a835506ae0b7c0fb80228fab10b4214883b107e209c3d78be30faa1c5447c838524b11f26213842b0baa14b440747b38fd6222c3e48429085a17bc2bb906f107e18142eb87b3110210a421685ef0aee41bc41f8609105e0fb43a785ef085210b42bb906f107e18142ea85d310f2069c4f089f3086a18e4421488f8dfe222638e8860908718d43e08980905f14d444447b38fd610a421685ef0aee41bc41f86090c0a1754445882f0f66210a446c5410871210e1be816502ce046c08388ad02c2210a445c429085a17bc2bb8887a0de20fc09f88828f9310a421685ef0aee41bc41f882f0f92529409f88c08fd723a4519882d065627a40d3891e8afb17d41fe8727027615f41b182d70fd522160d38888910324940d389ee90ff02b4407c80f09b121d60d389e890cf26d4431c12911691cd639a839b0f3121861bd874490b71a0c3a147358e9a10b4214842b0bea1c7439a4859884e10ac05985dd09b1215e233809088934bac0b98175084e10a470c8e0108ce112401148538e1e0a6a427c6c32439120e21384290106120a19dc0830675212e35486ff0e49210e16488909067111493f482d87ee1e62410c4270852116426487d91f9a11141774799885a10a42fa871d105a40da03ac4410f321bfc99994b90d5201d486c41ed884e10ac29781ec8afb10b421487270af916d60b6842d085616d43e48194901b13444ed480788b2239a3f9c6af257d07b635781ec8fb317f47f047d581020ddc0b447cb87b6440a180c27106010ad6206934f034e1f2c3ea87d90fe60ad23ffc43303491fd60948aca891b4d3c09683e5091a09c418947f381861f3a3f1c6ff0e911f563ea93128fb704a457347d5881a066c9a787d508de0b6409683e5008a0c6c38887090fb205bc8de93ff03d51f669a787d508de030c3e581a705691f563ea833f03361f2c9a781a7081a02f405182a105691f563e5934f05b20f942469387017a11ba3e5d34f025a0b641f28383278a0c4c000933901461f2c23782da8f9f0b6c21f47cda9461c3c9bf47cb85b20e0c9e291a5004508767dd8ec1043a3e7a3e2c5e5050a15b2261cd231a65007e818902d003d11a626083ed0c7210d40b785e30e9e174439b846b098615040f581852936510c23480228f8305bc97584c10bfe03cc98985d10e6e526c2a0846b0036515ca21472985b21ca2252c5db09491e9e7ae942100f91e96215842d0fdd1e7e2d485a70e3a15d23cec3d925891e662f093a71b7a046c437941b21591e4e382828508d61ce23c5c66d068653ba321c5d71e662b1201cc0390c851e16205838524a11e0e202913524a607c41db87152a1e0a8a379c4c102de17fc2f4874f0ba20fb4079877f20f2495c35e86f308d647cc273855101c11b1e2ea84a48c931924665406380c6430a14cc69d0531006e00d86c683ff006c0ff44df8036137a104c01b0411190600d86408143006c050400f8036003a23bc01b08ed11d600d84748c33006c30c446f803611ba2a9c01b0aa5) (ReplayFast.packedGroup 6 0x1ef499d418983122af2216c42d159116d61678a7889af101ca6e84d68afb09643184529880e17e412c8631073e2b6441d931e89c30494a4943a3900240d41d144d98bae101c12c839f292d135e3d88abc8857120c2158d59157a5374a4e439d89062a340268865206a40c41ce93df157913163f0931e8967063c0d5448383b610ae1c0842a88ef0e1c0ed442d85922a3415e8a9f059e29e4a48842b9ab22af21d1c83d04d22b821cec7c310ee4c54a5283978e2a04cc14e420f823604842688aae83db0df401240758a82515a038c07122a6083c03885d9085a10ac1cb84c50e9605ac8c084b3090624a423b8171118207b450c92eb005a168c29b807483db07b40384397890612cc49481710e9e083c038839725d6230450c852d0c12202442c4397890601c410785d902d610b42158477144e18148c0931d107620f41ce8397074626fc3f287b702fa1c3c198811b101913162418a38896712cc107848300e217643798a388967083c2f9848300e217643f78605073a0e5c41d883d1ece40c43db817d02363d7486b815b137e276c262870f09a227ca242c20909be165a241c20f0be201c42ec842d08561d340b5918088ef083c2f785f1144d11261f0847688530e040ed420f916a11249498071025226d409083d10bbe28b43a785dd1422174c51984290982478450e857d0656274c3cf891f1052154c3db820f12d51126215842d14661d34038816b09061fc43da807102521122241ca3300e217b42fc85f5123e287429e8129136a3d7409087b90f5e0dec33e89ff0b4611648a38fe10e2a04cc0a589d307fa1e9a230cec708dd112e260934288933d744da442788b2130429b943a874317942609493088214dc2a084ef0966068421c845d1f090e6e2fe82ef03490e5629b935685f314f431b84c1292647f486c42678cda06fe07e8690834302fc062802281fb191c322872481ef11843ec407180e2112413380f701fa06842eb85f10e9a10b421587ef037e46041cd93010e2a175c302884110360be219dc5e50a7a220a17cc427085222140d3905f122214f443f41bf8e9a175c0d085f1085a10ac8c0839b26021c5471685d7114e1814420881b0a7a109c214905f10fe277a0d0c5d70be21d340df89af034224640d3880f13c506fe3a685f1037e28342eb87ef0c0a24644238795269e069c056882f0d2a278a0dfc5d70eaa109c21481a1123222c430288411036417c4fd8441034e1dec44041a18bae1fba07ec26701ee112403880fd1446068448c833b141a22c448c85f1084e10a42608535284a18244c4883b108211a4818902d103616fca5292c121ae4c5491f905f0266035c4e687150da227ec82d949b0a6e11049ab81fb1fb21d843e241a180e203f451180f704ce11241f681a1141a18e421a85eb0e9e17c40df883b205a47643e08988837f04fc45841a18be21d340d08799023604b41d089ae834314b445840fd84ce03dc2f8874d089203f40d081a7072a20b4484837b037e2454225879902360be2225c52d11090e560b79437067622b4213842922921fac4fb433b8e9a17543f741a1889203f413380f702de069c492833b0342285219dc26702da03dc2f8874d085a10ac2ea87f11076180c29688ba81fb099c07b85f1089203f44f7833b142a1754445433b87ee05bc19d811b025a26eca7183730fee1fec3fe902d0f5e208ca9281650c121c5409981a1124a22ec86d85330b46280a19dc5e902de138207ec26701ee112407e8395037e0fdc08d85eb0e9e05bc19d853d105a26a41b994e30fee1fec81687af2a4a059438a81330bf647842d084c908ce0a1219dc5d506750e5607e811b04ce03dc2f8874d0892112c4f08395105a268c1d0c37b05f10e5629688a685f31754213842d0856180441d883d0fe21f7c40e83950742135c42582f888971d3c69f844881fb112413380f701fa06fc416844b0baa26a41e395092abe1fdc8169525158a1c544e481b1115a17f40a5853322ea168c4fb444b84ce03dc19dc5f1111503f607080ad0e9e17c40b780fd25d6278207ec7c9114d03de133844900e2287407b837b10cd03de07b833b036103de19d891f116a04a44da80f7075e274a07bc0fd116a0cec48f84030bf205b43a6842d085603dc22587f10f4a16d440b87c302660564876898f29ba17ec4a2848326aa27fa241c42708521a24242444b8bca22d429e816f089649fc2b689ff03ce14f439a8a11145a14a43a784830bf647842638817044a40c43968465294a04cc2d0444b8bca0f7c0c6853d02de011c26c85690ca6138439a844b145a1d3c8f084c7228e1c6e396822489c34e7c0f344d98bca05bc2d18559108628b439a84e10e3503de07e85e5116a0cec48f816f084e10a43b180f70e6a28b43a788430e0a1c2c8f084c703d61cb423291eb0ab23c9207ec33b123e05bc08d8807116a03de0b6874d0bf21e943e192c1085610b43f887ad02d2207c213876301ee03f426c8a10900f22d408d833b123e17e409689b5252a274c2f2816f084e10a43b18735145a1d3c2fd91e109920a140a684671fc215742ad925708423e9a3b1d43706450cee43a8819023605bc3b185eb10c626d445a83c70e9e0fdc2fe853d0ba20cec40383c707ee0cec41089fe8ec70fdc2088819023617f451683cd08261fdc3fc87fb205a40d43d7812d136a)) (q (ReplayFast.packedGroup 6 0xf4cabc92c51a1e1aa42f285df0192058426084f3005a153a155cd1b24ea189429a931301e6103c0b882ab2662343a155c5d70c0e20f481a825907d21abcabc875707221bfc42a86d1055601cc1d184750776000418d4799810a1e646484759803e02141698d188d9b11bc1de868989924a822efc0c9089516d604281b287474eac822815485070fcc3664085810a34e410f81a7003e2d742ef81292966335a042c0850746087c00f81a7081205c43bb828307ba096431e80f32626448427a830d0dae0f0c80d8d89047a03ec6b242838d12175c58a8c690a6a1824a5a9277107a30f408e8c48810b0e8c10f81a7003e0214141853527de52d43048ccf107a210426085e10f6e40d440d92fd257e02b4354875909e6332421b848981061a0c24442838bae16d429a82c0810b007c3c685350f32182499493ef107a21046168c9f0f6e40d440d84c10bc24bf46888dbd257e02b408d86ff0d521d642798283193610dc0428be88f330afc00f478d857e2c923b1c38725e11cd615f8caa8de70f4cabc46f18be2181c41e87b70b122c949418c788ca714d432946898ebe17c49948b608ca731a42c48c2c8747087c00f85350d120e8c66c84250ca50e8e29a8609107a1edc1d18c6724e6194a344c01f057e32a21d1c1db070e0e8a329c1a716bd087e10f81b08c630d9c95e45eda0620e7c9ef840b19cd16d64008b348a53417441e42b185b23e8210fc2b1043e34ea26cc2d1183113561658c6488ef0324834434b857e329a10fc2b10356007c10f8d3d08ee17cc2eb85350ebe181c634883b2062435c680834b05a230721a5c2590a6a17cc1c281e903b6035c66d84d507a61abc1a58d3088ef007c23b82d116e511de29a85d7059618245c2883d206a200423b8b9e87470b4460d421f8562007c1d184d7043e32aa26bc2bf172512ce1bf84839f6e3a948e18fb087472f24654834588b614d493642b183560f7c00f82b1068a34e40948bc719ae0f4c0738419284a329c3128259073e4fc4432923b1a5a307c0b080c9267e0a1413d81f320390d1615881ab003e0e8c12c840709060d141cf883b09b10d1612c85f109b214d441d883d205a40d4259839107a61dc45cf81db07020d12259d23b06962efa241c25917920e7c0de43a38966175c26284d9107640c424184d9107640c4876883d206a175c20284d707020e8a26cc5d70be214d430344d78be220ec41e903104de40d487683b705b231e429a83d3069648ec64f44c58b6e2e4a241d0ed27be321a0e6c1cf209e060c0e642b18906007c5e382b1098a356467f44c598ca53741618c188563319400f82b1194d120e00f85f109b213142eb84d70ebe17c429a8607107640c49ef84831891136663382cb003d135e2f884b3098a1d7ca128c2c898b1d7c5c244b397925094654448398ce120c13483811d0a20ea241cc67187a10b62eb87d704d10e8e4008c78868b1c7c5d543098bae0f3a175c88d03fd007e00f8ae10be22b9200fc01f15c1083e3689084803f007c533820f07460c241758a8d15ca0d14564442b8efe1da21a2c3f702e2062456c85d50a56546cab786d1153e103c12c931301e6018415583450513044c14442eb86120baa1d1c3a315c90f3e3c6880087472b8c1848e2d15910c26107801f034e299a107cae5061213a4527801f14ce05c41078ad9098a4c7c2958a8d107640b48ec8a9f04b2103c98980f300c20e8c186c11309ea1ab4144c07302a9083e144877f06120c345468a4f041e0f444298aae861b293c1ea82eb041f2b9418484e9149e181441d883d205a1edc562817d157a4a0c107870f155d0c263bb828995ca0a241848ae30ed22b64274801f14ce05c498f852b107640b48ec8a9f04b2103c030931301e60c341d1cac92132546a186c63d09ea01cc87d430995ca293c1ec83092af22b62184c309153e06cc14484e9061a293a184ca4f0c6a21dc816903509824afc354830885132a341448ae3149e035498e8aae85130a24527437187b60b641c0943e861b0f7482e886a8613175c3da883b25fa181c056852321610bae1648ac8851320944378823061906262f586c30536130406481610ac613ca00fc189153e0dc41448ac903122a7c572801f0fee0c24557840329c50a261848aaf03122a7c572801f107617e4201816d05d62b8c15c92410da629e443b887b20921f1c09992c105120e8c5278ae1263e182456c8523109d0e8e572874d07a21e1c16a82d7157a10141c2835506a219ec3978ae10de24c7c14d8ad885d70c245578189153e2b9400f886508061d340b683d305724904369923b14f221dc43d904915b21f1c09992c101ae0a243c382d505ae0bac55e8a4f080a0e1460f80c902c20d4409281f700460e76114923c8613062454f830906e30acc546430983122a7c57282b9057a1b4c53c8ac9209204cc1b8838705b21014a29829d1fde07e41844371826a2af20c4cae503120dc455783a3151a0f3c1ce43a3896610b42948ae086e312cc1b88a8d059210ac5644371890610b20c4cae515c606241b8439d85920b1456484d714f10dc65468371155e2b842eb83a286e30b24564839d15c10bde16c838305ed06265718ae50b6a2abc1e984d91592062412c8403081652441cf8a790fee0dc420944d989b22b822dac5f909062b242f68abd292216d22f6c3cd17e2) (q (ReplayFast.packedGroup 6 0xb445ec81f1084206ac3c184f3291917061658b1489e7066c38a950f0549131626285d909e6136629a84d889e7312493b8c6889b3176426bc4e524c5131629a84d6852313145b08b25043f18d429a955a821f0e8c210829103b6096420c808502560f843a7801f03564a4c1e1821f021e1cdc2e084d8821f335c1bd8b5d02421ccc67f93711e464bb4087829b026234b402180b31dcd087e12c874f078613cc39b85c128261e6410f842505a22fca2e0d4d320ea4472279c34b28be0a6a26bcb3f16c2556c562434b8f32207c1a584f30c1220ec2e0902d158a33da1a5cb3f24ee2d82148c085025606ac14885530256007c26b834b0f32207c3ac86f109e7109466d44d7803e04ac1d1808505224a4c210841907c21d3c16c87cb04b652b426b4291810a0a4414d86ff10a613cc66b8ca71a7633fc9b886211bf913ce00f812b010a1e341488853098b176439a85350de10a46095801f09e60a443cc881f0eb2131430485c1907620f481687b70c5620a466d44f38256007c04283a309e610841f085c10ac609e4a5145c182560e8c00881ab0832010c0938155087d158e0d19001063113ce27985628523335c6538d3b19fe34b45ae83d10c560b5c1bd937105221ed22b1c5630e6610843d28ee7057e21922b1d4750f32207c3ac80b3098913ce21084d788b61fc2262cd310b12327a22dc1cf209e09fc3b0938a82d3431c31a412b810a0e8c2f5845b2492495c326801f02d204ac070816f07c21d3c40487f1018609d431e840703320f0c183848b0e920e2a22dc169010a04ac070801f08b61e64064880888b705a400f84d9074610840b4808507c2007c22d872510121fc40ed87ee88b70e8c20c808502d204ac070882f02de0f843a7801f10121fc435f80c304ea13141e182df030a17020b4c01f02d2039c29a8085074617ac0b4924907c253a400f80e702560384417845b080e220c262c2751041116e27980c9100d05a61d1882f003e158c29a882f0746021400f85630842106409580e102de0f843a781690e4a1bfc39f8793008a19540f180c904e218241e1883b107e40c4816878f098a116c26b887503d21d2616f818489af2194655923f0dc21d22262d53d09ae2f2c43384c50f060b7c8c347938ac60f844078793100e2034a6e955b0f611e4e1f0880f057e1e4a407c4d7251a203a262c4c503d2219a42cd3c904491e4e2b1842108320f84064827d251a18241db84f3195609bc41d473f803e02141d1882f0256158c0b494a28ac734ec0948bc710b25374435416982d2182441d902d100e203440794dd0f61133e335825082d31d84210841901c205bc1f080c90d7e1ae413c82750c120c6441d903102d2135c279845b0e6e32ac0f5840303f21cfa0b4c06111020b7c43a412b810a17ac00f818302d204ac92b84cf074605a4203808507c204ac92b85eb249219340b7874f29d24bb41e1825f0f2504ae0b48183010a17ac00f812b0ac6133e26788088ac704ac1d1842102d2021400f8725101213c60c183e104b2076c91b412b874610840b48183105e0214095876120d237e427881f10496093499290bf24a513c6095801f010a0e8c0c18169080e10843b090691bf20f842b187050e1617ac278816f0e9e4bb41e1837904be07d4142824b01160194930886289e3148c278879882570e8c2108169080e060c417816f010a0f8400f8725269e04940958881278622140f8824b264a0d4492983b705c241d41514885a69e21ac29a88838c1220ec81688670f63203416587b12629220614d82590f3221d488e81e90e6e461c83a925290eb21ac410d53d0c1220ec818902d10ce0e7c410486b9a76335c5e383af19fd219ea9f8bca899f096426744f3aa7a1e64262926d09e5213e00c810f240105a60b48807003d05a60c1934f003e20bc042818910b21e6408d84c50c1220ec41f90310f5e116c427886501f605a2432c37b18f113165df85d50989218e29c85a51dda03e4784439d824a0e7414248599a76329ca128bc6909f116c9608caa909705bc23a939504b60182417c1a707450aa615492ef0e490a2614482a090532b1465a4821a1ae34023f7c25924491fae0618022898b13145e543a3803e0e8c3f744e18a821382175c3ed02de1d3c17545ed8bfe11a21d1c01f0746007c16981b31a36007c3f58259010a0fac3a7816f0bd615f468786c7107617b45da840f0efe48b40cc86bf01e6122a40fc5d90baa2d5240cc625183e006a1bbc08106ee059a40bc6bf0d7207aa091c383039e0b6499c81a3234a505c12d81230045203e1658b848fdf0b2c3f747a5857e1e92406c2cb18d1202616882cb17b1201e15f82cb18591fc615f82d117d112968c7907309491fbe1698c528fd70afc1698c908fc3502443c47d78d524eea3e4c4470ad51f163db902a8f631c7c6244235846a3a723acc75916c11e96655871f28011e7e3cf80b501662c523cfcc5d01622d523cbc5f30f2e116a3ccc53527991e2628084b68eb32d742db8b248ea30dbc7a547378ea242ca038c7510e6d001603880048d9b01c43c445b58d061d1a279d3ad21ae321a10fc2d1160504160828ecc810b007c042821f07470b4c68b42ab881a45bc366846f0b9a0efc950421f843e0b4c00f421f803e1d642da8085043e1e641558c5324ea1d7a155c5350bfe05c493a82ab197e) (ReplayFast.packedGroup 6 0x22342c58143099214643bd8538914f4c3c5f048a580de019412840a58bfa06940a480910736029419348a383a20932450d1ab04f51d5e6de87570d5e2d6a44fd3090355227612885fb08b214f47f08547228d024e12c9125012600fca0a489b90fa1e5ca8283889133066c0d548978842008244ac02d2ac5224e1db825b295918fe31f86e78dbe1b9c7fd47d182e61f42446c1ab08320e6a445ca8904fd19be0e7938b209d188e31182e508324ec22e2c1d10121081604085c4811f1e5c5bc8401011d080e3d5924721f2080c10293dc811f023c42a45c58b8a19bc74540f981f239e40808ecc90c33afc07d8f0e81f303ec07c8e72842f085c74c44cb84ba008c2658860910b219c14082990d89220e2c5846722d60572440d2850db1187630e845090fb2de42c48b6a86eb17ec22885090ca60dd428c487584f6219c409486ba24a479a433c2810ca209ea432d4050f9e4f3c78642199f36086475d48638426530c74a45c9a3061b6435d85828b370bec2fd91470b3600b41e142fb8b920bec1e1486180461cd4055485f8bae175465148578c52215ca954845a76207aa02cc1450452016241bc0c328960c9a2cdc2fb0b2e166c233908e905f2d3469094ed25f920a629585889043089c0ab480f8076446a406c0c70ef520261f19336900f2e442db8bc48fff49dc57f47f18c961a3a39ec2590e791fbe02291148fd73454662862b16991f6654d858915ad1dee21c81188ca705cca344021804206ca08cc1190182008a2c1c25d0501149675082191f21130e1128842885f0a0413f804904510f5e036908c874f14e441c8ff6871317cc97b437588ce1cd21a5c81720ad01de1b7807681ef05340a2802280574384015407786f632ca010c02101ee2b3c03b8c1f06962b7c32a882d156a0dd41e385d5071254dc53683f500490e264168ab506ea1bfc29e85eb0e9e05bc2fe85d1098e132411282ef08ca4c4c2d08aa50e2a0fcc3a2885f29c503de0d880770caa20b460f853d07120fdc2f5874f069600840b785fd0ba2131c264822505de11943f885a10baa1c5407b94e315590e26010834b00ee1d3c2f5882d1552195437f81b10a7a2b1c2ea85f102de17f41bd860524ee20fc55b878f2612052c3298744824b1874172407787120494010834b085e513c1eb8acf15d62b7c56b8ac30a4a01da1c4c1b1024a00841a5944f2612168c3bd83d7159e2bac561838906fa4e4c1d386ff067510be98481b087af49dc55b8e2d15810496092816f0a7a17941eb43c1a4fe44e419d412581ae00841a5944f0a7a10bc09284c30fd61c541e085a08987160c32b8acd09862aa22c1cacf15d6160c55a4125983e17941f4818d024a1f62217c42f269d1fae0108133017a499c5308a6b1c5a29b2217c0c3085d1f6621c81b08d771b0435d81ea8233046401147bd8e5a1cac88440f78f7a5492010c021266203da11ac23504391f3e07f80f91de910be0d887d50871086e7f68f9d2016086c81c41cba4be072c41b8fca876305241778229015502f605e87ee81ef06c401087d50bfa0fa42f28c1f056a4e4c416934f017a0bbc01187ff01ee168c3e7843908ce0ec41f7919d0e2a10bc98088070c1220fc3c787d900f2025c0e7831b06261bfc1ae87448fb3441c33d81cf29de0c6a217c5d70baa344c15d8ca281ef14f407b8e76804300841a5c0c902de1702010c02103620d2c98985fd07d205bc29e85e5183e10bc2d1802d100e478430484c9107a20fc42390350f1e1e543ec88090fd64c240778439050a42e23f5d54f0fd52026662924d1a411fae3f5841329c60f3467047d982de179401691e1098e195437f822508ca467438a872d0fb2218466247d98fd61d12217c5e50a7a05bc3ec862908ce00b48f084c9050a10ba1a5c19b183e05240a1834a900f14cc2968d2487130e243f58fb68fff103c3ff47eb86ce0dcc65d402182de00843c9c0c90b834bac225802c89871c0c0e4411984524282010c5f1036214f408c85d70baa17046698d13078e0dcc1fb84130fee40b43b8871f004233ec261814b0381170608c85d5183e179429e81b10bfa05bc3a785d10992131c17786550e161c1411284650fb216842d1855d0e2a19cc39683890b8203bc27d80910fd60fdca92887b10fa208c3ca86090a66538c66345c18be217f40d2845107de148caad87708233307c0d881190286170208ccc1f0bca14f40d885fd02de1e4c0d283b1076a0fbc2e884c90fe2119c011828502311fc629e85fd0b421c549804793983e179429e81b10bfa0fa40b780e901de10e4142818d02320eec16f85d10f26124c27d87d90b4645ac1c487ea8fdf030c17747eb82ba14cc68447b184b21e323d2c03d01c11e6640b87248f27124c3c946fd85be0d422a1c5430df91e4e2d087150cad1e361f493808eb344bca95473fa47a008a39ac0bd0fd51bc616f80608d131b4440246558efe495a329c49328b5190e52e864314bd1886562871f0c41170e13d827f0c8a21122e0c43902920d2e17782290d110a4609581ab021e02141d183e10e9e05c414882590c7a0d2c07985c28697043c04287690256007c06a834a8523007c095810f010a035414844d5870e5122262c12b0355043e00f84c5021e1352279c7152919131600f812b0746043c26285c10bb2136463486530a6a18242f8883b205a)))) (q (q (ReplayFast.packedGroup 6 0x3a52118c5a30a7a451c0e1845902920bbc1188445096e480c2b24231895a46ac199404382ba010c27d9293046206ac6d38ce88463014411880428837205c14040438086014400c841b0356070c60f9156883701440ae80430956128429b80210832108400c83dd270645bc01f803b007a126413d81a30b02143c20d404380a2057429b84590a46006402180150c1220ec818902d10fa1e5c5f794cf294a48fc38a81330d11010e028815d0a6e15fc2d1802108324c24021839b099203b48c286168087010c02387770b0314f436e457f8042106402883b10b46014422c8019088a12dc2ab869121d219b48979146876345bc0a1839b09920ec22abc6452979117e22f866d0b3906b636181ad053500562ea801516e1138622c917909c1142e5e2930f19f9138645e88ba89333de48eb9156864f066c193415d82ba008420c805100321ddc010874f04624a4c19381c28463066c0e1415d82ba014210bc5a30971057622c85a30b8902966118fa1161101462e785350032029411880210eee108420c8021012e17ec0288217005a0f74949815d064f512c1ee884d281e01b43e594412252407a118c0210eee0064052809702e217ec1ee8421033608c40aec697005a182441d902d064e020c0ae8eb70aae15743b591e10536183428581ca864f2f9431a8c0e80a30d64028806f228508c610b820786b2081c8ce40a58032025c01080190eee029429c84992605029629a80190d2e138401084210b8208c420c8777014a0c9c1ee92930356060c3bb85eb0d2e00b4a1686090afe20ec4168843098e40c43b087050ab24894385822508a2089c232867302ae22ec0e58133181e52945b740a5864e00b40b8916f2612080c74a942d0c12162c2c0883b0bc640b405280470396303c5628bf88b9f225429c45c19e0a03ec75044e19d7203ec78544c38b46130a055c1d12829006600c80ab00ca00841ee929309c206ac87f912901ea09ec2c2c0a9000233a2270c0190336008405580650832225c1ee84e10a4a0d36048834d0a4b074401d827b04fe0edc1a8877703f21afc46544e18156008444b80190bfa066c0f3808d08320d3621f85450b46215a0f3c0650122074401d827f0322079c9fc87ab2339079e45888a308ca41848ce40ab8032008444b9293015607043c981aa83834a4c29e819b0382079a055d2930a7a10641ee84950bf602ac2d1852508b2165c3148349281e01843bb40ab835617942fd92930a7a00b429c80cd01560d3444844958a7a066c0e0819b0bfa4a4c20c83dd00d612541a688c10eed0d36016834d0eed12560cd81a708320f74316825103a2074c0fc911511961cdc140843b902e1dda035c8b900d64672066c5fb11720334037806d114a192c8f887f0819b22e445791430cee192a055d293005a2264036819b106e03d402c80a90b9e192ca1d406ba5f2094433687f080330084066806b0156168c045808d02320064270888c81572254035c0ab2612033401083dd00d6022c04681ab11661702035c0ab2612033429e8021112e0f7429c843b092a4a4c0d585e5183e02440fb806b06ae1cb42c288be892b14f40d58c1f10ad10ee98488d50f464d9c0d5442f9a6e18ac67040ab819a1ddc05585fb0b4614e494985e30e9e14f42e885a30a7a125426381d10076010401e843b04fd02ae010889701560332086c5e30a7a49fc2b2810d0ec210ba28ec06700d63f8224ad0dd012201ac45d40ab8a7a02ac01d885700ce02448a38459230a171407694450942038c93f40ab87ba147429c84950116023405585c18bca0e740c6451d88321714035846508b222b428e40cd8042033424c92930b81130e112845f0d1612da066c021112e234c29e83dd019a168c3bb85e30986227431491470d16127c0a6814511aa1cac40b842f24fd130e2d1832711aa4f6a066c539064e1ddc46b80cc869b178c395872d102e1fc43b5834d04ba0892066d1130bc600b429e88d123c2119426484c701c6130c06648d7800e22ca46ac14d1165234e44b88d30b4614f422c889d228e1714345849f230a03b426394b9044a1dda469c897252614e445c853d0eee178c46840a58bfa02942e848d18bf6146c32592852699233e00381d1115e18b4338824a918b001c0e888c4919b2ca44008b1c91970edc12e83550e5607aa464c6d903d603b439591ea918f17f40a1822911692316316824b0d164242461c1cf0ac522e63d585ce8933031c45c4497892e1262460c35706aa19c478083b705c2205c13e44998932541a45fc8810a3522f62fd88b70a363e142d0872d110122ee2fd851b1f0a46142d048b98182032444648b788b221a245ac3a505f6165a055c41907ba22340d5825b015617f482785cd074a47aa459d30903561cd40c18145011122c60e888a3238a09fa457d0910fe1173eacb87f08b8b17ec28d851923d6131cac4451d88ce11943d585c50bf6147426485cf03221a3c228824d114609dc17180228b8b119c2e248ada59245ac2e2c5c504fd1fc612887f10495192e128824b0c9647a221dc43b0ad9203e121880f04fd1fbe2a2822905f514969da8628846b51cc0d5422fa0d21fbc13e422b811e21545f742178a4a08bc10b421d8f9e3c3210ac21d046a3a941108f968423037c10a822b04223e6210acfab042a3e42455cd1f28ed22a62fe80f32626) (q (ReplayFast.packedGroup 6 0x501219bc0190042005420481c10bfa069407c814302922032180c21b004200641f7822d912a005210dc0150c6e2252082c08b0956423442b404f8a7222e428d40358a720cf200ac0210032013c28a821b020a00d400a809727d21164a1893c123861d6200ac21b004200640278515020a005406b93b50386166200ac1050356008400c8035009e145429a821b04064a4c07f80f901da14e40c181870b8e0c041168014860303fc254849f0acd08b610a83010459023e9e085eb0e9e11642fd84a904ce13f43ac404f809e086c082808f2896507c00c802101ae0dd4a25929307ba13fc2028423066e070a27fd2470716161a047c04f08b2086c08281ab006a00841ee93c1288a023c8e1946d00ce1d62047c04f006a4f04291845904360414010801907ba03e40478405116623542118805068201e2047c0f9040613fc00ac01510fa023c453433780da0cdc05382772881166629c88390d2e0dd475d82331ff9161e10994c11d29144e29c80fe89ff0e2c1018862839b0e1c9e981cc89bf48b422c85fb07ba1d648a383b50a8e48d430c82770d161054128421b809e00841ee801929d2041410d8457a76a070a10dc019006a013c07685c704350ed622c85fb0eb2451c2a386190d16093a10dc459278211b41da84ad09561d648a3854704350ed62d1886080ab146c23287ab0d1e093a027c019020a06ac01a85710a7220e4802886501860ed49e7912908ce3aec027806f1fd23e6c3308457239e01521dac53901fe4d6c0484339a8f62c2461183b525f90576395872d02b9041600c802107ba102421181a7020a066c07484df2a0615fc00c803506720834124823d048614d402fd0051eaa3bd47fe8f9b01be48ac32d828d00bd137e082819b0afe04140cd80190a6a4dcc8b684fe820b00840d38409003200d407685bb09920e6c082853909be00f4020927e89bf00d407680190042069c0828539081213241cd85bb01f2038c4434105820a03fa22fc45f0d210dd629a8374876b3d0c05987ff16110dd600a889a8333066440b433d90724dca115c69d0cd61b6201ac0352526143400c802107ba0ed401a851309be4a4c2fd802123060dd4115874f004e24fa115c41507ba0c9c8ce872d04560cf2053c0a7225209ea1f7c3dd29d20fba284cfd91ffa4f547f443b5884651241da8ce889ff3cbc7aa81591d75137e01a802107ba0064a7484d3a3060dd21f7c84d03850dd628985fb10a221348ce435b927e0f749a98422806b00d444f835a86031054180435b86b614e427f85fb2306214429e85a30b2d0d6e00c803506b60416123810486b7006407f433584ba4e5a190c043004d091e00885fb2a0600ec2648587012108761ee828104fe0ecc0e8821c8457097436c421d876206aa0fdc4050e6d0786862944c81ff4e9408380ff1cf104163e78105043900d601080190bf64a4c1ee9131006a43a433586d90d1e1d4c12e869d098e116413e8519048e148c0fd4035a30644c401080190bf61b441ee8035066a078491685eb04f20c8426f8209045614f446a85a08457069c1ee853504560e2c20a83068457108c19983ef002a08aa0f0c035066a030c0108019004e0dd489883dd0a2a10140f0827d116623541db825d269a1ef41ad4375804e24fc01a9183004200640d385fb2526214429a81fb012e4fa422c859d0b4212ac7c24335a30644c42fd801900420f7419a92570a1248b219ad131004200642fd83dd004e222c14083b304ba108c36c881308ca19cc0c685b910d2165c29c84ab01f100d68c19131004200641ee94e910a2166401a83dd29d2069c2fd874f245a17ac13c832109be093c26983751f0a168c8a885a0806b008400c83dd29d214d49498599230621448988027127e00d40e7871303f6090c19a4035927e460c01083dd003253a4428820d226217ec13e825d0db24d340c381832aea134c01a83750b4620e22ccc5fb01f2460c1ee94e910a244c42cc922d09be038492b855d1069166689883dd004e222c140824327a507ee0fd93a48aff070c29c44d38a7213e404586530e6900d606f8f0d1f363ff4797900320f600d442484d28437086c78745098bd603842ae853d0909084629c88390d2e084219cc1c3012d07ee27c8ce881bb101c1ee912109ea03740fd88b285cb13d40fd8640845f09641ee822e823313d491c81188033008400c82e5011310840ed9293080e09641ee81ab01121ddc030853d0b46070c8a38349067112662fd840704b20f7417d85d109e203c42868185093213b2278c5fb224213d436b92e923da1682044c42101121dda24cd2cd096d02261ee840704b200b41e186250bf617ac29e8ce9183e131c24c80f1092606142868285259a13b425b8059011112de84793f30b411266312912109ea1b5c1128725108613c40f98284868f07ec27a43398bf6166c17d86f9246a1cc4232859885cb0064010842103b64a4c2fd840704b20f740798d1f0eee0bec3a783a510fe006498981431a3e008421081db080e0964949877700c20b9430a85fb01e60f743a783a50292421445581a723d20ce445481d1015618b219cc50900871d3c021415d86722112028c5fb0b3a16643ac83470cf6172c97940438bc6478200cc15d00a21ddc3a780430042108400c92930a7a168c0e185e3228e47842a384c9046206ac60f826722ae) (ReplayFast.packedGroup 6 0x193c14b403d94b616245364035806a014401e81c10bbe06aa028c0350c6e00f201fc09100ce467201ec02d2ac600d601083dd006a00f42028385007e014402c81f900de36fca2092930e6e10ea02cc05900ca03d405392930b0a06aa02cc1192896092c128800103a61a2c0f58777098e06449de911319d1014601a803f005a014403780f5252602a467481aa80a300fc01083dd007a0e14202803500a2019487f80cd2252219c39681910eed01460168035007e512c010803d070a1014125825103a641841a98357077208ec44c80a919d100fe01083dd007a0e142028051007e02340459293116604340fc823904f609fc1df805900d2232a086c3dd070a101404588b3011a046408681d308b2079c396835302ae0b7c39f41e78bf604640c881eb04ba2212086c24d04fe170c3458816819b055c1ab80ab21b900fe028802107ba00f41c28405007e07e40fb8239021a45ac066888a821b45ac13f80698d7e1dda01fc53900a2008401e8385080a01a40e9803f02321144086872d0d35046639594a8821b008402885fb0a720f7436c869d0d460974140851908ce45aa034c53907ba0e1412680690e5a418490281e680d3055c1ab88d504f50146010803d00d2014408c40cd84f609fc1db88cb0ec2205c1a7854280a307dc0fc83dd080a11641158777019a12a424f805111aa0432115c3850b46227208cc539007a01a40fc802107ba0464902868f03cf1914898877710221daa08cc02d007a01a40fb81f900420f741c28405006a18b40e981d12526016446581fb078607ac16f84cb035501a6010803d070a092c12881d303a20464034419183221cac0f588170b050646a548157083504661c282510d16092c0e983dd0bf6116406684a90eee232412e84c705320a041d68042819b11642fd88b727823e148bc888080d30084202906106a6055c1ab82df11aa053439f403d806a00f40348457004200f401a90ff00ca44a482783dd01ea02a444b944103224a4c2fd8539019a0c848a140cd81ea02a401083dd014e4a4ca20801308ca046431186c480d303340344119800217eca209293102e1d9468140cd806a115c01e4069806a00f444b8539019900f644b803511a604643d59195047209049fc806928a2184401e808d22e617ec28d944501da201425585cd09f900f6034802107ba024401d803d03560384445411991a6079c44b80350042022c04683dd08324a4c0d58119095612b41268001039e1fbc8a38629020a48d41e1827101c21dda08cc4590a22116404588b70b8a1384257908d211e046412641e78a72234c01a81e722a222ea0f3c8d3112e00d423384650356024406188b082330c740c64087953a296c0438a9680d7127c3c58564806b00841ee8409006a01ac1c2814b03ce0464032834c83cf01ac0a58021070a00d420483dd0a4a1252035c035004217f444b819b00d6079c08c42178a562b7a0f3c0650386024208cc021006a225c24a406b80d602340f3406b918a01aa01ac021006a069c9848421023222340b887770992010a08cc3dd0156046201ac021081217f40d2814902861084984825d006a08a208cc8c5119d00d60e880351146092c01d827f0aae046201ac5470f5642449a680350ce218b208cc1d11146092c115808d0a72187434740358a3644bc2cb84ab0a71006649f9352802b008400c80150c7a09641ee80350232085c0d5822d82c2032443a4217802a22ac08cc0350042006400a863d0127101c12c83dd0df6024c07981ab02c203242c880010fa20612049c38707ba096437d8699080e448427a81190cee08dc966833503d5015e12c912500ad00d601083dd002a101c04980f1042e015c01a41a987ba09640fd84070786017411684ed10ce11aa02bc25910d6228201ac2170126008400a9293003215c401a846d08b200ac1ee8259080e0f0c07980f101d618f40d582fb045a0e2c986827a805724fc0d48d651ca238ac313823300ae00ac2cf42fb81e603c4075863d080e09641ee83c300ba08b42768507280908f62fd863d080e09641ee835b05fa4db413d8185030e15142d1819c806b085c00a809301e603c407580212526006431e840704b20f7401a802d078608b60d580c30e6a11e416f838a842f005404980f301e2006401092930c7a0f74a74838703561ec410d82170486024494685910a1e45b419d421b87ba096420382fb01e61d3c2f5821b00c1085e0108015080e0f7412c809301e600640d587b1030a4b3494994e90c7a0e1c17d80f10bf608b422c821709da07d411b823f27e612dc94683c31ca239a40cc850f0d25085e22c850708d61a3410b422d802a0084203809301e600640d587b107ba4a4ca7482590c7a0e1c17d8035005a061c1e1821b89261262049c021002a13d400c863d224219dc10d901b080e0f740e1809283331d3c91685eb0331024e04985128437008400a84f500324a4c31e840704b20f740f48387047a0bec10d8459045a13c4a0c83c2845b086c01083dd002a13d400c863d047a0e1c12c81e92526101c22c85fb2832168c45a421b8042005427a80190c7a08f4289401586020054010822d066e50c410d433787ba17f40d38097066e0194a0f88990982109c29b845923ce110c27785b90b4219cc2e44337812e10242fe81a50cea5252116c3370032005411685370946))) (q (ReplayFast.packedGroup 6 0x2242fe8171021a066400a80cd033a1754a1c419d8be2181c41d82af205a2b14542410d802a0224157810c811302240668a98811317f40b880890333052c98481b301d2064607785eb0e9e14f4142803f11221c6c4214089819a2adc5638acf07f202220c3d28b1eba30da0aec5f10b5505661be86f6821b0aec5494105959a16ac54340ddaa862d2a069c5f105fd033600a809585a60252055c6af18dd029e0268d36812b0afc1658c28812730a405a8c8e81131c7c2ea92fe80d74a2c540406988ea038202bc1e300920114070402b80761e92013c24d23ca094200ac021004e02241ee84070846096400a805729d200aa02bc021004e0f7420380890846005412c83dd012608b411a402b845a22ac0d540158042009c04480152526101c1ee82590e6e037421194e900ae15c468f80eb01e206a4016846d08b200aa00ac021004e022494983dd080e108c12c809501e603ac07881ab002a0c1c9b68479047a00b200ac021004e022407981ab01ae4a4c1ee8407084600541c587b10436513c03580690c86100c93440958112009c2fd802125260f74203842304b2448427a86d7012a00c49b5901b243221448ce40958112009c01083dd04b2101c211929309ea448436b838b046e4a342c88095035606640c381830a1e51aa04ac02107ba009c0448407084613d489086d7071608dc2c8928d0daa069c98981af089221cc010802725260f7420382590a1e1b14a3586150b7a4c5a047cac120ba291a044c021004e101c12c808903b61ddc3a7929326b247dc23d40898042009c044853d080e09641ee81711156069c0799313210a108436b86d50eee010c11285e309921dac30d839b0d7e168c0e880ab0d1e094a02cd03500b1021e551924d152901e652e924d14d501ae5368aeb085a2ad2034ca6b15d63564560405f94da4c3c5614055a4ee297a027d0b7247e100452d4035807a00d420183ff1549009e010802700aa080c202804f07ba14f421182030bf60d643e9833f0b410156949804f004e00841ee85fb00aa017c3b4853d0bc6035483c8767007e089423280692892354c199821104ce21fa034c3dd0bc641e435f876701aa14f43a79293082a0e2c0ae85970b42157419388d501c2227a02fc0550bf64a4c027802700420f7429e805f0b46451c035944900d2179428e946c80d714f4013804f2526015400a805f0b46451c0e18343109a18dca27918501a6019e54b9277154901560278027002a019c3b4805480d3085495d821280cf00540138a71012a010453f405f812e00b497588390a720862027c0270042013c29e929308321ddc3a785e325d600fc9a6805f0386168c405914680bf17ec1ac92930a72146c193820680b3404c3e2404fa52600842108027002a17ec3bb874f25d6015402c8e950666025c02791aa80b34a4c3bb80430992178c3a7841908421a5c3f384590386168c19385c5011e08c40d5405594e229dc53f80518baa20a2027c5a30a39011e538858914fd01063698658806b0e2401e40278bf6009c01083dd006a53a41068015008213a4a24853d109a070c023874f0ed2178c55c853920f21d9c3ec86b9044a4a4c232804311223f84054850d25f219b42ac81cb0486540c02f4047802a008401a804109d2009c1ee94e9005a4a4c9758ab90a72134c80286df0dc2400c79e8ffc8083009c01083dd006a53a40d393b50386179429e816f0bf60054020802d25d633a444885391072143497c8f9b051a4012020ca5b152e3564552402780420f7401a8041289210540108035004e00c402083dd2892116431b85fb29d206ac94981a5029214f42d185970a8e4614076851b288a173403588c703a202341274041804200d4018802708b217ec1ee94e902de069c020842307661e3429e85a30bca165c01f80470892082464984df0942041493f40478a7a11642fd85a30b2e179431b83c103062212020c021082a00d40138021034e05bc01884590bf60f74a74853d0b4617940e18c1f0b2e00fc91a8041089248b41048061192609dc1da8275020a0632020c53d004e11642fd85a30b2e070c2a38133183e17940108035034e05bc31b83dd29d200540ce83c1127e060c1ce8ce904fe022c12284b90a4613e40698086807f1d4ca444027912a009a018c3dd039a1352013d293006214e401a802107ba17ec013842328920ecc3c6809108ce00fc4348f850081009e2fd9293006214e40108415004e06ac29e8c1f0bca0244233803f0083146c3398880804f14e441c824301be092401083870bf60f7401a820d04ca069c0d2880f048e1e8c1d8853d0082009c2c0858b0a11009e013850f102215b2018c02107ba00d4a749293006222e429c85fb009e21a47c29131230622049428227099d00c602381ab0a7200d401083dd0bf614f42f28031245a495c35f86b9044a1c1422884852aea157477c4031806a00540108047035620e429c83dd29d2513c75d87d9007a01440c18f2f02b200c41ff808680a30e9c2f28c1f004214e41ee8051031a0e742ad846700f208fc14b40518a7200841ee80590ade014413f4047802a20e40108035034e10542fe81a509d20f743ec805500b215bc02391412235016641c85391d760e9c7ec858b08e501560108035034e14e41ee94e9043a0ec40e8827b04ba014435f84492aea0152028c5c31116) (q (ReplayFast.packedGroup 6 0x1edc41d902d002a1754010953722462964536819726be05bc02a82c5080e1d3c2f58a57070a07c43c18119028a009e0358027030a00ac12581d903aa015a013c1f127fe07a411f802702ad01ae2fd838500d613ec28385d10b261e12035c1f103d20bb40ab40638362077441d90310be6435c00a81ab00d6018c0a6c2cb189d018e010801500d617cc41d903121ae018c0a682cb05a22f720a6c5fb0bd61d3c0b78407070a07c411e81190e5a08fc0c980270b1e3b6436480fd0ca20932013c72d03e207a415294db051646840a6858d0b2a193c2588026832708f40f882ed01ae141c0c982a302665362176c1f10bf60a94a6d84f9219508fe39293c905da07ac07e94d481ff1b4492d40638a5a005414387770c260bf40559003201e14e4236845909563fc4762806301023e8c0f88c232ad62f72055c6b3015501ae41d804f107608ec29690310be6435c00a87770c2603fc0359002847708ec29c40ff907640b491f86d120624b0406b802129ba053c076845909ee025c07f41dd836220ec11f81dd035508fe2f98523042e065441c41dd87be05bc010840703ba1d3c41d90310be6435c00a85d5047e2b0c54982c514fe0e140f88119047a1cb41808145029a0d241e1837904be03f4011802b04a10c060f88385080e44d4a6d83b705461434021423d83e2494c1a981330cbe1ab20eec83d206a20ec8169031002a1ddc309823d03ba5294960923f262a14ac09980d70da21c5480180ed09ee20120cbca612a6e296453683f7032d0bfe205910285fb341c2d58c4e85f714ac30442f98bd648b402d819c85830b0467042ef977216ac5c042c1a452200462142bb9eba4a2c62142978be23e1c3b6415d834e2d6a01ac1a717a100860108035052e2a7415d815d10be069c5c88ca5020a45240a78c9909c50aee01a8297194a00d414b8a9d0a6a005461580210be21d7c9378ca31646069c403823f820a08fa14bc297006a008415d8adf0552069c29a85a7178a49b49d642bb843e0abc0d3863514ca21ec411914910721822157c21f09d10aa62ec8b5a853314d42aa4297806a010415f8ade836f17c430294f9107a40d4372924d0dfe06dc55642919eba30ea147c14b03550a3656f8a4d0be253e4a5a860506e22ab2133c6d3216d099663b8f5d164500d6295803484c7069c536403584ca0b2c01a410d8baa043201ac26504c600d41338aa284cb098c00a803500422a0461893ef0d5e2c2c304883d206a493487382d1184a1bfc5e983870a7a1794096833b2975098e15f826305660992138c1a726bd099e160922884cb005454942638baa1622123c609107a1edc123425d950a16ac560424f8baa09242529277189909260698b0e848f4a2c2d58a528487034c5bf423d95d648a4549423b88b2053a11cc5f30baa4c3c68386f3197507365e888011749056e35786b3171101ae35786b31899013e082814e806b013c0ad88390c120054010823900d621043c880150baa069c11d87d9152600d4359823c80d7013c0ad88390c1220f440e87b70a7200542ea8021046e0afc035404f82b620e4304883d103a1edc29c80150baa00842c4806b0baa162400a81a7020a090c02741058e9e087426485e302de00fc2328467044a0412035c06b01a207349498ef50086108416584bd1dbe13741bd86a929463092122cb452516313a11ec683051e1bb20e0c37b0f01056e295815b0baa11640e085f10c0e20ec0a7803d002a08f4121414fa05a40c42fd9265294a053c98a42438baa08fc1658b7a847f17c4303883b206217ec93294cf294a053e2e38740809f17c4303883b205a00f402794cf0da21c540a7423d8baa16240e0414f8be2181c41d9031006a00f406b814f2949056e00a80210b46056a11dc5d50f2e08ea0e0c1c10a5a085a0adc53d228e070c2f183e10e9e05c420481430296010c01f84c904c60bbc1e1844502b648841828564838300540e08239954a0b2c61941c18472175411d83ff03823d9a11dc2bf14d908e6304883d0f6e00542ea8021034e08dc15f8c3324c62caa035c06b148508de52a8679152507360e680b3016a2c2a0e6d2af148506661818a5501722a4a0adc5e3106502261e483cd18c100860cc80210112073209cc15b027108b61f4822c846b14cc227412387d2048a119c5a305f108c61f387cc844710841114089899a0222115c6e90dcd08760b78ce88437011415442198eaa0212031c66900c508561db848c842710143e54211802a0a42104c06523cd081e12c81e88407102c20b41f7877e0ef20f3c36f062106463a7817119d213242fd814b03224c220f1caf301322f120e6c2d32871072e1f983f715490226044852d002a4aca0e0c133038506be00a8a8a8353175c1e68024832f0f240f64195880611642fd9031205a065c0ca80d702664f047c286d10eea16820d2c6cd102906761f382ed0ecd066604485350a562b1a0aec5d90baa2c8a082c2851085033600a8105158d024e6759229188902260d88089012600540668199079a0574a9183f702b105765408a9d02ba2a920cccaa3058e30c2066c09307e603341e68158819b024c00a808905760abc5484093811250cc0668c8f192a005454c8c29012604362d592290d6a16bc43640cd802a033495a4089821a022400a819907ee033454083c902b10666a918aa4821b) (ReplayFast.packedGroup 6 0x4ac2ea8159025617542f88605107640b47418079034e297a03cc5d50be218140d3883d206a20ec816807927da10a452d4059810e14ac14885d50be2181441d902d1d0601640d5825d023a03fc1658b0e81ff097416585d50be2181441d902d0b122c2c0798b0b05a220c407f8af884bb17542f88605107640b4741883d04ba290418880f3107640b47418a4710620b14368925b147d09763db83e10e9e17c43cd928b15062a141c082d926721c3ca5183150d42425a043c0590be21754302883d206a021c296825d148248a4529425d8f6e0c2c9458a90810f0a442ea85f10c0a20ec8168e83107a40d402c8087023a091c127c2cb1631091e146923a823b17542f883010c09021e2ea8605107a1edc12e8247049e290408e8a9080b314ac02c81ab081205c4010808704b20184081c0f3061a4c4a043c1ab0522016404385f10baa180441d902d1d0620f43db810305520ac2081c1ab0522016404385d50e9e0f741818589052a2c741c093391126040c18ec45b00610a562f88601041f20fc3c7883b205a08ea043c5d5010e17c42ea8601107640b41078830810f17c4300883b205a3a0c41e87b7010e0c443cd8589152a0e04146808f82fa046c387872880b314ac14885f10baa180441d902d1d0620f41ee81ab00b20c74047829506022d0a14ac5f10baa180441d902d107a1abc14a431d8baa021c15884a50b12322a158c589163d021e2c48a9680b30a440d58409010e016214ad0350be217543ae8391041e1dca043c0870be21754300883b205a0f743bb830329d20c141688b0682070b4457d40878be21754300883d07ba021c21482b114a61bcc52240878be21754300883b205a20f41889035052a040c04343118b12290a182c259206e20c41c886d1036a0a9c354822e860717c42ea8601060320f43db883b205a0aa2158c79b20ba2aca02cc5f105221754300883d206a20ec81682b100b214549f688cc80b317c4300883d107640b402c883f0f5e40d41ee84210e3a4fb44668b2905b20724176c6ff23aa3fbc08d942b15f50746140827f076e096c0e8846f06a90ac62f885d50c0220f441d902d00b21edc154c28d25e9016681a83dd010e0e0414a805927da290a14ad3ed1545021e9f68086852306ac2ea8021003e043c29686c7042220f4068879f0f6e3bd429c8589052203cc07c84ab1ded0a46616928b16490a361c8903684934f8c41d423f8e3a199a11dc71d106208de1bd82358dc21d1a0f1c1cf0cde140c18c41d98e463d842108f4a83171bfc0f3417b9d064fb45c741598806200a0a7d3ed16f5042638e952681130ffc40140278c2a11fa010c14f004e17ac3a7817b0bfa00540b780210211009e0138015031602240ec83f71c5a056429a8adc83b32b7c1638c62832b0fd4318418b8042009c56385350c1220ec816818b19ca2b1468a418b83b205ee01081b0829f00840d94139879617642f983f50c0a009409c8f66821b3d7465e40d3a06a0132066c1e3176500ae040836b02cd008601581a7004e008456f853502f50086010802b004e03340d3801501a617641658b1281a714d42f880151a3e034a066c02b034e009c010802b0be22934274828d263a53e456e8aad0e9e0432015c02b019a005401382cb18c503360138ade80570054013802b17060b2c532402b835600ac1ef80270be20054304883b108240c4816814f04760654027881b2582435c91f844d08ce11943bb8613019a035c36892e11fee400c40884c9050a1b6c0c68ffd046a220c0c58cee83db09a4838804c83bb2e0c1ea817d035f046c38784d0819b009c0d7944f019906de5268f5d155906665798f5d173905ee00a802718c62b7c15484d716b5055e1488b1281a7055c93780d31679055e0698c4681db40d46308b13249a0ac461d40cd836e2b72013c52b004e0334164801505a62a4a066c0270592077401385d505a600540f640278a56033407685eb004e069c3a780150bfa05c4084c77f24ae48b432686c90d3e429a076c1570596055c06681b30e9e005401385fd0042103c2ea80ed03322c6c2128609188620f4420883f021a1edc3d487af189e05ec1b7811b021214f42f1870f0ad251342d18c5a81db005401080270baa1b1c41d883d205a1edc40e823f01664bd411b84dd072212f442a86d101d908fe2f882d104922be40a58196846f1b1c41e87b70baa4bd41c886df10a9055e06680270baa00840ab81b3004e008400a85d5046e17c4303883b107a40b43db928b05da0b140a58197147d055e3a78015150e2a4c2f88607107a1edc127810d03d903b607980ec821b05c4984814b04260a5433f40cd804e1754010823f034e055c06680b5021a34840698d1f19d5033656785f10199055e00a85d51a3e055a11fc777002a184c068823f060202d43598efa860308dc2f88246847f005401380211a3e139411f42fb81a62ada176c0d3148d093e5208f5d150508fe11f9531046d08fe12785d503db034c54241dd804e076668f8020832f0e143c141938be20fdc0f6415798ae034c622414581ae536a031c387287900ae8a48838804f0bec00a8063005606c4013806b85962e2a013c02b0596008400a8063005606ac1ef816f080e17c4296883b205a17541218055070a07c43c1943d0232369c0a287770bd6009a02ac2d116d100ae031883d206a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3203bc2d907064f14237913480bf30dc2d58cc280ab045455b8047983e179402f403d806e0084007803d0d8e20ec41e902d206a1dfc02380d507463a0c2ea81b1056a1c74675863b2601011e0078021074600f4363883b205a20fc3c78037008e195437f81b100f601dc12c85eb02de103403082df183e10cc15540478042003c1d1803d0d8e20ec8168e8324ea015441890370da20e44023957919d5011e007877f0a5a008493a8047223a55e46024055a7da015463940778e3a01dc3a2407b8e3a4fb43a2837b18e5017e155819b01de03a421c8285215101569f6836d1929011e106837f01020e3c241403d806e1754010800f07460564530871d0a560bec14b86d310322a6201bc1b3001f003c01e81a700aa1754010803d025617bc023852d0c0620fc3d7803700be01ec1e2838701561ccc0a9811d176204ec3918750823b1754987814c81570e1ca3340878e2a08f203dc52d0c2602ac0434055804200f40958047006e01540d385d501fe01ec0ad806a81ff0b2c621407b85a20f141bd806b070a17542f7852d0c0620fc3d7883b20624d1c09b94f502ce046c165807b01c230cc10d925480bf0b0c0408b8b06fe017609b816680ab17542f7852d0c0620fc3d7883d206a017416080ff06f601541c287770c2602ac7df40558bde17540bd82fc808f00dc5498021007a04ac2f785d5042e16ac57582c514fe011c55a838728ce0292023c0371526085c010803d025617bc2ea8601058a29fc41f87af107640c42d58aeb06f6011ca55952105662a940d38a6d00be05448e88385028900de01e85d500aa00dc0a781d9034e0f7c11b8387023a00c20ecc14f0eee00c40d38236829f0084095842903b21ddc0a7838107be047608e831c83b310a4018814f834e088201bc2d1006d0156010803d025600dc2ea814f00aa1ccc0d3815302b62e945d8837b027607620adc5ef0c0a20fc3d7883b206204dc98791d102b632ea02ac74f034e04ac2ea85ef0c0a0b4441f87af107640c41ef805504720afc5cc82e50f621d241d54239a68e04dc8e880d7040e31fc0adc37b01f6059a02ac5ef0c0a20ec8188b7900aa08820a7c5d50bde181441e9035029e08e40ad423796f24c3c600422197de02245bc41cd827600aa0bdc5ef0c0a20f481a930f02b7069c0e6414f8bde181441e9035107e1ebc02e80ff107640c40d381cd268e474406b820719620db463f40ff97ee0db4611405580aa474202ec08106fe069c0b38137039900de2ea8021007a04ac052803715d61d3c02e40378baa0db455a82b5006d02960d3805e80bb17bc302883b2062069c536808923a22a9402ac0d705c9011e07081a7023653d4536403d804200f4023805500b214b433c8c6926164fbc41d883d18de1f943db870f25ea2d241c8839302360cc4268824480ab14b402a805985962c6a02ac5d509ca0aea023c5d5007a084429685ef0c0620fc3d7883d0f6e20ec3f283dd008e015402c82d1014a2d14584805d061d02961ee92f516920e441c9811b0662300426a83871185017626a83870236230a02cc5d50a5a17bc301883f0f5e20f43db883b104e1f94168805916762d1416b837b02761c8c1978331289a15ec1fc8f7e80b34bd4315839107260cc465d4055808e175401e82110a5a17bc301883f0f1e1ebc41e87b707ba008402a838105b2016402e84d5063a224c806405d961206bc5a44059810250ac1bf811b02ce134409986ff179a0a7202ac5d5042214b42f78603107a1edc16886cf0356542c02a82bf1655015631582bf18fd011e2ea803d042214b42f78603107a1edc1ee8777008e00c402a82d1067101561c082d9014a02042594047808e2d9c1b68b3a808f463c217403d8baa008452a801f261620f43db903525162a4c3f98aeb14aa008400f930b107a1edc7ae8ab5107e1e3c3d7883b0fca00f4561813b0e460dbc19781670e8e01ec11086810ec629fa01ec021003e2954985883d0f6e3d7455a80370e9e085c1ee9339070210a44498aa5063a0ae4023403794da017c04484291549003e02c81a7007a017407f8021025614b42ea8159001e0b2c121400f804204ac2ea81590d8e20ec816814f0be2101441886d100aa065c0f8803705460a9412f9127001e038202ac2cb00a9053e165814e81ff008401e805d02561b1c41d902d1d0620fc3c7852d0baa05640b780ff02f60b44203825910622db403086d10f62420c276818503ea0b8c40b88590e4903fe3a7812b07be05bc20280ff04b20b9403081fb05be20c436884ed00de07f439a834a81ff05649f683df01fe1c744188385052608dc5c6845b023b060c46140ff85a221f201ec1a700421754095815900ba03fc2f88605107640b47418a5914be14ac01e8831058a1b4452b819703e21ce401b82a52266449c07040ff804204ac2f885d50c0a20ec81681a71d061d3c0b785d514be14ac202803d04b20b9403082df183e061203cc72723e901760d3805d00f214b4010812b0baa0564309815b010f1ddc801900f0a7212a42558491093a40547628ff11fc6198c8c6959e80bb069c010812b0baa17c4302883b205a3a0c41e903502b21ddc9f6808700ba091c5d7405d8c7a09641ef816f0e3a20c436884ed00ba0d047344087907a40d441d902d048e2e5a03cc5d50be200840958605107a40d40ac82710042) (q (ReplayFast.packedGroup 6 0x1edc7ae813919a9009e698809916b6014c6988137080a17bc66a80270b522b7c29a860910760b448188827182e4d1c2bc8385010e3292013cd3101322d6c09b874f080a17bcaaa808924ce20ec41f8ca501ae40c43d782e515be0ddc60b838503e207a411e82a504c241d488c8026813317649858803107a0e443db8f5d02fa06bc66a40798042003c0038d311a6e175caaa883d0f6e40d40538c6300f22f140d38b5b0eae34447ae86ff0236134466a407987ba175caaa883d206a20ec8188137260e02249338391194a035c3ae86a920ba24fc1728b5a800f02ac003800f00420e8c01e8ce505a62aea01ec5f107fa1c9c03c85a92601001e04c80cd001e02ac01e83ed0bd61d3c3bf922d24ae1bfc061840d021a4ce435082f9033a001c13a81f7060e0384425820128a50436086870105a62ab2086ccbd158e1c741bd853517ad030e0b3805302f502660558021074500f604c80ab019a003c010877f01aa00f42ec8151168d00f6aaa803d20e6043204cc0ab001e0084687809916a902ae05581a70042003c05580c3024617c40a285a90bb201e459e4145801e555441d883d205a1edc7418635167a321481b883107221b440bf9085029d048e0d38cf7103e49da061c0c3015603340d3800f0be2048c2d485d909d20abc59185350e3a182441d882726de15e2091c00f081205c41f0874f024604e61c082d92672528c38786a1062a09dc84b4123aaaa20ec8168635107a1edc2f88265036e20c436882d101e644840ab927124b62c0206ec5e30e1e1c1a061c021001e02ac0d38b55103e17c498e8605199e20ec8168635193e10a400f927118b902ae00780210156030c00785f101ba16a41958079175103760ac955504922ea2061cbbf1ab233da055c0cd0156030c007832b01ba04fc53240ed86fe08fa06ec00f107e1e3c41d902d00a608ec5ce40c382b602ae066800f0156030c2ec80dc8187030c0ac9555107620f481687b70c6a06645c8842903b902ae00785f10042207c5df80ab16a9033606680ed28660b4ca2740ed819a048ca3d40cd819a003c01080852aaa20ec41e902d206a3a0c07681390326051467d4193801e55544238795107640b431a81931a26328c32b82cf2a121c5460a820319a5064e0079555107a40d402681d9008e314209cc0ed0247069c06640ed8042003c06680852aaa20ec8168e83107a40d40768139024605160ec8ce482732d6404c8d12824740d43db81710c6a01340ec8b47021a323c62882d9208a0f8c000803681db008400780852aaa20ec8168e83107a40d43db80ed167a33ec97e8825257e18d40568c470d5241a464240ed801e008406680852aaa20f43db883b205a03b45ac8f5d028a18d46698429194503b6204800f2aaa20f481a883b205a18d40269555107a048c1ed838105b203b40ed8fa11645048eaaa883d0f6e20ec81685f102ae048c98e830518ed03360078021019a175c15b8d2f087a40c441d86090a6a513a066c00f019a04e40ac9555178620f481a8193176607661fb8d1d0dbe42da0c9c159001e555441d902d0c6a2e445e1883d206a01345c1825907d23a0c5d4840b02de17c4010842914ca2e7429a83d3258a1aa449f82e507860b7c1689187032e2dc209cc02102560336a3d800f0272030c0ac9555178620ec41e902d0f6e40d47418635033220945d48b91170610a40664139a8f617c4007802116aa2efc09c80ab1a1d061e1fd872321a105ee19587011739059e1958bb280f33a0c09d8078807b00f466783c70325056e010812a82a31c04599414f957602c4623414598c2498c56e410d821a2d1a091cb5906da2cca08ec12106f6518206ec32b15e5030e5ad815915e502ae2019277263a4c047b38cf7072e333a03dc12128c101a604a92b280bf0b6401b400987e6538a003c009000e030c034405385b204b49a79465070608c201bd0350f6e4df2012c25f05fd003e00782d300a6003c01080370baa017c20883a3158617bc1b38605004a20ec1c987e5066100de010800f00a600dc03d809385922a4a03dc5d5003e17bc302883b206254d403d82b514d901ee00f85d50bde181441d90312a6a20f481a816f00f6102c12c8a6d156a3f04575806105be0b3c53f87b10866081a03dc01f0baa17bc30288470f2a2ad40e594e280bf0fc45614053801e10442ea802100a614b41d1871d29f5014e00785d50042007c01ec71d0cad003e010800f074649d401e8acf00a6017c01b805b0baa49d4567852d0c061d3c41f878f159e0e8c32a82d10dfe301c0f381b1024633b202fc00f007a2b3c2ea8021074649d42968603107a1edc3f58053107e1e3c3bf925703621bfc0f38ced008e016e1658c5680a71754567852d0c0620f481a87b710761f94690882f24763f041c88393198a200c5dd8331056a33b201ec00f00b60c9402d803d0042003c1d1927500a61b1c41d902d1d0620f481a80930f6e17540ac852d05de40dc1c892f5056a037202dc03d0042003c1d192750baa1dfc02f807b0a5a1b1c41d883d107e209c3db881d0f1e061c05580b5058606cc92b922d0dfe1aa402d864d09b6137438280570b661cbc38e87450e8615d47c7837b08e200e2055cb11186e223c92b407b8baa2aa4295879b0e3a0dec3008a49107e495c3c7939880bf014c29686c7041e017a029ca8700a6) (ReplayFast.packedGroup 6 0xb9c00b83db004215c420781bb011e027c20781710eee1ccc3a7870f07860c5c7b2812725ce0a2c0aa81a103ea192c9bc41bb870e0f6c16c948d03e207a4152825f223211820d0c1f50d16094206ec42107b60b9c00b840f03b61ddc06e94a30c72048a047c3b7051100860d08021011d06860cc808f810a043c06a4063a6d6089a029c2e701e6005a018c3db00c5009e20787d5275210cca4d839a802f023c00b802f001e0f6c0298027080a0e040dd91d50e1e0722013c0530ae2054c1ff9307206220ec30480890bae001c2b882db0342009c4298030804f0ffc98387c710f602242ec8635004e2d120d0c0270a6a2b02029c1a100a607263bb851480a7014c0d541a18ae2054c39981a10eee07242eb8041176204ec3918f60834315c40a982db000e214c01881a1007a01042ec8af083430acc5c54031a69e06849d4812d269e0f6c06a94a30e1e18e421086b709ce13ac18c81df08aa15ac2d284970061072615f8a6a8377046c1ff85ef0ae2022409b85a90c1e43441ae8715237254cc857408f801e023c26241afa526064a047c00f011e06aa0bfc1930041023e0d68020809f02b4225402f805e013c63c802f001e2e341958c7e809f00bc0078b8d0ae2013c63e81ed04223092027c02f001e2e3463f85f3002a2a54612853524e2182458e804f107500be0078017000e06ac0179331011e17cc0d78d5902fe101416c838104de20ec13486090a6a2a8a0d7caa518661d7c6584027826e009a0d6c16f032505fe64581ed184d023e5cb8a5b05322dea017c1ab011e0584064802f0359023e9d4816f0e9e0f6c38794a301aa18e4416934f025a1adc20c842109ce464427580bf063211e49b5856b03be07ac2d2846300631a2c04584b4805f0e1c064831c802f06c4007c02f0062005c0078c76802f00bc0188c7f0be22a5429a80170c1220ec8168ac505a231c45ef808f18fa1ddcab58c2507ba53a2047c02f00622a5429a8609107e1e3c41e87b7107640b463f85f10bce023c58e85d924e2309410886c3053640dc38e86ff0722216c0bf932f18e9023e0d3801680cf2cac585877d165100c60178017000e0f6c04781a7042200c452184e92616019c41e82d907023e844298aa2806304fc41f87af107a08441ed88530eee00c40d781bb05b20e047d082d117d906ee0dd803d05a22f820ddcc8d039a2fba0d7c21103922ca2047c08f03320f6c540801f034e290c274930b07aa019c41e82d907021edc7d0817d035e2a8a047c19907b6069c09f883b107a40b43db819d0bb249cc61981bb185a0b641c090371f420e440478c30833b0b2c5854017805e005c63981b3192e2a6429a8609107640b4562819c8393175caaa883f0f5e0f6c5218b2b007a1c7458f81c905b20e0417641bb986649dc613419d856a32020b3c4c10729042659c875f161900be017801702ce06ec108819d156a13a4084419d8376084410f8535000e182441f878f033a0a6c37f81e70aa632ea0cec609107a1edc0038b3b19c24bf4056844b033906ee00a812b0372001c0d381090efe175c3b48cc282cf00bc0dd8167156a310c26c8b3a82cf10040b341bb805e005c15f81b68373069c66241b7834e2aa20cec19d0a62182441d902d057e06da0ced511033906de31a8ab4833b33342db8aaa82f71544852415d82761c8c2bc40eda5fa4afc05687d6813f075ca43402f805e005c076809f080205740b3c2bf09d2099a0aec1a701db0c94076816703660574042803d0212175c15a8cea82cf03b45a680071a422b3c14c933118ad03b604f81710eee069c0b38015006202149f6887910f61e3c411813f01da28fa0b3c00702ce064c0424167a7da21dc43d90351046182429a80bb94a60134520409f834e0afc52a402f800e06640b3802f05661c3c14d82bf152500be2ec8199010a4c2c41e87b7206a05ec2f785ff099a05ac0b8819d0e960f6497e8d110eba02b401786ab089600b4852853b2302027c25f87a1057e02ea0cec2bf15d505ee026817a82cf17640b380d50212043a0ccc17103274bac01681878a6e08cc0e1417b8bde49c45754167810a1764084405f801e334a00ec14105b5005e15e801705a62a5200bc17b057a005c5518e2d1549005e0bd82bd030e084400b81670325005e1f1930b107620f4423902d0f2a005c166801d19622fbc64681cf00bd061e163818683272ca47168b2a830f30c47168c3282f7001ca1a93a90bfe528c9a784e705d5059e998800682bb00843ea93a90042130421c8637005a08720adc171286d055e0b087af207d05467558eb6829f1afc3858724828b17743d3402b82420594015807a82731a14343402b80561eb202bc3ed0bd648cc02b4123876e0b74245411d88be1a5a086c1b903761fb2066c1cf209e19bc10581a2818737cc3da40ab87d61afc323876a814f096420586f08133307c14290a90045021e1b1807b80f63d7203cc11d1eb900ae2d4903a804f061c2d4930e800f001c00780271a2a0b4c56f40278042003c0038d31004e33f409d802b16b6069c67e80211a622f1428585a9030d00ae010800f000e34c40138cfd027617bc2ec930b107a20fc3db87af0f1e3d7466a8adf005649c460b8c63070e062c0f140278042003c0038079004e2f140ae8007001e008403c8027178a05c41f0874f080a34c42ec930b107a))) (q (ReplayFast.packedGroup 6 0x15c54983df026e182441f878f0f5e17a41bd8165023611a42df805d15ae169434187e32191017629b81670882037c2b681c70ec253a453f403188160fa40b782590e6e0584064827b10ce000402487d10061014602381b08083101c2f4838503e2092c126823d023203f439690610516014c25384ad05461a74305402f870a536a007c051008205c401785f1000e01740448193001e084459292711859003e02885ff005e17c4003805d00d202242048041001e05c424d819b0a6a02540338b2907a64b143548167005a42942a082d115f63b9421f81470ef50256044804100ba0144007849b0336001c2a9819c8113014402e80070082003c0b88089148501a602e8007005e0104028800f02e2064c04a849b00d20b4c590409599222c941fb825680d3003c24d8a4280bb00bc028800f02e2069c02e817f07460454034809500a2069c0b8817f07460104007804719020764645406980a2001c0d3805d0312025202ec051000e069c01785f10082003c54c81cb06e654243fe88230c1206a42918111154500be028804102e201a4017805d000d01a655281a703b501760c98caa8083010409f816900b9010602e85f100a2003c98e805d00a201a40d384e9008101a6003805102e2064c1d1806900a2003c173809e80d3001c028817103260174007812b022a01a40288171032604ac00780470856075a02ec051001e01743aa800702e2064c0ea405d857e01740038051001e05c452a80898936043202ec05d034e014202ec051001e022402e40d983262d8202ec4e900b902265758acf00a2003c00487fd1046001c03fc6090a46044202eca5505062b3a017c02f09362caa028c07f0be20224108805100ba036410f810b16f5036603b808980a201fc10f802f0a6a083c304407f80ba2e6415f805180ba01440058a5c80a354dc02e8a5b14da476443b87b700a2299403f801f250606b451e407f80ba06ec02e8a5b14da0144532849b147a06241598a5880bb002c0d5805d00ef01dc003405d811214d405781870112001c2f9805d042232ac6199271035a2caa02ec187011214d44cb802f0be607742d481370c1220ec420883f2062209c40d87af0f1e0dec8e885790aee073402e816501b60364390845300fe047c0d241dd830e022429a85f30c0e20ec818883f0f5e03ec0174187868a02220b6cb610c5e061c5a94089800e02240b6801f154a00bc0c9914902de2a6c52185310c6505b61958aa48113001c0449293021b064c00f40898656001c55a810d15d6022410882b315250436086801f09821d3c2f9821d263a2952086c74f07fe05b4820880308621f0c81887c70b5a13a4567883b10f605bc1f681890c120434298813d0e1a2b5c20282d502ce112c1e186b722d1076e1698c9683b3175c2f783c7000e0dccaaa8161019206a441e811b07321f7c81a82f50eba07142fb415d83ce0c3c0ae86ff0236153207dc37b23a203ec02e41d786da2b020eac36d01090736041944d0d06187c2da41c9843a04aa044c5d7011106ee1b68a6a834307840d041a3aa5245aa0d0c5ef0a66180a09ec13d1585067e65d83691749066e5958115163d00de393803682e7102c92741118bfe0442053c173014d06160b8873c82fb00bc63d41758bf622420aac3b31195049e1f58562824705cc4274111886a0baa086d5571525042e52d927115d904262f7811081f32acc0888aaa81db044453540b782122912031c5f300c6181200cc75f1771001641d9031294a20f43db85d907aa0064aa280b7021640c40b6874d0806043400240cb96622aac9398c38817f1ecc2bc40bba776420204fca55148a1c04524408f8a6a0a7a026c53514a500e60268d18806f1f84741403188d606141534005a94a00149604025803e2f649388b02802f05d4012400b801606c401b82e7002e001c00581db0842076c0188039035501de0d6812a80eb064c0954037800e01d400581b10a2a0b9c00b803103564d3c05f93a9025a4a4c0c9815305b6008c0c280370b4a025c15640378bc2110429b845d248a3e1401b856c80eb002c0d582e7002e06c420383db08421ddc9a780bf275204b4a51870f0c7220b4a3286b709d60c642b5848f05ba048c0ef85a500a62292031d1c7107900e612c822c80430a94150866b051500661ea85d902f9002e173801701e60b9c00b9313004215c417380170032018c03b873328e204b49a783e5081e023c005848704b2420c0e782a104fa0bcc18d400b85ce005c03180210ae2006403b800b025a179401c83a1005a1f0438887c880730b9c00b809f0032018c0cf8077041a00842b881710b4a11b42208039214a01d496f40398c4e00e470a4077a65a01da031c2e7002e006404f80310365014e345868d03d5006602982e7002e4c4c010857105ce005c00c81a707ca103c0b89393056a0e34047821528ba46f41508063054d00de388870908d500660d982e7002e03cc00382e7002e103c04f83db084605c401b825900321b049b5848a806f049c04f83db05ce005c20784230a2a008498985ef0ae20b9c00b8133105629bc005808f019603e42748605107a20fc81a87af01760d740b2811b006e2b0493b8aea806f00dc8dd85e1206a1edc07694b7006d049e06a809f800e027c3bf40dd83aa44b40d1409f85ce005c989819b05ce005c98980dd070e) (q (ReplayFast.packedGroup 6 0x310c3c7805100b632ea012c02d00322ce400c802d00c60f845228535167617c40078609107640b45628b2d00b20b4457e94dd032e07c45778899054a53140124063805a006452282d3165d010602084ed0da20b4414b84f315f9013600f9271187900e60798171020613d40c2804119710016016800f050e0014541402d809a17c498e804d005a00e42f883090032294c5a1803d010a001c562862110f61bfc411947f0c5e2d42026c02d00720134a5a85d9001e341c043930f02664c4c5e84039805a018c01c4067801e08441ee85292615018ea5a85d9001e018c2f8931a80c70f442ec849b024202140318d1f17a100e601c85d7005a01342f883ce807300b4018804d007200641278a5280730064003800f081600e40b8804101e613d2020c25907ba07ec0fe86bb0081013600c8a55009a2d9a020c93f0081013600c800706da4934437882302d900e6007825900322bd41cf883b009a1822016c0390be200b4018931d00ce01a40359541037901ae0038019035e2cfa033c01909d25342016c0390be24c7401640558be2019a016c05500620f8401c805900d200b416880258be2003c68f8019021e53a40124069800e0f842f8802d00cf1c7402ec1710e9e003c98980f30bfe04cc0ff90a50a4614ec05f4059801e0064028800680ab00e400c800f000e015400f80591a3e28f202cc019001e00c40038051148200e4a6e956880ab17c400c84e90c0a20ec413902d001e20c402a86d1262603cc2ff81332886113428b4055803213a40ac8a3c807300e42ec83d10936001c090842500c614d400f819914d900e62f1801914aa001c02c805500722d141bd8609107640c41b48af702e20364304883f0f1e1ebc420881b1076209c00380190bde07340ae844116a5016e003821103160a6a02cc01914aa0b4c5a640558032001c52a800f00b201463a786c3008306ac0b8840b04b20f7483483c3018e030416f8433068e008a01cc53514a900c600c81b2805b06ac00cc03100720064005802d150608440288040805b0b2401640398032002c55a803185a600b6003816f00ea00b40d38039007a00c42f8802d0032002c003800f1966014461b875f0bda330a028c0470059010601e8aa6807300b400c800b037100d661a819717a900c60168019001606da016c0350032002c003800f005a00c42f880390bae001c0b78040806300b401a85d70032002c003800f174a17cc29a87790c0e310c41d90310062067a020c15900e900e63af8b7d042200f40188b9a806b0064005800702de00b401a8039174614d4057819319b100e6003816f00ea001c005800f0afa006419582cb16f900d601680190016001c0078ce10afa03fa016c0190016001c0b78ab514ba0cac03a4019800e05bc0c9801902561c04016801905a62bac0ec8092805b00640168035000e17b4007403585a629b2016c0e50033001c0b78193003214d4304883f0f1e20ec8168035047604aa00dc71d046a20c200cc019006a001c007801b07a606d43548477034e175c35487550be2001c0b7819302ce04ac0ac8a5901da298a00dc019034e006c00c80350016001c0b7800f032604ac08a802d14d6296452f805708d20dec38e85bf0072298c2988a730b6900e600384c10a6e01a41628a56805b0cac01a401b806a001c00782110afa00c408a8ac0803301043aa83d3006a175c2f8800702de003c30281b5107a1aa481a80550032064c01c4019806a17c4020875500a2003c00383d3036a1aa42eb860500aa20ec413811502b200640b784c102ce00b407985ff2626526c8528071026614ec2bb844d0a4211ac22393bb018a006c67181091889006600c8b8080ab0fa412c933c807300e4629405180820f4c01a81b50d622a1c108805503610106003816f00ea010401a8007001e014429a80af0c122ee441d883f205a1e3c1bd871d106216d4368907d1a190146003800f0bda06c2020c03500822b3455b877f24ae1bfc31040418082003c0d88d1f003d01060208acd006a001c3bf925706f61c7437f874510ba208c03f4041806a0cac5304035806a001c0b7804100b601441e985d70bde555441e90350eb61d74354875f001e001c23b81a700b9016e02d8041006a175c052405b808200d4003816f00b601441e985d7000e003c2f79555006220f481a875b0eba1aa40d3875f00bb555441f87af000e2e2c09b816718b6020c0d082f102c5016e003816f00a2175c003800f2aaa00c441e80d31525010601a800702de01046768363159e01442eb80070bde555409d808f107e055c62b4041806a001c0b7804100a3064c10c4041959e175c2f7808f00a2315a01ac04100b614d4033806b1a0e017401a406b801e001c2be860900ee003c003857d00d501de41d903106d20532033c067000e003c01882cb18dd019e03b800f000e15f4033806b834e01aa033c609107e1ebc41d903101f5016e0208d21000e003c2be805a8083001c5678aeb00821d3c26081a714da04f40e440418082148c5678aeb0a622b5c007800b000e15f402b8a93098211a42df806700d30e140f8824b049a12bc38b404180822b3c56181a714da0176936836880832b3c131805d00162b3c5758211003e2a4c02b85f3000e003c304883b20620104033c2c514fd017602e8263159d01765678aeb0016003c2b880070062) (ReplayFast.packedGroup 6 0x16c3a6800d01be0dec1e8812102d6002409482d707fa0afc02f93131be604cc3d681648023003c2fe8171008a030405b874f0a3d003e00482cb0012003c26680d1004a01e40d9802d084200340b880c101ca0484297837b1da23b7c15f82d10a72058404f853d0086178c0e185a301e60044263861b252e012c2614079801e023c022c2cb0011009605980b5011d003e0078025008a03cc004837b014201e409982bf00ba048431587b90f5e070c33e804080f30afc02a805d07fa1c7c0a240458012003c012800500f2026c0d9840922de04cc02240a1857e04fa04dc009057e017203cd313036644840c284f502661b4416a81e5008a022409e83fd06f61c7ca018328808b177403c40258012347c01282bf02b900962668019801200b40d9874f261203bc210841f0296347c206817100321cac3968817004a0f0c1a8815522fe074c13f93650c5a178c0554025876e0b7c13e8281008a10e200cd30901de052c68f840d0bfa0d5c1aa83b705be0b8400c8359233900660fc88170141003e004800d0196003c68f800a801f00240068137036603241fe836f0e3e002c98980f32242061409986d105aa447c3b7400b857e05f2004c171035e002403185db0012002c031800d01b6200443887950e0605441e9800f004a347c0b1400b8012018c0d38077001a52d406d40098136006402c83e1001a036c1bd800900ee05c40c98043029a002c0b48d1f2612052c21081630a1a13ec0e186d31f5a149c026400b8bba1d341e883fd0016030c0b1400b85ae0ff42ee874d02420f440b5800b1bfa1ed43ee887703020acc0698787015a031c0e2825504f5026e00481b2803300340c34009834e054402c83f7001a036c1b980090266052c0b4819b05ae0cb43f487fb29c500260d3815100b2003406d83c72626058c0c8816900161fdc0044011881e522c1cd400d802a05c40c9800d003205c40d380111156067a008c07707b60e1c0e79449013602b44398011017a1aa497d80630e9e049c3b280e323c102f60e7827d07524e1c114409b819a116c031400d829a00640d380c701a2003468f8026801b05a4063836f0032069c03b928b0f7e21c49148063001a009e1598162801b1d3c02c816907fa00640d3807725161ed41ea816b0e9a0f6c20481712626522c0a18149004637cc16a91bd078602e41628069070e03740cd8ee70cf6003200cc1ad002a06cc0a88027029a347c0b4836702fe4c4c0a481b5003202f406381a90792026c2094019802a05341f2818d01c2174c00c83cd08261fe481a875d24521aa482b80c6836b060ca458474835f064c0a641ad802a054415e8162835320b4031400f82a20fcc0078412818705ac1b182d701863d7203dc13b005700ac2d3807a8043090401040018776000418941a5834e03b40b480db00b2066c38c41a182d2036c08a805881a70b5c090950c801f0df41bd800f01a5067e03482b902c504be115863f0dc61bac80840d581aa1c3c09784d10efd00160028322833b0014324419b800a07ba0c5c0050ddd000e0028002830f00141b0417f800a53da0b6c00519fd05a60028abe82c700145504161800a30ba0afc005172905760028cac82b300146994157800a2d8a0a8c005159505360028ada827f0014644413d800a2d0209bc005196d04a60028cf8823f0014678411b800a341208cc00518c904460028d26821b00145e3410b800a2d72084c0051a7503fe0028bbc81fb00145e040fb800a2eb207cc005174103b60028a6881cf001468540e5800a30fa06fc00519a1036e0028ab081b3001466b40d3800a3302065c00519b903260028cde818f001454740c5800a312a060c00518d502fe0028b86816f001462f40af800a2fd2052c00517d5027e0028bda812b00145ba4093800a2ffa047c005162d02260028b64810f00145a74085800a2d5a03fc005166d01de0028a5080eb0014610406b800a2c12034c00514f5019e0028c0c80c70014573405f800a328202ec005164d016e0028d3480b300145744055800a32ba028c00518d9013e0028d28809b001456a4041800a327201ec00518b100e61bd802a806b1994135826d1dad00c60a880311fe611f47ed403189023f42012c00515620094573402d800a039a012c35f157d006600287da802b0014094400f800a1fd2005c3650b61001e9bd80058016009400a800f000a001c25285f10bae00b400c85352652181c3ce8c3b107a210435487b7206a206c68892fd1b7a046c05686ff294210dc220848901950096007800500ce00c2003c00f002a17c401880050eaa00b4003806715061ac407c804f25f5003e00a85f1006200142eb8755005a00640078a45016e14d41088007260a00f45778b2d02e2010200ac031000a00b400c8ab516764ca40338c42800b00b400c800f004a176401880590be20014559805f0a6a49c46208211002a4c1401e803917450016012805900620f84002805100aa17c42ec802d0032003c9388605009a20ec93b902d186a0b44147803480ab17c42ec802d000e49c40ac871d00ba2df2028c03107c201642f880250bb2003c10880070d861c7482b8605260202b40af400580620f8402c85f1004a17640168019001e001c93b8aa70c0a01440028a5d00aa347c0264059806200942ec802d0032003c55a8ce10a6a001c30484d7107e)))) (q (q (ReplayFast.packedGroup 6 0x1c408c80030b4a07ac38e8fb50cda3eca00dc0490076069c00a8001001605e43da87b9205a1ebc00d804180a2063c008803b0002010c0d38015008207049f685f50266065c0b0401b8076069c00a8001070a002c0bc87b90f1e1ebc3da902d031e0044021840d07ba512400d935d0381006e0c780110076000402181a7299a0afc02a837b0012006c08740498596000201dc18b000100d602f93ed00b5007600e87890a71002e01a8121001500d60d9800703560056000801505a201aa00ac009021600041c2803500ba03cc98981f1291a00540f4814702820a9438a807f04be008c04486d1013a17d4340876d10f20deca6b4035857e0002014c1b100430164024922d0e4a0044033802101f20324195810f279201da010d3c90022015c392922d00ce01cc16280010076101c03c807506f60e140f8803529aa00a4125802100a6315203cc32b021e01de3858705044a11ac0fe872d084205ca039c1770002023c02894dd001d019e000803b0596018e0628d5900a1012e09b804b01f101660248047000101260d8874f0092057c02a832b1ab200f409f4049a45a1c941f6816f27920964008874f080e009c02486f50e7611ac99081ea809b03ec0008005002203e408a810d005a369c0c5816f0e3e0dbc14d884301fa14bc15f815f004e1074210804d0afe3eba01dc2cb017d0086a79840703e200a4a6a824b0c8e00ec010806502ce0242027c2d1057e0b2c04a815f040e023a026c0fb07fa004407c8363000200b43a7816f02ee06c4210871f009a3f1491a82bf059600bc0af8259011d013618f81530e3e04cc37f801101f201f43f4884310f20f5c8468dfd0ede01cca4c815e80930fac3b09224808f0afc1658160808b3d1c7d485731f69010e00580848083002408c40038d06000a01fc40d008900de20681d0806300b4000402784b20f7420383c2804b020c0014017802e39b200fc24b23fe0d5a00ec0310976000a007c2cb05a2027a005c00b001e0afc0bb801502fa096400e80488017002c00a813707fa032200ed4cd03d1003e00a82cb01c9002e00a800b019605dc00380c922b203e400480d90bea40dc38e887710f21edc83782bf02fa03cc98986ad026606142bc80e50b52498a005c015001600548ac80f922a6003c1ee905d10ee0324004908501b21b44a41400f802a003a00bc10702023b7a008c015000300040d88017003a0ad40084001802e01640d380ed003a00441c08001042a007c17b8162803f007400b934f01460f9400882d907024e1c10a812d003e04ac0b782870326464440480ce800300740088381002e0f940b78213025a000200fc017034e03b41958058802301640088017034e03b46ac81688023016400f806302a20f340128169032a03b401387f7205a3a0c0084027803e018c0a8869502d1007e00f8325003900962fc8024803f05a400b81a700f203b200ec01d0362009c00b8009008e068400f4027818e00741648150804b0094076401d830e369c00b81a701da00dc02c87770806007401e9037205e009a01ec14f183e17940b7812b039214f4082803f0bf6132407b85a10f7a0262013c017034e10f4076401d80b2031c0138017034e03b401b94dd003900ce1428032805f106420f83c2800701dc00180e6805721cc3dd4003809a013c043819d000e0dec01e80ff00060afc020948d299a023438a802f022204cc015400380ce025c00186970102010c751404f80ee039c0d380ff007b00f4027407785a6013201ec077007a06741d7811f009a5094020949105a2019a03bc2cb009901a6352882080930b440574037834a005a003c1ab002e005401b811b027a04dc0248401027e00240b680070bea00e2024c009002a04dc090837b07a2046c0b6903710ee21e43db87af290a05e201bc1b30356005c024803700d200241b28109000e01ea01bc01501920dbc38f83fd002a00b400480d90e6604e409d8687084202bc01b86810d061bac7da81e504a206742558fae80d3005c0d58009022a043c0164049802a01fc0048089022a042a00bc1ab002e06ca00ec069058a031a00bc01d02c601dc04d8169002e036c02c80250092016438e801f011b533498440498012007c01cd313026600e200ec077013605a400b80db06f604841e88059004a1d34204817102d60a1c20086d323b221dc43c90350f1e414c031874f07c2178c004801f0e3a22242da81390d0e1bfc02680690d021dac1c2801d014201240468252814304c436582df0fa20d5412a86a1264e1e1c09182e904ee3dc200ecf210ac23c8a00bc059004a05c416c83db0702005c8ec8877003a3e84031401d87020f6c16c874f29461c3c109831504e60acc0634017803a0e041ed82d902c6483428a8da70eee005c06a80228137026c02c802507fa1c7c3b888790f1e1fa418f85710e6615c402c83fd0e3e0c7c0d0836f06624f5c0f3813b07b604e434382d503ca1bfc0348681070e09447a592e7062d00962fa809a801b009400680b68137002400f408f817e069c047408581f2069c03f40799ab20162025cd590191011623786fd0045010e210802c80330dec1bf80ae802300241d1400d801a053405c8076801b02d40588084801300340d3818b00110036004800d0eaa0012007d32901c900360068157001e056c042400d801e00440cc81590032) (q (ReplayFast.packedGroup 4 0xf2006c1a70596011c00780bf00a25374031400b80320dec06480f900965094a6e817c801304d404940038036000c01d81a7001a0094004822f040d002600d8001000a063c008803b0086003400481a7002a0f442f1800307c21dac38587050dfe002c1c2840d02e200ac2b0803700d202b4030827d02f20b540e28e568057006c0188da700020014008803b001a00942ff85e300060f843b58705070a103401585390d4e089402981f904a24dd404e808b007e03a412d83a4805700c400d8001000a063c008803b008600340128009021e069c00a83d10016178c00183e10ed60e1409790bf006e02b401581790f6a40b401a852f1e561b7c7944025800200142a9800d807600040188da7000a178c00183e10ed6069c0068001001605c42ff84c102ce05ec2a4855f004a02ec0d18e80801b00ec0d38015031e0044000804307a2002c00d800d02f21ed43dc902d0f5e0b2c020401b8002006c0074003800600040078003003700ec00080311b4e05c416882bf014a002408180268007004401d81a7002a00040c7838500860f4400d80b300060f74a24865d00b600ec0d380150002002408785f50e3a00e415f805e80070004024803b034e00540c7801100860f4400d80ad001a0dec028800100760e140b880050d6e1af42ff80090896) (ReplayFast.packedGroup 3 0x4074111801c8033011c00a81a70022002c21086b90d7e00240c480130bd61d3c1ef816f230e00640c6912925de09d4037802f0496006c102801d812a01d4a1280a48037092c0df801f024900660099187021e17ac3a7816f0306005c28284fb0a0214e42e8854f0a9614fc00e804500a647fa00ac1a70012035c3a7806501ea02a40e482bf00aa3bfc0af4009834e0024007c2bf004100263b0800d0d7e1d3c16882bf001e00240d38177009e0132007c16f00aa01d43129121004e13d400c82e308d500261ef800f002a101c312912109ea0964368846b20924b3400480198f6207cc01140159ab204fa007c74f0656))) (q (ReplayFast.packedGroup 2 0x4fcc338820902ea088c087807506560252007c5eb034e00ca005c1a700161d84007400b8bd60f7c3b581a70022011c00481890026002c00a8019003e01bc00e806d08421afc008874f02de0084125801b0d2e047401784a904ea005a010c2790afe005a00ec4212896229400e401f8e9e03d4054821c803b) (q (ReplayFast.packedGroup 1 0x1c002c005005a17ac3a781a702de0044004800b050e101c0148761001a1afc013825901e203ac00792ef0e6a029c171811702261e6423582a303ea) (ReplayFast.packedGroup 0 0x818b000e001400181aa800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37707 : (runProg 6 (evenMask 217) (s37707,get4 s37707 0) p37707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h56 h60 h64 h72 h76 h80 h103 h106 h112 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7810,(R u1 Z4 1)⟩,⟨Z982,(R Z4572 u112 112),Z982,Z982⟩,⟨(R u29 Z1568 29),(R Z5362 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6542 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z158 12),(R Z3978 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1145 u88 88),(R Z4799 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨Z2628,(R Z6757 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z365 24),Z4196,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1337,Z5079,Z1337,Z1337⟩,⟨(R u103 Z2010 103),(R Z5697 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2947 60),Z7087,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z696,Z4379,Z696,Z696⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z7542,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7852 u64 64),(R u65 Z32 65)⟩,⟨Z999,Z4686,Z999,Z999⟩,⟨(R u80 Z1651 80),(R (R Z5411 u112 112) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4003 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z4821 u72 72) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1857,(R Z5554 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6831,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4236 u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u103 Z2029 103),(R Z5752 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3007 60),Z7244,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4426,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1478 29),(R Z5242 u112 112),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2241,(R Z6232 u64 64),Z2241,Z2241⟩,⟨Z3372,Z7625,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z4753 u72 72),Z1025,Z1025⟩,⟨(R u106 Z1749 106),Z5441,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2531 49),(R Z6640 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,(R (R Z4047 u72 72) u127 127),Z283,Z283⟩,⟨(R u24 Z1212 24),(R Z4847 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5603 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z6873 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z550,Z4292,Z550,Z550⟩,⟨Z1395,(R Z5133 u112 112),Z1395,Z1395⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5960,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3067 60),Z7330,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4468 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5280 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,Z7728,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z4773 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5479,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z6700 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4152,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R Z5652 u127 127),Z1957,Z1957⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6986,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4328,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1415,(R Z5182 u127 127),Z1415,Z1415⟩,⟨(R u106 Z2180 106),Z6020,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3195,(R Z7397 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z933,Z4519,Z933,Z933⟩,⟨(R u93 Z1530 93),Z5328,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6500,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3566,Z7761,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7817 u64 64),(R u65 Z20 65)⟩,⟨Z986,(R Z4587 u127 127),Z986,Z986⟩,⟨(R u93 Z1582 93),Z5373,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6552,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z164,(R Z3983 u72 72),Z164,Z164⟩,⟨(R u24 Z1151 24),(R Z4803 u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1844 u44 44),(R Z5527 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u60 Z2648 60),Z6771,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4203,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1345,(R Z5087 u127 127),Z1345,Z1345⟩,⟨(R u103 Z2015 103),Z5708,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u106 Z2982 106),(R Z7145 u44 44),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 Z713 80),Z4399,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5220,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2223,(R Z6168 u64 64),Z2223,Z2223⟩,⟨Z3327,(R Z7556 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R Z4692 u127 127),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6596,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4008 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z4827 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1861,Z5575,Z1861,Z1861⟩,⟨Z2734,Z6840,Z2734,Z2734⟩⟩,⟨⟨Z502,(R Z4251 u127 127),Z502,Z502⟩,⟨Z1381,Z5113,Z1381,Z1381⟩,⟨Z2043,(R (R Z5782 u112 112) u127 127),Z2043,Z2043⟩,⟨Z3025,Z7267,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4435,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3395,(R Z7698 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R Z4757 u72 72),Z1035,Z1035⟩,⟨(R u106 Z1756 106),Z5448,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4853 u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5611,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),Z6893,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4306,Z556,Z556⟩,⟨Z1402,(R Z5143 u112 112),Z1402,Z1402⟩,⟨(R u106 Z2165 106),Z5988,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7347,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z904,Z4479,Z904,Z904⟩,⟨(R u29 Z1502 29),Z5301,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6408,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R Z7732 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z4779 u72 72) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z1810 103),(R Z5498 u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4171 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1316,(R (R (R Z4897 u72 72) u112 112) u127 127),Z1316,Z1316⟩,⟨Z1968,(R Z5658 u112 112),Z1968,Z1968⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6996,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4350 u112 112),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u60 Z1420 60),Z5193,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2185 106),Z6048,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3208,(R Z7500 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z957,(R Z4535 u112 112),Z957,Z957⟩,⟨(R u93 Z1534 93),Z5334,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6516,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3575,(R Z7775 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7833,(R u65 Z24 65)⟩,⟨Z991,(R Z4603 u112 112),Z991,Z991⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6565 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3991 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,(R Z4811 u72 72),Z1161,Z1161⟩,⟨Z1849,Z5536,Z1849,Z1849⟩,⟨(R (R Z2676 u120 120) u124 124),Z6800,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4215,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R u103 Z2021 103),(R Z5720 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u106 Z2992 106),Z7165,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4404 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),Z5226,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z6196,Z2230,Z2230⟩,⟨Z3335,Z7580,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1007 24),(R (R Z4706 u112 112) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5429,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6608,Z2522,Z2522⟩⟩,⟨⟨Z261,(R Z4027 u72 72),Z261,Z261⟩,⟨(R u24 Z1204 24),(R (R Z4833 u72 72) u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1865,(R Z5586 u127 127),Z1865,Z1865⟩,⟨(R u56 Z2749 56),Z6848,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z506 u76 76),Z4258,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1385,Z5117,Z1385,Z1385⟩,⟨(R u56 Z2047 56),(R Z5806 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7277 u44 44) u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z4448,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1489 93),(R Z5257 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3437,(R Z7711 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R (R Z4763 u72 72) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1787 u39 39),Z5455,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6672 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4134,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z4859 u72 72),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1937,(R Z5620 u112 112),Z1937,Z1937⟩,⟨Z2787,Z6906,Z2787,Z2787⟩⟩,⟨⟨(R Z560 u76 76),Z4316,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1407,Z5155,Z1407,Z1407⟩,⟨(R u106 Z2172 106),Z5996,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7363 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,(R Z4494 u112 112),Z921,Z921⟩,⟨(R u29 Z1506 29),(R Z5312 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R Z6424 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R Z7741 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z4785 u72 72),Z1127,Z1127⟩,⟨Z1821,Z5509,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z6724 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4186 u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z5061,Z1323,Z1323⟩,⟨Z1974,(R Z5667 u112 112),Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z7011,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4364,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1424,Z5199,Z1424,Z1424⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R Z3234 u64 64),Z7518,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z967,Z4548,Z967,Z967⟩,⟨(R u29 Z1554 29),Z5342,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6528,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3593,(R Z7790 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7842 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),(R Z4619 u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1642 80),(R Z5403 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),(R Z6574 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3998 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1190,(R Z4815 u72 72),Z1190,Z1190⟩,⟨Z1853,Z5542,Z1853,Z1853⟩,⟨(R (R Z2680 u120 120) u124 124),Z6810,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4231,Z455,Z455⟩,⟨Z1357,Z5100,Z1357,Z1357⟩,⟨(R u103 Z2025 103),Z5741,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 Z3002 60),Z7207,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z750,(R Z4418 u127 127),Z750,Z750⟩,⟨(R u29 Z1473 29),(R Z5234 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,⟨Z3351,Z7606,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R Z4731 u127 127),Z1018,Z1018⟩,⟨(R Z1733 u42 42),Z5433,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2526 49),Z6624,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,(R Z4042 u72 72),Z267,Z267⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4839 u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1869,Z5596,Z1869,Z1869⟩,⟨Z2769,Z6857,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z521 12),Z4272,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1390,Z5125,Z1390,Z1390⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z5855 u112 112),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R Z3051 u127 127),Z7312,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4462,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),Z5266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,Z7721,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z4769 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R Z5468 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6684,Z2575,Z2575⟩⟩,⟨⟨Z302,Z4144,Z302,Z302⟩,⟨(R u93 Z1281 93),(R Z4870 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z5641,Z1946,Z1946⟩,⟨(R (R Z2835 u120 120) u127 127),Z6951,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4322,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1411,Z5163,Z1411,Z1411⟩,⟨(R u106 Z2176 106),Z6006,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3180 u64 64),(R Z7381 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z925,Z4508,Z925,Z925⟩,⟨(R u29 Z1510 29),Z5321,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3505,(R Z7747 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1140,(R Z4793 u72 72),Z1140,Z1140⟩,⟨Z1828,Z5515,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z6747 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4191,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1330,Z5073,Z1330,Z1330⟩,⟨(R u103 Z2006 103),(R Z5675 u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2934 113),Z7029,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4372,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5207 u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2212 u44 44),Z6096,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7531,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z971,Z4556,Z971,Z971⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6534,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3615,Z7803,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7811 u64 64),(R u1 Z8 1)⟩,⟨Z983,Z4583,Z983,Z983⟩,⟨(R u29 Z1569 29),(R Z5368 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6544 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u12 Z159 12),(R Z3979 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1146,(R Z4800 u72 72),Z1146,Z1146⟩,⟨(R Z1840 u44 44),Z5522,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6766,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z366,Z4198,Z366,Z366⟩,⟨Z1341,Z5082,Z1341,Z1341⟩,⟨(R u103 Z2011 103),(R Z5700 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u60 Z2959 60),(R Z7106 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4380,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1441,Z5213,Z1441,Z1441⟩,⟨Z2220,(R Z6144 u44 44),Z2220,Z2220⟩,⟨Z3317,Z7543,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1000 24),Z4687,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1654 u88 88),(R Z5417 u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4004 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z4824 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1858,Z5557,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4246,Z491,Z491⟩,⟨Z1369,Z5106,Z1369,Z1369⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R u60 Z3009 60),Z7246,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4427,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1479 29),Z5245,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u106 Z2270 106),Z6244,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3375,(R Z7626 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R Z4754 u72 72),Z1029,Z1029⟩,⟨Z1751,(R Z5442 u127 127),Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R Z6644 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,(R (R Z4048 u72 72) u127 127),Z290,Z290⟩,⟨(R u24 Z1213 24),(R (R Z4848 u72 72) u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6876,Z2780,Z2780⟩⟩,⟨⟨Z551,(R Z4294 u112 112),Z551,Z551⟩,⟨Z1396,Z5136,Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5964,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7331 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4471,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,(R Z7729 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,(R Z4774 u72 72),Z1091,Z1091⟩,⟨Z1801,(R Z5480 u127 127),Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z6704,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u39 39),Z4155,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1299 93),(R Z4892 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,Z5653,Z1962,Z1962⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6987,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4332,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1416 12),(R Z5185 u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2182 106),Z6024,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3196,Z7490,Z3196,Z3196⟩⟩,⟨⟨Z934,Z4531,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5329,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6504,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3569,(R Z7762 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7822 u44 44) u64 64),(R u65 Z21 65)⟩,⟨Z988,(R Z4588 u127 127),Z988,Z988⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6556,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z177,(R Z3984 u72 72),Z177,Z177⟩,⟨(R u24 Z1154 24),(R Z4804 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1845,Z5530,Z1845,Z1845⟩,⟨Z2664,Z6793,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z408 1),Z4207,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨(R u103 Z2016 103),(R Z5712 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u106 Z2989 106),Z7146,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z715,Z4400,Z715,Z715⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5221 u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2224,Z6172,Z2224,Z2224⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R Z4702 u112 112),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6600 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,(R Z4012 u72 72),Z244,Z244⟩,⟨Z1200,(R Z4828 u72 72),Z1200,Z1200⟩,⟨Z1862,(R Z5576 u127 127),Z1862,Z1862⟩,⟨(R u56 Z2736 56),(R Z6841 u44 44),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4252 u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1382,(R Z5114 u127 127),Z1382,Z1382⟩,⟨(R u56 Z2044 56),(R Z5788 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3041,Z7268,Z3041,Z3041⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4436,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1486 93),Z5252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6264,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3427,Z7706,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),(R Z4758 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1761,(R Z5449 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4126,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z4854 u72 72) u112 112),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z1917 109),(R Z5612 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),(R Z6894 u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z557,(R Z4310 u127 127),Z557,Z557⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R u106 Z2166 106),Z5990,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7351,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z906,Z4480,Z906,Z906⟩,⟨(R u29 Z1503 29),(R Z5302 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,Z7733,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),(R Z4782 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1815,(R Z5501 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4172 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1317,(R (R Z4903 u72 72) u127 127),Z1317,Z1317⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7001,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4351 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1421 12),Z5194,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u106 Z2186 106),Z6052,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3209,Z7514,Z3209,Z3209⟩⟩,⟨⟨Z959,(R Z4536 u112 112),Z959,Z959⟩,⟨(R u93 Z1535 93),(R Z5335 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6520,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3578,(R Z7776 u44 44),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7835,(R u65 Z25 65)⟩,⟨Z992,(R Z4604 u112 112),Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5385 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6567 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z3992 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,(R (R Z4812 u72 72) u127 127),Z1167,Z1167⟩,⟨Z1850,(R Z5537 u112 112),Z1850,Z1850⟩,⟨(R Z2677 u120 120),(R Z6805 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨(R u103 Z2022 103),Z5723,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2994 u124 124),(R Z7169 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4414,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z6200,Z2231,Z2231⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1008 24),(R (R Z4707 u112 112) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5430 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6612,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,(R Z4028 u72 72),Z262,Z262⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4836 u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1866,Z5587,Z1866,Z1866⟩,⟨(R u56 Z2750 56),(R Z6849 u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z512,Z4260,Z512,Z512⟩,⟨Z1386,Z5118,Z1386,Z1386⟩,⟨Z2048,(R Z5809 u112 112),Z2048,Z2048⟩,⟨(R (R Z3048 u124 124) u127 127),Z7285,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4450 u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6288,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3439,(R Z7712 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R Z4766 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1788 u39 39),Z5458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z4135,Z298,Z298⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4862 u72 72),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1940,Z5623,Z1940,Z1940⟩,⟨(R u56 Z2796 56),Z6912,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z561 u76 76),Z4318,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1408,(R Z5156 u127 127),Z1408,Z1408⟩,⟨(R u106 Z2173 106),Z5998,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7375,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,(R Z4495 u112 112),Z922,Z922⟩,⟨(R u29 Z1507 29),Z5313,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R Z4788 u72 72),Z1128,Z1128⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z6730 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4187 u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨(R u113 Z2927 113),Z7012,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4366 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1425 12),Z5202,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2209,Z6084,Z2209,Z2209⟩,⟨(R Z3235 u64 64),Z7520,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z968,(R Z4551 u127 127),Z968,Z968⟩,⟨(R u29 Z1555 29),Z5346,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z6529 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3596,(R Z7797 u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,Z7844,(R u65 Z29 65)⟩,⟨(R u24 Z996 24),(R Z4620 u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1644 80),Z5406,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R Z6575 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,(R Z3999 u72 72),Z194,Z194⟩,⟨Z1191,(R Z4816 u72 72),Z1191,Z1191⟩,⟨Z1854,Z5545,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6812,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1358,(R Z5101 u127 127),Z1358,Z1358⟩,⟨(R u103 Z2026 103),(R Z5742 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z3003 60),Z7240,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4420 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1475 29),Z5235,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,Z6216,Z2238,Z2238⟩,⟨Z3352,(R Z7611 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,(R Z4732 u127 127),Z1019,Z1019⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z6626 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,(R Z4043 u72 72),Z270,Z270⟩,⟨(R u24 Z1209 24),(R Z4840 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1870,(R Z5597 u127 127),Z1870,Z1870⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z522 12),Z4274,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1391,(R Z5126 u127 127),Z1391,Z1391⟩,⟨Z2083,(R (R Z5856 u112 112) u127 127),Z2083,Z2083⟩,⟨(R u60 Z3054 60),Z7318,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4463,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5267 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6368,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7722 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z4770 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),(R Z5472 u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),(R Z6688 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z4146,Z305,Z305⟩,⟨(R u93 Z1286 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,(R Z5642 u127 127),Z1947,Z1947⟩,⟨(R u56 Z2841 56),Z6954,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4324,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1412,(R Z5164 u127 127),Z1412,Z1412⟩,⟨(R u106 Z2177 106),Z6008,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3181 u64 64),(R (R Z7382 u44 44) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,(R Z4511 u127 127),Z926,Z926⟩,⟨(R u93 Z1527 93),(R Z5322 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,(R Z7748 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R Z1142 u88 88),(R (R Z4794 u72 72) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,(R Z5516 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6750,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4192,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1332,Z5074,Z1332,Z1332⟩,⟨(R u103 Z2007 103),Z5678,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2939 113),(R Z7030 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4374,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5208,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2214 u44 44),(R Z6100 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7539 u44 44),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z979,Z4567,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5354,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3616,Z7804,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7814 u64 64),(R u1 Z18 1)⟩,⟨Z984,Z4584,Z984,Z984⟩,⟨(R u93 Z1580 93),Z5371,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6546,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z160,(R Z3980 u72 72),Z160,Z160⟩,⟨(R Z1147 u88 88),(R Z4801 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1842 u44 44),Z5523,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6768,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u24 Z369 24),Z4200,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1343,(R Z5083 u112 112),Z1343,Z1343⟩,⟨(R u103 Z2012 103),(R (R Z5701 u112 112) u127 127),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u106 Z2978 106),Z7120,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 Z711 80),Z4384,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1444,Z5216,Z1444,Z1444⟩,⟨Z2221,Z6148,Z2221,Z2221⟩,⟨Z3318,Z7544,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R u24 Z1001 24),Z4688,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1659,Z5418,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4006 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z4825 u72 72) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1859,(R Z5558 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z6838 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4247,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨Z2041,(R Z5760 u127 127),Z2041,Z2041⟩,⟨Z3012,Z7248,Z3012,Z3012⟩⟩,⟨⟨Z776,Z4428,Z776,Z776⟩,⟨(R u29 Z1483 29),(R Z5246 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6252,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3382,(R Z7629 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R Z4755 u72 72),Z1030,Z1030⟩,⟨(R u106 Z1753 106),Z5443,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),(R Z6648 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4849 u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z1906 109),(R Z5607 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z6877 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z554,(R Z4295 u112 112),Z554,Z554⟩,⟨Z1400,(R Z5137 u127 127),Z1400,Z1400⟩,⟨(R u109 Z2122 109),Z5968,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7345,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,Z4472,Z883,Z883⟩,⟨Z1500,(R Z5284 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,Z7730,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R Z4775 u72 72),Z1095,Z1095⟩,⟨(R u103 Z1808 103),(R Z5494 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R Z6706 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4156,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1304,(R (R Z4893 u72 72) u127 127),Z1304,Z1304⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨(R u56 Z2852 56),Z6988,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4336,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u60 Z1417 60),(R (R Z5186 u112 112) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2183 106),(R Z6028 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3198,Z7493,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4532,Z936,Z936⟩,⟨(R u93 Z1532 93),Z5330,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6508 u44 44),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3572,(R Z7767 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7825 u44 44),(R u65 Z22 65)⟩,⟨Z989,Z4599,Z989,Z989⟩,⟨(R u93 Z1591 93),(R Z5377 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,(R Z3988 u72 72),Z183,Z183⟩,⟨(R u24 Z1155 24),(R Z4807 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1846,(R Z5531 u127 127),Z1846,Z1846⟩,⟨Z2670,Z6795,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨(R u103 Z2019 103),Z5715,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2990,(R Z7151 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z722,(R Z4402 u112 112),Z722,Z722⟩,⟨(R (R Z1464 u76 76) u124 124),Z5222,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2225,Z6180,Z2225,Z2225⟩,⟨Z3331,(R Z7565 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R Z4703 u112 112),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5425,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6602 u44 44),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,(R Z4015 u72 72),Z247,Z247⟩,⟨(R u24 Z1202 24),(R Z4829 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1863,(R Z5579 u112 112),Z1863,Z1863⟩,⟨Z2743,Z6842,Z2743,Z2743⟩⟩,⟨⟨(R u106 Z504 106),Z4254,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1383,Z5115,Z1383,Z1383⟩,⟨Z2045,(R Z5802 u112 112),Z2045,Z2045⟩,⟨Z3045,Z7269,Z3045,Z3045⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4446,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1487 93),(R Z5253 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z6272,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3432,Z7708,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),(R Z4759 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6664,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4130,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1218 24),(R Z4857 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1924,(R Z5616 u127 127),Z1924,Z1924⟩,⟨Z2785,(R Z6900 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z558,(R Z4312 u127 127),Z558,Z558⟩,⟨Z1404,(R Z5147 u127 127),Z1404,Z1404⟩,⟨(R u106 Z2170 106),Z5992,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7352 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z907,Z4491,Z907,Z907⟩,⟨(R u29 Z1504 29),(R Z5305 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7734 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R Z4783 u72 72) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1818,(R (R Z5502 u112 112) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z4183,Z343,Z343⟩,⟨Z1321,Z5059,Z1321,Z1321⟩,⟨Z1971,(R Z5662 u127 127),Z1971,Z1971⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7009 u44 44),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4352 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),Z5196,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2187 106),Z6060,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3232 u64 64),Z7516,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,Z4546,Z960,Z960⟩,⟨(R u93 Z1536 93),Z5338,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,⟨Z3589,(R (R Z7781 u44 44) u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7836 u64 64),(R u65 Z26 65)⟩,⟨Z993,Z4615,Z993,Z993⟩,⟨(R u80 Z1638 80),Z5388,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z3994 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1186,(R Z4813 u72 72),Z1186,Z1186⟩,⟨Z1851,Z5540,Z1851,Z1851⟩,⟨(R Z2678 u124 124),Z6807,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨(R u103 Z2023 103),(R Z5724 u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2999,Z7180,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4416,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5230 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z6204,Z2235,Z2235⟩,⟨Z3339,Z7586,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,(R (R Z4708 u112 112) u127 127),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5431,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,(R (R Z4031 u72 72) u112 112),Z263,Z263⟩,⟨(R u24 Z1206 24),(R (R Z4837 u72 72) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1867,Z5592,Z1867,Z1867⟩,⟨Z2754,Z6850,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z518 12),Z4262,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1388,Z5121,Z1388,Z1388⟩,⟨(R u56 Z2050 56),(R (R Z5810 u112 112) u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3049 u124 124),(R Z7289 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4451 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R Z6292 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,(R Z7716 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4767 u72 72) u127 127),Z1042,Z1042⟩,⟨Z1789,(R Z5459 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4136,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,(R (R Z4863 u72 72) u112 112),Z1254,Z1254⟩,⟨Z1943,(R Z5624 u127 127),Z1943,Z1943⟩,⟨(R u103 Z2829 103),(R Z6925 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4319,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,Z5159,Z1409,Z1409⟩,⟨(R u106 Z2174 106),Z6000,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3158,(R Z7376 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z923,(R Z4496 u112 112),Z923,Z923⟩,⟨(R u29 Z1508 29),Z5314,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,Z7744,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,(R Z4789 u72 72),Z1131,Z1131⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6740,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4188 u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨Z1976,(R Z5671 u127 127),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7015 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4368 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1426 60),(R Z5203 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2210 u44 44),Z6088,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3237,(R Z7521 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z969,(R Z4552 u127 127),Z969,Z969⟩,⟨(R u29 Z1556 29),(R Z5347 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R Z6532 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3613,(R Z7801 u44 44),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,Z7846,(R u65 Z30 65)⟩,⟨Z997,(R Z4675 u112 112),Z997,Z997⟩,⟨Z1645,(R Z5407 u127 127),Z1645,Z1645⟩,⟨(R u113 Z2512 113),(R Z6576 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4000 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,(R Z4817 u72 72),Z1192,Z1192⟩,⟨Z1855,(R Z5546 u112 112),Z1855,Z1855⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4234 u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1359,Z5102,Z1359,Z1359⟩,⟨(R u103 Z2027 103),(R Z5745 u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z3005 60),Z7242,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4422,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1476 29),Z5238,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z6224,Z2239,Z2239⟩,⟨Z3357,(R (R Z7617 u44 44) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z4751 u72 72),Z1023,Z1023⟩,⟨(R Z1736 u42 42),Z5437,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2529 49),(R Z6628 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,(R Z4044 u72 72),Z281,Z281⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4843 u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨Z2777,(R Z6863 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z531,Z4277,Z531,Z531⟩,⟨Z1393,Z5129,Z1393,Z1393⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5862 u127 127),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3056 60),Z7323,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4466 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5272 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6370,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,Z7725,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z4771 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5475,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),Z6692,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z308,Z4148,Z308,Z308⟩,⟨(R u93 Z1287 93),(R Z4874 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R Z5645 u112 112),Z1948,Z1948⟩,⟨(R u56 Z2843 56),(R Z6958 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4326,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1413,(R Z5178 u112 112),Z1413,Z1413⟩,⟨(R u106 Z2178 106),Z6012,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3182 u64 64),Z7390,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z927,(R Z4512 u127 127),Z927,Z927⟩,⟨(R u93 Z1528 93),(R Z5326 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z6448 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3563,(R (R Z7753 u44 44) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3886,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1143 u88 88),(R Z4797 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,Z5519,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6751,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4194,Z360,Z360⟩,⟨Z1335,Z5075,Z1335,Z1335⟩,⟨(R u103 Z2008 103),(R Z5679 u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2942,(R Z7061 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),Z4376,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5209,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2215,Z6128,Z2215,Z2215⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),Z7540,(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z980,Z4568,Z980,Z980⟩,⟨(R u29 Z1566 29),Z5357,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6538,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3618,(R Z7807 u64 64),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7816 u64 64),(R u65 Z19 65)⟩,⟨Z985,(R Z4586 u127 127),Z985,Z985⟩,⟨(R u93 Z1581 93),(R Z5372 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6548,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z161 12),(R Z3982 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1148,(R Z4802 u72 72),Z1148,Z1148⟩,⟨(R Z1843 u44 44),Z5526,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2647 56),Z6770,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4202,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1344,Z5086,Z1344,Z1344⟩,⟨(R u103 Z2013 103),(R Z5707 u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2979,(R Z7127 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),Z4388,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1450,(R Z5217 u112 112),Z1450,Z1450⟩,⟨Z2222,Z6160,Z2222,Z2222⟩,⟨Z3321,(R Z7545 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1002 24),(R Z4691 u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4007 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z4826 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1860,(R Z5572 u112 112),Z1860,Z1860⟩,⟨Z2731,Z6839,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z495 106),Z4248,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1380,(R Z5110 u112 112),Z1380,Z1380⟩,⟨(R u56 Z2042 56),(R Z5774 u112 112),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z7254,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z806 80),Z4432,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1484 93),Z5248,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6256,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R Z4756 u72 72),Z1031,Z1031⟩,⟨(R u106 Z1755 106),Z5445,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2550 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨(R u24 Z1215 24),(R Z4850 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5608,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u120 120),Z6890,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z555,(R Z4296 u112 112),Z555,Z555⟩,⟨Z1401,Z5139,Z1401,Z1401⟩,⟨(R u106 Z2164 106),Z5980,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7346 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z894,Z4476,Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5298 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z6400 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7731 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1096 24),(R Z4778 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 Z1809 103),Z5497,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z4167,Z340,Z340⟩,⟨Z1307,(R (R Z4896 u72 72) u112 112),Z1307,Z1307⟩,⟨Z1966,Z5657,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6990,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4348,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),(R Z5192 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2184 106),Z6036,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩,⟨⟨Z941,(R Z4534 u112 112),Z941,Z941⟩,⟨(R u93 Z1533 93),Z5331,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3574,Z7770,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7826 u44 44) u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z990 24),Z4600,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1593 93),(R Z5381 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z3990 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z4808 u72 72) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1848,Z5533,Z1848,Z1848⟩,⟨(R (R Z2675 u120 120) u124 124),Z6798,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨(R u103 Z2020 103),Z5719,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u106 Z2991 106),(R (R Z7157 u44 44) u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z724,(R Z4403 u112 112),Z724,Z724⟩,⟨(R (R Z1465 u76 76) u124 124),Z5223,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2229,Z6192,Z2229,Z2229⟩,⟨Z3333,(R Z7566 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1006 24),(R Z4704 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6604 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,(R Z4016 u72 72),Z249,Z249⟩,⟨(R u24 Z1203 24),(R Z4832 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1864,(R (R Z5580 u112 112) u127 127),Z1864,Z1864⟩,⟨(R u56 Z2748 56),(R Z6847 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u106 Z505 106),Z4256,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1384,Z5116,Z1384,Z1384⟩,⟨(R u56 Z2046 56),Z5805,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7271 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4447,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z6280,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,Z7710,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R Z1038 u88 88),(R Z4762 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1786 u39 39),(R Z5453 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4132,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4858 u72 72) u127 127),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1936,Z5619,Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z6903,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4314,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1406,(R Z5152 u112 112),Z1406,Z1406⟩,⟨(R u106 Z2171 106),Z5994,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7354,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z920,Z4492,Z920,Z920⟩,⟨(R u29 Z1505 29),(R (R Z5306 u112 112) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6420,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z4784 u72 72),Z1114,Z1114⟩,⟨Z1819,(R Z5508 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6723,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4184,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,Z5060,Z1322,Z1322⟩,⟨Z1972,Z5663,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z7010,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4362,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5198,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2188 106),Z6068,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3233 u64 64),Z7517,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z962,Z4547,Z962,Z962⟩,⟨Z1553,(R Z5339 u127 127),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6525,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3591,Z7789,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R Z7841 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z994 24),Z4616,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1639,(R Z5389 u127 127),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6572,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z3996 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1187,(R Z4814 u72 72),Z1187,Z1187⟩,⟨Z1852,(R Z5541 u127 127),Z1852,Z1852⟩,⟨(R (R Z2679 u120 120) u124 124),Z6809,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4220,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5097 u112 112),Z1356,Z1356⟩,⟨(R u103 Z2024 103),(R Z5738 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 Z3000 60),Z7204,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4417 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1472 29),Z5233,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,(R Z6208 u44 44),Z2236,Z2236⟩,⟨Z3341,(R Z7587 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1017,(R Z4730 u127 127),Z1017,Z1017⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6620,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,(R (R Z4032 u72 72) u112 112),Z264,Z264⟩,⟨(R u24 Z1207 24),(R Z4838 u72 72),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1868,(R Z5593 u112 112),Z1868,Z1868⟩,⟨Z2768,(R Z6856 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z519 12),Z4266,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1389,(R Z5122 u112 112),Z1389,Z1389⟩,⟨(R u103 Z2057 103),(R Z5816 u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7291 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4452 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5263 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R (R Z7717 u44 44) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3856,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R Z4768 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R Z5463 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z4867 u72 72) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,(R Z5638 u112 112),Z1945,Z1945⟩,⟨(R u103 Z2832 103),Z6948,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4320,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1410,(R Z5160 u112 112),Z1410,Z1410⟩,⟨(R u106 Z2175 106),(R Z6004 u44 44),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3179 u64 64),(R Z7379 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4506,Z924,Z924⟩,⟨(R u29 Z1509 29),Z5316,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3501,Z7746,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z4790 u72 72),Z1139,Z1139⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6741 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨Z1329,(R Z5072 u127 127),Z1329,Z1329⟩,⟨(R u103 Z2004 103),Z5674,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u12 Z1427 12),Z5206,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2211 u44 44),Z6092,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),Z7523,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z970,Z4555,Z970,Z970⟩,⟨(R u29 Z1557 29),(R Z5351 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z6533,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,(R (R Z7802 u44 44) u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨Z998,(R Z4676 u112 112),Z998,Z998⟩,⟨(R u80 Z1648 80),(R Z5410 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1193,(R Z4820 u72 72),Z1193,Z1193⟩,⟨Z1856,Z5553,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4235 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1360,Z5103,Z1360,Z1360⟩,⟨(R u103 Z2028 103),(R (R Z5746 u112 112) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u60 Z3006 60),Z7243,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4423,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z6228,Z2240,Z2240⟩,⟨Z3359,(R Z7622 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R Z4752 u72 72),Z1024,Z1024⟩,⟨(R Z1737 u42 42),(R Z5438 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2530 49),(R Z6632 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,(R (R Z4046 u72 72) u127 127),Z282,Z282⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z4844 u72 72) u112 112),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z1894 u39 39),Z5602,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2778,(R (R Z6868 u44 44) u64 64),Z2778,Z2778⟩⟩,⟨⟨Z538,Z4280,Z538,Z538⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5868 u112 112) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3061 60),(R Z7325 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4467 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6372,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R Z7726 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z4772 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R Z5476 u112 112),Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z321,Z4151,Z321,Z321⟩,⟨(R u93 Z1292 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,(R (R Z5646 u112 112) u127 127),Z1950,Z1950⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6984,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u12 Z579 12),Z4327,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1414,Z5181,Z1414,Z1414⟩,⟨(R u106 Z2179 106),Z6016,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3183,(R Z7394 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z932,Z4515,Z932,Z932⟩,⟨(R u93 Z1529 93),Z5327,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6496,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3564,(R Z7758 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3938,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1144 u88 88),(R (R Z4798 u72 72) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1834,(R Z5520 u127 127),Z1834,Z1834⟩,⟨Z2626,Z6756,Z2626,Z2626⟩⟩,⟨⟨(R u24 Z363 24),Z4195,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1336,Z5076,Z1336,Z1336⟩,⟨(R u103 Z2009 103),(R Z5693 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R Z7067 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),Z4378,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5210,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z7541,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z981,(R Z4571 u112 112),Z981,Z981⟩,⟨(R u29 Z1567 29),(R Z5358 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6540,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3619,Z7808,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37707 ok37707)
