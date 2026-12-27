import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s20377 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 702645110390882328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1080987063388209236) (lf 1384489) (lf 1384489)) (lf 1843345) (lf 3424537)) (node (node (lf 7379454317793297612932) (lf 7527028272577902870556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 7969741118750436147220) (lf 1466419) (lf 1466419)) (lf 123159866687688) (lf 3424597)) (node (node (lf 9731956877) (lf 7084360459103108497438) (lf 9731956877) (lf 9731956877)) (lf 1548459) (lf 7047258149) (lf 864776894657355804)) (node (node (lf 828746454143238280) (lf 963864884029325356) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729259987013) (lf 1080995317913796782) (lf 6641530507245635469328))) (node (node (node (lf 4630683653) (lf 756688305919426584) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 6789149491433807593480) (lf 128105521160359) (lf 128105521160359)) (lf 48933972254741) (lf 3309861)) (node (node (lf 42334217805837) (lf 7527055294175667142684) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 1949806) (lf 134702591025317) (lf 134702591025317)) (lf 122060556353738) (lf 3490145)) (node (node (lf 46732801187861) (lf 8265060166213724373022) (lf 46732801187861) (lf 46732801187861)) (lf 12685058205) (lf 13208364209916567142438) (lf 1080958476085649452)) (node (node (lf 120958896808084) (lf 8265060175009817395246) (lf 120958896808084) (lf 120958896808084)) (lf 13490495625) (lf 1990867) (lf 8855148803294062952464))) (node (node (node (lf 4765048839) (lf 8264925054926368129048) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 81373255860236) (lf 15772016811) (lf 15772016811)) (lf 122610110881943) (lf 3359031)) (node (node (lf 7526974222789667537028) (lf 7527172387765978988572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 134154915053656) (lf 1515577) (lf 1515577)) (lf 6510338079) (lf 3375481)) (node (node (lf 5838675991) (lf 900812290088566824) (lf 5838675991) (lf 5838675991)) (lf 106115624304824) (lf 108807456308923179341512744) (lf 1008913531800387648)) (node (node (lf 1351843) (lf 8265060178308352278580) (lf 1351843) (lf 1351843)) (lf 100344827939107644646129676) (lf 206715971502136) (lf 7084333429808762830864))) (node (node (node (lf 40134926016521) (lf 963853888913047576) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 127552744914956) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973401673) (lf 3195205)) (node (node (lf 96217938927759) (lf 7527028273677414498334) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543129) (lf 127556503011396) (lf 4362543129) (lf 4362543129)) (lf 15101305049) (lf 684626312694005776)) (node (node (lf 48929945346057) (lf 8855220876281263800364) (lf 48929945346057) (lf 48929945346057)) (lf 918844288368394372) (lf 15906726061) (lf 5756068777307456864272)) (node (node (lf 6641602578041397330052) (lf 1008911876090396736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630351) (lf 3187075) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597573) (lf 6346391613663047041048) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 82472499068936) (lf 31338833174537) (lf 31338833174537)) (lf 15101141137) (lf 3440925)) (node (node (lf 9597722763) (lf 6420241642551826022428) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 118757322850326) (lf 16308936883) (lf 16308936883)) (lf 778333) (lf 3424599)) (node (node (lf 1543675923) (lf 8264952079822667284510) (lf 1543675923) (lf 1543675923)) (lf 104466222563498) (lf 16443580645) (lf 1008895937198424092)) (node (node (lf 972878684850667656) (lf 7084360467899201519662) (lf 972878684850667656) (lf 972878684850667656)) (lf 57729259986953) (lf 202317723713644) (lf 702640712344371216))) (node (node (node (lf 11074084997) (lf 6420241640352802766872) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 118756383326216) (lf 828755251310133384) (lf 828755251310133384)) (lf 102762089264516544363790356) (lf 3457321)) (node (node (lf 112710479093899) (lf 7084360458003596869660) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 118759604551736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321693) (lf 3195235)) (node (node (lf 86321931657349) (lf 8855446048566051340318) (lf 86321931657349) (lf 86321931657349)) (lf 1548445) (lf 15638257831) (lf 900818886352986164)) (node (node (lf 157236471259158) (lf 1080959575597416494) (lf 157236471259158) (lf 157236471259158)) (lf 15638012041) (lf 7852433461) (lf 756683907872915472))) (node (node (node (lf 13355786375) (lf 8264952076524132401176) (lf 13355786375) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 7305577262904345001996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 118211661586583) (lf 3391803)) (node (node (lf 7527046286980976582788) (lf 918820091528314908) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 466997) (lf 6789149506826970382372) (lf 466997) (lf 466997)) (lf 15101321431) (lf 3506553)) (node (node (lf 118207768879251) (lf 8265060171711282511912) (lf 118207768879251) (lf 118207768879251)) (lf 680003) (lf 1080992019110461640) (lf 1008916274136809539)) (node (node (lf 1351717) (lf 8265105214304626065460) (lf 1351717) (lf 1351717)) (lf 15906480325) (lf 2007277) (lf 8264925050528321617936))) (node (node (node (lf 92919001325703) (lf 8855446045267516456984) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 118756785979406) (lf 25841409253391) (lf 25841409253391)) (lf 53332287332377) (lf 3293511)) (node (node (lf 11745222795) (lf 6641602572536254922782) (lf 11745222795) (lf 11745222795)) (node (lf 101716973658265) (lf 7305793459875714990136) (lf 101716973658265) (lf 101716973658265)) (lf 1892581) (lf 900799095143686160)) (node (node (lf 48932092846101) (lf 8264952087519248678956) (lf 48932092846101) (lf 48932092846101)) (lf 1630279) (lf 15906676941) (lf 6420151563962208682000)) (node (node (lf 8412526040113556504708) (lf 918844280784126024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040681615) (lf 3482023) (lf 918813494458548240)))) (node (node (node (node (lf 1204363) (lf 7526983234382605828120) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 107761266884616) (lf 57728185999397) (lf 57728185999397)) (lf 1728595) (lf 3359007)) (node (node (lf 909820592747806859) (lf 7527046286976412385308) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93089501971846011145191444) (lf 118758396592166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 778315) (lf 3391835)) (node (node (lf 14161191059) (lf 864777995511398430) (lf 14161191059) (lf 14161191059)) (lf 4094074925) (lf 15906676901) (lf 864777994370547742)) (node (node (lf 1279072873654419468) (lf 7527136368864564609070) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 57730333745161) (lf 16175194345) (lf 6346391609265000529936))) (node (node (node (lf 13221601413) (lf 774702704428941336) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 7969822176946659196936) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 102762974726248130400518164) (lf 3457325)) (node (node (lf 95118293082253) (lf 8264952078723155656732) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424645268) (lf 108864805060676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843421) (lf 3195245)) (node (node (lf 702645114753925252) (lf 783718699776720936) (lf 702645114753925252) (lf 702645114753925252)) (lf 105565935485086) (lf 1892519) (lf 900825483422752832)) (node (node (lf 122056462221454) (lf 864790090139303988) (lf 122056462221454) (lf 122056462221454)) (lf 13758980235) (lf 1982694) (lf 6641602564839673528336))) (node (node (node (lf 11208417415) (lf 864774696976515096) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 118756651761676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 25840603766799) (lf 963856087936303132) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 8560118002699601379364) (lf 3825541145) (lf 3825541145)) (lf 14967038111) (lf 3416479)) (node (node (lf 118208171532435) (lf 1080956277062533160) (lf 118208171532435) (lf 118208171532435)) (lf 1728707) (lf 16040960235) (lf 1080976068271767619)) (node (node (lf 88255274414891845003001860) (lf 900825484228100160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 121509793800333) (lf 3129454) (lf 810727103401459728))) (node (node (node (lf 110511187370117) (lf 6641539521041959993372) (lf 110511187370117) (lf 110511187370117)) (node (lf 1360147563759878182) (lf 1212436) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 6510288969) (lf 3457353)) (node (node (lf 6420178585566483398790) (lf 774706002963824670) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716906541208) (lf 8560181070686570725444) (lf 101716906541208) (lf 101716906541208)) (lf 1990887) (lf 702645109250031640)) (node (node (lf 10330573028832560971784) (lf 864785692092792876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 15503794375) (lf 1957999) (lf 7526956208386795044880)) (node (node (lf 88859811084653856798556166) (lf 1008916274136907848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679561) (lf 3211529) (lf 1080943082922999824)))) (node (node (node (node (lf 1089541) (lf 6420223625954293252120) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440740) (lf 130851011411976) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 16309215443) (lf 3490079)) (node (node (lf 42334217707533) (lf 8855211860285916020764) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 1622086) (lf 101716973740181) (lf 101716973740181)) (lf 1810643) (lf 3375457)) (node (node (lf 46732801122323) (lf 900806792530427934) (lf 46732801122323) (lf 46732801122323)) (lf 12953559213) (lf 1892455) (lf 1008893184392585246)) (node (node (lf 103914386137229) (lf 7527172397661583638574) (lf 103914386137229) (lf 103914386137229)) (lf 110514274869385) (lf 1974505) (lf 7379409277394614468624))) (node (node (node (lf 7231862348606289805445) (lf 7084333434206809341976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 8560172030501967134728) (lf 11745468587) (lf 11745468587)) (lf 119311441748167) (lf 3375413)) (node (node (lf 112710479093893) (lf 864776895999770652) (lf 112710479093893) (lf 112710479093893)) (node (lf 1396146674166186006) (lf 118760544075846) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1810589) (lf 3482023)) (node (node (lf 810733705035423876) (lf 7527136365566029725736) (lf 810733705035423876) (lf 810733705035423876)) (lf 175926223011896) (lf 7047258153) (lf 963875879145463872)) (node (node (lf 303139) (lf 900818887158333492) (lf 303139) (lf 303139)) (lf 12249124504285601153092) (lf 7852597305) (lf 774698306382430224))) (node (node (node (lf 1122313) (lf 8265042148516679974936) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7305658327697637818380) (lf 130303739076749) (lf 130303739076749)) (lf 5973401685) (lf 3473729)) (node (node (lf 9731956875) (lf 8855401011470265925660) (lf 9731956875) (lf 9731956875)) (node (lf 4362543157) (lf 8560118003799113007142) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348696) (lf 3441023)) (node (node (lf 963857191810515078) (lf 7084333445201925619756) (lf 963857191810515078) (lf 963857191810515078)) (lf 97926681079912863791333380) (lf 62129722712141) (lf 1008923970718318659)) (node (node (lf 125905692598437) (lf 7896125303430559924288) (lf 125905692598437) (lf 125905692598437)) (lf 1958091) (lf 1974497) (lf 7527136352371890192400))) (node (node (node (lf 110512261243017) (lf 711654508668895260) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071952929991475342) (lf 118757188632596) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 103971162662587912732344344) (lf 3440973)) (node (node (lf 149534722342924) (lf 7379481342685233922078) (lf 149534722342924) (lf 149534722342924)) (lf 417835) (lf 1990851) (lf 1008889885857701912)) (node (node (lf 101715094446217) (lf 900814489111822380) (lf 101715094446217) (lf 101715094446217)) (lf 14430036103) (lf 7449927727) (lf 5829873768000938803216)) (node (node (lf 783718705347707014) (lf 1008918473160163404) (lf 783718705347707014) (lf 783718705347707014)) (lf 1843401) (lf 3490065) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 1106053) (lf 8264843990133075312664) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 8855446079352376918102) (lf 31338833174565) (lf 31338833174565)) (lf 1974417) (lf 3490073)) (node (node (lf 7379454317793767399558) (lf 756690504942682140) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 434227) (lf 7969876226739257507860) (lf 434227) (lf 434227)) (lf 123159866687640) (lf 3490133)) (node (node (lf 9731956873) (lf 7379508364282998194206) (lf 9731956873) (lf 9731956873)) (lf 1564851) (lf 7315693605) (lf 900805692213452828)) (node (node (lf 972861642219094152) (lf 1008900880974118956) (lf 972861642219094152) (lf 972861642219094152)) (lf 40136939708425) (lf 1974385) (lf 7084252365015470014480))) (node (node (node (lf 4630814725) (lf 7895963151853741735960) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 8560036922513145774088) (lf 101716168319113) (lf 101716168319113)) (lf 64327403610133) (lf 3309863)) (node (node (lf 86321394720907) (lf 783712102706954268) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025301) (lf 1998964) (lf 134702591025301) (lf 134702591025301)) (lf 1810525) (lf 3514795)) (node (node (lf 86321931657363) (lf 8855355976573503766558) (lf 86321931657363) (lf 86321931657363)) (lf 1548469) (lf 16040927463) (lf 900815587818102830)) (node (node (lf 120958896808076) (lf 8855355985369596788782) (lf 120958896808076) (lf 120958896808076)) (lf 128106595131529) (lf 1990835) (lf 6420223621556246741008))) (node (node (node (lf 9597689991) (lf 8855220865286147522584) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 6124985642184786214924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14564384967) (lf 3408183)) (node (node (lf 7527046280383705464964) (lf 900805693018800156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543157) (lf 130857453863016) (lf 4362543157) (lf 4362543157)) (lf 778327) (lf 3408249)) (node (node (lf 5838725143) (lf 7896107275837910876200) (lf 5838725143) (lf 5838725143)) (lf 565315) (lf 132506789404873) (lf 1080969471201927232)) (node (node (lf 1368227) (lf 8855355988668131672116) (lf 1368227) (lf 1368227)) (lf 12249124504285601103884) (lf 206715971371064) (lf 7379481334988652527632))) (node (node (node (lf 79791760605864921497911300) (lf 1008889885857841176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 7969876222341210996748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973401625) (lf 3293509)) (node (node (lf 10671497359) (lf 756691604454309918) (lf 10671497359) (lf 10671497359)) (node (lf 3825541145) (lf 127556637229126) (lf 3825541145) (lf 3825541145)) (lf 1843421) (lf 702640711203520528)) (node (node (lf 48932092846103) (lf 7084360466799689891884) (lf 48932092846103) (lf 48932092846103)) (lf 8412634141899923931268) (lf 132507057823917) (lf 5829855753602429288464)) (node (node (lf 8412526040113757855906) (lf 1080969471202066496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1958111) (lf 3227907) (lf 900799095949033488)))) (node (node (node (node (lf 1138823) (lf 6420178589958019465240) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 91268592222216) (lf 57728185999399) (lf 57728185999399)) (lf 16174882961) (lf 3473693)) (node (node (lf 11476770955) (lf 6641602571436743295004) (lf 11476770955) (lf 11476770955)) (node (lf 1089970077883973778) (lf 1343524) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 761939) (lf 3490135)) (node (node (lf 3422740499) (lf 8855247890182446678046) (lf 3422740499) (lf 3422740499)) (lf 4362575925) (lf 15638241477) (lf 1008892084880957468)) (node (node (lf 972878684850651272) (lf 810743596075876398) (lf 972878684850651272) (lf 972878684850651272)) (lf 57730333745221) (lf 202317723713640) (lf 8264843985735028801552))) (node (node (node (lf 13221568645) (lf 6641602569237720039448) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468516) (lf 127552476479496) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 102762974726248130400632852) (lf 3375405)) (node (node (lf 112711552835723) (lf 7379508363183486566428) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 127555697705016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6241820749) (lf 3342691)) (node (node (lf 99516339658901) (lf 774711500521963560) (lf 99516339658901) (lf 99516339658901)) (lf 12953575599) (lf 1958119) (lf 98961684193332)) (node (node (lf 157236471259150) (lf 8855446057362144362542) (lf 157236471259150) (lf 157236471259150)) (lf 8560262138234951729288) (lf 16443662517) (lf 8264898028930557345808))) (node (node (node (lf 10134610055) (lf 8855247886883911794712) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 7969660049559096819724) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430134423) (lf 3440955)) (node (node (lf 1171471) (lf 7896125283639350624284) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 8560036937906308562980) (lf 4362543145) (lf 4362543145)) (lf 1843423) (lf 3539321)) (node (node (lf 87421443301511) (lf 8855355982071061905448) (lf 87421443301511) (lf 87421443301511)) (lf 1614019) (lf 1080992019110461608) (lf 1080973869248479299)) (node (node (lf 29140078370853) (lf 8855401024664405458996) (lf 29140078370853) (lf 29140078370853)) (lf 13758931085) (lf 2007261) (lf 8855220860888101011472))) (node (node (node (lf 110511187370119) (lf 6198817663272125448220) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 82473304375316) (lf 61026049810471) (lf 61026049810471)) (lf 5973385289) (lf 3342663)) (node (node (lf 10671480967) (lf 7084324430306089467934) (lf 10671480967) (lf 10671480967)) (node (lf 106115288604825) (lf 8560172056890246201400) (lf 106115288604825) (lf 106115288604825)) (lf 1925349) (lf 79170474893328)) (node (node (lf 48932092846089) (lf 8855247897879028072492) (lf 48932092846089) (lf 48932092846089)) (lf 12027664485213765386246) (lf 15906676909) (lf 6641512492847125954576)) (node (node (lf 1368103) (lf 8265060189303468556360) (lf 1368103) (lf 1368103)) (lf 14966907023) (lf 3514795) (lf 8265060158517142978576)))) (node (node (node (node (lf 1597579) (lf 711652309645639704) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 108860778528776) (lf 57727112224777) (lf 57727112224777)) (lf 5839167571) (lf 3408159)) (node (node (lf 1155085) (lf 774704903452196892) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 127554489745446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 680011) (lf 3440987)) (node (node (lf 14161207443) (lf 8265006123018195828766) (lf 14161207443) (lf 14161207443)) (lf 4094074909) (lf 16443547845) (lf 900806791725080606)) (node (node (lf 1279072875734867988) (lf 864786791604420654) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 12101532535098123534404) (lf 16175194345) (lf 6420178585559972954128))) (node (node (node (lf 11074183301) (lf 8264916047727113371672) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962452104) (lf 8560117987306438590472) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1761367) (lf 3522861)) (node (node (lf 112710479126669) (lf 8855247889082935050268) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825623079) (lf 118760409858116) (lf 3825623079) (lf 3825623079)) (lf 15101304989) (lf 3375473)) (node (node (lf 810733705035423890) (lf 8264925063722461151272) (lf 810733705035423890) (lf 810733705035423890)) (lf 1581121) (lf 15503777959) (lf 918839882200670272)) (node (node (lf 122058542669974) (lf 7896071253637961613364) (lf 122058542669974) (lf 122058542669974)) (lf 1925323) (lf 1982678) (lf 7084324422609508073488))) (node (node (node (lf 13355901063) (lf 8265006119719660945432) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 127552744914956) (lf 95119232770189) (lf 95119232770189)) (lf 1777753) (lf 3375425)) (node (node (lf 9961448974183116652550) (lf 1008892084881096732) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 466985) (lf 101166210285606) (lf 466985) (lf 466985)) (lf 1826975) (lf 3359103)) (node (node (lf 118208171532423) (lf 8265105207707556298792) (lf 118208171532423) (lf 118208171532423)) (lf 46734412161093) (lf 15906726059) (lf 117653516222531)) (node (node (lf 88255274414894044026257412) (lf 8265042170506912530496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 130305886822541) (lf 3129438) (lf 8264952072126085890064))) (node (node (node (lf 110512261111941) (lf 7084261378811794538524) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360147563759878158) (lf 101165002326036) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 53332287234073) (lf 3490121)) (node (node (lf 1187857) (lf 8264916051025648255006) (lf 1187857) (lf 1187857)) (node (lf 105565532782744) (lf 8560262135479863541828) (lf 105565532782744) (lf 105565532782744)) (lf 1892547) (lf 783709902542848024)) (node (node (lf 84122774184073) (lf 7896071249239915102252) (lf 84122774184073) (lf 84122774184073)) (lf 13490512007) (lf 62129856897071) (lf 684626313834856464)) (node (node (lf 96218610196615) (lf 1080973869248577608) (lf 96218610196615) (lf 96218610196615)) (lf 1843405) (lf 3244303) (lf 8855446040869469945872)))) (node (node (node (node (lf 2483101701) (lf 7084306412609045069848) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 6125057697579801018376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 14430134419) (lf 3522847)) (node (node (lf 24740957888517) (lf 6641611578635998052380) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573477) (lf 1769560) (lf 134702322573477) (lf 134702322573477)) (lf 1810635) (lf 3408225)) (node (node (lf 29139004497941) (lf 8265042151815214858270) (lf 29139004497941) (lf 29139004497941)) (lf 12953559197) (lf 7047274567) (lf 1080950779504255006)) (node (node (lf 121506572181645) (lf 900815588623450158) (lf 121506572181645) (lf 121506572181645)) (lf 14564270279) (lf 2007283) (lf 7526983229984559317008))) (node (node (node (lf 1006706695) (lf 7379481339386699038744) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7969885227341442498568) (lf 11611234443) (lf 11611234443)) (lf 14564384979) (lf 3391797)) (node (node (lf 112711552835717) (lf 7896071240443822080028) (lf 112711552835717) (lf 112711552835717)) (node (lf 170428060811302) (lf 127556637229126) (lf 170428060811302) (lf 170428060811302)) (lf 1826911) (lf 3506545)) (node (node (lf 1237015) (lf 864783493069537320) (lf 1237015) (lf 1237015)) (lf 21475369020) (lf 7584161865) (lf 1008911876090232867)) (node (node (lf 319523) (lf 8265042163909842763828) (lf 319523) (lf 319523)) (lf 12249052438445024641036) (lf 7852466233) (lf 8264916043329066860560))) (node (node (node (lf 13745036271623) (lf 918817892505059352) (lf 13745036271623) (lf 13745036271623)) (node (lf 846771849111306380) (lf 7969741114352389636108) (lf 846771849111306380) (lf 846771849111306380)) (lf 48934106603545) (lf 3506497)) (node (node (lf 87420906365063) (lf 8855446047466539712540) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639465) (lf 118759604551736) (lf 3825639465) (lf 3825639465)) (lf 193520556818524) (lf 3473791)) (node (node (lf 1253401) (lf 7379481350381815316524) (lf 1253401) (lf 1253401)) (lf 97926681115941660810297348) (lf 62129722662957) (lf 1008923977362178134)) (node (node (lf 99517145063557) (lf 8265060184905422045248) (lf 99517145063557) (lf 99517145063557)) (lf 1663119) (lf 1974465) (lf 864770298930003984))) (node (node (node (lf 6198790635083801870468) (lf 8264852999531353325596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260750) (lf 127553281785876) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 123709622509769) (lf 3457357)) (node (node (lf 149534722342920) (lf 7527055295275178770462) (lf 149534722342920) (lf 149534722342920)) (lf 172627352502314) (lf 1990819) (lf 1080947480969371672)) (node (node (lf 119307280490633) (lf 8265042159511796252716) (lf 119307280490633) (lf 119307280490633)) (lf 8486466154191170060422) (lf 16175194287) (lf 6198808649475800924176)) (node (node (lf 1035923583082487970) (lf 1080976068271833164) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1974473) (lf 3522833) (lf 7084252369413516525592))))) (node (node (node (node (node (lf 1138821) (lf 8855139800492854706200) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 78074452492296) (lf 22542605918217) (lf 22542605918217)) (lf 16174915785) (lf 3375389)) (node (node (lf 7379454317793767399556) (lf 8264898035527627112476) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 942131) (lf 1228822) (lf 942131) (lf 942131)) (lf 119311374549144) (lf 3539285)) (node (node (lf 9731940489) (lf 7527082316872943042590) (lf 9731940489) (lf 9731940489)) (lf 1564843) (lf 6778560549) (lf 918820090991370268)) (node (node (lf 972878684850667668) (lf 1080958476085788716) (lf 972878684850667668) (lf 972878684850667668)) (lf 57730333745223) (lf 62129856946281) (lf 7379400270195359711248))) (node (node (node (lf 9463472261) (lf 8264898033328603856920) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 107761266884616) (lf 128105521160357) (lf 128105521160357)) (lf 64327135043605) (lf 3326247)) (node (node (lf 95117487743115) (lf 8264925057125391384604) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 107764488110136) (lf 134702322458773) (lf 134702322458773)) (lf 6510321749) (lf 3539297)) (node (node (lf 99516071190675) (lf 1008893184392724510) (lf 99516071190675) (lf 99516071190675)) (lf 12684992669) (lf 1908967) (lf 918829986596020270)) (node (node (lf 990895282651824268) (lf 963865983540953134) (lf 990895282651824268) (lf 990895282651824268)) (lf 15638143177) (lf 16309182643) (lf 7379454313390888255504))) (node (node (node (lf 10134560903) (lf 7084360455804573614104) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 81373255860236) (lf 1417261) (lf 1417261)) (lf 14564384919) (lf 3424567)) (node (node (lf 7527046286980976582794) (lf 8265042150715703230492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825639465) (lf 134155988795496) (lf 3825639465) (lf 3825639465)) (lf 6376054815) (lf 3424633)) (node (node (lf 84023517438318590189256710) (lf 8265042157312772997160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 581699) (lf 132506789404841) (lf 918844280247222339)) (node (node (lf 1400995) (lf 1008905279020630068) (lf 1400995) (lf 1400995)) (lf 13758980237) (lf 206715166064696) (lf 7527055287578597376016))) (node (node (node (lf 79791760605869319544422404) (lf 1080947480969510936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877763625100) (lf 81373390077966) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53332287332425) (lf 3162439)) (node (node (lf 11745239183) (lf 8264898036627138740254) (lf 11745239183) (lf 11745239183)) (node (lf 106115288703145) (lf 134154915053656) (lf 106115288703145) (lf 106115288703145)) (lf 1843417) (lf 711647910458277904)) (node (node (lf 31337759285257) (lf 7527082324569524437036) (lf 31337759285257) (lf 31337759285257)) (lf 1026930679425286276) (lf 16175177933) (lf 6198790635077291409424)) (node (node (lf 8412490009117514285188) (lf 8265105220901695832128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1958031) (lf 3326211) (lf 8265042144118633463824)))) (node (node (node (node (lf 1204359) (lf 7084261376612771282968) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1114120) (lf 57727112241161) (lf 57727112241161)) (lf 16175079569) (lf 3490077)) (node (node (lf 13624254603) (lf 7084324429206577840156) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1359910) (lf 1482805) (lf 1482805)) (lf 761931) (lf 3211609)) (node (node (lf 10134659219) (lf 7379562407478526738462) (lf 10134659219) (lf 10134659219)) (lf 4362575917) (lf 15638241445) (lf 1008913529384468508)) (node (node (lf 1286173) (lf 8264952088618760306734) (lf 1286173) (lf 1286173)) (lf 48933166948361) (lf 202317723697256) (lf 8855139796094808195088))) (node (node (node (lf 10000375941) (lf 7084324427007554584600) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 7231952413996934955016) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 102762974708232082422267924) (lf 3391789)) (node (node (lf 86321394720901) (lf 7527082315773431414812) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 130854232637496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241820701) (lf 3424615)) (node (node (lf 99516071190661) (lf 8264916056523206393896) (lf 99516071190661) (lf 99516071190661)) (lf 12953575583) (lf 16040911015) (lf 1008905279020490804)) (node (node (lf 105014031999119) (lf 7379562419573154644020) (lf 105014031999119) (lf 105014031999119)) (lf 1663051) (lf 16443547829) (lf 8855193839290336739344))) (node (node (node (lf 11208351879) (lf 7379562404179991855128) (lf 11208351879) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 1146892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14967038151) (lf 3506491)) (node (node (lf 25839664226315) (lf 8265060165114212745244) (lf 25839664226315) (lf 25839664226315)) (node (lf 4362543129) (lf 101166076067876) (lf 4362543129) (lf 4362543129)) (lf 15101321375) (lf 3187075)) (node (node (lf 118208171548823) (lf 963862685006069800) (lf 118208171548823) (lf 118208171548823)) (lf 1630403) (lf 1080992019110232232) (lf 112155823800387)) (node (node (lf 55528894341157) (lf 8855446060660679245876) (lf 55528894341157) (lf 55528894341157)) (lf 14832738445) (lf 1941725) (lf 7084360451406527102992))) (node (node (node (lf 84122371432581) (lf 6346391615862070296604) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049777679) (lf 90169885884436) (lf 61026049777679) (lf 61026049777679)) (lf 48933972287513) (lf 3375433)) (node (node (lf 11745222791) (lf 7379472335485979164702) (lf 11745222791) (lf 11745222791)) (node (lf 105565532881064) (lf 8560181064089500958776) (lf 105565532881064) (lf 105565532881064)) (lf 1990885) (lf 1008885487811190800)) (node (node (lf 10330573028832560988180) (lf 7379562415175108132908) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12027736542807803314182) (lf 15906480301) (lf 7084234350616960499728)) (node (node (lf 3154452519) (lf 8855355999663247949896) (lf 3154452519) (lf 3154452519)) (lf 16040648847) (lf 3547567) (lf 8855355968876922372112)))) (node (node (node (node (lf 1597587) (lf 8264852997332330070040) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 118756383326216) (lf 57728185999369) (lf 57728185999369)) (lf 7718215763) (lf 3440927)) (node (node (lf 24740957921293) (lf 7895981168451274506268) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 1507384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1558297154291384394) (lf 3490139)) (node (node (lf 945853788350218387) (lf 8855301933377975222302) (lf 945853788350218387) (lf 945853788350218387)) (lf 4094009373) (lf 16443547813) (lf 918821190502998046)) (node (node (lf 1279072875734867980) (lf 7896071250339426730030) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 12101532535098123517960) (lf 16175177961) (lf 6641539514444890226704))) (node (node (node (lf 13221666949) (lf 8855211858086892765208) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7305793433487435923464) (lf 1400875) (lf 1400875)) (lf 12617996333166656897094) (lf 3359023)) (node (node (lf 112711552868493) (lf 7379562406379015110684) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825623063) (lf 127556503011396) (lf 3825623063) (lf 3825623063)) (lf 1810637) (lf 3408241)) (node (node (lf 810731505810817156) (lf 8264952085320225423400) (lf 810731505810817156) (lf 810731505810817156)) (lf 175926223011896) (lf 1908841) (lf 105558753935395)) (node (node (lf 122058542669966) (lf 8265006135112823734324) (lf 122058542669966) (lf 122058542669966)) (lf 1663115) (lf 1884374) (lf 7379472327789397770256))) (node (node (node (lf 13356032135) (lf 8855301930079440338968) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 129751768203276) (lf 130303739125925) (lf 130303739125925)) (lf 53332287348821) (lf 3408193)) (node (node (lf 87420906365067) (lf 1080949679992766492) (lf 87420906365067) (lf 87420906365067)) (node (lf 466969) (lf 118758396592166) (lf 466969) (lf 466969)) (lf 1843297) (lf 3383707)) (node (node (lf 711652314142883974) (lf 8855446054063609479208) (lf 711652314142883974) (lf 711652314142883974)) (lf 55531042086981) (lf 1071986469458493610) (lf 123151745450051)) (node (node (lf 99517413531813) (lf 8855337980866691924032) (lf 99517413531813) (lf 99517413531813)) (lf 8707854107422429315212) (lf 25636487262) (lf 8855247882485865283600))) (node (node (node (lf 92919001391241) (lf 7379409283991684235292) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780147877691534) (lf 107762072190996) (lf 855780147877691534) (lf 855780147877691534)) (lf 6510288921) (lf 3375437)) (node (node (lf 9346855575561) (lf 8855211861385427648542) (lf 9346855575561) (lf 9346855575561)) (node (lf 499763) (lf 8560262136579375169606) (lf 499763) (lf 499763)) (lf 1892515) (lf 900803493190197272)) (node (node (lf 101715094462613) (lf 8265006130714777223212) (lf 101715094462613) (lf 101715094462613)) (lf 118210990497927) (lf 7584210991) (lf 8264825971336519286800)) (node (node (lf 127005338443943) (lf 8265105225299742343240) (lf 127005338443943) (lf 127005338443943)) (lf 1974477) (lf 3408145) (lf 6346382606463792283672)))) (node (node (node (node (lf 4630585349) (lf 7379454317788934766616) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 6789140484234552836104) (lf 101716168335525) (lf 101716168335525)) (lf 1089988771729391762) (lf 3178789)) (node (node (lf 42333143932933) (lf 7084333436405832597532) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573461) (lf 1900648) (lf 134702322573461) (lf 134702322573461)) (lf 1827027) (lf 3440993)) (node (node (lf 46731190542357) (lf 8855337962174994251806) (lf 46731190542357) (lf 46731190542357)) (lf 1581245) (lf 7449927751) (lf 94563637682220)) (node (node (lf 103364630315148) (lf 8265042160611307880494) (lf 103364630315148) (lf 103364630315148)) (lf 13490512009) (lf 16443662547) (lf 711647911599128592))) (node (node (node (lf 4764803079) (lf 7527055291976643887128) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 8560181037701221892104) (lf 15772000427) (lf 15772000427)) (lf 119311441748119) (lf 3424565)) (node (node (lf 112711552966797) (lf 8265006121918684200988) (lf 112711552966797) (lf 112711552966797)) (node (lf 170428060811286) (lf 127557845188696) (lf 170428060811286) (lf 170428060811286)) (lf 6510338135) (lf 3539313)) (node (node (lf 2080579607) (lf 8265006128515753967656) (lf 2080579607) (lf 2080579607)) (lf 21475369016) (lf 7584161833) (lf 1008911880586788928)) (node (node (lf 352291) (lf 8855337974269622157364) (lf 352291) (lf 352291)) (lf 12249124496039062568972) (lf 7047159865) (lf 8855211853688846254096))) (node (node (node (lf 22541666230281) (lf 8265060162915189489688) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877763674276) (lf 107761535320076) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288983) (lf 3522881)) (node (node (lf 96216999387271) (lf 6420223629252828135454) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825639449) (lf 127555697705016) (lf 3825639449) (lf 3825639449)) (lf 193520556818520) (lf 3506559)) (node (node (lf 31337759301653) (lf 783720898799976492) (lf 31337759301653) (lf 31337759301653)) (lf 125907840311429) (lf 62129722466349) (lf 1080981565829988419)) (node (node (lf 99517413499013) (lf 8855355995265201438784) (lf 99517413499013) (lf 99517413499013)) (lf 1827015) (lf 1843393) (lf 8265006115321614434320))) (node (node (node (lf 7379382255801213173892) (lf 8855148809891132719132) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 130851816718356) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123709622509721) (lf 3375445)) (node (node (lf 149534722326536) (lf 783713202218582046) (lf 149534722326536) (lf 149534722326536)) (lf 1564861) (lf 8929278100447367282850) (lf 711654507528044572)) (node (node (lf 119309428007061) (lf 918828887621337132) (lf 119309428007061) (lf 119309428007061)) (lf 1646665) (lf 16040943791) (lf 6346382602065745772560)) (node (node (lf 1035920284480454790) (lf 8855401037858544992332) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1646737) (lf 3211543) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 1204357) (lf 6198817661073102192664) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 81372987424776) (lf 57727112241189) (lf 57727112241189)) (lf 15101173905) (lf 3391773)) (node (node (lf 1006739467) (lf 8855193845887406506012) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 101165136543766) (lf 12148170899) (lf 12148170899)) (lf 123159866572952) (lf 3359063)) (node (node (lf 79724123619464) (lf 810734799982854174) (lf 79724123619464) (lf 79724123619464)) (lf 1466539) (lf 15906709733) (lf 85767544659996)) (node (node (lf 7969822186296669536392) (lf 8855446056262632734764) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 48933166964745) (lf 1657386792662171752) (lf 7526974222785304559632))) (node (node (node (lf 10000343173) (lf 8855193843688383250456) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 108860778528776) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400632900) (lf 3375401)) (node (node (lf 95118293049483) (lf 8855220867485170778140) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 108863999754296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510321741) (lf 3162467)) (node (node (lf 99516339626131) (lf 1080950779504394270) (lf 99516339626131) (lf 99516339626131)) (lf 1548461) (lf 15638257863) (lf 1008901980485607470)) (node (node (lf 1288081172555022350) (lf 1008901980485746734) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 14564270217) (lf 2007157) (lf 7527028265980833103888))) (node (node (node (lf 11208302727) (lf 7379508360984463310872) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 7231790286609372577804) (lf 59926403915789) (lf 59926403915789)) (lf 14430134471) (lf 3359035)) (node (node (lf 7527046286980775231620) (lf 8855337961075482624028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639449) (lf 91270471270436) (lf 3825639449) (lf 3825639449)) (lf 778271) (lf 3449251)) (node (node (lf 87421443301523) (lf 918826688598081576) (lf 87421443301523) (lf 87421443301523)) (lf 614467) (lf 128108608430249) (lf 109956800512067)) (node (node (lf 1466531) (lf 1080962874132299828) (lf 1466531) (lf 1466531)) (lf 112713566560397) (lf 1693417238545760312) (lf 783705505637187600))) (node (node (node (lf 84122371432583) (lf 8855401009271242670104) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 1163278) (lf 1433647) (lf 1433647)) (lf 6510288981) (lf 3211591)) (node (node (lf 10671480971) (lf 8855193846986918133790) (lf 10671480971) (lf 10671480971)) (node (lf 106115288703129) (lf 130857453863016) (lf 106115288703129) (lf 106115288703129)) (lf 106994141370981130044981282) (lf 783705504496336912)) (node (node (lf 48929945329673) (lf 810742496564248620) (lf 48929945329673) (lf 48929945329673)) (lf 1026932878448541828) (lf 16175177901) (lf 6346364587667236257808)) (node (node (lf 8412526037914533249156) (lf 8855446067257749012544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13624729743) (lf 3449251) (lf 8855337954478412857360)))) (node (node (node (node (lf 1597575) (lf 7379409281792660979736) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 101164197019656) (lf 31338833158153) (lf 31338833158153)) (lf 1080987069563076752) (lf 3522845)) (node (node (lf 11476787339) (lf 7379472334386467536924) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 101166210285606) (lf 64324987412517) (lf 64324987412517)) (lf 778323) (lf 3359067)) (node (node (lf 12013707411) (lf 7527136360068471586846) (lf 12013707411) (lf 12013707411)) (lf 4362575901) (lf 15906676933) (lf 1080949679992627228)) (node (node (lf 1279055281468375052) (lf 7379562416274619760686) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 57729259970569) (lf 132507192107241) (lf 6198817656675055681552))) (node (node (node (lf 11074117765) (lf 7527046284777389129752) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 7305739390291907379208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 102762974726246480931749908) (lf 3440941)) (node (node (lf 95117487743109) (lf 810733700471226396) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 134152767569976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6241755165) (lf 3211625)) (node (node (lf 99516339626117) (lf 7379481348182792060968) (lf 99516339626117) (lf 99516339626117)) (lf 12819226783) (lf 1892551) (lf 1080962874132160564)) (node (node (lf 104464276177038) (lf 7527136372163099492404) (lf 104464276177038) (lf 104464276177038)) (lf 1679563) (lf 134706416615604) (lf 6420241635954756255760))) (node (node (node (lf 13355835527) (lf 7527136356769936703512) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 101164465455116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14430036119) (lf 3522875)) (node (node (lf 25839664226311) (lf 8855355975473992138780) (lf 25839664226311) (lf 25839664226311)) (node (lf 532537) (lf 127554355527716) (lf 532537) (lf 532537)) (lf 1827031) (lf 3219847)) (node (node (lf 118207768879239) (lf 1008898681950863400) (lf 118207768879239) (lf 118207768879239)) (lf 1663171) (lf 1080992018976014504) (lf 1008918473160097859)) (node (node (lf 88255274378863047984037892) (lf 7527172407557188288576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15906480269) (lf 134156258083004) (lf 7527082309176361648144))) (node (node (node (lf 92919001325701) (lf 6420178592157042720796) (lf 92919001325701) (lf 92919001325701)) (node (lf 1360112928808026126) (lf 91269397528596) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 5973385241) (lf 3408201)) (node (node (lf 11745353871) (lf 7527046288075924013086) (lf 11745353871) (lf 11745353871)) (node (lf 105565532881048) (lf 7969885260326791331908) (lf 105565532881048) (lf 105565532881048)) (lf 1925351) (lf 1080943082922860560)) (node (node (lf 84628054252196339615170568) (lf 7527136367765052981292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 14430052551) (lf 8855504637150434525356) (lf 7379382255796850196496)) (node (node (lf 6912598055) (lf 963880277192114248) (lf 6912598055) (lf 6912598055)) (lf 1071978770662473870) (lf 3178761) (lf 1008885487811330064)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855148807692109463576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 127552476479496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5704933395) (lf 3473695)) (node (node (lf 42333143965709) (lf 8264916049926136627228) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740197) (lf 1605700) (lf 101716973740197) (lf 101716973740197)) (lf 1827037) (lf 3318163)) (node (node (lf 1220629) (lf 7527172388865490616350) (lf 1220629) (lf 1220629)) (lf 12953559221) (lf 15369543845) (lf 86867056287774)) (node (node (lf 10478164998020038557708) (lf 8265006131814288850990) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 128106595147973) (lf 1974509) (lf 7084261372214724771856))) (node (node (node (lf 13221798021) (lf 6641611576436974796824) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 7969876220142187741192) (lf 3154485291) (lf 3154485291)) (lf 12617996333166656897046) (lf 3457327)) (node (node (lf 95118293049477) (lf 7527136358968959959068) (lf 95118293049477) (lf 95118293049477)) (node (lf 3422871575) (lf 134153572876356) (lf 3422871575) (lf 3422871575)) (lf 14832738461) (lf 3457393)) (node (node (lf 810733704834072708) (lf 7379562412976084877352) (lf 810733704834072708) (lf 810733704834072708)) (lf 175926223011896) (lf 7584161895) (lf 105558753960000)) (node (node (lf 999903581552427150) (lf 8855301945472603127860) (lf 999903581552427150) (lf 999903581552427150)) (lf 1679437) (lf 7852597337) (lf 7527046280379342618640))) (node (node (node (lf 7305658333200028598407) (lf 900803493995544600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 7231871351402665394188) (lf 130303739125901) (lf 130303739125901)) (lf 48934106603593) (lf 3440961)) (node (node (lf 96216999387275) (lf 8265105201110486532124) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953542169) (lf 127554489745446) (lf 35737953542169) (lf 35737953542169)) (lf 1585320401457348696) (lf 3408255)) (node (node (lf 963853893275631750) (lf 6641611587432091074604) (lf 963853893275631750) (lf 963853893275631750)) (lf 46734412128261) (lf 1941613) (lf 131948912214083)) (node (node (lf 95119098552453) (lf 918839882737614912) (lf 95119098552453) (lf 95119098552453)) (lf 1663175) (lf 25636487262) (lf 7379562399781945344016))) (node (node (node (lf 110511187435657) (lf 7526983236581629083676) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260774) (lf 108861583835156) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 5973286937) (lf 3391821)) (node (node (lf 1224988445433233416) (lf 7084333437505344225310) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499755) (lf 9002983994349209714758) (lf 499755) (lf 499755)) (lf 1990891) (lf 83568521404440)) (node (node (lf 101715094462601) (lf 7527172396562072010796) (lf 101715094462601) (lf 101715094462601)) (lf 15503909063) (lf 7449960495) (lf 8855121781696298680336)) (node (node (lf 127004935774343) (lf 8855446071655795523656) (lf 127004935774343) (lf 127004935774343)) (lf 1679505) (lf 3457297) (lf 6420169582758764707864)))) (node (node (node (node (lf 1409392645) (lf 7527028270378879615000) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 8560027915313891016712) (lf 92919941079177) (lf 92919941079177)) (lf 64327403610181) (lf 3195173)) (node (node (lf 42334217674757) (lf 7379481341585722294300) (lf 42334217674757) (lf 42334217674757)) (node (lf 101716973625493) (lf 1933420) (lf 101716973625493) (lf 101716973625493)) (lf 1728715) (lf 3473761)) (node (node (lf 46732801155093) (lf 918821191039942686) (lf 46732801155093) (lf 46732801155093)) (lf 12685058221) (lf 6912794663) (lf 1008900880973979692)) (node (node (lf 120956816359564) (lf 918829987132964910) (lf 120956816359564) (lf 120956816359564)) (lf 14564270277) (lf 16443662515) (lf 8264852992934283558928))) (node (node (node (lf 1543626759) (lf 783709903683698712) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 8560262102494514708488) (lf 11745452171) (lf 11745452171)) (lf 122610110881991) (lf 3522869)) (node (node (lf 6346382602072256233604) (lf 8855301932278463594524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 170428060712982) (lf 130856380121176) (lf 170428060712982) (lf 170428060712982)) (lf 794719) (lf 3252619)) (node (node (lf 47830836387863) (lf 7527172394363048755240) (lf 47830836387863) (lf 47830836387863)) (lf 12953575609) (lf 7047028777) (lf 1008911876090257472)) (node (node (lf 417827) (lf 918833285667848244) (lf 417827) (lf 417827)) (lf 12249124504285601153036) (lf 206715971502168) (lf 6641611572038928285712))) (node (node (node (lf 40133852274697) (lf 8855355973274968883224) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 118756651761676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348761) (lf 3547567)) (node (node (lf 9731956871) (lf 7379454321087469649950) (lf 9731956871) (lf 9731956871)) (node (lf 4362543145) (lf 108864805060676) (lf 4362543145) (lf 4362543145)) (lf 193520556802136) (lf 3539327)) (node (node (lf 48929945346069) (lf 8264925065921484406828) (lf 48929945346069) (lf 48929945346069)) (lf 1026932878649893058) (lf 13429734148749317144620) (lf 1080987063388209219)) (node (node (lf 125906229502117) (lf 963875879145603136) (lf 125906229502117) (lf 125906229502117)) (lf 1958087) (lf 16107962560) (lf 8855301925681393827856))) (node (node (node (lf 7379454313395251101828) (lf 7379454319987958022172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959233624260750) (lf 134150351650836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441666201) (lf 3391829)) (node (node (lf 79724190736521) (lf 8264925058224903012382) (lf 79724190736521) (lf 79724190736521)) (lf 1548467) (lf 7047258181) (lf 783712101566103580)) (node (node (lf 119309428007049) (lf 8265060173910305767468) (lf 119309428007049) (lf 119309428007049)) (lf 48933166964805) (lf 16040911023) (lf 6420169578360718196752)) (node (node (lf 1035923583015338118) (lf 8855446073854818779212) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1974497) (lf 3408153) (lf 7526974227183351070744))))))
set_option maxRecDepth 524288 in
private def p20377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab619681ae8d070a1c08a45918b2215222f9c683159900062f980008d5713340d8450b8a160d921d8c3b101211a8e26981b0837706ec1a546a18a1e0d8a34ac10d02ad1a4605180168d1f13340da46258966067a0ddc66b0c4a06ea341cacf04162b1a295c34f0a55147629885b086db14741b6465f800e2e422a7c54f155d06e60dc8b6a83e312dc59a41d38372074a0e8c1b903a106ee0dd81f080430e2c010460f8cbe183a2fdc65f0bf5192e351864a8cf71a8c35046738d461a0a328c6a30ce5180e3518602883b194420e46778d7219ea338c6b90ce118a635c86288bef1ae42fb45218d8e148231ec6c70c79192636886488bc71b442f1464d8da219da24ac6d50929190636a86408a431ab429044e78d56139a24ac68f0929192e34a84948c931a4424a42fb8c9a0bea2f2c64b05f5178e32482fa8003178c000441d8bca00021a6c34d0d7d0d2e0208b8884870d2c5bc41fb86562ce20f4c1c50485070e0e181fa838307040f441e78382079a0f1c1c103c507960e081e483f3070c0fc436186960d821b3c34b06cd0dee1a6837a8517071c145435186a210720f0c1c103c10d8e1a5836280ab01545aa4b2f86962d9a27fc4b5165d09960a3801684bf097c18082648043008427f46978a1e1a5a306c60d05f61a8c32646258ca218925b8c4bf16e12c660e1853103f519fe368867e89ff0d0c27f8b188d9f2cac19a452b81921284089841c86db06ec1b6826d0a551a4e02881fe8d1303a400b4623886a125434486c70d2517be2cd85130c4501962f780648cd305e45d7444d889a19a21f5c3eb09411ac636786b097630ebc21e4baf804e0202323c6d50c8e0bea1cbc527072d2eb605e813086d70d141b54bab82f62ea6013807c82cb070c0b2436586960d925a9c5250a951a5e1a580310d2d1aa65cb8b9c8d2f0f4c1b143d187a20f1c25043978a160e5a334c44709410db628e836c8cc31b3c35484e683fb070c0fe4623854616ba1cbc3970a910d6e1a1801d06b5184e30386128bdf17bc330452b8cd207c434b8622888314ac59e84f70b0110f6220843d09412c66210835a95130d2c58c46bf8a5e01241bd45f38d7e17ca158c00700060552156c2b105fe0ab2535c4bf0ba605ae58781a882cb01545a9416382c629cc0b38aa882c705940b58a7882bf070401781e082bb057c53c8aa902ba2a220afc15f14e6058c535415f82d2057c54346318d7218c2319c65f0c652e9e2a88580974b022405f4ba381ce005a5d0c09911992e7e0868134973b02240784b9b899e12822dac089018516ce2d984f10b692c9659284a083ff070c29881fe97330cac5ad4b9789a606ca327c6df05f6197c3274b95857a2e4e36c86458d8e19125c8c34b09da0d9a5c7c25d04ca08ec0604b57865e2d5a5c6c0890181018e0e2823b002d00f601e806297170cac1a04b898a3e0db61a2836c86bf0d2c1af46cd869600ac1b34665838614b427e45f18086023a2f7c6cf0be1018e1a2836d00c6199436685ee970f08e413a46818d8e1a025c2c5a509412e0e291854a97031a6c26c4b7f861e0ce2362c5c30bcf179c362435986860d625beca8b153a081c54641cf8372073a007c1c30a5a13f400781fc8b3b14fc3d640c98b3a1282047c239011e03c2062c0c5000a03221e1c3c309b12dee09e81a8891b136c1e1c33b077b1a84351865a82730ef424683c2826704cc0038138810b070401485150542088c0f34083810a000c0414b79806a0d825bbc41b07c211425bac08d078a030a5b9c44b09412dc626d8b6f8baa2db658686988c031b1c3004b6b8a02073a5b4c34b06ce0fc41b243dd87ba112425046af8c3e1aba5b3c517006e0d8a30fc6cf0c3d2d7604b80991131186e0eb80168bdb186c26d85ed0d4918465ae861096cb15c413d4b63838607fa5b0c4b316012d7e077827a96bb1b5434c4b5b847209ea5acc2eb16712d5e26980ef03692d560e1853303fd18fe2f6863e96a714cc0fe46878daa1a1a5a8c6070d3518b6368862c8d171a8c3454b4f8bce1a225a6c4b70cc70c6c0d146218cc61a5c3104b4b896a0f525a4c31916611a3633086cf0d192c0e25b8b02968f18f43638608968b12e45a24ae78a7a2b9a5a2c32903452d0e29e81cb159d2d0629e805d14552cfe35b85888da71b4c36a8638958308e413b45bb8a4a15222dbc4e90b61153e2a785b70b722aa22a7caab0b762af22a6c54d09d2153a557caaf158216f45624b3d8a5616c259dc58b0d6f1b4c36a86b28bd317a435b4b3986320d0259bc2eb06812c261738b08966b02e40d14b33838a071c1844b3184720982597c3270ada173a596c53d0b152cae32a86078da2181a2fcc65b01f217ae2f585f896530bbc54a4b2783aa0c7c12d4b25822606ca31dc6d10c750d3e1a7835109412c8e141829296430a5c58fc239063e0c2258ec3210256068258dc1a3033e0c8409a4b198a260d9258bcb0506791a9e0688a668cbb17b432e45e18bc21a9c27346378d7218da31ac6d50c692c5608680169627194c588c6d50c212c3e36e86198d461862586c6d50da52c2e1728b09862e0d02583c33b160b1b4c36a8652960702f4580c32503452bfe187833b012a196c0ca8afd8bd618322fac6070da217d257dc4f709d60ca425c81a10b9e04ac2d744df80f2062a26ec4df0912137257cc2cd0679) (ReplayFast.packedGroup 6 0xbe413582ba8d1303b43444d05850e2c7a681c47f031134060ee812d055933fe1158047046533f6318860a99f72f9c17c826e99f3229431089a099ef049c097801699eb2cac19d4b1396260cea679c2df05c22092678c0d112512eb60168bac99df0c1c18082a899db049400b41e585520aac01981e48c07180c32d4555876615525f7cbef0cb1069625b81a48bd717ac32d4ce984ee33a413d4ceb85020c1c15d81eb04fd33a602681fc99cf068c0d0802d0b6933965338ce3927a265c6228ce183da2a3266fc08f173a2c9a66ec2890611336e06881aa99b3234c31089f884c7098c1574ccb863e332a66bc9490c42221266ac4b7079e068a669ca0d151a334602381f8964308e418f8b2104b5333e17c8270999b077412f4ccb84ba0a5c1844cc9863e075417f82ae84c70c1c1314cc782560c840d24cc586420682661c1d5046532b611c825c97ff32b45ff4c6b8a2631aa5eac31317a9330618a8c86839f01240e74bc3864a2f0a659c4d319650e76288839c86db0a741b641bb8a2606ea65fc32d18ed321e2578c86997b12bc19c8b2b190d1a5e597869704b532ee0d18c85018532e6186833498d70d7c25b8c6a996f12b46314cb5898e2c342e94621895e1882659c32f01de06da658c52f088e0dea657c4bf09b130361928c0c995b02c461f4cab961a174230bc1ab0c2e03ea5b4c3af09fe15b45a5825f0a2600dc5b44ca989a6329e07181b4994b2db42e942ff860e0bfc0ea825c97a30c7c5e882a8994722d404b89ce994301340ff4c9f8bda06aa310c0970329147e23389d085f7129c26d42b3846e0cd417d82b304dd0e76017825903810db60878bb2839f0e7464c41bb806a0d9a011c5050045010602081ba8047008c0e7435980820db20e7c3590c42073a0ddc51f03751abe357876b023a1e02357c121023e1d821e9c50f00620f4c1b341b98d5e06e23f0c5070fc13276287835e993700b405f4c99820a009403f4c97898e06aa64acb130671324e31886589923131c6088b0f16f51f862ca854a8f6b1f843c280a10f69323e174822897af131c5eb43c98a1e0f22646c0a10f5d19962a8866487930f241af4c8b83ba096a4bbc7b5111e025c4bb4c69898231a2644c3fd0a91321e0508194990b2d140168c52990705440a98016990312fc254864898ff16ac2d684fc98fb12fc60c8b6d09b131ee27884e90b5d31e6268814d036131de268814d036531d62548c6298e712a46318b5109b131c62548c6318df2d4426d4c6d8c2213722fdc4dd01f217ec3524c6b8a262dac1b280b9034931a60d582518c221362126c25105ee0932633cb0d162217540d5857118cb032c1f74a6b827629aa631c315012a0652630c32d0bbd0f561d783d498bf104c22d842a98bb195419b4c538972314a62dc30d0c79316625c8b1c84fb133c1bc83ee84f309f41828278987f0c8461f4be9829e06225e5c5d317960b645f44c5789662c7262ac0b31689314e19481a098a30cdc627cb050ba531360918c4b88360452624c5a90529311e1958b36988b01340fc4c438aea175626385d4852b0c440e582db052931061da8090987f04ac0ce4c3d86562c2261dc10f026930e6141864f0ba530de0f982f0986b119c42b4c338b462eea618c5c31796174a5b2c0cb16c930be02881f88c5f0c4414182c503960a4431782508bcb19142f24c2d8aea1742615c4a508ce135a0f1c1e31853145428885ce984f02cc5a64c258526191c31c463d846e093a317c63d0c5d308e09d841308b210da610c63f0d9503661da80d8983f130c2e94c1d8d1610da5eecbdf0b1212445ee86b498372c3460cc4bf0ba52ffe19280b1033a048c094806700ea018c5ff4c15815e305260bc5750ba93056052801681b303640484c138a1e0d92608c4c70ba5303e29e85c4981b12cc5b081a1005a029c0918016981707ac15d4c098c8a1852603c51306c5301629681c29807174c5e585c08d0b0c94601460f8c1e1a12601c4b31785300623388c297ff02c40ce826104b604a45fc4bfd84c22fee12d8bf98a22079a5fbc53d0b192fd6175806903112fc60ea8bf117e7172412e4bf183aa0aa25f7c5e90b152fb65c982ba97d702c45a24be98b52170a5f3c1ed05752f9614181ed0576191436c85d297c715d45ef4be1816a09825efcb3f0ba92f7632683be97b718dc1384bd988ba13725ebc5d3161e06aa064c0c90b5d2f5608d819297a70abc5e8c30704b92f3e24883be979b170c5e5c5e70db12f261418646978b2f141dd4bc7862212ac05081978242065a5e2c6770c151a2e34586dc978702c40d141e1806607825e0c50d03c52efe25981a2977b03e430bc5f70c2d2c560258b14885f19f42174bbb821e0a2a5dcc4d103652ede01781e4976b13440da4bb38b3e0a2a152c0330a2a0a940f34baf80620d8228bc517006e0d9a5c8c28b09da079a275c4f709d616ba5c4c517006e0d925bcc43f087212825b5c03515110fae1f383ea96cf14242a4410d821a06ca040c04701012d5628a81e696730c7c5984b3582920452567c32b161516462918590959b0c641a0830504c12b1e01583a100fd2abe01583608dab01140bb807a8da304ac19084b703411afe26a85de84af095c2a986be8d8f1364324869a8d7f022c0f4458f96ae2102069c5230a0e163c2a540018002034a35cc31b0341)) (q (ReplayFast.packedGroup 6 0x15d45ee437186e20eaa670c33d0ca62d5c5888cf910f5126e429849b1179034e25680d294130c3c6948a0899b32e740018b8c9673214c59c88bc854312e462982a30b9d011e007804705420bca59cc2a314e2126e08e89e08543003c067893d054215ac2b389e70a7a2d4c54e42a1801e033c02381f90472316418f80f30bbe2ce412e82a103ba125c24d84b5171a15ec13c8bf182ca0fba0fcc93d132e338c6728ce101a207e44898b8382961a8a551c5c108461712504c30f19b2064c310811d10b9199e256830f01a704740c9404781e6034c5518a09008e003c5c1893d1ada214a023c2390cce010c023827483fb15fc0fe82749547034c181832f14122a8c5c1ccf315292a8e00780f3127a214c55189129413003c0678a0912792c7e65a860484ef0c1c14d825c84ab358c42040d3801e2a5406980cf19e5034e49e89971ade3382007c31f001e0b941a082e5063e0c0c1828bf0801f35dc17380d3001e2d5c30f400f9aee034c1958239199615842b585db163e095414482771706003c5be427781a60cac11c82770a6233a2069c0d31266176c602c95515cf15d4330c44115410a5e10b860481a735dc17385db01a6070e60281c281a735dc6be82e7063e2d046bf80d30b92095401386611af5070e0f581c319a2334c294805d15ce0a5a6bfcd771afa0b9c5a080d303ba009412f4b41941a338402e884081a735dc07986d5172e034a14bc841168226aa12ac31f052e09526bec33f1aef07ec6bb4d7b863e07746aa4aad85aa11045564ae790d215d45734d77863e354c50485db1abd35762928d5d0b61347604b81909547017409e82d1150e2a8c5074091814e0242655cba30d45322e47f8c91108128261698a9482d7131c0b585d48ccf0c7c6ba8c8b00f5187e4728c911049095612a830881a7034c17282e70a0b14146bd8a088a0b0114025861e81a70c7c17282e701e6199c6bb850504b6097c04780d31413210465588fe81a735e453380d316fa3472282c0f3173a35d42828933108223fc02e813d141135de17382e50cce03cc0ee807b1aee35ee670882519562392333c0f30562055403d801101e2187e6bb850599c23474533434b8366012c0da412f863e04bc05b819c83a72a345458a9715320d2c28286670c3e074a6bcca8d14ce09b45504d779266210402e8a0c8d531aa40d74d75804a01ea6b9c49709360fba6b8c3af07dd353e0478b9d04c11a9e6b881d519260c7c1a089971a9e08cc2948b63009a01440d786a71225353e6a78c929ae3324c18f8341127a2a546b7c1eb0386334c29482151539324e18f83411926214c16a8a9499bf009403e4c93863e0d044cb8d6f03aa08a4079806f00d2324c4898cdf0d4d324e39e8741192535be18f834119c224f26b6c05d05a2283a6b5c6d7183d35a6021807f1acf00140784d658a76162a6b1c8691a9620526b0c4c5183e050c0b54a939526082c1048a1695272a4c10a8a0a9abf24cc4aa8d4b11c93576276854a9ab719043024d5987e22522551c31f008a2a8c03d4c9389a606cc64981b4954707745514d5785aa214a6aac02504b52f46025808e961f08e413a8ac1019615c45878c9683bf077c5e84d53865a0d026a8c1d51aa208cc6a7822a9aa307542a285950b62166c5e84d4f808e07fa6a6c57116bf08e41978b5e9a9715d46858b0f961e17526a2c2e1152911b623681709a870ac436a4d37827a0af2690c13b036533e62638b7a99af017402f8944995704f45424aa3804e0a9a46bc05d00c22162384c33d06760c3c358c2cd1005198618382ae819f316406745fd91e6342c4af42a184720c8c2b385cf054209722afc3f50bbd033e06785de842f15d465540cf81e6033c1fa80c5042e0cec32a8d21119a225c04c8a4c8a7323cc65b8924842f0c3c1868896828b0c3c69b410b974606d2067c5df1a920b04191856707ea0cf432a8607019e08e412e829f0542145c5518a71152e1094469830f19b1033e2c182e905820914191815b0e120cf432986550cb2195c5888b0d0c82181c32686290bce351466b8cf9183e07b46a18d0b17ce174415f80cf050206fc08582850aee15e40a285fd042e0abc2d385c10a7219843a786210e15085e35885d30912124416081c90432085c29c80f50cc2157c6a383bf0e091c36367818e8e130b3c0968125022e0cf43298655161a19043038d45183e30442e9848903261c3438488d710f62e8c63c4d45859e0c3c6a288a49a930b3c54a4d2f9a5e236a17fc56705fd09ae3208b0d0c8e09ac2e84d479a3206526a2c2f5061e2f9c4424d438caa181c3298cfb19ad35060a681849a7f181465b4d3d83aa097a649c14717451556167833c848309042aa4c5b9926316a69dccf5196d34e61918bf09a6f33d43104d358b4e1702699c095149934c62b485ce9a43181c6904d2f861e27fc36786209a5b14f454e4d2b930e32dc5004d29895a3362693c32303aa159c692cb8f05fe348e09682a69a430c3c66c8621196e25fa68fc30f0c41347649980d111c9346e021804b0305346624485d29a2f08fc1844d1586a604e2689c2df067934460b2827896cb17545b28c969a1f05346594d0d982223ca685c4c719b534262f580fa84cb052c1324d07808601fa678ccf11355069605e81a4974703ac5d14cfb8c8218d40f682cb19f50be60ea822a84d7) (q (ReplayFast.packedGroup 6 0x1b161f7836f081d1af6627833c8d63000c09841e5864607942e742b399360aca009c00b0006030a004c013001202fa354c3af07e20d945a546a783b6348a345c4c703511a1e169892c8cd723944a78cb51a7d18d616988848c6718cc23b846f13e118ce431846b10b118c6079813d00ba2a146a18a0c8c3b0b3c6ab45fd81e603142b98a4e8bc3008c2c3c31717150d3e3ad84cf069d09fe5f8827e8af315e466b805d1ab115e6412885d07e2235a282c5e90b0d0ae660482b889cf20cc64888f283eb07d413c449b8c661af212ac57d0afe13f20fec51d04f107e60e1805104e9070e0fe827a82af0f3c2e7402382ae003c2ef8023168a29341fa85728047008c0ab81f90bbe0c8c00780f30386095404983230582031413785a705462ce4538833d00b6195c40185e702ce170a0e1c02302ae177c19181c304ab12e462981ef8546074e2cb85ce8387003c506802502ae07e42ef80f3018a02fc00581ee82af008c14680f305ce0b9419f85db038601640418cd10936334c1be8b45149a139c5cb80450daa001c00c80290056055c1b781d307e20952273cd5f03da322a0e1ca0d09ce30140e18b4089cf139c420449b80460cfc17282e701e633446ba849b0a0915ce12a8897012e25fa298cd75004a002c05f449b972e01146ba41f98046033c17481f8886f316c2bb4255812a2e82011c02318a6321462c843704aa35243a0873d10a6278423782d50a622aa42688445093510d634584348a73106c2504437886e0952085c4d3069e042a12ac539004609545a285730af2244c6a288148af3024c0688bbd1a1515de186833a8ae7033c2b2c0f7122515165bc8a1484ab008c25c85db163a14e412a85450aea2ab22acc4cf1ae115162ed892919e22f5a29cc02309722c7464545378c2a18040b6453190a627844f284c3183e116c20985038282307221bc43700450ace1598bb7054d126e0938ba3036110de1908d5285670a9c28a82aa850b0ed41f74273822e314a0f2c2a90a22079207bc0d117ad008e07b8023117a033c6a2880284df12d42b285ce849f33f412741d18096055207bc023001e0a340e8826f04e60a141598095062a214c4f080f701a50a160e883150196034414282b3812a0b3c02d428590a6126c4f0891308de034c35186090276180416a816c84e7025418a828d019e278465b860501ee1a1c06580d1122631e435189e50276104c22c84c3086d09be00789751306033c187883304930cec59580d283a3265c4af89a7061e34ea07bc2370c0a182c3038afd0c6a191c2fb86310caa09cc13781bf01ee093c12485790aee0814281801b03a2187414282b30e7e1782290c57504e5139e02e8932882b0cb40da44058a761632011c3171aa6101400785db004621ec29c82971251008e20a80230c0a352c6954405880a269c4528cb70c0a2c3460888fe883b104c22c8143086d10160078404882f32dc57e86dc882b352c46d44058bfa186436e8d0c86e30cb4584421184222b5a1abca211436084451142ff91e6025443d40239622342a00aca93141e2a3c1068aaa801f0054011800f063e12e42e780cd8ace177a023c0a719fe005a011c31f008e075401185c91959008e011800f0bbd008e00a80231aa2011a011c2a318a500560078371002a22f440180230d623382011c00f002a22f445280230ace236c1b8880306d62be200ac2ff061e005427f837101990bfe0118557002a13fc007837110a6276c257809705fe265c1ab86050c162c4433b83bf09222d5c5bd891285ff003c00a84ff13b612bc1b882ff06af126c68e43558c9a17dc1df80f9075a319217fc0230ace003c14b89e6804703cc023801509fe075418f8cc9192634f200ac5c9008e008c00a82c10b4e0dc469e809300b6200c469846f15f208f6362865680b70c3c19c86530caa2c343038d46802b0c7c02381d5195a016c079800f06e2177c0ea831f05fe34f4153825d01762eb40e2823d002a003463f8545046607be202807c80470c7c02381d5195a016c1db800f06e20804122885313c2126c23781ef054629b453c848706fa008c1cf8a7483df0c7c02381d5195a097418286a680b70dc402d81ef05820d5c69783550e1222941b5c2170ca50d5e02380f303aa0c7c69e825d171e071411e8009004a31fc2a2853104590d5618786cf141107be079800f008e338c2ef40cd99ea282202dc5a701e6003c1b8804703aa0c7c42988bd13c2126c4ed899708de12b468e80970c1618242fb86770c021a0462f842b0862124c20a841706aa0d5c1a9805b13ce34f4671825d171e0b04182800302da04ec09e86a91225016e39f873b077e03f407c855900b6033420e866b09ce0dac29b857303de1482671c1d5063e0bfc69e82a7192700b45c74371801e0dc427f804705d203cc69385de86e3003c06788bd0e7a1d0402382e903aa03cc64985670ac215b463f837103ea08ac2a3840e86e3003c067856d13b6025c39e87410ac231fc2ab89e1095a169c0238ce3022e06ec68e860b0c1217dc33b868101fa0efc09c805909260d4c21589d308a6151c1b84ce3801e033c02382e903aa0c7c15383030d4d324e02381d5063e338c656800f0bbe003c067873d0e82011c17481d5063e0bfc69e82a704ba02ec0928305047a018c64981f718fd338e02380f305d2075418f8d2497bb) (ReplayFast.packedGroup 6 0x2b460928ad099ff130426c8699161a1752634c0d118d133f654e8a0d071e2a5a67bc67b195d33ce1318c7c9837114c63e4be586620c22576c4cf08a1127624e8be486af0d5c26d4aeb8d36136a571c7a908d21d92517c4a7094a251a516ca2d070228ba570cae107062b8a51fcaeb07062bb201bc03706c128de5778a36947712fc187848c946f28dc51d8a3e9457306c34c4a27845a0bca512ca2b144a0e045134cf1862a064a676c3230b9d329665284da99d712fc186848c99d312fc2464ce5877a0cf2671c011000e030a670c4b90b9d08365068a9d041a2a3266bccf7034109de18f81dd1a0209dc1534aef95de2bcc1c18af499ab0c3c367819494770e0451d4aef87120e3c5774cd3894e12944eb4cd1894e12944cf4ccf897e329426e4ad188362b42664c471118132f625384a50fd1329e23387a8993f12e46734c9b897e136a649c4a518f90a8619182a08ce719cc32d42638952129c25288c8806f00dc1314277863e09da647c4a718f9322e18a8cbc98ff0c8c63f85ce990f12a42528788980312e42504bd38276094259ac09710d9003e00780c695b323ac660887295a30a1c59a40f1800a000c0784acb88e23002105cabd1522082c5544ac9805a33b250fc6071981287618f8bd290c3009c157421588ea0852308c049005201fa1abc61103510946260825103510a7e04c809510ed085622e8860842700a4683420f83060a7c0c44205840a0854107820704260d5a10ac205042a082c1ab420f943a08345644205943e0814101820f06ad081656c82051465287e5688acb0412287a632c12d024a2e8a40ec47508e22072131c31f006200d41314c5f88ba119c4ef4c5b86f613c41a84c4f888e0faa61dc097111908f611e833c85f30ba417c4c1d88ce11c43f14c0b88ea119c4094c0983aa323a602c46710412fc62608c9e97cf119c3ce451f88e2147a5f2c49f07dd21862338860976f342419e494388ba11c44a14bb181c631e2595ccc1165615da1a7c34f0c790bfe050855d05fd141628286da85130a246014bad898e0b12315c5d712650d3e1a7862a857304f415c4a4f8b52293a5d2c4d3065a329a599c4af17a90ae615c8cf88baf15d4263828316661b5c2eb41e185062cca0afc15f03c206725d0c0431ace01f249ec05116c507465cb81d0817f02fc49a82c31279299e05b8129033903d65268a0d01ea299a03dc02900f52e5e008800d01e10a2e2d1828a81db03b413c4197862612b40cb4b8f83da0b4c6678be6968f12dc0948b46970730ec0d042c5858a2f920d2c32503492de618985688d0f046c3434b6583962a2a5aac30b05252d1e05c819e96830c2c1868968967f0de402b4b398832128259bcba31706005a30accf90c2a191456b4b33846e0c442f14afd9922242256bc283058e34da563c3110ad11b1626786c4955b0b1c1494a938aea2cfc616428f98a6321409a424b8c5a178c147824a83e3134c59984b703e20ebc592810a9443075c5104a85864e0c22536c1d904bd293e189805b0285290623585c694470b1c15e4a218176096a2d2c5a508360a2a50dc2c9059e26d2504c011000e03024f2c0110181235e1648bed18211d6e5888b0d16c918c604686308e830af409d8cb28da71b4c148473d858e0a4239dc30b04fd1c2619d865305b21b56141826a8d53159c12e4687823e234a02dc12100b519ae0eb80bb04bd18d6099811d14e518c60eb80c08c3f009406045fd865a2cda0a0c141047d07be0f786528bf3194c2f0cb0d183d16b608e89c4830f01e40c345798bf20cf22b9c121148115a61648283098e30445eb8c390db2032c11a8645181609d2298c5570b4e173a240c5a9129d105e5a3818e87ab04842d48292869f2c3460b42ff8c7a33f464342b38b360a7663d85b0851316a44d3427f85b20ce211fcb95183d079628881e483df2c4464b41e58052079a0acc50d04bd050e18984ad0242064a067c143098a0af460481a8817f0b1416589b480b72d1c149402384c209740178b54801f00bc01682a68013008c5ab80cf0bbe0fd40048b45001e15cc5264009819e177c00480cf0c3a016c62984b9064607bc54a405b81260024067861d001e139c05f805b197221ec0abccb50ca502fe05f80cf8012003c0678b450bc20b9452684e705fe025430f86311005033e011832b0646003c07985e1019e12e462982a30532173c184823f19aa32ea067c00f0012178417280f3018a0edc29885791419002662c8009019e02fe05f89128013003c173827f0646008c6238159096a079414481c70b9e15a4195800918b2055c52782ff1ac20d3c6088bd704aa1b64065864519d509fe0118323188e0b9c00480f30b5a172c2e481590d520fc41d78003025a0f54563818b030210f424041598046003c1918c4705ce31642fe81578c6a1a1c169866a801300240678913019e316405fc8bd098e003c4ba85d3082e2782004c02306560b9c1918c4701e6316400780c5096a0acc1438009017e000c0968025031606045d88158801303cc00780230646316419582e7188e0acc1448b33018a12d400481570b9e15a412a4157801e03cc00480230b5a095205fc0f318b2003c19180c5096a055c079800f00460c8c62c832b05ce311c1598287060e0a7405f800b174a0234062827f07e2133c03f848102b2060a159cd170565)))) (q (q (ReplayFast.packedGroup 6 0x10c20e3c237061a071a59bc8c316a235fa592cbd51ab61992324c3470692192212ac255010d1ade2c586b70ba9211616782d505922112569c4b10b9d142e091845a874700ac1d1850a959333d40ca4a2f89a60ebc25b892b0223044425041f1863607c2461c4a71935215e1948c9e908f35ec4dd421f843e211c3fe812110ad211e08d811f1185087e4558847023a26e2040c21f010113d627a8c82944b13d465544f389ea13ca180c4f50601116e27a845a83bf13d40ef4a1389ea2e8a4a9c4f5166d253e27a8ac8929b13d4592426589ea0992498c4f51425095627a8254808f13d4023410b89ea042a344c4f50d1124ae27a8952904b13d4412482389ea208a410c4f5129d13f627a84fc802f13d400b419f833a067c17e8497036520761858ce88d4f131c618454598322c1469e41f3865e2a12076c1d91959021e0f980ec807f12d42e74001807e021c00044f789ee15ba234c3e104f110ae2568121085501961948ce0803b007403240818052020222ac30f07850e1e16c83bc854b12b42344277870e28920a0c2c7028107160e28c64834f131c0d3424b8622092a023c0b7008d04b60968276806f327401b41df86422ffa0d2c50703bd04fe17486a6817b1294251813f099e28bc1d780bd02b603cc1f8881d1282020c26e805f0d321514633413f894a02f40ad84d5129a115409f84dd0d322c4434540bd95a613d425484a5094620845178883129a0fd44a880bd12761ae43318b470246024c0548017178e24c41d784cf06f21a241f783f10ae2250429d8c670d66162a05ec4a5145e12a444180bd125615dc32d867b09ba11c41f88940817b13fc2b680bd034a0a9412f43bd877a13625f0c3270ada2f826c1c4af19a92c5e58b8c428bdb13042f68d6298df12fc63744f9864e13e26c0c4a915fd35fe18986208d7b131c35e42a385460bba6a0c47d1a812f1e6b180d11779295618784af0325141628285d4944712b45744247944629541238a4c81a70c3c06944fb8972067a27ac4f509f616c2306c60d178d186e263823718710e0e30d838288db017c2364c5d82761a2a0e3c5e318b907160e281c706520c220f7c0d103dd288e54f8247848e2a2a332c283144509ee03781d7045109d613d866504e935f60b28a689af700243f24c9580121eaa51aca25146903060058003018106a664a81a899b712bc04b8cd496272c4c66d4d7781c61a8a6bac32f01c206ba279c32f09e535be2358353156535b62d4842a9acf2c145bf4d638982336a0f8c32d03e131061b78aec81d308e405380e91881357e2f084da95d30c3c574460382e2180c19c4d598666177a2f5c5eb01f9335e1a983b889e7133434784f3036514de29b81a884930c3c12440d38d9e034a307c4ad0242183a655c07100d6005a641c089005a13ca63fc1b505fa068a5d5c04301fe2eaa632c4b1099a0ca40d08bbf190a1a3c0d9808909e5305625284d88b6b16642a64101820216d2606c03107a60d9c58ac5130b9d13ce2798b1497ff13cc66b4ba389e631fa59bc4f318c92b262798ac8964b13cc59b426589e60992509c4f3195509562798254808f13cc023468989e61a224a9c4f3174519962798664929f13cc606482589e6320a411c4f318291a462798bfe80c713cc03144fd89e613f200bc4f3002d186e30d8a1306fe284230dc38d070e2ac20b9c027008a05cc03e411182222c9417e81a088d304740c8430189e6098412e80890c350a9e1838301054d117e0e5824c88b713cc056869088ab115422d894f08be253222dc46908b6254a22ac821104a11544114573814215ca6abcc670d3134761858d1c9aa7197469e46798d0219e26a8c4a50be532be22a8caf0bc3178434c4ce599ca34925ecc4a918f92b7618582d7067128662688552940b284c50c835914092b0634c84dc957f12fc60b4a6986562b022f9c46718f9084623a8c7c840f2afc55c8a6906b22a42101c5f3040e080c1084ad394562f62103cad3040e2b726a4c57116e1154e07085529a8f0bac69f45898b1213726a2c117012606426a1c11d0af90bfe18a82fe9a7f0c6c1a04d3d861e0cea5e2c4a9176b0c3c2464b878cee1a7a1dec3bd0671287e50f869a95e3181c0694ae98d9e064a307c1430c1e10aa51fca2d147e28ca550c575154113e62b38cac89e713cc27c85b0945b28b41c4838f15d117e618585f904fd2bbe6608ab796a2137253fc32d176929d61958b86947b2af41c08ab294732bbc1c38391071a2bc2512c37f070a28e24a2c38b14790e0e5598ab9070628521abc4c106ad154e19781b489c7138c2504551837a06fc2f14541812e2f12280c6090d0210a2277c5510aa609ea274c4e909de15ba262c5010a81108e2628a24883f108c53a841f14fd108e2118421156d0d6e1ad89550a7625121adc53d0a7e27da032c06506b534ee18d819c9a6f119c2528cae9a5f15d45b8448d89821232695c4c11a53136c693cb6d1821329625f8ca48d6300343584d2588ea1372128c13d04a1184e30981a882830a0c0a041ef83de0cf22c4c5890bd21a7a691c3bd09b9347626e83bd04fd193e11b864f182d345e25e845d09b12b861898192898b2b841c7838915bd1076262841c8afb12bc68e42418afa0902633c4c718cd077e28481de96df12fc5b784d89a1b0c540ca40b5816a2da2684c46710f1) (ReplayFast.packedGroup 6 0xf4425f83930e6e314c5a28c8507a619b438b43d38a82048c0598623095602a400b86230956133c1d783791aae13721e0c71d061a0f021e8c0b30a82314c25f811702560e5c68e872a8783348c19d439786860d24206439386860d246298117081a1d4a059c54116a202ca0cdc4d10ca1066632285be8167002c3ac80b303320b5437c4199897202cc005819903362c74396419b80160b642ed873e8333002c3af800b03321bb400487550686314c5a28c85022e048c04983930e9e02a400b819b085a19f4267894d075e0de463387188337002c39685a90ea90666005875509720d0c1a4834717861c7c6298b4518aa045c049874f095610a42ae83c08167002c0cc8719072e1cfc1e886f9098e02cc19c8add061a1cb438f80090dda02c427d8117027a14da059c00b03321c6419484b9098e0d241a38653092a12ac0d1800b072e1cfc3aa80b30dda0024629872d022e066a1e8c00b0eaa0e5c39f834318a6316408b85d50e590e5e005831b072e1be425c8c53168a2a6c1a1834502fa2a9c5528439087e0f44606439798a6002c0cc8719022e1d54005834306920f4c21484ab184e1bb400483970e590f4e263867d078f2c445bd419980160664336873e833306645a2419b868617520cccc53066613441a1834503322aa455c8ab3001600b40cd84d10bbe14bc22685ef089e16c41e380650362197c2b380d510ad06660cc819b0016110c60683d318aa0f4403286ed0832144c00485ae88870d0c1a284428cdf0f4c03245d5861616a42ea83388cdb134453f832d168a314c333c4f50365194625c80e3036231fc64280a31049188e1a4834709821b1a301c41b02a2049c341454180161c2c2a0800b18fa1c2a2a0c4a50e0d143e6298b450146321433a44ab8016143c3aa84ab0e9d143e25284a70e99035606d80d5002d1036252840d0851115e6298b45190a02a433a43c18cf20f020ddc3290972303427d803503760d9c2878064886b07b415f440d8cfe2e021cbc11f0a810e4e1a18349068e0e5a005c5dd081a0e4c00583f906920d14398873908ae10d22f5c349068e130c24a440d87261d4c1fc840d0e8d16fe36c8c1089e70d241a283470986188a1ddc349068e17aa1cbc4ab077619e421443938bba0e5c005873707f21cc4229834306920d141a384f30e220ffc3a184c70a760e4c336849509560fcc39944f3872e1324222843b0d561384230c3db09410e5e2ee800b072e0ffc3a143978b06177400583f90e6214ec1cb846b0e6d0e5e1a18345072d0ee632886c880170fcc279846100160fcc382830f07722d5c39282cf06d60ce2230c00b07e616fc2308c53022e14ec1a18349068a1d3423583930cda19bc586867f1a3210a22eac673085916fe2ec85d50b7e1d5a2eac2e105b21bec62b872e8b7f118423584f3160617643908c550dde314c08b830d0686175419b86fb0caa315c33f872f0a8316a421644f380160ffc3a8446187f2002c2304485904a1aaa1dcc00b07721c52230c3f30e8910362308b508017002c1fc840d0ccd11261928b61014e068405b84f2881b180c34a84cd090a002c20685d916a21d7463c814d16ee1124387854108021bba224cb45190a02244a6440d8d2a10342428695076e0fe41a18c5304862aca206c48500160edc1fc8449081a16fc2a086f10686017c5598aaf14291a5634a846b07f2002c333c3ff0e95180e33386030d2b002c1ff87568c07180c1a383490d2a12ac26384950ca60fe4235846f0e761bd462b87288d2b0fe435d460387f21a54370860309560d241a384c7092a181468f846b0dd11b861fc86e08d2b103434a46e188d61c0a35dc46b0e251a5600583f908d61d2a333c48500160edc1fc834306920d1c1ff87570e3612ac26384950c0a19f421385a70cce1c3c0a18cc10e5e1c8401b8ab28ccf0d0c2558349068e125433e82730851180e2a086e48893112438745eb898e1252242c48508fa16ca2eac05f0c0516fe33386e2890b0fe42428343068a16fc221c443156116fe1db83f906be16de27685b688931bec28087568017002c1db844907710e5e5598abd072e2ae2224c3f9068632141b08a9683bf19742aa400b8b7e17541fc800b0e062d5c37f85750a76004e59d8c2c801716fc25884cd076e0fe40ef800b080232146298b4506520d0c1a2801319c632ec4988695076a12842248c0d15bd002e6428c53168a0ca41a18345024619d4606893100160ed40a684a118b62b7a0efcb45012616fc0e2832f190a314c1fc8685014e19d40ef87230dce1bcc02f85eb15f1077e5a280a7190a314c25883f903bd19d6091894c83bf19d409381df1262054c2d946758aea0b3c61686db0dbe17a432e858b066e14ec18587288b7f175437e83f90e260d0c1a2853b0cea0e4c328853b0d761b24202855700ca169c2df467588d61c5a2eac5410baa100437245d5861e15041fc84010dd214ec5ab86e70aea2fbc19d43b98dc2131c1fc834306920d141a386eb0e061c1c255864b092a1b7433686750baa0ee42c2846b07251bae257830f06920d1c325865b06751b861a483470e0a1b84263864b0cb634f2370c4ad0e99183e2d4860e8a030d0c1a485008ccf0d0c1a486eb0dc21406256811d0a02199a5a8c349068a10d660f84c3086915061a183471a3e12bc2a0448b85c22dfa216c42d0916)) (q (ReplayFast.packedGroup 6 0xd5c47e4755947a2ae23a9c0c119bd1d4641f846510751d3e46e8d2f11cd04d65cb80f102691446130851104b516962d283088e9b12fc26d86991622358c69789268e9711fc62047498506046c556474788ce278a3a2c1ed127102ce35f83f501661d1422987068e8b1afc05983fb0a3e2a6a3a1c5390d111cfe1f88c1c806f0d7c28980368863123c61540b3886202cc21884a919351ce6233885a886328ac218873919360fc4131473988621cde56584dc877b119c1de47338952129445c43c584ba098428a83c501911cc60908ae88e5f274445a814313591cb6286854883e708e40f9472b956e050a38fc4d50e3d1ca63f88d2f0f8d1c9e20c85608e4b02ec1d7856d09fe12d45a5835d01911c8e015803503051c7e243871e8e431354207471f826630743578a7887630ec405580168d5f1abc3c4877302361f4238ec3fb18391c6e177884515511c6626a8b03081d090e1218baf03391c5e0a781490e2510be33f842e8e2b0dd41d54713849a2d12388c46708ea1dca1d8c3b1002d1c2e053870a8e1f0e94116470d9256106c1f58aec8763018c1d8470b816e209212ac0b703ae097a0ecc23904b6076412a46ed829e1bb2126c0a704991c0e2b38b30886310c43818b031a5612942538c9110b51c1e6698c7c8e0b29ac576470398b210c458187050e061294253866f137d1c0e21885eb0e051c162f58b0319a61c0e6298b450246029c00b814f06f2306c2678aed093e319c34c8c9a8df70c9424c841b1602068405b813488631bec2188b0318161bfe3738c7c8dfb129c10846fb8122135415980cd819a019237cc3050696018a37bc9310606312a218c4d508621bd62c185de8de7119c48846e7894a129c48f44318dce10c462c8b03120a241c25385f288632c0c218873b0cb619ec69b88c3123d10c625f85eb160624444878915094a119c2d48c2b18a62d140dd869b022e048c053867f0862005c1a9890d08fe28941ba859907551bc60a78bf48ddf30dc3448a748ddb052400b46eb8b521ba660c82c91799180e0a48123030904be23f8017144a2fa2048c603025e24c44958153104a018c04846e78bd619d663b830318f20534073894d0cea312a372cb9518311b8e25f8c70855b30645b68d24854f0a9c5f982ac8dc30754593825f0b9233ba045ccbb01160c2427bc36d1776019427684f68d9334945b68abe8d8f00340018134821b15c424e410b89a6043408546bb85ae046c386469588d616a42e3455582ae15520e2c32f03891a0e0ab8af88bab0b6423583530ba919f616985308cf311ac1a985008ce7181c32a873a8cdf055c39d4667970e04e22adc30f1591093605b8016839b156c0e6824c8b83129c695445998a604a422c8b448a6314f45fb85310b81168633d8c2a885f11bc21741138b42044c1a8465f9456230a2b0c56b0ac213f208fc5a9023e2d52325c1571a79192614182c9149d188e015818a8c2f0c642fe45ef8a7615d435b45eb864a299a117c2eb045d16fe09480b71a7511261668cda801712cc2244001801600022a5ccfb0ca51506065813b0d5514de0f68a42885711bc215452f80be03f2284cbbd192d14062728ab281230ed404844f585ca330a241c215090513ce23a8c728907120c54d44ab81a2017430b449598a613d45a24459814e19d2217c11f1ad910365838c1687770b846724397865a134c0f8885703690d260a183478c0e1a6c61543438d4a197439d415f82be2a2a139ca1f05f502ce6a986a48017002c25f80b309520d241a38c8115d5002e059800b04e61cfc1a186f90eaa11bc2804343801609cc39f80b30686131c26187190eb22ec437685df028a0fd43a74343801609cc39f80b3059e359c2e9427380161d5400580b306860d2425682730df204741cb86ed00121cb40a186090d020eea1cbc0b3001609cc37c811d095a0d0c1a483970cfa0eee2378428872f002c1dd8ba50e3109ce05984ad001609cc38c8cbf0eb211642794273801602cc25682730c0a050c3968c3d0e4e0d241a384c70c961b7462185db0ebd09ce00583bb0e3217ac65f87588167002c13983970e321c2c059875508de116437c875918a63164206811702461cb41e985a9095610ba206c273001602cc3aa846b0e9211bc37c83970e32131c385845318a6316408b81230e5a16a421784ab1606103438f818906220b042e986d70c762c8a217c34306920eec217439784e6002c38580b30eaa11bc22c86f90eb2314c0a68129024624c21a2c32d09a2199c53f41b789a220940db427384e602cc233870684e702cc13980b3072e1254255850906860d146298b45024602e41ba83cb156114261a18345085a314c5a28ab102460de405c4495897e192434d8c9a8887149421fc3d10a9510e61e581ba885b0ca42168c6b0cde13ea1e9c14f07a5103603583d3968a02e605480b9002d0f46284850700c90f061bc8aec84e711d4139439788ba119c3a943938112060c68d8025002d09ce23386f681672d4413980b30a8212fc1c9427384e602cc2a083970cda0f0464987168783188c2528c910ded0e5e05984bf0a820f4408b83d3081a0e5c58183c0885b00d45b58c1300c9103608b84bf06920d1c20684a70d8d10361cb874c87a70f4408b80b3097e0e5c39b43d198a61502139c541016612fc1e88273072d0f462a08b510166) (q (ReplayFast.packedGroup 6 0x135426783af06820c14510804b127201a41d8404b80320104267839b04a635c2020c019007b02cc02e82eb05ca2c0c38f40198082328400c80410166017418c803d008617c46a78b9d011e2c9c3908079197a04d428b83a70b921ca420f8a9a807b0064020803d01660c6411887210a8e0f6c1d280f1039e012c5fa41cf899e353c2b085cd167103c63a8875e80830104390807901e10566597869704b904de1e88548808300f426a8721008204dc23f81590e4a14b449e4137816600f418c8341060a0c0c0208d3900ba07fc00686c7051e0742020c03d0e4208a411881d703aa0e943928a9b008205240c58717026d010602e8710807b006405983190082088c01e8043011d00f6020803d01660bac26a893901e301741d381ce808302cc00c805d00820bac172813507920742020c0f10e4202cc17282eb00ba0c641b78725074a010410e81ff0d8e1c640e8c6af14e101061b7837d0402110402040f181660bac02e80738e22111454d403d89aa00f4039840e807b02cc17580190562075c07880030e421c940ff870e803302cc1968319068202cc18c875709a20cb40d981510696006418082e50b4a1734230401989a202cc19681b302a21be400c80730e41006602e80b30cda32fc268832d0366054437c801906960b9410081d100aa2d8c28c872106fa04cc3578a07007a29da0e8c0b3197e134419681b302a21be40eb822d0e4201741d281cf8e222a6a0b6ccd119490566362849f076a103c3a586ed0d2609ea086cc4b125503ee376874a816f0cb42c0408f811e13aa02ec0b300ba01ee1958239150a168c59e851d14d1017602e81cf016e0fec1f88159019602cc65f827d063211fc03d8b0918b22a6c1828cd904c6043412d8c9b0276083c34f80590bee03ea03dcb1901e201ec3a5849908320acc2d885cf0a4a2fe45be4159839e0fc41fd805d08fe02cc65f872502761c5c54d810d84c6119c171405d839e0fec05b810d188a017203dc49517a21d6202ec10d0196073c1f880b701660c640ac8341065a09f4255820900f601720acc1cf07e2133c059833f02da12ac0ac81b304120d5c54d4159839e05b405b82f101660cfc08680cb07e212540e8858103ba098c5be84bf09b61a7c2fb80f9012605645a9416d816e0bc4059833f0582043406584cf02da06cc13ec27d103105b61ed813b03a216040ee830709ba2a6c34c869d087a2c3430085cd0b960f340b6811714390d5e23a88dc821b02dc58c81cf016602dc1ab84ab14fe0dbc392813b021912ae1d383a5041901ee02183a900f6080a1abca7f04fa1d3a171c74d06ad082624484a7094a334437384ab10b50176104805d05c611d45184209841217cc41f42098412119c697886491bb119c60585ed107d1d3e695874e860f11d460241598a0e056213ec27d16060f2a031c307022a018a1e5c4a7017a23820e7c0b3016e073c0aa84d5099e0f6c2ed840f16d212d405d853912560f2a40ccbf10e9d0f364138abf1031073e05985db016e0f3426784d5081e0ebc0e784df88820fba0e7c40f039e2da21e6c0b7016629fc07a85db0797024c26784d50a9a103c1d780bb01560f341e58539002e0de421184df1632083226fc92f178e237a13ec4a9017a21aa0aacd69197e020a05bc0b70bb602ca05bc27d099e02cc18c80b706820cb418283031a72055426f8acd0b9a17241ed84a1083215842a388dd074e153a46ecca10461137e5cb80f101122e74097828f07e203020aac0b3016e0c641a08305060634e413e83f102aa1c9423f83a7074a03d411881ff001a0a3c060415584fa02cc05b831906820c141818d3906de0cb409d815500f20e9c086c10d153505561f880f502aa1c5c0a4847f09be00b409b415585620554422cb9f18a509f605980b7108a176c059831906820cb426a827d008623746a748458166176c26780b3063202dc1a083050606135469c8845120a24e40348721075e0ec625a8539076124e6267807d0092103c2208d70920b075c6aa48dd8ada103a422c4cf01ea103c1e683cf078a13fa3a8c4190b6109f665082310a4a09f2396cc11101504366058705021a05aa392c36f1882110424e463183aa0a9a1cdc055073514361ba8056873709f4293823084fb08c4396822884a708c4114850d0b2102de13e80b305d6135424383fb04fa114c05982eb09aa121c17283f1016e094c1e48cf284a7133c19f8445036502de05982eb09aa09f424383f1074a0e6c1d3833f05ca0c6407a80b7018207fc220822d0c621b1205bc0f5099e1bec05b871904a60c243928d7317051c961ec8c008e3308b42208d7303421b1c0ff44eb973a096a1e4cb97051d09f605985db04f9055615880c102a909f613e871907e2098c652427d81660bac172871902660cfc26a840f04fa0f842758581174229c410f838307922e241e5825e8b03133c0d98151125513ae267872484fb1354267840f075e02cc17282eb082a1d4427f872509d631ec03e858104f91d4654d80f508ea302c0498bc70ea11d7620d80630b4901066bc8a8d00822a6238cc0b30bb602cc17282eb0eba1c623afc1d118811d766428c530df62e7c620420994522b6c1048ad48517018c145830882ab27940aa475999b203c45fe416984720c645fd8b4882c7058c5038a0f02d228523abca7f01650fb61f68d7c86af) (ReplayFast.packedGroup 6 0xcbc6598a8502760a0415e4165909e059440f4061864e020420084b10096002c030881b101a304416986d90db6179c2f4853080c30bcc00581f50aaa201c167853d07f21534407808300c228ca0fac7630eca05960ab8d1281031004040885f10aa1ddc1678cdb100a002c35e8816810305940058081109e155440841df83be1b7a040c165001612c4040880d17ae304406586dd0b661864345813b0996139407683d7089902062008165001608e419384e507f20564040880f15362a5c0ec837f026e11a454c408196c2024c04082270a1207f406581370b2207d2113c76f0a7616ec55a83530ee507f654d8a9d0b7a1af20b2c04b109e1ffc187833b0ca62c34608881116be15c42e8404b87f2012a076c45108322cf40fe404b80960594200841f0a762a7407685231541076654d8a9d07162a5a0b2c401087903b6193854916ce15ac569404b880210f4272804a81030c9c275404b864e08e40ac80ed0096030466f84690705012e193823904b613c40ac84690706020c04081d9044e088c02540ed864e08e40ac84b10956030466f838306f6132c1ef83d707c2128413c841902ca15842e78241142603b42d744ab864e08e40ac8b3104b614442e4854909f60f7c1f084ab1a2113ee21184ab010513ae2b580ec89570754177854e88d315fc2998468893f29c42108a9a892b0d4c4284473946e28e451a443d8ede21340a287fc879b0f3441c442b859e20e220fc8390ed205143fb43ed87da026404b87f487db1d84050876687a7025c07c85f51afd0f3616c8836879308d43ad420d8d16083464b43c7865a042a1e2c503183d0ece1a98a82875b0c3424643a7897e196c33d82fa873f1ecc6608782821712e4642810b18a50e5e10485b283f303840fc8d7486db32144224209855a01ec1048ca486af0c341858964816f0c34187889080f701ec5ab85c1016d0d5627487e0851f15dc41a40dd8a720a3a06bc0d701ba005a127c4c1049d027e04f800086830c3443643078aba2fda14dcd05199615ac5908cdd1046037413a424f878e1a620e7c539002d05b66158800811f3304050824e80f7023c668807b011e084441e408f80f6073c252885b011e073c131866d08ea05b40e78cbd0dce09466368d0a839f01ec0b6801504221dc40478739105e1b8c3ff8c6904fa20420b6c16d19a201ec0478ba502da23ec41e83fd133211cc128416d839e129403d885b039e100c364816c839f100c03d82111a5e217a0d7c47508ce20c20a9c0991669054623a834080f701ec1a58c8e80f70fec25384bf09b61a6465a807b016f302c647407b87fa0054047866d00f611d4183407b894e12fc26d869b0c0e0ff400a836f099e023c336815106aa01ec0e78357072e157405b415187fa0054047866d018a0cb425384bf09b61a6c326860706de0c7426a8d2f16e215c41e28b5d14a20e9c1cf8151019617ea0a8c1af0d8a35cc0a88153075a0ecc1da8017077e07a42ab83090b9e0db45d9829b00710f163c68cc10f7902de2c48571016d0eee065841487631304139439791120a944ae407b80f61dfa1abc357012e02644444357991a1dfa1aac7cb114e31cc4b0434b88ea11c461a4307860e0d06233883e860f119c400886505fe20c208fc2e1023d0b8e2d4842a85630c4c3a4427d974a0e5a0a4c14907a509ee21985b284a70c9c3814231802a16ca023c259008d082e2ba820a845700543db420f8f9a04cc2b9420b88ea2dba0b6c4a7094a27ea047c08f02d902ce25484a71141023e04783bb19a63292047c20b041e023c6958811094e12fc26d86a50cba15dc0598808841f023c427880d094e34bc2f6885508061db2106c1090001066e2548ca4811f066c047420b894e0826252885a83371344328819b055a151432f87fe819308dc064419b8336023a0eec0a10f65066e2688651033607740e8819b8166213c41684a7097e136c34d860719821fec0cd808e83bb1bf445b41d1895208420e7c82919821fda0aac2cf18322c1465c40f1904a06ca064c31505061832047c65f011e0ab442740b78d360d5434f408f802a023c2bb865b0cf633ac46184a50776216a047c65f077620ba03dccc10f5d00be0e08033005e13ea02ec4cf0191012e1158231005201f2020c32b04720f0457683ed038500f61958239063209745c88308802b005403d80b2803301543498aec802b02cc2ed8019002a2c641f8801500ba32f407880190166012c65f804108fe0dbc047820b17ce1c146a4803c811f0c6419f82e703a101063d484a5016d005600c805d183a1c8458c805d1606321c00c80410a9a133c059804b039e005410181550c2235c42b88b6e8083023c0208b03190d0746106806b00e205dc3ae874a839f2a6c0bf820c81e300646ae403d86de02cc0258cbf00ba1274065803c816f1eb43d187a90f1e15d42338cfe8097006458c801900ba1354388804b153612ac243404b8f521294025408f8f5a1e8c3d3804d894e34ba025c7ad0f462b8c021c57516dd01063d68d2f0f4500f65f887a11a5e1e4a00cc01907e2012c00c80b306320104021803d06820cb42b68d4e8083012c00c80b306320104026856d0cd602dc6a74041803202cc18c8041068208a418281d50ada13fc25a84cf0789012e00c83f10096015400c8b0300ba321c6a485588097010400c80b30632))))) (q (q (q (ReplayFast.packedGroup 6 0xa165d28928843305045018a190c2a24a210bc2830bca2b5a0f2c8ff131a131c14441c7859226320d5c05b134d055e2638c38818f32fc2d9408f811e2e942ef408f811e35644ba82a1018e30f44af82e70aea23cc2638c59112e310c0b586d70db61b7409d86070bd218640d580cb02ae2cb4496415780ea0604083811707ee024c0c884af12fd031e04789691ab225d418e82a111e6031c6238b8b125a0b0429e84c7180616a44c140c787ee023c4af8969054223cc4bf84c70aea310c0b586d70276181c06382c51259031e4b48d5912ea0bac03a82f70302225c08b84af15c1023e063808f054235644898c3d11fe316443d82ff07ee2482063c08f0542031c61e85de818f023c1508c5902ae0b9c06383f703ca0b4c29e81c71555031e150808f02ae0b9c1918c5900ea2c2c181813f07ee031a0afc323055208a42d5851c818f2f5c2d984410196133c1fe810707360a1406341579ab2316416f88bc811f0a846ac808f1226242418e815711fe311c15b88e482af24240ab88e50a7a072c16d81ed0432085c313415785d60b2454a408f8542055c2ef831d06562e2c62382c1011e12d45638935098e14f46018a9d0b4e34c45a9408f958e24d44e0815f011e22c215bc53d056e2d9211dc23b11790ade5e08a9c82af177c18e833502ae12d461381e306d6263415b88b086d72d943154157863a055c0af862b126907a60f4825715f50cd615085df05d60bdc1fb8157866a175c452815713410bde03a802f18a62d1411482330a1607dc1e880510a920e940c442a189ce0f241c1836b05ee0a8443d83f71242157466084af014218143058b0d0cee2f3c2e942a18656309c69f8acf05420dec47243c986d624241e4887b079b192449243c986d6205448482dd06220bdc1c1832b063a309c629811709ee0a0c1848235124a16a4612438386d62b9c47f428f85a60a3a1bdc4e90a7a1f8454e42b7862a15d411b84c7185a05ac32786db056e2f6a1b5c3f71922002a1a7c6151319023e18a855d1982023c1e48604866b27044c682ff1161057e0af81cb1382157429e8a9f06aa2a7217bcd5910a6324448942df932e0bfc1fb89da83cb24cc44282ff1291027e04f8d14805f0ca425c8c29005d067603b8d0281b3036407180af00da041a070c23901c1052e06f8106816302c4192819d024617ac3488107044e037c00b414784722cc412d81e5020d03666548d77060a051c0a5826510460362151c57504d3042c6164241895e156a0d4c269057502761878b7f0caa1544263830f095e2dfc66a81a915d2194c04e8109162200040d541f986260f520cbc233054608a202dc313032e16a402d40e19aea0cbc0708147029607e44118240859701d40c442a38a52322214cc0df167d0a3e29e8aa2848301d4083423b8c922782113c23b01b1071e1fe854c837f0c1418182e91a7106f60de81bf0c8d06d61678c2d0dbe197436d86370db2191419b82f705ea14842a082bc81e31344078410f83f608e41958a85168a3214629810f05321bbc126410b8db618dc36c8645171d00de67d865305960cd2005c03707fe002a01bc0370bb6002a040c2c30506071a01bc03710a6002c20187750012212416c80810e76194c32082830e81020600584030eea002442488530cde205201bc00b08061dd4004884910a60c2c38488408017002c01b80810eea089c0858841036a2d5c40a41b5865608e454282810012212458781eb11ad042e005803701021dd4004884910ba21a46a58815065a134c08581b51006032c1e94227801600dc04087750012212442e886910660c4411388150b1e059604c855d02ca0d3a113c0091092352c42081fd865615a20facbf70936117a040c037174a002c01b885d102a02044018157106607d41958239161e2a142d1851c83eb21a4573884082af2c7c66041398dc235143184081801620540058869006e21745f588330aba04e4420832b01ca2a7c27484ef0ade13b42d840378bbe002e2ee800b006e215441a885f01022cac4024081806e215441a885f0102210c2008777013210dc2ab806518a60b3c1518a94810300dc42a81c5102e32d4329828e806f00dc040815683bf2f8c0b2c48917b9055e5738838827315742638be2810300dc040883d105e03de1b58576810300dc0408ae71051020601b8401010202640b24081861a0cec32c85e90aba10dc20283f9107500de01b882d0802213c3b680990aba02041fc884c8103101435a864d092a04e201bc037038a0204417804b102102060e28555101215742bb86590bd210141fc880e8097055c2bb4037806e20bc3ff8401018a34cc3b840378802031420083ed1499002e00580371086215442f804b0d0a1ddc07b881704f60b3c43380911651012e42a8805028a10043bb4037801600dc4278081107900de00580371072012c342876d1a9620342668b61190a16cc38586ab126213945bb403780961a1401b81650102202c2158b61190a024c05385b30af2209406586aa82cb1da4040c1df185900de02586850102352c1fc883b02ca0f3401b8679107d059629d833d0cb2195c2f485e7080a155c032883f0b4e2902040c76900c30b3c58b400b880202040308777104e215442f8d13028a194c4028b0d0016304440b406181020184427881f1a260b7c329864103ea059440841f58472) (ReplayFast.packedGroup 6 0x23c208ac4bf007a2f9c2338114807b0f0c01e8340832f12a4252887882a30ba403a81d5198606940cb413188ce2352092c4a9094a235208ac8f11b0221e2083c0af1aa2262a057c0af00e6041c08a84c118b20494233847107fa266a092c4670462228c3e38c7112b9045662c811518f9041e083846711f904562548124820f324c47e40d5899e0372057c073015d031e1fb8208815f02bc2608151018e20fc60a8699161a1cb2063c15109ba093c057c8fd094a0844405407380e602bc08380c703322e9406a889d09522ec408a8994818f02bc03981070262031c4c44131818e08c425f87c112b231c462c889c824b12944514107826204940834199974a2622092cba50d7d041e1cb80af033220dc3df8475097e049444d8c73020d04960f8812483330494057839703321da425f81f10fee31c41188828833316cc0e883170346228c2528210824b02bc03982ad107102be0cc8ba5033204940578073097e143c45484a91762357c4d94125824a066611881e5033202bc03980c70f9907960f280c7033107960cc80af00e612fc0f289af094e17cc4d841e588ae079423389b083cb258c63988a8833308c40578131033207943b58c8704161f520f2c4bf03ca20ac63887f883cb12fc364896b09e622ca0ccc27d033105b61698c0e815f05b4039819b06e2316405788b7094e073e63e81af88ce22e2057cc59015d05b60d781cf03320f1c25f85db100a2afc36e867b02d9073e0cc81cf0bb611d463e84a50d9223520e7c19903e20e5a057c0af07ea22fa0e3c2d50b85068e25b86b9068a068a0d7c125035e0e5a0e1c3bb01f106be1fa81af0952085463e41af802a12a40e181af18f9070e25f84a9062a070c5b78c7309b215d434d87f115e21dda0e1c6e30e2106ae25f85750aba2f7a092c3f7072d029625e8125183101ce03984d506660292092c6d9169e308c6bb40d5963a30fc05680a301a9041e118895680e7041c0398125035611640aa87b083571e0425f803d08ce1f42083c073020e049464286750b6506662d984d50abe0822083c231020d04b632f88ac820f04b44458577020e196a096c4a9061e2bfc19d865b0cf613742338966820f19ec69b88ae80e7041c039812d18b2321c38e8c7c8297321c01e83c3061a1df2039c107026213542698c61036601cc241413187ea0e5a083c231024a041c62c8263026217cc0a3c26319d6224a098c30f15fe051419d897d0cb6119c67b412d86661afa092c107072d04562f08d16820f0ccc072c3f50d7d02be2c186be807b12a422a400f801e02d401e8ba50149023e0b38a0a810b02bc666403d810a003c193808f007a08e42c3832b053500f6007808f010a00f40ad80e50bb6324447f88e5054624a2072cbeb064e075417286e1054e02bc06f82870261037e1728d39060a2c2a047c03d02b6003c30e8beb011e324401e40a58806177a047c91310f6034c4924085810a2e9401e8afd007a003c0428beb03320b1c047832b05060f3415c81eb161d023e042803d011e2e9457e408f801e02145f5803d174a0b1c0cc808f069e23fa047c3130daa18543028b33124102160428217047626d2042c085042e00f4166808e810b00f416b821702b60bbc042408f9162034c4e2408582b604cc0478a730b5a22c201ec403001e02d42ef800b007a0b9c0078b09060606fc61e8063159a04b42d9806d95a201b4033882280db029456886ed16320a644114063864e172468082a9055609640928227002e019c0a5403d801e018c05783270bbe002c03682390656311c0728b5b038600341ec83e3007a08e42b585cd04ea2e14542406d80c6003c5f5809300da236c4e682830592016c500406d801e018c0498beb15ce22944c681c7050606aa031c00f064e177c00581470bbe002c06f800f159a0bac12f82c1064e09845d283fd06b61534031810700da24a44d589cd175a2552036c57503c9018e193806d00ce02140bb86690b9e12640314107820e0f9456140df801e155c2b585cd001e177c0058ba5022a24a44d589cd098e0a0c16482c5019e255406f8a02822b002c2ef800f17d60ff40e788a5038e26344ce82830a7604544d341cf801e0ff45d285750b66037c1ad81cf04d223920e7c5750a09037e267822705d601d4083819701be0f6c0eb81ce828f311c0728146822b07e406dcc210d2903561328499092e06cc0d8830301b603544a78114842f2fac00741fd895a1cc20d3c6730285066630a887a82bf12bc592408f82661a1c539400f8806023c6ac89e703fa06640078c3d05ce255416989ab03da2c64547400f811e261c0fe819918b2236c18a8d5913ce30f44d5823705ce0c7403a8b0b0bfa0c0c4948c1114021b5c36c86dd0bc62d3c2f38619083a280c0af83fd0736085c15a81a70196041c1fb800f011a133c26f4217940227dc1cd8b89145a11ac2e24199811e35644f38869042e06644d58c911252154c50c84bb1406118c1e2841314010666142895510d20b4409e81990869085e0fe808f1ab2279c5858acf065a26ac16a8929182204f436c86dd0c8a186415f81a704da19820fec08f139a08644aa8d5913ce085c4c383110b6632fc49484c7058a07f44d542199ab2023c4f38217130e2734188831d188e17f44d5861b1251085e04789cd10d2261c1888d5913ce08644d58237042e)) (q (ReplayFast.packedGroup 6 0x129c695812882a704a40aa80e500c60d5c4b2897d094a0422094c15500f6039447784a70332018c09488e8828f0e9c39d410198a62d142858067190a028c3768123037611fc205812f06ea0eac080844304421432084c4c102110296233847113dd01761d7805c813f133c2d9403d82a612a40a3807b00c600f447589630982136c34d8607028625c201ec153028e00f404f84c118e2018c3e680a50fb5027e0a3809e82a701ec0a388730e6634aa0a3c07b00c6051c0a98bc5033e36044778b3711d1067e0a38153178a01ec0318d8111d20fc447881a30e55054e0a98bc5028d054e0a3803d033d051e01e807b028e06bc06281cf02a629320d7c03d00f606bc3bc4147828e018c0f0888b06161234252889283c315dc32d867b07e21cda0d7c4c1190e34a20cfc07b00c61e54052879c82130b641de409b88e222aa021c4c10952136402180018d322c44345869b0c0e12a418a80851a1a026c0848b11037a000208cc4a9094e21da01ec4030079027e03d8063033d00f601e807b013e0fdc0d784c1023222e44b8827313ad04662338118835f21cc4758915121e0bfc47b411987ee027c01e873300f6018c0f084c109b21a6c303820b1152223445f88b7113a08dc0d78118813f00f403d83f7013e119c48888b912e20ec44eb409f87ee00f4399807b00c6078426084d90d36181c04f88b9041225c204fc03d0e6601ec1fb81e10982136434d860704ce018c10588b7007a22fc44687330982136434d870100c622a433f864d0c0e1a6458880f3192e1a2c04f811987fa1cba04fc55d06a6335c04f8493023210a2105c209041500f601e83f7039e098c5da41cf84c608541a18263039d085603183ad111500f603d803d028e074410a807b042e23c448f82c31915085e052821580f6018c2338906828f01ec684807b00c6051c438403d807a01ec10a830b032e33a210ac063120e11941f88902807b01ec0cb803c8417050c4b14209998202144eb8121135d06be2ae867f0c9a06ba0f0c87311d62bbc48741af99ae0d4c249824b084d067e4398901014a24420a3c19702530c2c25f838681930b2414186e48103001c0948393033d01ee04080c9028e215c63c8b45065212e465d808d18a6048c64284d509a609f4498807b0b2e177a0a3c457010103262878080814b050c303869b08ce10c43074081814a03242d98cbf010212fc2a28c7112e1020606485b3197e12a4052808114761f6a064c0a500c622bc4498311097e032465f88b9028e2d5c451840d07ea2352064c0a51126018c45788d116ae228c60f81e10dad029605284bf06920822052c0a50b6632fc0d78c92814b12fc5ab807306160cec2d0865a81032d5c0528ba5176201cc0648981134a02044ef40c98bf20322052cb5700e6082c0a186070caa0fdc052873b00e5082e5d284a5176232bc45d8155112903265ab8993041635aa052cba500c6029410a8b57176227644b980c9132908560398d0f136508465ab88a2841707844b8420996ae01ca031c28d00c600520fcc18b0302114c5e941cf8982136a031c13118b22d5c0e78063032e066463e4063839e018c105864b039e018c0988c3d03a9018e5ec81cf1126129403141cf82aa2d5c0e781310412073c5ab81d0839f055410881cf03f222e20e7c4a5042204c461e81ce8423084410a84c1026209cc61e851f07e2275a10ac4a90982099c0988c7309b21a6434d8b110c0e3434678809b187a1cd4106421188ce2f620c3c47f030d027e2ae809e807b12fc01e40018d16000464b420b88ce224a095c4670255082661e86f282a7054c14f88ee806300c460341f9987a04c20f8c46711c5079623389d683ab119c4b8413182620e5a0e8c19718f906fe26783af0e8504c60e884d507e2121c54d4115946e11cc51c8277128902b60148860810b0c54254819280f712e4295806480db1d442284015802a16ca025cc2b124e2cb447140158096176c00a40638be6224a00ac107009602b41db807b05ce0c5c08a801516120c0c18281bf00c602140368260822b0edc03d8c59094e013408a8131198217cc4c24131894e31ba08ac13118f902b602585db0159031e2f988c8815b012c063811505ce02b41fb826318fa0ff405b41a588ce11c44f9412b88e225e2056cad1025630fc05180ad08b61bb40338180822b031c08a810718b2069413185ed1a5e1fb20d2c115018e041c62c81a5095212946438d4b11a906962f981a50bda1cfa063c115018e012c08385db0412075464981a483ab08240e8c3f1069506961f882510fe2052e2f787e2822b012c0838073022a052c1fb85db097e248c55f86dd0cf630ac48f414b8bb6052c4918d2f18b212a443b414b802a1b440cb814b1a5e119c493414b897e010c3d088f518e621f208ac04b020e01cc2ed814b094a04520a5c9270d92204a08acc0b18f9012e2d9811503aa041c07286bf009606940e884a70bda100c38e84c10295012e08a81d5020e039435f81a50806012a05bc46708e227a2025c4c1002a02dc589804b045507560728107022a1afc0d28cd303aa074426085ed08061f6c1a3839e83ab334c4eb846718d2100c3ec411580e61afc07281d5034a100c37380150229075603980e50d7e243c0d28911097e30ac34d860715b207462018230834b316410441a391e21194476419988ce) (q (ReplayFast.packedGroup 6 0x159c27c857b0046095428a80870b5e167c00b40858136022c62981171606116400085df07f602144848921124a175448d409b8002265c04584590ac9022e00087d30fde1f746298123168a09342d9871708b2133c1bc879f019a31ec263806d08a62f2a042c001143607bc337804a80cf019c629400980020022040c0010fdd01ee00089e080ef00044e240758d5606cc17e8ce680e70b2436a4067968a0ca425c808a80c72eec5f2404d87e2015a00ac3af173500060988015000100f6174803c800308c40004043987625ba01dcc790cea0534040402f846e2f2200bc6ed189a005a00ec64b136d00560cd8403000200bc5f5801504f6236465f806710f9005602180150076170400e401580020054021c001005e07ec1958043009a0b0458781eb18320a0c5f6401d800200bc05a84c117d60c644508c4305060b2406482c50db2033c09d88810bce232c175807516b206741828159118233241cd8a2d0b89005605a801d09822fac0838063094e310c36e867b09ae00541fe809a80d3106c07d4063915a0544616857502162202026c00104722f8461e8beb02590076000802f17d600ec43e8617003a038425f8887058a229a01dc001005e2fac01d8043016a03644378119097e15d416280c916de21ac09d845305d60b2a021cbeb04722e945f081191a1231f201dcbeb003a21c461e8b0900862afc2ba83030216037c435402f805e02c4000402f805e00ec43988bf0002018c44e804d016a22da031c00104722f842e088b6807700bc00080e1113a22fc02683f7116d00be017803b10fa018c0008069094e02d446740698616042446a403b805e018c5d885f911b100be01d8d2b005e098a01dc07300c601a4017803b016501ce40e8062807700ec55f40698002038411c8be1028e21da033c001016a1704467406380c613040338a2b05f5019e00080b504c6031a031c001003a21c400a800104722f8408c8ca480af0d2c319404b820e263200ac28d0029010e14680ae807b0c7c318403b86161b7c32e827e805f02d4000401d81c201ca000c001003a01ec47884c11a4e0bec26e897d07e204aa00ec03b000201ec03188e90b5201ec000819900f6018c37488e8800300042ed801c8003007402b8043168a00f40498bc709720c6c00084d50a12032c2d9802f188e012c65d8cd11a920142025cc5302462d1405c814917ea32d42298ac0805f015c000801d0086018c0178b4518a6048c01e804b0636024c2d98509019612e403d84d500ce32ec5b2808d079635243624067968a02e45b280bd1936133c1d783791aad012e01e8d5100c6349c46184dd137e0fc4042403d80ae00746298123168a018c01780431aa201ec4838311007a23f411b8927097e305c2ba81650db61b7448f86370bd219ec05c82710b16012c03481eb0a6a08ba01ec927120e2d14049831b04ce311c01e81f50aae019463d8066808700742ed806300ae00bc6a880010fe21f4403d879d003a01dc65e8c5302460c6c2d98b650f520bac623804302961f1a03bc0011aa21fc42d98c7d183a01dc3e381ab07e21fa203bc001183a015c00e8c530246321425c8d510fe201ec3ce831b09aa311c3448ca707e214f465d86b70ae20142033c43f1685015e03d80011aa2015c69584a904c60fc45658cce80af1e740cb887918de31d2029c4cf00d901461da86c480872d1c5a680a9025d00ee2608a2b1855000600e85db0076114c00e80630002010c03b831b184e314c6428b450376048c051845b00a20bac0ba833f09ee0c240f480d706e60eac02b8529087d01466298123168a116c0dd802f00ee06240288053075608a421f835518f60192021c03b034a00740008c2700c600bc6298c85168a0394091845b0a9a019c0218175097e02dc229855d17c6119c22e80a501da11c44cd40ed81ae036e267837901d9021623889b88087028c18d84531716062461786ed040a250a000c0db01f2010c00e80fd010a0bac260800112a20b144d4810186562de2000c4c104e600042eb83f7133d000625484c101e6099c00084da810b03f407c803b08a6040403b80848203007418e8b8b01f203f406d84c10076114c031808500ea040413984b5016d021625484c103f2062408b813b0c260212080cb190a9a078c1018471128103f601d83fd159503e62d980430076007403d80db08e2246403b831108a603e40ce818305820bac08b81f1050630640e586d281f304ec06440db88ce00ea021c03b00f6018c23388af120e130413983f7137d00ee00e85db003a16cc031803b184e00bc62981170202010c072854d191e309c07c89fb1296036c4f640f9984e2d0c375894681cb2d14629850b00ce0bac114823303ee04da021cc8f184e324c4df403b81f200ec072801d063a1bac07980430622130416482831832193c36c88a30bce311c2e2853d1105039601d806301ca03e60928c7c81cb03cc6498043115d00ee00e807b0076309c37f403d91fa311c471403b80f6074200ec129003a03944b784a703aa31f200ec03d0252039403d815b00c6334c0aa851f0de60df426081e508ce1f6c4d884db0d361a7c31685f70bd200741fd8746803b02642ae830702a603f407c81cd0076007201ec155007a04a40728c5f0202147a0aac12901ca1c1a06dc5a905b614fc06d829482a7199c17d412982a6) (ReplayFast.packedGroup 6 0x744689853f0cb218a40f6821a83eb03840988649010101a60a6872300d107c609680fb0c9201ea0f7c33d0ca601cc62880e9028e122457f41e9861e347c0c981370242067a034cc7901ce24ac034801c83cf053c161813683cb155c2c28d3500c9027658b809c834b0bb40c4418b8a262b4a01fcc1306c22a2401f40c99922000201bc1a5006e00040c5808513f60b8406481cd119e314c08b8af90cae180423683f913d9073601b8001049227ea0c5c401019100de01b85dd019100de01b89fd13ba03240c5800b18ae233c18784c302230b3c62840378192062c0058c57119e2774187847d039a248c6878c791346032c16789fb006e12b44a58ae90b6e0ba408841cd8192062c0058c570c96233a0c5c28d0316069606485dd13b9062e00580c90802032419980a3119e1cec32a8607028627ea095c30f0d75044608b8aa9031610843668aa4810b07340d2812b0f4216cc0e684b1099a02143bb81e50f1a32145a28111104a049e0468b728223073425885b302561e84042877703ca1e346298b45190a0b3c19984cd036228bc1fc870d125606ec3f38bab0222049c1f382ef015228fa042c12b0f42073425887f108fa053463c83f307f21c341f087ed0fce1c8c054846b06a60454579806f010904ae0e685dd02561f7c0f3878d05b207f43f841e799221ddc095828d009d079612487f0839711bc2638bca8257073409581a58bba1f7a095c12b0c961e32095c1cd0016315c648877681fb06944368b57111204ac44680fd034a21b42ec81b51131069607e85550bba2232095c5dd01f902ce08d8417016502d609883c702a60c6c6298b45022e024c09581d10bb6073405a80db034a046400682f103f502d662380b4834b0c4416482830a7a072c31782910aae18ec03286c31a6904ae098812b023208dc18883c702ae054a095c131078e054c00680b58c2a0362059c28302361cf2058c00f008f0b3c0238009035d00861c580210d1a069200ec5b706c9002e095800b0bba26da005c3330016212c00e88b30166013a00ec01d1216002c425827b139602c45d887d4801702d417089c708de0ccc0ad801d12160bbc4e3812b0e3611ec4de800b11660db42168c53168a1aac5528bab06a6283c4e1805f18aa1f52005c15b031a18d2000c0010015078e000884683c3000464a41d5800220ca0e8c0010f91073e00088fe839b00043f941af80021f720d5c0010fd506960008478834700044f8419f800227e20cec0011249066e0008862833300044d34197800227d20bac001140505a6000891a82cb000443d4161800224220acc00112250556000892882a700043cf41518002214a0a7c00113b5052e00089d2829300044f34147800225a209bc001138104c600087d2825f0004424412d800226d2095c001139904a60008868824b000440141238002216208cc0010f75042e000897e821300044ba41078002261a07fc001130503f6000889681f7000445e40f980022312076c001119903a600088b081cb000446940e180021e2a06fc00112a9036e00087aa81b300043ba40d780022292067c001135503360008996819300044ff40c78002236a05fc001140102f600089ea817300043f240b7800225ea05ac27b13950076000801d139902ce00089cd0a1e242c00ec5dd003902c600089cd07e605144e1401d803a3244425401d84f6272c058804f003a22ca058c001139a11f44e384070812270c4de846b06a6007445981bb156502be3918360815316dc2dd40a78ac629b2044c08901fe187a052c0c11931028e2598b1d009d026e0008aa9141e2a1c0c481610015003e000800e811700044e48d611211018e0008401001d013e0208b4509660ca400685b3009e2b4c1e784c907fe13a46428b750ea21282027c041168a12cc2d984c9001a32145ba84a108320a72020c041009e01942ca85de809f01040278c7b0b3204da027c04107a2177c2ca854315f601942cd84fc8083314c051817502fa026c2168b4502460ca42d985df00c609bc05c8c7b0082134463c804f00d9018e62980a302fa026c216800d0b66215c63c80418082076404540418582018c02040a3808e2a5204dc5b308fe314c5a280a30b66026c03c80111529026e5a28c8518a6048c097808d08fe12e40c483dd0135028e0bc836f013710e41d5408b800226ec337891a808300044f089130082274a031c001136a16a44f040478002286a020c46b0d4d005e0008b408023000405f400d804616fc2d98325001a08e41958c470b4a05a405386ed0082008c00681fb02fa314a006c0230bba00040068017004616fc19285db18a62d1422182b3163216dc619806500c6079c12b8309067e0042006c017001a008c2df8b030b6616dc1b385db18a62d142218123014e09345128714802f003401185b305d61bc43018712801b008c2ed80010b6611fc006854d18a62d140be82b300c601941ce8b190023080c2408934801b16cc23f80230b7e351c17583030566003400b8011014e011c2cb8acc801b008c15982eb0b6611fc00685db008f2d14032856b0b76011a031c00106b615345624023804620842f5800d00c61a2403180230b6611f4410814f01b5021629d859c80c716cc0118821029e0c9425981a116c211f422c83c10832018c159825715a5008e04285b304720c9407485df019a)))) (q (q (ReplayFast.packedGroup 6 0x2a6c237803f13a100be01780008067005404783f9035a02cc001832d065e0fcc0138033017607fc00a83ff002e000405482d5144e026a05dc01509a20f6c270843b094102ce059801509a20fbc1da848481671344495801509620f6c29c403f807e039c06989e881631e143f180d30fad010e0398043012a22da055c0730f69023e00a8bb90d1e00541ed84d109622dca034c35f193a2c5202ec4770ea9016e548808f14dd00fe66d80e6805f11dc54d4015802a12e419483c70bbe074c02d82b2802b00fc01780ed096a00542088017024a016c07480e5009b11bc2d482dd038e30c43618489085d00fe017805b007e04dc324819e807f00fc026832d00b6005c25a84ff0ada017428a83f104be121c05d80ab104a1c340db403f802e0134017805b007e024c0588069026d02c600b80bb015603c441281330ded01a6000812b029d00fe00b802f00b600fc000814f03ce034c0cf403f809a016c1d78327096a13fc2b683f1169600fc1ae805c809b00bc034805b002e013404a814703aa042c25a801501fe10440588142809b00bc02d8017009a051c0ea810b096a0c4c08d8015031e02cc07f404d80d203cc02680c51499013602684b5002a104403480f300b602f403b8cb70c1617dc29783f103c502f603483150236063c30586090bee1a0429782e307e2068a026c4b5002a104402d801700d204bc0cd84ad196e04843048681009a35b2059c4110163182434082e2805f01a407983b7005e03145268073812e026407e402f805e01cc05880ef0bbe01a400b83b7000213441968d210166057c06b40b3858e0a0c05983131afe09ac30240b3818e30b45c98664816300bc26884150bbd01ce017806900b603a404b8017076e0004268807305aa02c465980ef173207cc09d857105022e542e840b18016012c61686db0bee070a039c05b01d2005c1db800100e601a2017c017076e0004034805b005e03a42ed8073889204b2017c073016202cc5ab80690626188430285db019a00bc08440b380d2005c1db800101620c4c3108605012e0c9c2b380b31792072411a825c816301cc2ed80fa80e7005c1db800100b60ccc036c2d7165101a602d8017001e04c406c806901c2020423785a900da1b2c0e3406d8c7e0ac2034c00f078e06bc00b80d900b604c416b806902760a0c15e86430c76047c0404069801e0f1c0d7805b02620c2c00b80d919660744039865315b9016e007800900b60cb45ab81d11616176c06d82a30109016e5ab80b100b6045c00481af03f2005c058800901b20c8404084b9012206bc23781d1023208f407b85a703a6021202dc009010206bc00b80d90162034c62980e08083011c66d8047061e1b3c0fd403b8296068c0f181a701f1005e65f8bb1007611f423f8c7705fa177c034806d002e052c13780bd028a03e401ccc59009d005e65f8bb1007611f423f814d00b603ac0868017171200e40198181044a33f201cc03b08fa32fc5d8805b18ee31e417e83050bbe01a40758017007216dc0e040398082075c1378567171a098200bccbf1a1e2ec401d847d08fe31dc17e83050bbe01a4036805b01d6043409f81150d520104023826f018a00e464e85cf094607c419e80170caa181c0f481ef01ad04fe65f8bb1007611f463c8c770bbe016c075810d060605344958c4b022b05f42cc8232821b31dc1818c7900760534037817b021903ae023808985da2a52036ccbf1a1e2ec401d847d00d231dc17e830318f2032c0d7806d15a2254c1578c591256076c0fb406d807611f45d88cbf008207d2034c2b300b700ec63b82fd060631e4065847d1762343c65f8ad118b224ac09f800903ee06ba01dc14d00b600ec044806f00d200cc63c8d0f01d607fc26883e100da149411640e7913e06d4463408983c231e40a6820280d3016c01d8c77060631e40a68183189607f202dc3f903c100ee02d81e1007631e41f980691762053465f84d107fe2ddc49580e707260222073c953004e0692044c54d18f2032c63b830505fa05340ad84330306350402c82130582096c0ec808914c200865228a5f14ba10840104089976e1ed202dcd0f029a078463c80eb03fe039c63b830300760fcc0348bb1197e016c0c18c4b011224ac512806f040a085408a81ed152211ac10441ed841635bc0f64115842e082c08a81ed927607b44c9421794ae296c1bf83e114b1085649b89d10fae263c65181ed14ae108452d4205840a24dc3eb898f194614da102c205042a082610487da842b11ac54083b304171d144c8420993ae025c45c4205948e292c1bf83e11491016e0a681e118f200ec1f98069176232fc2688953040a0fe40c482c1041224ac016805b11521f344d689af1362025c08ac35308d6298a02dc28307f20fcc1f0806d0a4a04544e889cf0fae22d404b805a8413078463c814d000e080a102c1e118f20534013820389621c320fec06f1255078665f8bb103c201040f881fd197e2ec40f08041008e343c07480d706160ce40398652833319240cc41fd861e078465f8bb1008e0ce432a860703fa04c40a1808083fb0c3c19c86550c0e177c0a283f503f707a4256819e83f30384511808083c307840a68c7912a6060a0f0cc7900b22b445d88d0f01ce24ac512806f03c107de02381d101c2036c187854b066d078665f828d008e00240f181e1035e) (ReplayFast.packedGroup 6 0xfcc651801716ae21344c78297054900fe011800502960fcc002802302960ffc0118005002a015400d87d713aa328c4e784c713a212b458f8c630e5e15f4152896d022e21342e986d90bce0a3c01e89368037100400d40118b060042011c5dd003700fc00ac01b0bba006c1e38169002a324409140158036005425b86b9022e309c1e381e3034616a405c8009001a02dc188816905920a0c1498cb50c71006e002801507e6052a00ac023000a00544ea83ff0035008e2ee801b8022005600a8583001e103a00ac329177e024c00285dd139e006c00a81df131d005600285dd038a243400a8c57010500562ee80148037177400289cf0aba25b434287d70046006c4c78d4b121a00bc2d9401b8046005600281c50095001600280150036022403b891c802b021c00a8333009a028c2d983f3005e32145a284cd0962215c06181270d55013600d801500aa001404385d90fce05140e64005800a08042c1854d1a5900160438015000a1e9400d893f028a017402a88df038a06d44974005800a006e1f98014800b021c03b82cf009a01541878d3d18a2194c2448b0d000a335461685d10f32006c6a687c2809b00542588583009a07142d984410006313c22786aa809b0ccc00a80870146000416780770f32245c57c86530caa195c586864d0bce30b42e985d111f21244244848f03ca0efc049809911da08e45938903009a246203bc087002a0ccc648864b00ee0002044c3ff0029021e2008015801e078c04385f90029021e00781e3066602e40048087009e048c56e8653162233e40b4408780aa003c0f1873b0caa181c0a181a2802b00540cb4083810610040274083963e1cba03bc0a300a90016187818d0676195430380551a3e194c19985b3196a245c00b8005000101ce03988c9012a25f200dc01b12ed01762c1814500aa0ccc07985df01461a0c000405581f2015443a85dd116a017433788aa80bb017402a887501f2131c2ec85dd116a0b3c2e98c5101521b6436f82f5061a191432e82bb111e344c0f582f910fd017602a887519221ff202ac0f90bba22d42ec8b5701cd008e3428c57004500be26584b10122020c06e86fb07d60fa4017404b909a3244486404788de1f6a020c0b5005900ee01d803f801e006201dc00f18b2003200cc05b005a002400c816501d219bc14182c918222f5c07d86d901a2191406b82bb065615a40f58311161e03f200cc02d003200240b08649033900665eb802d0012034400c802d0022160c2ef831d001200ec648812f098e022c2e986d70db61b7430385e90c321a2c09d803f028e32dc03b403f8656032c0048239173216942b8874b1aca078a01dc5830202177a016c03f00b6054c070802d00220c7464884c70546305c2ba8bd701b216cc06d86d70db205ac17586070c8a01040988081095a00ec18a8139023100ee256813b182e1b642f386d70c0e0a8c06d82eb0326065408b8093030e00ec05c81190a76193c15a8aa280830c4c14182c90352055a01dc2e50dc100b6070805b02a607441958c9116f2036461e81308023002c02e806d002200242ed8151025e0b0c59440198332012a008c00b00da00642ed80090022022200cc00b07ea01b4079800b008e0ba4175804f003215ec043802d04a6282404d401980da011c17580f305d2013c016804705d601b407982e9009e002c2b38019014e097c0eb8223044a03d41fd83e106c6108c01d401980da03cc0058327048a023c02382eb06620ba402780c114122e7405080410032075c1454019953a28341008a8b045a006402a8a9881430ba4037828a8137159c193857b09f208e410e830104f1010617580f305d2013c110859303e235e4020404780da002c2ed80f3008e2a52020c00901e6010406b408f802e16ca036c00b0bb6003c02e80d9001e00e4007803f81c206bc325803e80bb3244007803f00ba324404d815b001201b4004808e8137016c0ac408f80b60582041c4d106da06c2016c0c5149a01cc016810a80bb176c005403f80b6054a005c03f0252002c64881548017002c01f8129028200540ba405b802a16ca005c05b001500fe0078085007e0024005403f8bbe00fc0ba828300ba0b0417580df098608fc04782c502761ab407780ce807f00fc65f815500ba0bac06f82e700160cfc2638c11058a1b5c067863b0106017417580df05ce002c0078c53001a02fc08b8c49020d00fe007808500ba0b040a480090016013c1858339007e031a02ec05d04f605d2047cd6102a90176007808500ba033c00a81550012002c2ef832b1a7e020e5bc80c680bb0174007808501a2005c0aa405d802a2f5c0aa405b8012003c042403f8caa181c0a180be806712c4007402d805a06ac05080e0805b026404a80ec8037091405587b5012a230200cc51b0712131400d81b8800b273c460824913d1000e00a83f3011e0bf40598005005e35cc20086a300660ffc1fc849d065a0cbc1828303002e00fc00c85b70152017400082d50162000c02d802d01e9016e02d816305e60804103809b02ce2812001c003010605cc66f80290402026c10f80ad0b9235e4482824712b5026e53e8a7714ca0d64537405d80020d7c02e403f805e11143514033977e1c2c65d402f817600cc00a808f07f206b4071832d065e0bf400b83f300022bb41ff8499034200bc0ae82c10162)) (q (ReplayFast.packedGroup 6 0x924032877e80af018c02b80ad005e16ca02bc0a700c6021400a801b00020b84029ccb90cb217a4008805e80a3029c031808500ba022c2e2401f9886007a027c02d00d101160078182803300f400c404380760112004c063001100be22c802e8053018c0218029003501160078188806b004400e4019814e004401b803b00ba02a400c8abc80670b8419e86590cae19c430085e708de013402e8171013a171a012c0a70151001e0038025009d00ae3588ba8801f00440158369001e16ca015c0a7015200ec00a80af00cd00a60ee8782804f0054000400b8a46002a00ec03b014e00a400e8001193a021c0068027157a025450a4027804e0f5c04f8075009232c2013cc9d0065007664e8033004e327400e4027993a0da4013834c8053141c2dd401d8052007401a4029807600d403680950019007655e80991569003e013800f00f201bc00e4027804e111c02b83d700e9009e013800f00f201440194027814e003c03c80a8801f003c0158051008a012403580530065003e028800f00ee009c0c2844f005101c629380a7001500a603885b5001e01c4028802880ef018c008807e805700ac0318077001e2a9a015c3a300c601dc55d85bd07460144031807700562bd41d08a890b722bda03bc02b00920e6403f40538a4a014a00fc01f04190026052800880eb138c004407380ea0022033c0830011013e0278008807f00fc004402f805e0022032c1b50011016e569800880af1324004405188fa002201ec5dd001100ee2728008805b12c400440198112275a00ac3f3001100461fc8008801b1404004400b8b6e1522004c02d002203cc2ef801901e6005400585dd00120034087400b801603cc25c831b19ce321400a81bf0b6500562ee80150b92019200ac5dd078e03cc005831b0972173c00a80f3001612e418d8b45079e339a00acc530012003409a400b8bba01942ee80090bb612e4079800b0b6600ec00a83cf063613a465d806700a20cac5d3400b8b9200f42ee8245014217742ed800b19220f1c039403d8bba00242e480f3078e00f42d9805700b6177400485db152a0cfc033405b85ba01da02bc3af0bba002425c80d4807b04bc00083f10336121c02b85a915c9004e03d803d07f2004a01ec021007a3244428403d80f6176403187db13c632d436086b30c0a016c45c83270962026c1f989d70afa045c01e867d1275026e03d80630fb626c46bf83f313ad004e009804b8096278a009cb5700ba264c2ba80128097176403d401b803602ac3ec401b80961e6c00d864b0f0d006e04d87cf0036315c000804b19221e6a04dc7e90156006c04d8787014600043ec804b03961e6a04dc0ab0fb2069c3f4404b8036012c2ee87d88097006c02580010b66343c04d404b8036012c3c381c50137026c3e2404b8666012c058409b836a026a058c0d30fd102b600d85b301561ecc0568767014603f400b864b0f2102b60568c910f2102b605587b305c2006c2ec80850f72034c07e81c5036a1eba055c5dd0035029e1ff8010814b177405140a1800215b40ea409d884a001204dc5d9010901d625984cd00e9022e04380890ee5020e272803281030c3c18680fc806b285c01a8a1480ef0584648812e80cb0024159806480e7160c2ef815b00ca155c549810f039d010645c8023116d00d60458a10805300cc01a86228043008403b8910804301cc02088790052204c49382e1067a194c58686570bce17440f28029102601cc49382e1067a19642f4819d07f20082014c33300c61e740ce805b005101de2ee819c80e70ffc0ce405f8aba0082020c18d0053067403183f300e5008602e858c801f00842ee800e8043003c1ff800f02ee028401086ab013600a4683402181420104010805f153901ce43c879d028a247a020c3a90a9900860508021001e0fcc55740218042029c050854c80430084050817f069a00ce0408abb157a01dc55a4021810603cc0ad817902fe10cc05380a10a9a003c1f98aaf099200cc25880a5013a02041bb861107ae128420c80ab0042010403940ab8ac2097a04ec0f3014a29ec55e8ab514a6108403b807315760ddc30883d704be1c9c250408382f2003c050817f07e62abc053854d00660b04200808500ba29ec55e8ab508421e243ed809d0fd10206040808301162ac2040cab901022aca053c3ff001d02861fc800e80bf017c02e88e68067003c0518179020a1892014c17902ee003c26681b30d56005c014800705fa0c0c17682af0b5600cc1a884608137040c355400f801e00640bc8c52800b0e540024099871a001204ac38f0009022e1c58004811311ac002408788ee0012041c385000902061c0800480ef0dfc002406d8722001202fc53f0009017629d8004802b331c00a405b81e6028a02cc44b022501560198cec809f12cc31280271635013602f800480970b843ec4041893e2a5a01fc6a103160d8a004c00f001100ce01984b1001100b6007801a8013002400d402386a6001200dc06d0dea01b401684b900360f1c58e815301b204f416a8c110dae1b6466286630c5a180432285e70102045c04982bd08de0bd40e3816d0b8a05bc2d380db0a6a01646768acf09ea155c0e8863d0231006e02081af026200b402780d900b6054c0e58080802b198c02740058b66008c002814b0bb2275401f890d13a2006c3eb801500aa) (q (ReplayFast.packedGroup 5 0x17416a800507721712004c0090006002c02180650421002e00382e1002a11bc11e85a70069002600080030042007c0088032800f0044043815b00761c6a001c5b3000e0044043801d00220024038800b000500260008011009a021c0c6815b0042047400c802b14e1001e009804b000e17fc303800f0011001e009804b023a0b54008800680270b840298009802a006a003c0870025000600880010012009c0038000803b017401d8abc8003000401e8011001a02242aa88b8801b00ec54d4007809a00bc0ad8019000e013c0248015065200fc03385350076003200cc03b1429004e0268170801b021c0128abc800300340088015007a06343258029000200ec00c84af18221b5c36e86070c320644345811702760112006c015007a192c008800d0112004a006c327002200ec00e805b0c9600640238a510062003401180128003000402680870076294402b8a14801f350c00740338066003a015c0630055002e053800a80af018c3a9405580c601ca026c04d001d014e66d800e80a3018c65d404f80c601f2023c097001d010e05388d48073027c2504037814e22fa00fc0a710f9006e0538036802f090c00f400f807a018c0078015002e000402387db003600e4193832906461ecc062820f0f0500e6031800f002a006c3ed8011009e015a00bc5b3014e018c00780850022005c3cb805d18221b642f3805100860b0401c85c480a3018c00780170f2e304436e861918b900e604487da805f0044043401f8046021c006400f814e018c00a800f00020b84042801b003e014c056401f80c6007c2d98015001e00041708039004200bc3c4848b0cae179c00880508073005400780c8803f0154007c08f00c60ccc01c801f0ef2131c00780810221003e03183330072007c3bc806900c60ccc01c801f001e1de200fc063002a006c59580ad064e007c02f8011003a2cc200fc06300c20c3c00a801b04820cec32986550c0e29540358063014e2c345888085037a007a035c0a700c6018418780850676194c5868c2d0f2501860538063066600e4042877900c21dfa02fc063002a024c00d805f0482029c0318333007202143bc85b300ca343c3bf405f80c601ac00a83330072031402f800f80c60ccc01c82cf098e304462886d90dbe0bd4322865d057a0aec689813b03d61dec0078c0880d7018c00a80930482006a02fc063002a024c00d824100c60ccc01c805f00d319bc3c0405f80c6024c1998039002a006c1678d83011e1de202ac063002a000402a846f003606ec00880578046003202ac06300ae0054000824919221de201ac03500a9015e02b801500022d5c0538063010a) (ReplayFast.packedGroup 2 0x3011e0002001c003004d00060088001004202240064003807a000c0028007001202442d94009800600145a280070646005402a802d00a2023402c8038800b00440008005002a001c0018021121e0c8c00b40058002002c0104003801200540018037117211bc008804d0082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20377 : (runProg 6 (evenMask 217) (s20377,get4 s20377 0) p20377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u123 := (R (R (R (R (R Z7432 u16 16) u24 24) u59 59) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s20377 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4914 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5843 u106 106),Z989,Z989⟩,(R u104 (R u103 Z2065 103) 104),Z3434⟩,⟨⟨Z191,Z5079,Z191,Z191⟩,⟨Z1254,Z7220,Z1254,Z1254⟩,(R (R Z2289 u106 106) u124 124),Z3710⟩,⟨⟨(R u104 Z383 104),Z5236,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u93 Z1486 93),(R u49 Z2526 49),Z4145⟩,⟨⟨(R Z612 u80 80),(R Z5488 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1821,(R Z2835 u127 127),Z4755⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4945 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,Z6807,Z1024,Z1024⟩,Z2151,Z3495⟩,⟨⟨Z267,Z5106,Z267,Z267⟩,⟨Z1348,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1348,Z1348⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3762⟩,⟨⟨Z478,Z5280,Z478,Z478⟩,(R u93 Z1532 93),(R Z2600 u59 59),Z4355⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5554,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u104 Z1857 104),(R u123 (R u113 Z2933 113) 123),Z4780⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4974,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2222,Z3572⟩,⟨⟨Z295,Z5148,Z295,Z295⟩,⟨Z1413,(R (R Z7471 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2386 45),Z3858⟩,⟨⟨(R u27 Z522 27),(R Z5375 u106 106),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1653 u80 80) u88 88),Z2651,Z4536⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1949,(R (R u60 (R Z3074 u59 59) 60) u64 64),Z4815⟩⟩,⟨⟨⟨Z160,(R Z5036 u106 106),Z160,Z160⟩,⟨(R Z1145 u88 88),(R (R Z6976 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 Z2250 60),Z3633⟩,⟨⟨Z334,Z5199,Z334,Z334⟩,⟨(R u60 Z1432 60),(R (R Z7646 u24 24) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u104 Z2472 104),Z3975⟩,⟨⟨Z574,Z5427,Z574,Z574⟩,(R Z1760 u106 106),(R u126 Z2769 126),Z4733⟩,⟨⟨Z930,(R Z5733 u106 106),Z930,Z930⟩,(R u104 (R u103 Z2010 103) 104),Z3318,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4922,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R (R Z6764 u16 16) u80 80),Z997,Z997⟩,(R u104 Z2074 104),Z3454⟩,⟨⟨(R u65 Z221 65),Z5088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2297 45),Z3719⟩,⟨⟨(R u1 Z408 1),Z5242,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2550 113),Z4170⟩,⟨⟨(R Z616 u80 80),Z5510,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1828,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4952,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R (R Z6822 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2158,Z3512⟩,⟨⟨Z282,Z5116,Z282,Z282⟩,⟨Z1355,(R (R Z7437 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2333 45),Z3767⟩,⟨⟨Z496,Z5303,Z496,Z496⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2605 113),Z4431⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5568 u106 106),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,(R u104 Z1863 104),(R u60 Z2962 60),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4986,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z6908,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2230,Z3591⟩,⟨⟨Z299,(R Z5158 u106 106),Z299,Z299⟩,⟨(R u60 (R u27 Z1417 27) 60),Z7490,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,(R u109 Z2409 109),Z3863⟩,⟨⟨Z542,Z5385,Z542,Z542⟩,(R u49 (R u1 Z1679 1) 49),(R Z2675 u124 124),Z4571⟩,⟨⟨Z883,Z5638,Z883,Z883⟩,(R u104 Z1962 104),(R u128 (R u126 Z3195 126) 128),Z4821⟩⟩,⟨⟨⟨Z175,Z5047,Z175,Z175⟩,⟨Z1160,(R (R Z7075 u16 16) u80 80),Z1160,Z1160⟩,Z2255,Z3649⟩,⟨⟨(R u103 Z342 103),Z5209,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1453,Z7688,Z1453,Z1453⟩,(R u113 Z2506 113),Z4011⟩,⟨⟨Z581,Z5438,Z581,Z581⟩,Z1765,(R u126 Z2777 126),Z4737⟩,⟨⟨Z934,(R Z5754 u106 106),Z934,Z934⟩,(R u103 Z2019 103),Z3335,(R Z4869 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4928,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R (R Z6783 u16 16) u80 80),Z1004,Z1004⟩,Z2083,Z3460⟩,⟨⟨(R Z244 u77 77),Z5093,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1328,(R (R Z7416 u16 16) u80 80),Z1328,Z1328⟩,(R u45 Z2303 45),Z3735⟩,⟨⟨(R u65 Z441 65),(R Z5261 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1505 29),(R u113 Z2555 113),Z4211⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5533,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z1838,(R u128 Z2871 128),Z4769⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4959 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z6832,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2162,Z3531⟩,⟨⟨Z287,Z5122,Z287,Z287⟩,⟨Z1359,(R (R Z7444 u16 16) u80 80),Z1359,Z1359⟩,(R u126 (R u109 Z2358 109) 126),Z3811⟩,⟨⟨(R Z507 u106 106),(R Z5333 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1604 u91 91) u127 127),(R u123 (R u113 Z2616 113) 123),Z4515⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5601 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u109 Z1906 109),(R (R (R u123 (R Z3047 u91 91) 123) u124 124) u127 127),Z4800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5005 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),(R (R Z6939 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2237,Z3613⟩,⟨⟨Z308,(R Z5172 u106 106),Z308,Z308⟩,⟨(R u27 Z1421 27),Z7516,(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u109 Z2421 109),Z3875⟩,⟨⟨Z551,(R Z5399 u106 106),Z551,Z551⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2708 113),Z4607⟩,⟨⟨Z907,(R Z5710 u106 106),Z907,Z907⟩,Z1968,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z4831 u106 106)⟩⟩,⟨⟨⟨Z182,Z5060,Z182,Z182⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u60 Z2259 60),Z3656⟩,⟨⟨Z347,(R Z5215 u106 106),Z347,Z347⟩,⟨(R (R Z1463 u91 91) u124 124),Z7735,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u113 Z2512 113),Z4051⟩,⟨⟨(R Z591 u16 16),(R Z5457 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u103 Z1797 103),Z2787,Z4742⟩,⟨⟨Z959,(R Z5769 u106 106),Z959,Z959⟩,(R u104 (R u103 Z2057 103) 104),Z3352,(R Z4885 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4938,Z35,Z35⟩,⟨(R Z1011 u24 24),(R (R Z6789 u16 16) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u109 Z2121 109),Z3465⟩,⟨⟨Z263,Z5098,Z263,Z263⟩,⟨Z1336,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1336,Z1336⟩,(R u109 Z2314 109),Z3758⟩,⟨⟨Z469,(R Z5270 u106 106),Z469,Z469⟩,(R u93 Z1528 93),Z2575,Z4235⟩,⟨⟨Z714,Z5542,Z714,Z714⟩,Z1848,(R u128 (R u104 Z2883 104) 128),Z4774⟩⟩,⟨⟨⟨Z87,Z4968,Z87,Z87⟩,⟨(R u93 Z1070 93),Z6842,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2217,Z3563⟩,⟨⟨Z291,(R Z5141 u106 106),Z291,Z291⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R Z7454 u16 16) u80 80),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,(R u126 (R u109 Z2365 109) 126),Z3830⟩,⟨⟨(R Z511 u106 106),Z5364,(R Z511 u106 106),(R Z511 u106 106)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u60 Z2643 60),Z4531⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1945 u40 40),(R u60 Z3067 60),(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z141,Z5016,Z141,Z141⟩,⟨Z1140,Z6962,Z1140,Z1140⟩,(R u60 Z2245 60),Z3617⟩,⟨⟨(R u103 Z330 103),Z5179,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u60 Z1426 60),Z7582,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2458 u16 16) u64 64),Z3883⟩,⟨⟨(R Z564 u91 91),Z5420,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1735,Z2737,Z4675⟩,⟨⟨Z922,Z5719,Z922,Z922⟩,(R u104 (R u103 Z2006 103) 104),(R u128 (R u126 Z3304 126) 128),Z4850⟩⟩,⟨⟨⟨Z187,(R Z5066 u106 106),Z187,Z187⟩,⟨(R Z1197 u88 88),(R (R Z7195 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2264,Z3674⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5225,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u29 Z1477 29),(R u113 Z2518 113),Z4103⟩,⟨⟨Z605,(R Z5466 u106 106),Z605,Z605⟩,(R u103 Z1809 103),(R u63 Z2805 63),Z4751⟩,⟨⟨(R Z983 u91 91),(R Z5797 u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u104 (R u103 Z2061 103) 104),Z3397,Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4916,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z5853,Z991,Z991⟩,(R u104 (R u103 Z2066 103) 104),Z3437⟩,⟨⟨Z192,(R Z5081 u106 106),Z192,Z192⟩,⟨(R u29 (R u27 Z1255 27) 29),Z7250,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R (R Z2291 u106 106) u124 124),Z3713⟩,⟨⟨(R u104 Z386 104),Z5237,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u93 Z1489 93),(R u49 Z2529 49),Z4151⟩,⟨⟨(R Z613 u80 80),(R Z5489 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1822,Z2840,Z4757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4946,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z6812,Z1029,Z1029⟩,Z2152,Z3505⟩,⟨⟨Z275,(R Z5108 u106 106),Z275,Z275⟩,⟨Z1349,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1349,Z1349⟩,Z2329,Z3763⟩,⟨⟨Z486,Z5281,Z486,Z486⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2602 113),Z4383⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5555,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1860,(R u123 (R u113 Z2934 113) 123),Z4785⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4975,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,Z6904,Z1091,Z1091⟩,(R u123 Z2223 123),Z3574⟩,⟨⟨Z296,(R Z5150 u106 106),Z296,Z296⟩,⟨(R u27 Z1414 27),(R (R Z7475 u16 16) u80 80),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u63 (R u45 Z2394 45) 63),Z3859⟩,⟨⟨(R u27 Z531 27),Z5376,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u49 (R u1 Z1669 1) 49),Z2660,Z4539⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5621,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1950 u40 40),(R (R u60 (R Z3075 u59 59) 60) u64 64),Z4816⟩⟩,⟨⟨⟨Z164,(R Z5037 u106 106),Z164,Z164⟩,⟨Z1146,Z6994,Z1146,Z1146⟩,(R u60 Z2252 60),Z3639⟩,⟨⟨(R u103 Z335 103),(R Z5201 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1433 60),(R (R Z7654 u24 24) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u128 (R u104 Z2475 104) 128),Z3979⟩,⟨⟨Z575,Z5432,Z575,Z575⟩,Z1761,Z2773,Z4734⟩,⟨⟨Z931,(R Z5734 u106 106),Z931,Z931⟩,(R u104 (R u103 Z2011 103) 104),Z3321,(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4923,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,(R (R Z6780 u16 16) u80 80),Z998,Z998⟩,(R u104 Z2075 104),Z3455⟩,⟨⟨(R u65 Z226 65),Z5089,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1304 u91 91),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2298 45),Z3722⟩,⟨⟨(R u1 Z420 1),Z5243,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1501 29),(R u113 Z2551 113),Z4171⟩,⟨⟨(R Z617 u80 80),(R Z5514 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1832,(R (R (R Z2865 u24 24) u40 40) u64 64),Z4763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4953,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),(R (R Z6823 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2159,Z3527⟩,⟨⟨Z283,Z5117,Z283,Z283⟩,⟨Z1356,(R (R Z7438 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2334 45),Z3774⟩,⟨⟨Z497,(R Z5320 u106 106),Z497,Z497⟩,(R u93 Z1581 93),(R u123 (R u113 Z2612 113) 123),(R Z4443 u106 106)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5577,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,Z1868,(R u126 Z2979 126),Z4794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4987,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),Z6910,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u123 Z2231 123),Z3593⟩,⟨⟨Z300,Z5159,Z300,Z300⟩,⟨(R u27 Z1418 27),Z7495,(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u109 (R u103 Z2410 103) 109),Z3864⟩,⟨⟨Z543,Z5386,Z543,Z543⟩,(R u113 (R u65 Z1695 65) 113),(R Z2676 u124 124),Z4575⟩,⟨⟨Z894,Z5639,Z894,Z894⟩,(R u104 Z1963 104),(R u128 (R u126 Z3196 126) 128),Z4822⟩⟩,⟨⟨⟨Z176,Z5057,Z176,Z176⟩,⟨Z1161,(R (R Z7173 u16 16) u80 80),Z1161,Z1161⟩,(R u60 Z2256 60),Z3651⟩,⟨⟨(R u103 Z344 103),Z5211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1456,Z7691,Z1456,Z1456⟩,(R u113 Z2507 113),(R Z4023 u106 106)⟩,⟨⟨Z585,Z5439,Z585,Z585⟩,(R Z1787 u39 39),(R u126 Z2778 126),Z4738⟩,⟨⟨Z936,Z5756,Z936,Z936⟩,(R u103 Z2021 103),Z3337,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4930 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R (R Z6784 u16 16) u80 80),Z1005,Z1005⟩,(R u45 Z2084 45),Z3462⟩,⟨⟨Z247,(R Z5095 u106 106),Z247,Z247⟩,⟨Z1330,(R (R Z7417 u16 16) u80 80),Z1330,Z1330⟩,(R u45 Z2306 45),Z3737⟩,⟨⟨(R u65 Z447 65),Z5263,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1506 29),(R u113 Z2556 113),Z4215⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5535 u106 106),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R Z1839 u40 40),(R u104 Z2872 104),Z4770⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4961,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z6833,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2189,Z3534⟩,⟨⟨Z288,Z5123,Z288,Z288⟩,⟨(R u27 Z1362 27),(R (R Z7446 u16 16) u80 80),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2359 109),Z3826⟩,⟨⟨(R Z508 u106 106),Z5335,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1606,(R u113 Z2617 113),Z4519⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5602,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u109 (R u103 Z1911 103) 109),(R (R (R u123 (R Z3048 u91 91) 123) u124 124) u127 127),Z4802⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5007,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,(R (R Z6940 u16 16) u80 80),Z1127,Z1127⟩,Z2242,Z3614⟩,⟨⟨(R Z323 u39 39),(R Z5173 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z7567 u24 24) u88 88),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,(R u109 (R u103 Z2423 103) 109),Z3880⟩,⟨⟨Z556,Z5403,Z556,Z556⟩,Z1723,(R u113 Z2714 113),(R Z4651 u106 106)⟩,⟨⟨Z908,Z5712,Z908,Z908⟩,Z1969,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z4833⟩⟩,⟨⟨⟨Z183,Z5062,Z183,Z183⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z7191 u16 16) u80 80),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,Z2260,Z3658⟩,⟨⟨Z353,Z5217,Z353,Z353⟩,⟨(R (R Z1464 u91 91) u124 124),Z7748,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2513 113),Z4067⟩,⟨⟨Z593,Z5458,Z593,Z593⟩,(R u103 Z1798 103),Z2794,(R Z4744 u106 106)⟩,⟨⟨Z968,(R Z5770 u106 106),Z968,Z968⟩,(R u104 (R u103 Z2058 103) 104),Z3385,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4941,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),Z6793,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u109 Z2122 109),Z3467⟩,⟨⟨Z264,Z5102,Z264,Z264⟩,⟨Z1342,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1342,Z1342⟩,(R u109 Z2315 109),Z3759⟩,⟨⟨Z471,Z5272,Z471,Z471⟩,(R u93 Z1529 93),(R u49 Z2578 49),Z4239⟩,⟨⟨Z715,(R Z5544 u106 106),Z715,Z715⟩,(R u104 Z1849 104),(R u123 (R u113 Z2921 113) 123),Z4775⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4969,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z6849,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u123 Z2218 123),Z3564⟩,⟨⟨Z292,Z5142,Z292,Z292⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R Z7455 u16 16) u80 80),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,Z2382,Z3831⟩,⟨⟨Z512,(R Z5366 u106 106),Z512,Z512⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u60 Z2645 60),Z4533⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1946 u40 40),(R u60 Z3068 60),Z4808⟩⟩,⟨⟨⟨Z146,(R Z5022 u106 106),Z146,Z146⟩,⟨(R Z1142 u88 88),Z6964,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2246,Z3618⟩,⟨⟨Z331,Z5183,Z331,Z331⟩,⟨(R u60 Z1428 60),(R (R Z7636 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3884⟩,⟨⟨Z565,Z5421,Z565,Z565⟩,Z1736,Z2747,Z4676⟩,⟨⟨Z923,Z5720,Z923,Z923⟩,(R u104 (R u103 Z2007 103) 104),(R u128 (R u126 Z3305 126) 128),(R Z4852 u106 106)⟩⟩,⟨⟨⟨Z188,Z5068,Z188,Z188⟩,⟨(R Z1198 u88 88),(R (R Z7196 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2273,Z3675⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5226,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R u113 Z2519 113),Z4107⟩,⟨⟨Z606,Z5468,Z606,Z606⟩,Z1815,(R u103 Z2823 103),Z4752⟩,⟨⟨(R Z984 u91 91),(R Z5798 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u104 (R u103 Z2062 103) 104),Z3399,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4917,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z6733 u16 16) u80 80),Z992,Z992⟩,(R u104 Z2068 104),Z3451⟩,⟨⟨Z193,Z5083,Z193,Z193⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R (R Z2292 u106 106) u124 124),Z3715⟩,⟨⟨(R u104 Z392 104),Z5238,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u93 Z1490 93),(R u49 Z2532 49),Z4155⟩,⟨⟨(R Z614 u80 80),(R Z5490 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1826,Z2841,Z4758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4947,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z6819 u24 24) u88 88),Z1030,Z1030⟩,Z2156,Z3506⟩,⟨⟨Z276,Z5110,Z276,Z276⟩,⟨Z1353,(R (R Z7434 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2330 45),Z3764⟩,⟨⟨Z488,(R Z5293 u106 106),Z488,Z488⟩,(R u93 Z1534 93),(R u123 (R u113 Z2603 113) 123),Z4387⟩,⟨⟨(R Z722 u77 77),(R Z5566 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u104 Z1861 104),(R u113 Z2939 113),Z4789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z6905 u24 24) u88 88),Z1095,Z1095⟩,(R u123 Z2225 123),Z3575⟩,⟨⟨Z297,Z5152,Z297,Z297⟩,⟨(R u27 Z1415 27),(R (R Z7476 u16 16) u80 80),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u45 Z2395 45),Z3860⟩,⟨⟨Z534,Z5377,Z534,Z534⟩,(R u49 (R u1 Z1675 1) 49),Z2661,Z4555⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u104 Z1954 104),(R (R u60 (R Z3077 u59 59) 60) u64 64),Z4817⟩⟩,⟨⟨⟨Z165,(R Z5038 u106 106),Z165,Z165⟩,⟨(R Z1147 u88 88),(R (R Z7038 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2253,Z3642⟩,⟨⟨(R u103 Z336 103),Z5203,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1450,(R (R Z7670 u24 24) u88 88),Z1450,Z1450⟩,(R u128 (R u104 Z2478 104) 128),Z3983⟩,⟨⟨Z579,Z5434,Z579,Z579⟩,(R Z1762 u106 106),(R u126 Z2774 126),Z4735⟩,⟨⟨Z932,Z5738,Z932,Z932⟩,(R u104 (R u103 Z2013 103) 104),Z3327,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4926,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z999,Z999⟩,(R u104 Z2076 104),Z3456⟩,⟨⟨(R u65 Z227 65),Z5091,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1307,Z1307⟩,(R u45 Z2299 45),Z3726⟩,⟨⟨(R u65 Z434 65),Z5258,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1502 29),(R u113 Z2552 113),Z4172⟩,⟨⟨Z671,Z5516,Z671,Z671⟩,Z1833,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4955,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z6829,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2160,Z3528⟩,⟨⟨Z284,Z5118,Z284,Z284⟩,⟨Z1357,(R (R Z7440 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2336 45),Z3787⟩,⟨⟨Z499,Z5322,Z499,Z499⟩,(R u93 Z1582 93),(R u113 Z2614 113),Z4451⟩,⟨⟨Z767,Z5598,Z767,Z767⟩,Z1871,(R u126 Z2990 126),Z4795⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u123 Z2232 123),Z3595⟩,⟨⟨Z303,Z5160,Z303,Z303⟩,⟨(R u27 Z1419 27),(R (R Z7501 u24 24) u88 88),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u109 Z2412 109),Z3866⟩,⟨⟨Z545,(R Z5397 u106 106),Z545,Z545⟩,(R u113 (R u65 Z1701 65) 113),(R Z2679 u124 124),(R Z4595 u106 106)⟩,⟨⟨Z901,Z5643,Z901,Z901⟩,(R u104 Z1965 104),(R u128 (R u126 Z3198 126) 128),Z4827⟩⟩,⟨⟨⟨Z178,Z5058,Z178,Z178⟩,⟨Z1167,(R (R Z7188 u16 16) u80 80),Z1167,Z1167⟩,Z2257,Z3652⟩,⟨⟨(R u103 Z345 103),Z5212,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1461 u91 91) u124 124),Z7699,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u113 Z2508 113),Z4031⟩,⟨⟨(R Z588 u16 16),Z5454,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1788 u39 39),(R u126 Z2780 126),Z4740⟩,⟨⟨(R u27 Z941 27),Z5757,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u103 Z2022 103),Z3339,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4932,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,(R (R Z6786 u16 16) u80 80),Z1009,Z1009⟩,(R u45 Z2089 45),Z3463⟩,⟨⟨Z261,Z5096,Z261,Z261⟩,⟨Z1333,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1333,Z1333⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3739⟩,⟨⟨(R Z455 u77 77),Z5264,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1508 29),(R u113 Z2557 113),Z4219⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5536,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R Z1844 u40 40),(R u128 Z2877 128),Z4771⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4962,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z6839,Z1042,Z1042⟩,(R Z2210 u59 59),Z3536⟩,⟨⟨Z289,Z5138,Z289,Z289⟩,⟨(R u27 Z1363 27),(R (R Z7447 u16 16) u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u126 (R u109 Z2363 109) 126),Z3827⟩,⟨⟨(R Z509 u106 106),Z5347,(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2628,(R Z4525 u106 106)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5603,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u109 (R u103 Z1912 103) 109),(R (R (R u123 (R Z3050 u91 91) 123) u124 124) u127 127),Z4803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5008,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R Z6941 u16 16) u80 80),Z1128,Z1128⟩,Z2243,Z3615⟩,⟨⟨Z328,(R Z5174 u106 106),Z328,Z328⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z7571 u24 24) u88 88),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,Z2435,Z3881⟩,⟨⟨(R Z559 u91 91),Z5408,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1729,(R Z2731 u125 125),(R Z4655 u106 106)⟩,⟨⟨Z920,Z5713,Z920,Z920⟩,Z1975,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4834⟩⟩,⟨⟨⟨Z184,Z5063,Z184,Z184⟩,⟨(R Z1195 u88 88),(R (R Z7192 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u60 Z2261 60),Z3671⟩,⟨⟨Z354,Z5218,Z354,Z354⟩,⟨(R u29 Z1469 29),Z7776,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2514 113),Z4083⟩,⟨⟨Z594,Z5459,Z594,Z594⟩,Z1800,(R u63 Z2796 63),Z4746⟩,⟨⟨Z969,Z5774,Z969,Z969⟩,(R u104 (R u103 Z2059 103) 104),Z3393,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4942,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z6795,Z1017,Z1017⟩,(R Z2133 u106 106),Z3488⟩,⟨⟨Z265,Z5104,Z265,Z265⟩,⟨Z1343,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1343,Z1343⟩,(R u109 Z2318 109),Z3760⟩,⟨⟨Z472,Z5273,Z472,Z472⟩,(R u126 (R u93 Z1530 93) 126),(R u49 Z2587 49),(R Z4343 u106 106)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5546,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u104 Z1851 104),(R u113 Z2927 113),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4970,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z6850,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2219,Z3566⟩,⟨⟨Z293,Z5143,Z293,Z293⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R Z7468 u16 16) u80 80),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,(R u45 Z2383 45),Z3832⟩,⟨⟨(R u27 Z518 27),Z5368,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u60 Z2646 60),Z4534⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5613,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1947 u40 40),(R u60 Z3072 60),Z4809⟩⟩,⟨⟨⟨Z158,Z5024,Z158,Z158⟩,⟨(R Z1143 u88 88),(R (R Z6972 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u60 Z2248 60),Z3619⟩,⟨⟨Z332,Z5194,Z332,Z332⟩,⟨(R u60 Z1429 60),(R (R Z7637 u24 24) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3885⟩,⟨⟨Z568,(R Z5424 u106 106),Z568,Z568⟩,Z1757,Z2750,Z4679⟩,⟨⟨Z926,Z5721,Z926,Z926⟩,(R u104 (R u103 Z2008 103) 104),(R u128 (R u126 Z3306 126) 128),Z4854⟩⟩,⟨⟨⟨Z189,Z5069,Z189,Z189⟩,⟨(R Z1199 u88 88),(R (R Z7198 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2275,Z3707⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5228 u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u93 Z1484 93),(R u113 Z2521 113),Z4123⟩,⟨⟨Z607,(R Z5474 u106 106),Z607,Z607⟩,Z1818,(R u103 Z2829 103),Z4753⟩,⟨⟨(R Z986 u91 91),Z5803,(R Z986 u91 91),(R Z986 u91 91)⟩,(R u104 (R u103 Z2063 103) 104),Z3424,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z6749 u16 16) u80 80),Z993,Z993⟩,(R u104 Z2071 104),Z3452⟩,⟨⟨(R u1 Z195 1),Z5084,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2294 u106 106) u124 124),Z3716⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5240 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1493 93),(R u113 Z2549 113),(R Z4163 u106 106)⟩,⟨⟨Z615,Z5499,Z615,Z615⟩,Z1827,(R (R Z2862 u24 24) u64 64),Z4759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4948,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z6820 u24 24) u88 88),Z1031,Z1031⟩,Z2157,Z3508⟩,⟨⟨Z281,Z5111,Z281,Z281⟩,⟨Z1354,(R (R Z7435 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2331 45),Z3765⟩,⟨⟨Z491,(R Z5294 u106 106),Z491,Z491⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2604 113),Z4403⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5567 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u104 Z1862 104),Z2946,Z4790⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4981,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z6907,Z1114,Z1114⟩,(R u123 Z2229 123),Z3589⟩,⟨⟨Z298,Z5153,Z298,Z298⟩,⟨(R u27 Z1416 27),(R (R Z7489 u24 24) u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u63 (R u45 Z2398 45) 63),Z3861⟩,⟨⟨Z539,(R Z5383 u106 106),Z539,Z539⟩,(R u49 (R u1 Z1678 1) 49),Z2664,(R Z4563 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5634 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1957,(R (R u60 Z3078 60) u64 64),(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z172,Z5043,Z172,Z172⟩,⟨Z1148,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1148,Z1148⟩,(R u60 Z2254 60),Z3644⟩,⟨⟨(R u103 Z341 103),Z5204,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1451,(R (R Z7674 u24 24) u88 88),Z1451,Z1451⟩,(R u49 Z2505 49),Z3995⟩,⟨⟨Z580,(R Z5436 u106 106),Z580,Z580⟩,(R Z1763 u106 106),(R u126 Z2775 126),Z4736⟩,⟨⟨Z933,Z5743,Z933,Z933⟩,(R u103 Z2016 103),Z3333,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4927,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R Z6782 u16 16) u80 80),Z1003,Z1003⟩,(R u104 Z2082 104),Z3458⟩,⟨⟨(R u65 Z232 65),Z5092,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R (R Z7412 u16 16) u80 80),Z1316,Z1316⟩,(R u45 Z2302 45),Z3733⟩,⟨⟨(R u65 Z440 65),Z5259,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1503 29),(R u113 Z2554 113),Z4175⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5532,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1834,Z2867,Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4957,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z6830,Z1039,Z1039⟩,Z2161,Z3530⟩,⟨⟨Z285,(R Z5120 u106 106),Z285,Z285⟩,⟨Z1358,(R (R Z7441 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2338 45),Z3794⟩,⟨⟨Z502,Z5330,Z502,Z502⟩,(R u93 Z1593 93),(R u123 (R u113 Z2615 113) 123),Z4455⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5599,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u109 (R u103 Z1899 103) 109),(R (R Z2996 u106 106) u124 124),Z4799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5003,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),(R (R Z6935 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u123 Z2235 123),Z3596⟩,⟨⟨Z306,Z5161,Z306,Z306⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z7506 u24 24) u88 88),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,(R u109 (R u103 Z2419 103) 109),Z3868⟩,⟨⟨Z547,(R Z5398 u106 106),Z547,Z547⟩,(R u113 (R u65 Z1704 65) 113),(R Z2680 u124 124),Z4603⟩,⟨⟨Z906,Z5708,Z906,Z906⟩,(R u104 Z1966 104),(R u126 (R Z3209 u125 125) 126),Z4829⟩⟩,⟨⟨⟨Z181,Z5059,Z181,Z181⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z7189 u16 16) u80 80),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u60 Z2258 60),Z3653⟩,⟨⟨(R u103 Z346 103),Z5213,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1462 u91 91) u124 124),Z7734,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u113 Z2511 113),Z4035⟩,⟨⟨Z589,Z5455,Z589,Z589⟩,(R u103 Z1796 103),Z2783,Z4741⟩,⟨⟨(R u27 Z954 27),(R Z5768 u106 106),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u103 Z2029 103),Z3351,(R Z4884 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4933,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),(R (R Z6787 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u45 Z2090 45),Z3464⟩,⟨⟨Z262,Z5097,Z262,Z262⟩,⟨Z1335,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1335,Z1335⟩,(R u109 Z2313 109),Z3756⟩,⟨⟨Z459,Z5268,Z459,Z459⟩,(R u93 Z1527 93),(R u113 Z2558 113),(R Z4227 u106 106)⟩,⟨⟨(R Z696 u13 13),Z5537,(R Z696 u13 13),(R Z696 u13 13)⟩,Z1847,(R u128 (R u104 Z2880 104) 128),Z4773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4966,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z6841,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2212 u59 59),Z3540⟩,⟨⟨Z290,Z5139,Z290,Z290⟩,⟨(R u27 Z1374 27),(R (R Z7450 u16 16) u80 80),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u109 Z2364 109),Z3829⟩,⟨⟨(R Z510 u106 106),Z5363,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u60 Z2633 60),(R Z4527 u106 106)⟩,⟨⟨(R Z776 u77 77),Z5604,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1924,(R u60 Z3066 60),Z4804⟩⟩,⟨⟨⟨Z139,(R Z5014 u106 106),Z139,Z139⟩,⟨Z1131,Z6961,Z1131,Z1131⟩,Z2244,Z3616⟩,⟨⟨Z329,Z5178,Z329,Z329⟩,⟨Z1425,(R (R Z7572 u24 24) u88 88),Z1425,Z1425⟩,(R (R Z2456 u40 40) u64 64),Z3882⟩,⟨⟨(R Z562 u91 91),Z5418,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1730,Z2734,(R Z4659 u106 106)⟩,⟨⟨Z921,(R Z5718 u106 106),Z921,Z921⟩,(R u104 (R u103 Z2004 103) 104),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4849⟩⟩,⟨⟨⟨Z185,Z5064,Z185,Z185⟩,⟨(R Z1196 u88 88),(R (R Z7193 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u60 Z2262 60),Z3672⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5224,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z7779,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2515 113),(R Z4095 u106 106)⟩,⟨⟨Z599,Z5464,Z599,Z599⟩,(R u103 Z1808 103),(R u63 Z2802 63),Z4747⟩,⟨⟨Z972,Z5779,Z972,Z972⟩,(R u104 (R u103 Z2060 103) 104),Z3395,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4943,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z6800,Z1018,Z1018⟩,Z2150,Z3489⟩,⟨⟨Z266,Z5105,Z266,Z266⟩,⟨Z1347,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1347,Z1347⟩,(R u109 Z2322 109),Z3761⟩,⟨⟨Z475,(R Z5278 u106 106),Z475,Z475⟩,(R u93 Z1531 93),(R u49 Z2591 49),Z4351⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5552 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u104 Z1855 104),(R u113 Z2928 113),Z4779⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4972 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z6863,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2220,Z3570⟩,⟨⟨Z294,Z5144,Z294,Z294⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R Z7470 u16 16) u80 80),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,(R u63 (R u45 Z2385 45) 63),Z3854⟩,⟨⟨Z519,Z5373,Z519,Z519⟩,(R u128 Z1639 128),(R u60 Z2648 60),Z4535⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5618 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1948 u40 40),(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4813⟩⟩,⟨⟨⟨Z159,Z5025,Z159,Z159⟩,⟨(R Z1144 u88 88),(R (R Z6975 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2249,Z3620⟩,⟨⟨(R u103 Z333 103),Z5198,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u60 Z1431 60),(R (R Z7643 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3886⟩,⟨⟨Z569,Z5426,Z569,Z569⟩,(R Z1759 u106 106),(R Z2756 u62 62),Z4695⟩,⟨⟨Z927,(R Z5732 u106 106),Z927,Z927⟩,(R u104 (R u103 Z2009 103) 104),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z4855⟩⟩,⟨⟨⟨Z190,Z5078,Z190,Z190⟩,⟨Z1200,(R (R Z7199 u16 16) u80 80),Z1200,Z1200⟩,Z2277,Z3708⟩,⟨⟨Z380,Z5230,Z380,Z380⟩,(R u93 Z1485 93),(R u49 Z2525 49),Z4135⟩,⟨⟨Z611,Z5476,Z611,Z611⟩,Z1820,(R u103 Z2832 103),Z4754⟩,⟨⟨(R Z988 u91 91),Z5807,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u104 (R u103 Z2064 103) 104),Z3433,Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20377 ok20377)
