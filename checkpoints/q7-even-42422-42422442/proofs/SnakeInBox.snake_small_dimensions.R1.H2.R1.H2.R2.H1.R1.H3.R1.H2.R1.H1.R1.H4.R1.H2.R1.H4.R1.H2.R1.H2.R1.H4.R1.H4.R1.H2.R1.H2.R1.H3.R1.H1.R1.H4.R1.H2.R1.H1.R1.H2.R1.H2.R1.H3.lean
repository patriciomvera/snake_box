import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s18339 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135006070465888308) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 1108015258624950352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443613413) (lf 3391821)) (node (node (lf 24740957888523) (lf 139651667968076) (lf 24740957888523) (lf 24740957888523)) (lf 4094074925) (lf 139104396091627) (lf 11275624488)) (node (node (lf 1279055281468424212) (lf 90168208523300) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1044953874296258696) (lf 7986913395) (lf 98960341893148)) (node (node (lf 128104447385737) (lf 738668409583337486) (lf 128104447385737) (lf 128104447385737)) (lf 53332287348821) (lf 140204310388959) (lf 138549740404776))) (node (node (node (lf 2483134469) (lf 1080963973643763766) (lf 2483134469) (lf 2483134469)) (lf 846776247694688404) (lf 6912794663) (lf 3514795)) (node (node (lf 1171595) (lf 16912449632) (lf 1171595) (lf 1171595)) (lf 1564855) (lf 9298240007368016167084) (lf 12080930868)) (node (node (lf 29140078370853) (lf 138004682096688) (lf 29140078370853) (lf 29140078370853)) (lf 5436399631) (lf 134706483601589) (lf 1135019264605519900)) (node (node (lf 59926672416781) (lf 738672807629848598) (lf 59926672416781) (lf 59926672416781)) (lf 1827019) (lf 3514795) (lf 954857684640202796))) (node (node (node (lf 4764803079) (lf 13422362688) (lf 4764803079) (lf 4764803079)) (lf 855784546461073558) (lf 108807456308923179341512744) (lf 3482023)) (node (node (lf 1220629) (lf 137998104920076) (lf 1220629) (lf 1220629)) (lf 125358554284164) (lf 140203773485231) (lf 786499)) (node (node (lf 88858040197222780681601030) (lf 17181925456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295916691) (lf 140204310421687) (lf 7895981175048344272936)) (node (node (lf 61026184060971) (lf 140748494602276) (lf 61026184060971) (lf 61026184060971)) (lf 2089183) (lf 3490077) (lf 8855247898978539700270))) (node (node (node (lf 13355901063) (lf 16912449600) (lf 13355901063) (lf 13355901063)) (lf 1007679) (lf 16040960235) (lf 3441021)) (node (node (lf 14429642899) (lf 1130512368053829652) (lf 14429642899) (lf 14429642899)) (lf 57730333745223) (lf 62129722695729) (lf 918828887084204060)) (node (node (lf 1384489) (lf 140754334629998) (lf 1384489) (lf 1384489)) (lf 48934106488855) (lf 1711436586065756268) (lf 1134999473396121640)) (node (node (lf 1071961176664260750) (lf 972868784883105830) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990887) (lf 3244337) (lf 9298122879135705120814)))) (node (node (node (node (lf 1106053) (lf 9371864822732938641460) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 1153056759033544792) (lf 12282388627) (lf 12282388627)) (lf 16443547813) (lf 3293523)) (node (node (lf 42334217805837) (lf 14227865684) (lf 42334217805837) (lf 42334217805837)) (lf 8389107757) (lf 139104127639725) (lf 11544059948)) (node (node (lf 1826967) (lf 137999850012710) (lf 1826967) (lf 1826967)) (lf 128656552321162) (lf 16577896691) (lf 100059853537308)) (node (node (lf 127554691580040) (lf 8781388847497343172622) (lf 127554691580040) (lf 127554691580040)) (lf 6510288969) (lf 9445881521099197104318) (lf 6715398563727063498796))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 9002857884217955877012) (lf 15638257831) (lf 3260771)) (node (node (lf 1433743) (lf 139654889193596) (lf 1433743) (lf 1433743)) (lf 2089151) (lf 69826572574767) (lf 10939531328)) (node (node (lf 95119098552453) (lf 1130522267014070342) (lf 95119098552453) (lf 95119098552453)) (lf 12322848423588385046542) (lf 134705544077493) (lf 117654187327516)) (node (node (lf 130304812884133) (lf 140747555078166) (lf 130304812884133) (lf 130304812884133)) (lf 2056395) (lf 3178761) (lf 1135001672419377196))) (node (node (node (lf 2617434119) (lf 116554675683392) (lf 2617434119) (lf 2617434119)) (lf 1107989974220062870) (lf 132506789404873) (lf 3277173)) (node (node (lf 5704491029) (lf 1130538755796418572) (lf 5704491029) (lf 5704491029)) (lf 56630687883271) (lf 1080995317913796782) (lf 17046683715)) (node (node (lf 88859811120685952352403462) (lf 1130538760896692312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1744981) (lf 1144050111280365782) (lf 7379481348182792060968)) (node (node (lf 61026184060943) (lf 8707755005684329529380) (lf 61026184060943) (lf 61026184060943)) (lf 193520556818512) (lf 3162407) (lf 7379517380278345973806))) (node (node (node (lf 9740205152082650513412) (lf 117661166649416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1548459) (lf 9224444023324234301610) (lf 3408255)) (node (node (lf 963870385950048390) (lf 1130537656821645332) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729796874249) (lf 13577312605488242360368) (lf 11543085084)) (node (node (lf 2751782921) (lf 1153040260990173192) (lf 2751782921) (lf 2751782921)) (lf 65426780905495) (lf 141304224653533) (lf 112161460944936)) (node (node (lf 62125695688749) (lf 9076861025044543668262) (lf 62125695688749) (lf 62125695688749)) (lf 1990819) (lf 3506491) (lf 138550143057966)))) (node (node (node (node (lf 1204359) (lf 9298122882434240004148) (lf 1204359) (lf 1204359)) (lf 3557187605) (lf 7986815079) (lf 3359067)) (node (node (lf 13758472331) (lf 138552693194836) (lf 13758472331) (lf 13758472331)) (lf 16980091053) (lf 132507057823917) (lf 1080959579020197934)) (node (node (lf 319523) (lf 1130534359494672422) (lf 319523) (lf 319523)) (lf 15906480331) (lf 9224480056519836713138) (lf 116553870213148)) (node (node (lf 11745468587) (lf 140747018207246) (lf 11745468587) (lf 11745468587)) (lf 14564376776) (lf 17249059068) (lf 9297942734051098345516))) (node (node (node (lf 1155205) (lf 8855401025763917086774) (lf 1155205) (lf 1155205)) (lf 3691307031) (lf 16577781959) (lf 3228009)) (node (node (lf 1171597) (lf 137997836746760) (lf 1171597) (lf 1171597)) (lf 680003) (lf 8523735143) (lf 138549404860480)) (node (node (lf 125906229502117) (lf 1130537660177088582) (lf 125906229502117) (lf 125906229502117)) (lf 6510223433) (lf 2023543) (lf 786460)) (node (node (lf 1062952877763674276) (lf 9076861016248450646038) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16980353229) (lf 3195149) (lf 8855401020266358947884))) (node (node (node (lf 9597689991) (lf 117654187327552) (lf 9597689991) (lf 9597689991)) (lf 532535) (lf 132506789388457) (lf 3277175)) (node (node (lf 98966046916740) (lf 1130512367651176462) (lf 98966046916740) (lf 98966046916740)) (lf 117661167575174) (lf 1974385) (lf 92363272028188)) (node (node (lf 100616656707719) (lf 1130533264412213352) (lf 100616656707719) (lf 100616656707719)) (lf 14295916693) (lf 1144050110474928310) (lf 95668786282536)) (node (node (lf 91276186993368266130636814) (lf 1044925280483409956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 827427) (lf 3309863) (lf 963865983540789294))) (node (node (node (lf 13490266249) (lf 116561923440716) (lf 13490266249) (lf 13490266249)) (lf 2056383) (lf 68726792478765) (lf 98959536447516)) (node (node (lf 5972877321) (lf 1130512368188047382) (lf 5972877321) (lf 5972877321)) (lf 13490512009) (lf 141303419363561) (lf 819750793317302300)) (node (node (lf 7046766629) (lf 972854491231944716) (lf 7046766629) (lf 7046766629)) (lf 118211661586583) (lf 9445872513899808129212) (lf 116559507521576)) (node (node (lf 35737416605737) (lf 140751984590896) (lf 35737416605737) (lf 35737416605737)) (lf 7852597349) (lf 3473729) (lf 7896026217641687826484)))) (node (node (node (node (lf 1089541) (lf 9298239976024551850036) (lf 1089541) (lf 1089541)) (lf 64324987297813) (lf 7449927751) (lf 3408225)) (node (node (lf 112711552835717) (lf 9298239994716249522262) (lf 112711552835717) (lf 112711552835717)) (lf 8523358271) (lf 139104127590605) (lf 98960341893155)) (node (node (lf 1368227) (lf 16844980272) (lf 1368227) (lf 1368227)) (lf 15906480269) (lf 68727329169461) (lf 138546787123228)) (node (node (lf 15772016811) (lf 738671708118220820) (lf 15772016811) (lf 15772016811)) (lf 1827037) (lf 3187075) (lf 98967589650476))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 100617327796375) (lf 1908841) (lf 3285391)) (node (node (lf 10134659219) (lf 1130534357481406472) (lf 10134659219) (lf 10134659219)) (lf 14295867525) (lf 132507192090799) (lf 13690830915)) (node (node (lf 1368103) (lf 138004279394384) (lf 1368103) (lf 1368103)) (lf 7718232147) (lf 69826975031351) (lf 1144046255204073500)) (node (node (lf 1062952877763625100) (lf 1153012775078117412) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8523604055) (lf 3424537) (lf 131952938975276))) (node (node (node (lf 10134610055) (lf 1144031961552699456) (lf 10134610055) (lf 10134610055)) (lf 532521) (lf 1080992019110232232) (lf 3219847)) (node (node (lf 116560313360516) (lf 1130538755930636302) (lf 116560313360516) (lf 116560313360516)) (lf 1646665) (lf 62129856913489) (lf 11274616860)) (node (node (lf 127005875364007) (lf 1108015258624950299) (lf 127005875364007) (lf 127005875364007)) (lf 16443416725) (lf 2072827) (lf 9371756729744811786280)) (node (node (lf 131403384938639) (lf 1107975676206120996) (lf 131403384938639) (lf 131403384938639)) (lf 1925349) (lf 3457325) (lf 112161863598126))) (node (node (node (lf 9597722763) (lf 131955086458956) (lf 9597722763) (lf 9597722763)) (lf 1126004373065187498) (lf 62129722466349) (lf 774711505823563816)) (node (node (lf 729109) (lf 1130534358420930582) (lf 729109) (lf 729109)) (lf 15638143177) (lf 140753663541484) (lf 11677319196)) (node (node (lf 7046766601) (lf 6051207674188580175886) (lf 7046766601) (lf 7046766601)) (lf 8191327264458147414166) (lf 14093884496544902398014) (lf 11275075624)) (node (node (lf 11216124826914795126824) (lf 140753998102576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15906709733) (lf 3162439) (lf 9371765743541136310324))))) (node (node (node (node (node (lf 286725) (lf 1144013269854847028) (lf 286725) (lf 286725)) (node (lf 12282405043) (lf 9076861052532334362712) (lf 12282405043) (lf 12282405043)) (lf 1941733) (lf 3457357)) (node (node (lf 42333143932939) (lf 9372081008709192351820) (lf 42333143932939) (lf 42333143932939)) (lf 4094074909) (lf 132507057873101) (lf 783720896249823267)) (node (node (lf 1279055281468424204) (lf 137999715794980) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 630859) (lf 7852679251) (lf 12080021532)) (node (node (lf 92919873962120) (lf 7969732108252646506510) (lf 92919873962120) (lf 92919873962120)) (lf 5973401685) (lf 9445881521099734106334) (lf 139649252048936))) (node (node (node (lf 2483200005) (lf 12214337590) (lf 2483200005) (lf 2483200005)) (lf 1098981675319574692) (lf 16040927463) (lf 3539297)) (node (node (lf 11745222795) (lf 17046683744) (lf 11745222795) (lf 11745222795)) (lf 17114325175) (lf 8855504637150434525356) (lf 12215148598)) (node (node (lf 88255274378863047984037892) (lf 138005084799024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7449747471) (lf 139104664461525) (lf 1144026463994478620)) (node (node (lf 59926403915789) (lf 7969732112650693017622) (lf 59926403915789) (lf 59926403915789)) (lf 2056415) (lf 3547567) (lf 963864884029161516))) (node (node (node (lf 1543626759) (lf 1080976068271767616) (lf 1543626759) (lf 1543626759)) (lf 1107989974220161190) (lf 13282128667113555558440) (lf 3178869)) (node (node (lf 1946329107) (lf 1130512367516958732) (lf 1946329107) (lf 1946329107)) (lf 125358554316932) (lf 140203773452463) (lf 16107044931)) (node (node (lf 88859811120685952419553314) (lf 1130531064315183192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 16309215443) (lf 140204310323415) (lf 94569274638376)) (node (node (lf 26941189316623) (lf 891802891542118436) (lf 26941189316623) (lf 26941189316623)) (lf 1585320401457315920) (lf 3522845) (lf 98967723868206))) (node (node (node (lf 13356032135) (lf 17046683712) (lf 13356032135) (lf 13356032135)) (lf 94905178124558540946620442) (lf 15906726091) (lf 3506557)) (node (node (lf 12282159239) (lf 137998642053140) (lf 12282159239) (lf 12282159239)) (lf 48933166964745) (lf 62129722499121) (lf 963864884028997660)) (node (node (lf 3288670247) (lf 1130538762775740532) (lf 3288670247) (lf 3288670247)) (lf 65426915254295) (lf 1711436586065756220) (lf 7896107275837910876200)) (node (node (lf 1071961176664227982) (lf 140748628820006) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1892515) (lf 3162419) (lf 11677728814)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (node (lf 16308953267) (lf 9076861061328427384936) (lf 16308953267) (lf 16308953267)) (lf 1876133) (lf 3391829)) (node (node (lf 9887797121270128132100) (lf 1144030862041153620) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8389107741) (lf 130307900154029) (lf 11543273516)) (node (node (lf 1564815) (lf 1130522264866586662) (lf 1564815) (lf 1564815)) (lf 1679437) (lf 16443662547) (lf 963870381587218460)) (node (node (lf 127554691563656) (lf 9076536752677232869390) (lf 127554691563656) (lf 127554691563656)) (lf 119311441764553) (lf 9408965512754617893054) (lf 7822203208151649861676))) (node (node (node (lf 1122437) (lf 9371846809433940754486) (lf 1122437) (lf 1122437)) (lf 1098981675319459988) (lf 16577847527) (lf 3309923)) (node (node (lf 11745222795) (lf 1130494775062216712) (lf 11745222795) (lf 11745222795)) (lf 1441187619047702576) (lf 7584210991) (lf 131952334995520)) (node (node (lf 99517145063557) (lf 1130531063107223622) (lf 99517145063557) (lf 99517145063557)) (lf 12322920488879407054862) (lf 1135041812513980628) (lf 1080981565829988380)) (node (node (lf 130303739076749) (lf 972859988790345750) (lf 130303739076749) (lf 130303739076749)) (lf 1126021967398977738) (lf 3211529) (lf 112161729380396))) (node (node (node (lf 4764917767) (lf 1080980466318344256) (lf 4764917767) (lf 4764917767)) (lf 9076653868811560468630) (lf 132506789404841) (lf 3342709)) (node (node (lf 5704687637) (lf 1130485979371716622) (lf 5704687637) (lf 5704687637)) (lf 98531217821732469624815622) (lf 1144046262788374702) (lf 774711497837576220)) (node (node (lf 100617059377319) (lf 140751984590875) (lf 100617059377319) (lf 100617059377319)) (lf 1531272257522515988) (lf 1144050111280365750) (lf 7822203205952626606120)) (node (node (lf 25841409253391) (lf 8781541981979301953572) (lf 25841409253391) (lf 25841409253391)) (lf 193520556769360) (lf 3211559) (lf 8855256906177794457646))) (node (node (node (lf 11342520455) (lf 1080973869248675912) (lf 11342520455) (lf 11342520455)) (lf 2056381) (lf 1941613) (lf 3506559)) (node (node (lf 1543675913) (lf 1130538756333289492) (lf 1543675913) (lf 1543675913)) (lf 57730333745161) (lf 13577312604388730732592) (lf 1135001672419213340)) (node (node (lf 7046766631) (lf 9076861008551869251592) (lf 7046766631) (lf 7046766631)) (lf 135804250415303) (lf 9445872513900345131228) (lf 9298077839840896450600)) (node (node (lf 35737416622121) (lf 1044953867785797680) (lf 35737416622121) (lf 35737416622121)) (lf 1089999768121016482) (lf 3350935) (lf 139649654702126)))) (node (node (node (node (lf 1204363) (lf 12080382004) (lf 1204363) (lf 1204363)) (lf 3557072917) (lf 7047274567) (lf 3391835)) (node (node (lf 11610988677) (lf 139652204838996) (lf 11610988677) (lf 11610988677)) (lf 1564735) (lf 139104396091597) (lf 11678277678)) (node (node (lf 352291) (lf 1130537658029604902) (lf 352291) (lf 352291)) (lf 13758980237) (lf 2007157) (lf 117653516058652)) (node (node (lf 11611234443) (lf 1153040261392826382) (lf 11611234443) (lf 11611234443)) (lf 14564360392) (lf 17249059056) (lf 9371729710346070769708))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 7986405415) (lf 16577781927) (lf 3309929)) (node (node (lf 1171593) (lf 1130522262853320712) (lf 1171593) (lf 1171593)) (lf 14295867593) (lf 8523735087) (lf 139648916504640)) (node (node (lf 8412490009117514285188) (lf 1130538759688732742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7584096337) (lf 69826975260759) (lf 139646433230876)) (node (node (lf 1062944631225090188) (lf 7305658340891777351716) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510338135) (lf 3244301) (lf 117659287601196))) (node (node (node (lf 10134560903) (lf 1080981565829988416) (lf 10134560903) (lf 10134560903)) (lf 450601) (lf 1080992019110461640) (lf 3342711)) (node (node (lf 116558232961156) (lf 137998239399950) (lf 116558232961156) (lf 116558232961156)) (lf 126457260597382) (lf 62129856946281) (lf 918826688060915740)) (node (node (lf 127005875314855) (lf 1130534363923857512) (lf 127005875314855) (lf 127005875314855)) (lf 121510599237781) (lf 9372058511608756486326) (lf 9297942731852075089960)) (node (node (lf 91277957943850287122169894) (lf 1062939679261327396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 942187) (lf 3326247) (lf 1080959575597252654))) (node (node (node (lf 900812293645844612) (lf 9371900864724097204300) (lf 900812293645844612) (lf 900812293645844612)) (lf 1466539) (lf 68727060930661) (lf 10939269148)) (node (node (lf 729111) (lf 137998776270870) (lf 729111) (lf 729111)) (lf 128107668906183) (lf 141303419347177) (lf 963865983540641820)) (node (node (lf 3288670217) (lf 1153040261258608652) (lf 3288670217) (lf 3288670217)) (lf 122609976533143) (lf 9335178535360133824700) (lf 8855401018067335692328)) (node (node (lf 62126769446957) (lf 1108015258624950320) (lf 62126769446957) (lf 62126769446957)) (lf 7047258149) (lf 3506497) (lf 8855256909476329340980)))) (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 99517816152213) (lf 7449927719) (lf 3440993)) (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 139104127590573) (lf 98966985769012)) (node (node (lf 1400995) (lf 138003205521456) (lf 1400995) (lf 1400995)) (lf 1062970472097464460) (lf 13724904574675183108148) (lf 139646432968732)) (node (node (lf 8633859947400709554314) (lf 140747420860436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810643) (lf 3293443) (lf 7896026213243641315372))) (node (node (node (lf 1006706695) (lf 138550679928886) (lf 1006706695) (lf 1006706695)) (lf 135801968418983) (lf 62129454227529) (lf 3342703)) (node (node (lf 12013723795) (lf 1130537656016338952) (lf 12013723795) (lf 12013723795)) (lf 15369609349) (lf 140203907735783) (lf 14227767363)) (node (node (lf 30239724199943) (lf 138004682096720) (lf 30239724199943) (lf 30239724199943)) (lf 102158438002440724053245970) (lf 13798732086116386390102) (lf 16912449564)) (node (node (lf 1433647) (lf 891802890870849572) (lf 1433647) (lf 1433647)) (lf 1040479) (lf 3375389) (lf 9372026947921477763116))) (node (node (node (lf 11208351879) (lf 786496) (lf 11208351879) (lf 11208351879)) (lf 499755) (lf 1080992018976014504) (lf 3375485)) (node (node (lf 1237015) (lf 1130485979774369812) (lf 1237015) (lf 1237015)) (lf 48933703852103) (lf 62129856913457) (lf 1144006672784883740)) (node (node (lf 8486285992611741450374) (lf 1108015258960576620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9003002018649834406036) (lf 2089211) (lf 7379517376979811090472)) (node (node (lf 855780147877691534) (lf 140748494864420) (lf 855780147877691534) (lf 855780147877691534)) (lf 1990885) (lf 3359023) (lf 9371864819434403758126))) (node (node (node (lf 11476787339) (lf 9298239989218691383372) (lf 11476787339) (lf 11476787339)) (lf 4362575917) (lf 68726792429645) (lf 783718705078321192)) (node (node (lf 729097) (lf 1130537656955863062) (lf 729097) (lf 729097)) (lf 14564270217) (lf 140753663541480) (lf 1135002771930857500)) (node (node (lf 92919941079177) (lf 6125057700878335901710) (lf 92919941079177) (lf 92919941079177)) (lf 9076798002144061571222) (lf 14093884496544365527102) (lf 131952670539816)) (node (node (lf 11216124835161333678120) (lf 1153040265150922822) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16443580645) (lf 3211591) (lf 963869282075672628))))) (node (node (node (node (node (lf 548875) (lf 112162266251316) (lf 548875) (lf 548875)) (node (lf 12148170899) (lf 1153052360986968152) (lf 12148170899) (lf 12148170899)) (lf 15906676901) (lf 3359055)) (node (node (lf 24740957888517) (lf 8855401042256591503444) (lf 24740957888517) (lf 24740957888517)) (lf 8389107765) (lf 132507057873069) (lf 94568939257900)) (node (node (lf 1237135) (lf 137999849750566) (lf 1237135) (lf 1237135)) (lf 15772262603) (lf 7852679219) (lf 1135006070465789980)) (node (node (lf 127554691580068) (lf 8560027918612425900046) (lf 127554691580068) (lf 127554691580068)) (lf 6510288983) (lf 9445881521099734106302) (lf 9372080988917983051816))) (node (node (node (lf 9463472261) (lf 1135007169977516086) (lf 9463472261) (lf 9463472261)) (lf 1098981675319574676) (lf 16577798375) (lf 3162467)) (node (node (lf 1171591) (lf 138554572243056) (lf 1171591) (lf 1171591)) (lf 1564847) (lf 1957999) (lf 12214362166)) (node (node (lf 88255274414891845003001860) (lf 138005219033136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 7449665551) (lf 139104664461493) (lf 14227767324)) (node (node (lf 90673421238059478307651620) (lf 747680006884605974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1728715) (lf 3358983) (lf 1080958476085624876))) (node (node (node (lf 2617368583) (lf 13690830912) (lf 2617368583) (lf 2617368583)) (lf 1107989974220161174) (lf 13282160193960348811304) (lf 3195253)) (node (node (lf 1946329093) (lf 1130531059214909452) (lf 1946329093) (lf 1946329093)) (lf 1630279) (lf 1144046262788374758) (lf 16912769148)) (node (node (lf 88859811084653856798556166) (lf 1130533263338471512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134419) (lf 140204310323383) (lf 9297933724652820332584)) (node (node (lf 61026184060967) (lf 7969885242734605287460) (lf 61026184060967) (lf 61026184060967)) (lf 1585320401457315920) (lf 3195173) (lf 9297969756748374245422))) (node (node (node (lf 7305658333200028598407) (lf 1144052852273938496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564861) (lf 15906726059) (lf 3359103)) (node (node (lf 14429642887) (lf 1130533258775068692) (lf 14429642887) (lf 14429642887)) (lf 57729259986953) (lf 62129454063665) (lf 94564442800156)) (node (node (lf 26940786663433) (lf 738665111048454152) (lf 26940786663433) (lf 26940786663433)) (lf 65426781003847) (lf 1711436586065690684) (lf 8855337967672552390696)) (node (node (lf 8781505959233624260750) (lf 8781623047872106397734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990891) (lf 3195187) (lf 1144009971320225838)))) (node (node (node (node (lf 1335429) (lf 8855401024664405458996) (lf 1335429) (lf 1335429)) (node (lf 8929043885775664726162) (lf 9076870070726705397868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892455) (lf 3424597)) (node (node (lf 9887797121271134789642) (lf 131955623329876) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685058221) (lf 139104396091621) (lf 819750800632234030)) (node (node (lf 122058542596238) (lf 1130531060959739942) (lf 122058542596238) (lf 122058542596238)) (lf 1495254455284244554) (lf 16577880275) (lf 12214255644)) (node (node (lf 1400875) (lf 1153011674090078222) (lf 1400875) (lf 1400875)) (lf 14564376788) (lf 141304359002353) (lf 7895990184446622285868))) (node (node (node (lf 10000375941) (lf 112162400469046) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 16040911047) (lf 3178857)) (node (node (lf 11745222791) (lf 137997836484616) (lf 11745222791) (lf 11745222791)) (lf 581699) (lf 8523735147) (lf 1335360)) (node (node (lf 125905424130181) (lf 1130533262130511942) (lf 125905424130181) (lf 125905424130181)) (lf 6510223437) (lf 1135041812513980596) (lf 14362001436)) (node (node (lf 130304812884109) (lf 140747555340310) (lf 130304812884109) (lf 130304812884109)) (lf 14832804045) (lf 3293449) (lf 9371864818334892130348))) (node (node (node (lf 4765048839) (lf 14227767360) (lf 4765048839) (lf 4765048839)) (lf 450613) (lf 128108608430249) (lf 3162487)) (node (node (lf 117110136283283) (lf 1130494775464869902) (lf 117110136283283) (lf 117110136283283)) (lf 127008023060679) (lf 1144046262788341934) (lf 810740295393411100)) (node (node (lf 96218610196615) (lf 140751984877656) (lf 96218610196615) (lf 96218610196615)) (lf 12544308436063486623764) (lf 1144050111280234678) (lf 7895990182247599030312)) (node (node (lf 34637770711055) (lf 1153030367264423972) (lf 34637770711055) (lf 34637770711055)) (lf 843877) (lf 3227943) (lf 100067235512366))) (node (node (node (lf 11342520453) (lf 13422559304) (lf 11342520453) (lf 11342520453)) (lf 1564851) (lf 68727060930667) (lf 92361661374492)) (node (node (lf 188437) (lf 1130494776001740822) (lf 188437) (lf 188437)) (lf 14564270279) (lf 132507192107241) (lf 1144008871808172060)) (node (node (lf 57727112241161) (lf 7305649320498383061004) (lf 57727112241161) (lf 57727112241161)) (lf 119311441649815) (lf 9445872513900345131196) (lf 9371864816135868874792)) (node (node (lf 62125695688745) (lf 1062968266563715120) (lf 62125695688745) (lf 62125695688745)) (lf 1876069) (lf 3375425) (lf 819754092523339828)))) (node (node (node (node (lf 1335443) (lf 1144013269855109172) (lf 1335443) (lf 1335443)) (lf 7852171301) (lf 7047274535) (lf 3318163)) (node (node (lf 13758472325) (lf 14362083414) (lf 13758472325) (lf 13758472325)) (lf 4362592311) (lf 139104396091565) (lf 11677491246)) (node (node (lf 417827) (lf 1130538757541249062) (lf 417827) (lf 417827)) (lf 15906611405) (lf 68727329415253) (lf 131948912050204)) (node (node (lf 15772000427) (lf 9076861011850404134926) (lf 15772000427) (lf 15772000427)) (lf 778323) (lf 17249042672) (lf 810742495222071340))) (node (node (node (lf 1220741) (lf 9298122883533751631926) (lf 1220741) (lf 1220741)) (lf 7986405399) (lf 15503777959) (lf 3342697)) (node (node (lf 1155209) (lf 1130531058946473992) (lf 1155209) (lf 1155209)) (lf 13758963845) (lf 110621361578709332567834670) (lf 13423108168)) (node (node (lf 8412526037914533249156) (lf 140750776918086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62128917192781) (lf 65428660084791) (lf 16107044892)) (node (node (lf 1062952877763674252) (lf 747687703466000420) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 794719) (lf 3162383) (lf 9298122878036193493036))) (node (node (node (lf 11208302727) (lf 14362001472) (lf 11208302727) (lf 11208302727)) (lf 4362510377) (lf 1080992019110461608) (lf 3449251)) (node (node (lf 116560313360530) (lf 1130531059349127182) (lf 116560313360530) (lf 116560313360530)) (lf 1035945575462789254) (lf 62129856946257) (lf 963862685005709340)) (node (node (lf 127004935774343) (lf 1130538761970434152) (lf 127004935774343) (lf 127004935774343)) (lf 16443449557) (lf 1024123) (lf 98967321215016)) (node (node (lf 91277957943850287122169870) (lf 1071946878650286116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 106994141370981130044981282) (lf 3375405) (lf 11677466670))) (node (node (node (lf 1138699) (lf 117661435084876) (lf 1138699) (lf 1138699)) (lf 2056371) (lf 68727060930637) (lf 1335324)) (node (node (lf 172041) (lf 1130522263792844822) (lf 172041) (lf 172041)) (lf 119310502125705) (lf 1153054011731837160) (lf 95663954444316)) (node (node (lf 7046832169) (lf 9076861010750892507148) (lf 7046832169) (lf 7046832169)) (lf 135804116066455) (lf 2089087) (lf 117659019165736)) (node (node (lf 62126769446953) (lf 140753461166128) (lf 62126769446953) (lf 62126769446953)) (lf 7852630117) (lf 3522881) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 134702322573477) (lf 7986798663) (lf 3473761)) (node (node (lf 3154239495) (lf 139652339056726) (lf 3154239495) (lf 3154239495)) (lf 8523341871) (lf 139104127393965) (lf 918833285130780707)) (node (node (lf 1466531) (lf 138004279394352) (lf 1466531) (lf 1466531)) (lf 5436432399) (lf 139104664576213) (lf 1144024264971190300)) (node (node (lf 1417261) (lf 9076861015148939018260) (lf 1417261) (lf 1417261)) (lf 1810635) (lf 3416479) (lf 8855256905078282829868))) (node (node (node (lf 1543577607) (lf 139650191573046) (lf 1543577607) (lf 1543577607)) (lf 135802505322663) (lf 57731139051561) (lf 3408241)) (node (node (lf 14161207443) (lf 1130538755527983112) (lf 14161207443) (lf 14161207443)) (lf 116561924391044) (lf 132507192058031) (lf 14362001475)) (node (node (lf 56628540203047) (lf 138005084799056) (lf 56628540203047) (lf 56628540203047)) (lf 14430150867) (lf 13798700558169410289718) (lf 17046683676)) (node (node (lf 26941189349415) (lf 90165322580004) (lf 26941189349415) (lf 26941189349415)) (lf 17114587351) (lf 3391773) (lf 138550008840236))) (node (node (node (lf 13355835527) (lf 16107044928) (lf 13355835527) (lf 13355835527)) (lf 516139) (lf 1925227) (lf 3391869)) (node (node (lf 5838921751) (lf 1130494775867523092) (lf 5838921751) (lf 5838921751)) (lf 57729796874311) (lf 62129856716849) (lf 783720896249823260)) (node (node (lf 8486322021408760414342) (lf 1130538762238869612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1761367) (lf 2056435) (lf 100066832859176)) (node (node (lf 1071961176664260774) (lf 8560262117887677497380) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1876131) (lf 3178801) (lf 116559910174766))) (node (node (node (lf 909820592747806859) (lf 9372026965513663807564) (lf 909820592747806859) (lf 909820592747806859)) (lf 4362575901) (lf 68726792233005) (lf 1080956277062172707)) (node (node (lf 1261056275651919880) (lf 1130538756467507222) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 15638012041) (lf 140753663525096) (lf 1144009971319816220)) (node (node (lf 128104447402149) (lf 738668407435853838) (lf 128104447402149) (lf 128104447402149)) (lf 9076798001593970114710) (lf 141304358953199) (lf 9298239969427482083368)) (node (node (lf 11216124835161333661736) (lf 9076861042636729712710) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1908965) (lf 3293511) (lf 1080962874132135988))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298077846437966217268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 1153055659521900632) (lf 16308936883) (lf 16308936883)) (lf 2007269) (lf 3162451)) (node (node (lf 42333143932933) (lf 117661971955796) (lf 42333143932933) (lf 42333143932933)) (lf 4094009373) (lf 139104127639757) (lf 11543085091)) (node (node (lf 1564823) (lf 1130512369261789222) (lf 1564823) (lf 1564823)) (lf 13758980235) (lf 7986896979) (lf 1144013269854748700)) (node (node (lf 1044928033423917192) (lf 8707601871202370748430) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510288981) (lf 9445881521099733975230) (lf 6641611587432091074604))) (node (node (node (lf 10000343173) (lf 8855337975369133785142) (lf 10000343173) (lf 10000343173)) (lf 1098977826827436180) (lf 15638257863) (lf 3195235)) (node (node (lf 11745222791) (lf 139654083887216) (lf 11745222791) (lf 11745222791)) (lf 17114325167) (lf 8523751535) (lf 112161125400640)) (node (node (lf 99517413531813) (lf 138001997496390) (lf 99517413531813) (lf 99517413531813)) (lf 12322920488879407054918) (lf 139104664330421) (lf 1144030862041055260)) (node (node (lf 90673421238059478307651596) (lf 82468741185558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 2056403) (lf 3383707) (lf 11543248940))) (node (node (node (lf 4764852231) (lf 1135019264605519936) (lf 4764852231) (lf 4764852231)) (lf 1107986125593821334) (lf 13282160193960214593576) (lf 3228021)) (node (node (lf 3557007381) (lf 1130534357749841932) (lf 3557007381) (lf 3557007381)) (lf 5839069255) (lf 9372026984762366017710) (lf 16912449603)) (node (node (lf 88859811120682653817520134) (lf 1130534362850115672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1089988771796639890) (lf 140204310192311) (lf 6715398561528040243240)) (node (node (lf 34637904994319) (lf 8560181053094384680996) (lf 34637904994319) (lf 34637904994319)) (lf 193520556818520) (lf 3227941) (lf 819750793988456494))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 1548467) (lf 16040943787) (lf 3383707)) (node (node (lf 14429905047) (lf 1130534358286712852) (lf 14429905047) (lf 14429905047)) (lf 57730333810761) (lf 13577312605488510795824) (lf 1080958476085461020)) (node (node (lf 57727649128487) (lf 140746615554056) (lf 57727649128487) (lf 57727649128487)) (lf 65426781003799) (lf 141304224719085) (lf 109962437656616)) (node (node (lf 35737416622125) (lf 1153040263003439142) (lf 35737416622125) (lf 35737416622125)) (lf 1925283) (lf 3359035) (lf 131953073193006)))) (node (node (node (node (lf 1138823) (lf 117659824472116) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 9076897092324469669996) (lf 1482805) (lf 1482805)) (lf 7449944167) (lf 3539285)) (node (node (lf 11610988683) (lf 9372026969911710318676) (lf 11610988683) (lf 11610988683)) (lf 16980091061) (lf 132507057823949) (lf 95668450885678)) (node (node (lf 303139) (lf 1130533259983028262) (lf 303139) (lf 303139)) (lf 12249124497688531386380) (lf 16577880243) (lf 1144014369366392860)) (node (node (lf 3154485291) (lf 972855590743572494) (lf 3154485291) (lf 3154485291)) (lf 119311374647496) (lf 141304291885296) (lf 95669054717996))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 7986470967) (lf 16040911015) (lf 3211625)) (node (node (lf 9597722761) (lf 1130512367248523272) (lf 9597722761) (lf 9597722761)) (lf 614467) (lf 7449960495) (lf 548928)) (node (node (lf 99517413499013) (lf 1130534361642156102) (lf 99517413499013) (lf 99517413499013)) (lf 7583965261) (lf 1103514964915290292) (lf 1135024762163740700)) (node (node (lf 846771849111306380) (lf 1153040261929697302) (lf 846771849111306380) (lf 846771849111306380)) (lf 16980353237) (lf 3326217) (lf 116559775957036))) (node (node (node (lf 79187223900077411688054791) (lf 1135023662652096576) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4362526761) (lf 132506789388489) (lf 3252619)) (node (node (lf 117110136283269) (lf 137998239137806) (lf 117110136283269) (lf 117110136283269)) (lf 126458200129735) (lf 1144045712696983726) (lf 819747494782369820)) (node (node (lf 127005338443943) (lf 140754334449752) (lf 127005338443943) (lf 127005338443943)) (lf 119311307530389) (lf 1112522164304265398) (lf 8855220874082240544808)) (node (node (lf 61026049777679) (lf 972867685371740196) (lf 61026049777679) (lf 61026049777679)) (lf 827459) (lf 3260711) (lf 9297978763947629002798))) (node (node (node (lf 13490004101) (lf 139651399532616) (lf 13490004101) (lf 13490004101)) (lf 1564843) (lf 68726792478797) (lf 95668450738204)) (node (node (lf 188425) (lf 137998776008726) (lf 188425) (lf 188425)) (lf 15638012103) (lf 141303419363565) (lf 810743593928343580)) (node (node (lf 3288670245) (lf 738667310071709708) (lf 3288670245) (lf 3288670245)) (lf 135804250415255) (lf 9445872513900345000124) (lf 8855392010868080934952)) (node (node (lf 62126769446959) (lf 1071975465952673840) (lf 62126769446959) (lf 62126769446959)) (lf 7315726437) (lf 3408193) (lf 7822239241346715402292)))) (node (node (node (node (lf 729663413244969092) (lf 131953475846196) (lf 729663413244969092) (lf 729663413244969092)) (lf 7852171285) (lf 7986864231) (lf 3375457)) (node (node (lf 13758734477) (lf 131955757547606) (lf 13758734477) (lf 13758734477)) (lf 4362592303) (lf 132507057627309) (lf 1135002774548742190)) (node (node (lf 1351843) (lf 138001997414448) (lf 1351843) (lf 1351843)) (lf 14832738445) (lf 68727329415221) (lf 524316)) (node (node (lf 11745452171) (lf 7305649324896429572116) (lf 11745452171) (lf 11745452171)) (lf 12765696389844098957338) (lf 3162371) (lf 8855247897879028072492))) (node (node (node (lf 1351813) (lf 12214599734) (lf 1351813) (lf 1351813)) (lf 65424633159703) (lf 9076870068535266164902) (lf 3195245)) (node (node (lf 9530605704) (lf 1130533257969762312) (lf 9530605704) (lf 9530605704)) (lf 15369674957) (lf 140203907735787) (lf 13422362691)) (node (node (lf 8412526040113556504708) (lf 138003205521488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839167571) (lf 69826975162455) (lf 1135039055815114780)) (node (node (lf 8707709974640019669132) (lf 8781397866791225835556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8523620447) (lf 3244303) (lf 11543511084))) (node (node (node (lf 13355786375) (lf 1135024762163740736) (lf 13355786375) (lf 13355786375)) (lf 532533) (lf 1049465172316979368) (lf 3187075)) (node (node (lf 954862087049461892) (lf 1130534357884059662) (lf 954862087049461892) (lf 954862087049461892)) (lf 126458200121478) (lf 62129856946225) (lf 1080956277062172700)) (node (node (lf 100617059360903) (lf 1130534364192292972) (lf 100617059360903) (lf 100617059360903)) (lf 14564368533) (lf 1040507) (lf 9297969753449839362088)) (node (node (lf 131403384971431) (lf 1098968476817162276) (lf 131403384971431) (lf 131403384971431)) (lf 1892581) (lf 3391789) (lf 109962840309806))) (node (node (node (lf 1006739467) (lf 13690994764) (lf 1006739467) (lf 1006739467)) (lf 2056363) (lf 68727060930605) (lf 548892)) (node (node (lf 5972860937) (lf 1130531059885998102) (lf 5972860937) (lf 5972860937)) (lf 128106595147913) (lf 132507124990184) (lf 1080959575597105180)) (node (node (lf 57727649128457) (lf 6051198666989325418510) (lf 57727649128457) (lf 57727649128457)) (lf 9076798002144061571270) (lf 14093884496544902529118) (lf 9298122875837170237480)) (node (node (lf 91882494649641645491191848) (lf 140753863868464) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 7852564517) (lf 3547567) (lf 9297978767246163886132)))) (node (node (node (node (lf 2483101701) (lf 963870381587300406) (lf 2483101701) (lf 2483101701)) (lf 134702322458773) (lf 7986798631) (lf 3490145)) (node (node (lf 1215997189164187654) (lf 16107044960) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 12819292335) (lf 9298240007368016167116) (lf 963869282075574307)) (node (node (lf 1351717) (lf 138004547862576) (lf 1351717) (lf 1351717)) (lf 7449747527) (lf 139104664576181) (lf 13690830876)) (node (node (lf 26941055082509) (lf 7305649325995941199894) (lf 26941055082509) (lf 26941055082509)) (lf 2056413) (lf 3482023) (lf 100067101294636))) (node (node (node (lf 2617319431) (lf 918844280247222336) (lf 2617319431) (lf 2617319431)) (lf 135801968320663) (lf 13282160193960349040680) (lf 3457393)) (node (node (lf 945853788350218387) (lf 1130494775330652172) (lf 945853788350218387) (lf 945853788350218387)) (lf 125358017413252) (lf 140203907735727) (lf 1335392)) (node (node (lf 56628003266567) (lf 138005219033168) (lf 56628003266567) (lf 56628003266567)) (lf 16309199059) (lf 140204310421719) (lf 1144052852273938460)) (node (node (lf 26941189349391) (lf 972867685371478052) (lf 26941189349391) (lf 26941189349391)) (lf 1827031) (lf 3473693) (lf 139649520484396))) (node (node (node (lf 11208417415) (lf 1135039055815114816) (lf 11208417415) (lf 11208417415)) (lf 516123) (lf 7449976939) (lf 3416479)) (node (node (lf 12282159251) (lf 137998641790996) (lf 12282159251) (lf 12282159251)) (lf 44535120453641) (lf 62129722695761) (lf 94562295316508)) (node (node (lf 8486322024707295297670) (lf 1130538762373087342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426915254343) (lf 2056427) (lf 11274813480)) (node (node (lf 1071952929991475342) (lf 9076861023945032040484) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1925351) (lf 3211569) (lf 117659421818926))) (node (node (node (lf 1155085) (lf 138552156323916) (lf 1155085) (lf 1155085)) (lf 8389140541) (lf 110016382146554406048989228) (lf 1080956280485314600)) (node (node (lf 237595) (lf 90165322481691) (lf 237595) (lf 237595)) (lf 128107668906121) (lf 1990771) (lf 819754091852234780)) (node (node (lf 128104447402121) (lf 7305649321597894688782) (lf 128104447402121) (lf 128104447402121)) (lf 1777753) (lf 141304358953183) (lf 9372026945722454507560)) (node (node (lf 3691421747) (lf 140751984590928) (lf 3691421747) (lf 3691421747)) (lf 15638241445) (lf 3342663) (lf 12080119860))))))
set_option maxRecDepth 524288 in
private def p18339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108402684b580ee2b0a257c9b5016626f44c0816303861d6c3a48635053e09cc0ed445d954617221e8c42902fe0bf455b43cf8462051a18cc31905850c5e573831705e70444257422b884e0bcc115438f855a08dc5678351062f2b842fe423d862e0c4c1d540f786de03a2075c9d101d62a6c25a80f6847708ec11e827881ef0f441e689c300820e3c2148423084a26d44ea80f708ba01a42d686150ba218ec0a2438f95ae0e3c1f684fe871f299c4e189d307ea275c1e783cd15ae010422e82f906aa01a42d785eb0bfe0b2c1ae838e81d72a6c07546538bd6194a313c6590c4e0f520aec11902b92bd632b864c956f0ff422b4a9b82e626f2075c9d1096a03aa257c41f156d03ae07589d1153612bc4da4aef88c21322257c9c3095e117456b4ae986ba08b407444af8842044402082ad00d216ac2d785ad0cb217ac30a86270bfe17441a88145046606ec2574a9b95ae274421480eb07f213fe5768a9a895f27642128ae907ca13fc1ea84af13aa13b42644aed89e6276a075c9d1096a03aa31dc1c5137915d60cc8278896b2b5c21382f305a503ae4e989d1138603ac56b4419806a2bb21a8c1110842051a075c04108ba01a42d785eb0bfe0ab407589d9083a0b2c1ae80f51332057e1ab838c81d7010422e80690b5e17ac31d80eb136a2b8c2148119047e0dbc0af854d037615d44de89db0afa275422f84d7083212d2075c04108ba01a4075835088bb006400e8af486a327642108111055a240c2d585af0b5a19642f586150c4e17fc2e882cb028e051429a81bb07aa117422f89d50846132426784f105520f042c340eb884204440208aef134203ac2d683510c2a08b42e8814681d701a4075801915eb26641ab83fd15db0be41604351884a108408885ad06a2185457689bc95df1084088804115de08b40a385c90cae16a403480f500322bce4cc8af186ae034a577c36f01ea03a405c899895db17440a281c513aa13c44ed4aeb83860512574c2ad022210840a382cb045a0d742a743518842044415685ab0b5e16b432c85eb0c2a189c2ff85d1059605141ae81bb15d2153a07bc9c3084204444e7804113b22b9c2fe85f90c2a195c2e885a9028e01a4116823701ee00644d089990172034c074810906a20dda574c3e509fe13241ea845f13a900b601680d295cf0ab420e835f05952b960308ae381de2682570c6150ba12b7e1f7844295bb10ac2a983e5099d2b6e0e2814495b3159c25083e50a552b5e07d89ce953f0bc454f4ad580c6296a569c33d06f5101e284840707d52b46203835515412b3e20e836905952b3630a85ac9597014c03942498862015c16a4247848e09b41244ac987f6115a54ac10f15292b1e0dd84ca958b0444119816b028e2a942224ac38222070c0a285cd813e16de2e6864f0b6d08ae1b682d4844f08ac13382269493018c5244ac1873e0e64151858684ab095412c87fe8bb319042ec4abf8826110a0eac18f03a918d614f82408aa317ac31a454d8a9a0f842a84abd8866057a55dc33f0a2117ee2fd86458cb2191255cc11b0326005a55bc233028d2ad6156804d0595192631c86489567080c13c4ab1823210bc1f54aaf899a16a2556c6311557193c2f04aa988822a9e0a28aa5899a18b2551c6570bb9195617482dd115d183632a860c8c7b155431e4aa185f62a7e01582c0953b0fac2ae850d07552a6e17c84528cbb108c22a459d8cba167454cc619078d2a5e32b85f88247043c091450b8aba142c1d54a9584260fcc01181249527149c2b740d38172034a548c3c105521622544ca89078d2a3e2ad83bd0a8e161a537c29714dd1476291851d07d52a36144847d0ac92a2e1e48a898556187c31085f2950f118406c4571876215c206cc5590ade15c4284840107d5035606a800b01b12a060308a80950b0f242bd8a83943e185a2dcc6550b712a061ba843105ad29fe153858a94fb136c207844494f70fcc0914a798546161253bc20b04f129d61d6831a94e7080c1214a71806a035a537c27f055529b605c80e88b17156c2c54a6b822e00dc00b4a69867a0eaa533c2ef14bd299646b83aa94c7102c01b82be8b8b19642e24a618a12153a52fc42705a515862aa856094bb156c0af842f0866162a52dc43505a52966219815c94af04640af46058c0a199c30b4a55832207822d3c3b50652169c3024a53948a0f22528c43505ad293e0c88495036916ce32785b2949b199c3024a4b8ab215c2524c43502b9291e2de86188baf197c2eb45a78b4e185c1e44a45944218622c2c55b0b09290e23084a0948310ac262445b8322077222cc45907ae116a51fc3e107ca131251ec3d707b2131251dc5a10cc528e603f846b146518fe273859f8b3e18fa514c287145128de2ab83bb094e15da51ac11b023a09e2519c191036928662ab84a7143128c62ac8291093a15ca2b1c5550ac528be2f785bd8cbe16f2516c127051a06ba515c0c10a260d6a514c4770ac9289e1018a2583220a3413c4a2381fe0402312ca210bdd17d620382c0899b195c2e444cb89960f7c26645a38b4617d22ccc5990c4a0f522edc6670bb518f627385650c7a288632f865c943f199c3324a1d80fe06d250dc28d0361286614c83bb0af6285e15586650cce17b22d0c5a10b81285619983b50791284e07f827d020113a60f784ab09d12846199832d10f1) (ReplayFast.packedGroup 6 0x12d22b7c6150bf915b6320860289ff197c27f456b8cbe18021cbc667072d013e333804e8a7718e4328433b8cae0cea100c6570401001e32b800687ab18ac1ea45118c520f521cbc611072d13fe30983968677181c19d44e18c120cea131c5e904c508062f18200809f169402740078b2e001a25ac59b000d0d46026835088ff157455d44698ab215c20b8c17115290f4e2ae85108337046c0cd43738ab6160a1b8c55b0b0d0c4e2ad858882b704640ad4137822e04da09ac117026904ce08b8132857b157c23442498ab215ba117c5590ad908362ac856a83fb047410641c78ab215ca0dcc28b0ac506ce02f860a81d710c4075415f85462a3a07bc55b152102361d88a308063011c026897a804b09cc1378242800300944e18001008e057a012c965004a0bc40464025804a0bc44b24025936a25940188053004a0b44169837106e60f5c21689d515da03dc0afcae51301051e050801681ef259401284150222240c02281cf028a172432b85dd00562a7c15f83ad075626f4189831109b612d40fc4043882a044452c8146806325944d080f700aa00c405989810086296c0004031934203cc4e7896505b20bd4018804b138504060d98269037103de4d089b5009203dc16c8965136a01240008057004a10e40768999030a192a07bc0310c76273a046c435156e2592018c9650002009457d800313b2104404689d5006226d44de80d782ce2aa2046c2f500ae01ae21682d280630bd402b8a5a80070bd41b582488003000c4e785ff12ca000401289bd02ce01ac4d080531386104c00189cf05c22a9c4ea802701722ba432b862d0886111456f8ae113b60fb426889d313ae159c23083590942035c01885f880d7000c27f402d853e289a001c9bd15f6000409c80251386104c4b28439030a000c16c802b15d62b5c4e989a1080603b403582c0800700044e1896501ee26640768ad71341000601682d912ca26d402a80251386104c17089cf137a00044cc80b3130203b44d08ad113ae085c1138afb12020e441c9881306ba0dbc1a483cb13b2185c28086670a36199432186570c9a14f429d83b5064a08bc2bd400192ca00ac039816115f6009448088ff01820d5c16082bd08060c2c4e984e1087e18bc31886590c9e02d405986370b6217942f0896f1302299c03b81a1038e06fc04681fd011611fc13e825704a2000c00083d3020208042e082630c4217a2016c9b515f225944cc80551386057c4e780f3134202e457985fd0c2a18cc4de80b912ca009c012841302ea2b8455f844515be275c1f684d113a60d644ed8ad9005a29c42fcc28d157206ba0afc9bd1332292401289c308260ab40ba8abf0c5a195c2fc82cb06ba057a11fc0b9047d2be64de80f9139e2bec012817515f12bee4b2802507e22b444eb4af9804a270c20982ad12ca2afc31686570bf20b2c1ae8af785f60e4218cc16b06312ba608882ad0b9217e40a38ae905952bce4b28055004a0b8420982ad05962b9c1ae89d9047f08fc0744aed82ce26f2575c025136a05ac4b2843909c2061421f8ad70c5a268432b85c90631299e01284e112ca299c0fc40f794922594012841302d6110c31686570b920c644d08053017203da524c96507da2922553c167022229f40e28aa695cb02cc4b24aa98222071426d8aa895af00ac17d8aca954b05ac1798a59954a110a305c119047e2962285c65f0c1502f628583ab017a0d1a1e7c111028d0c660888415079d00c60188318957b017c08c823f15790c660128413157e2b7c1f6831913a525964b280fb15ad2b6e0888ada95c710543ad4ad795ae273a570c3f1157d2b5e4b280ef134203d44cc8357006a034a54dc4610afa13124e8c2b3071916b631986150b5a01a22d7c06314a115462a885ae84570184115434f869e0eaa075c06106ea0b52012c0eb13a2109c01282d915362ade02b82d295470b641694a9b92ca03ac57280eb004a0b6452f89d0950b0edc542463b81e6268225ac4b512dd17ae01580728b6b195c2da43d188ba07e2075c9c30bd6274401289cf07fa0b64171896500560b041e889b5084201344de816301d60d644eb8a9b08a610944ec835f046618ea54dc9bd02c6044405989810386051422e8ab68bd717ac4e1464b804e01ca20cc3fd083117ae4e883fd1535174e2e9851b0bd6192a54dc3d1153625944da89bd02c610840268111004a0b644e88aa31302070c0a285c90cae177455b845308460c944ea40f7809a03da55bc4d113a22bb40fc89d314cf06845334aa3953602cc4b24a9b804a0b641c9835701ea26621e8c3d11536273a1e8c02513a20b8c1e88964953727441fe89d10852009416c845702fe259407a899908330d5c20c45e78cce179c131406b86ae2662012c02500d62742533c0b512dd29261ab8aa08eb704440b28aea895f14242a4406b8eb6014c4d084ff00aa014c17f806b136a268411884ae8eb7259456b800915c603d4579474987ca132217bc23106a103ae2ff89ce804b03ac4b289d1004a109c17b82d28ca70464524463b85e6140429e86530ba50c5e02683168bff03e44cc44ff81e6273a012c0eb12ca00944e844b58342274a012c9c3096a0bf4039802512de02cc4de898107a226d40b184fe896b05fc4da89bd02c212d207bc35105e608b407b89d8896b108402680b5016625bc25a898089ff)) (q (ReplayFast.packedGroup 6 0x2652115c41b15b5089e011896b01f603d450184191339085618282bc82ff080c122417181ea26720adcaaf0289048e01180ef12d502be011896b02e627ca011c63b015e27a40b88a0b05fe008c21084468047056c01140218042067c091415b8c7605fc4ef83f702b505fe0b88a0b13e602bc4f481630c76060410a89b1048e08c43ae402382e2282c4f980af13d2058c0bf89b1048e08c402485cb0b8a008c4ef81810eb9008e0b88a0b13e602bc4f481630c762b4420c8a0f133a085c011417f82e2282c4f980af13d2058c31d822b13fa013405989950c56172c2e2817e842b0bfc0148181159505fe0b88a0b13e602bc4f481630c762b4420c8ad7141e26740c0821713be008e01181248093012411883ce82e327cc05789e902c618ec20a817113fa015c17a861f042a10fc31684cd02fe01244d8836d0c29085631d83f102b505fe20a8145038a17e20b8c7630c762b4450783f1015e27a420a89f302c6193422140af8c760bec31d817f02f6277c057821502b72b4450740af82b6282c0bf817b13be0fcc02a8171015e26720b8c17f02f6277c4f9815b141605d41f9805502e2171431782271402139421f841305a5089e206842f087e136c506417f80aa17aa0adc22700aa18ec4f9895d05fe05fc0ad84290c96277c564899d02de283c10c8754844f18ec568820f00aa283c33389df044e0fdc33280af815e296c4fe40af80aa277c4f9816f0eb605fc50580af0ec70b7450040af957e18bc2e28125004225d405786508eb71994325466780aa00a40bd80730ccb0bec31d465f83f22ab41e64659805201ca32bc28d1465193631684cd0b6e1932320c6411401056e0c0802900aa056a328c99506422802326c0b3132918ee0598a010c7626c44ca80530c9a0c8419185f913f9193e31983cc8c9b0bc4320c32113f918ee0798a028c3f136c2fc42d385a627f2305c4e51401056e21483ff02ba056c09a802d0265181e20581348c07102c09945f980d62832223c9fd00ae297a1fcc41502da05121b0c49709ed07660ec842f14ad051e05c814686a707642fc434f854209120a0c353069d035610780d480630fe40188979028203cc4c1414185f60502018c14105fa0fe401884470366262c1b0897f02820bec4c1835f12fa26140ba877487f30fe417e81408bc70f1c27f861887f3178c1fc45f7840608820fdc25103f50fe6018805502820b6400083f9085e0b5c4e389bb0bee180c1e68631155601c405a815b12da06ec0fc81a113922734277877a8417082c23f45fd83320faa1fcca510c3d0d86018805514a100c61b0814100620bec4c1403186c225ec0008141088e0bc44bf803112fa0fe417e898487f30b641fc85fd02ce1084222862d131a10842668a97079e0514573822d0376262c2be8adc87f3139427184dd130a261c1fc89888c03058c18b45ff885617fa1b0c5e302820d8417889b286c300040a082f105fa0d822f4c385112d0d8616c836087f3108c1fc84ed08a90d862f489bb06c2271a2f0c2a304f113c621682d68633012418c444780e205021b0c5b709ca133422341418002050427885e100aa18044bc836100e6009c305436180aa17944bf804b02c205fc4c2897d082613941e6862d152e0d82300c0010282178430080550bca0c843034637819a02fa309c3f10885180602a85e50c6d17860a085e112f203cc300436186c20b2a2f0c001064205042f08613133e181e1c886068bc313c40a085e112f225ec4c2897d02ce18544bf81850ec60d861b086008c730d5c16045e18002185405a8321138e26cc4dd896d0bd2105403b85e08c6f0c844cf462b83860512305c0ed12ed13c61c884f08bc70c8400043fd80560ff415f44f18002178c27889830c260b6c4bf45e3800205042f1860b0642181e07989c48bc700ac02b85e30c0e01ca314c425095d18860f98a18888f18b41e6c447079a111230fc3230642272a2fac3590be9185602b82d08c27015c2f1461187820432305c9a305b6267a304c30700f9050601581408c030e444c145e9938e26cc0b389ba8b6f01140e18415028913c64c182e7130905061c880010bd2014c1688073016a05840bf85b7028200c419085fd12fa260c4bd84230842182407c8601017203a411683510ba215bc1658385131a13c4435460989a2138c4c383f908a5050616881408b6f00040a082db0642260a0a0c97f136626ec4b68045038601dc30480b901d208b404f85b7028117a60298073072217a402982d1030a182c11f86110642260c4c5835f10d118464e2886d070a21a2305c6090642260c07c89768c13271407c89968bd3014c16883910bd1181e0c285e50bd1180e4dd8175138d180619089768bff28fc2a445fd86420c7c4c445e98bd2271416e89dc8bf310bc0ad45f7937613944e345e985ce0b6c4e345e5886a0b522f1c42705a917860228ac28b93105456240d7882a035a2e1c415154d170620a8aa48b63046452e423f80be08fa2d2c03b15c5166e01f875a871f01341c74597855a2b3a17bc04d05ed043e0878a7a8b13155454645878ab22a4a092c10f0249040e07f8102829304440a4414182220502165c2ad059505160888144828704440a145798aae15e22bbc5570aed160e2aa8a288acb15542b2457b8aae15ea2b9c5f70b8515c6310861e89c3185427044b58c2a) (ReplayFast.packedGroup 6 0xa2c4cc49bb851626ea32ec17902ea22d20bcc8ad02f2247222ac65d08aa10942c549dd844209cc0d749db868e0eaa222c445029925a64d780ef12d1274e4e989d980a603a20a8c0e302a12676153899c93af0a94512496b892225aa4eac0e70489266651181b90182266201dc3c1055200ea4e9c205017208824e7c27f0ac527362a3858a939709643bc46e584fa09ec3724267892a099a241c483042925b6146896d044127260938100933b130c260899c938f125c08049c5854e130c0ee84331301016e2b382248077016c01d89809387124c23441cb8776072a4dec4bf01ed26ee2b28a3b081d15ce1cc8572936b157c0ca82788b6316c451149b38a260d4a0b8c12708d6144c0b845d9840a2892056c28b0bb2288a055c0ad015526c62a382448bb328ec0dc45bf8bb216fa41bc251106d16c651782aa84370a34139821b035d016e55e85b100b6184201dc03b0b62017c08649a384e609a42fe49a184e609a411140ab8156005a1e9c20707a5267e1118225006604ca4cec28d144a28d410383ea9333144c114497d8a8a25f24cbc305060e066a2feca350bfa09e24cac20704f10f6e1ed83d70a9d26364b68228931709e451a819507d5262602f85b0930f04c40804013802603a24c2c50d07d501ee03d819a930704bc080498187820aa42c5497f89860faa4bec54107d525ee0ca821492f3130410a4977854209e24bac12704ce08824b7c4750ac925b613981b68a2b1454313434f84060d3a4b5c28d026206440d844b9897212f41f545ad8aae2a12091c28702450a0e14e85ac818f0a0c0634353851a0d4a315c0450c55138615884e086770ac419d4201822a0802247c287091d05a614d8168881f0a2c081403d809a00f201ac035081d16de0b385b68b2f012c2cb4603806e180a1fec2fd07f9259619a83c886570a2c2de8a2114460cac0dc495d8192256e1458a228c6b052c31a4169877205a24acc3b7078d240e1d983c6920309bc13281b08af30f1c541857881ab0a7c06a42ef87820aa41b8426784e6099c09381b080f307740f0807905dd05c61468171044523fe146812702e20d4a436c497036921ae24e84688c230aa4308431586220c541d54859880219023b1c05314d9127e04b849e8eb702d40c1474994a615920d5c02f080a06ac099466788561322332c28b0ac90f460e283d10455171e1bd8614848f091c2e3466185e2008a328c0b303b5035e02680d68c9f13bc2158a9a8c9b0104165464188c22ac231dc4390311161e1d7828f0b0d123e0448102861f120c24783ea82470cb4044810302460c3a31cc0e101ca005a30fc3b70aae03fc27f460f832e0782306c48d09020faa305c51f0a4a0faa297c3b3076e21621f0c3e107ae14ba2fcca47079117d61548592869b052c0ef414d866e0e0c1a640a784d209940a680a683c70ef41b841df83c609bc0ef4227844e16222f5c29f029600940ee45d58baa19822f2c40502650cae060832a861f0c0c18745d58c1a0d3225ac4b507a9172e248848507d5171614c857887f30eec1fc4285850a14642b145ab812616aa2d6c4a90af516ae04780168b4b049c0c1459b840608922b9c3a1063505460a882408adb18942b2430d86060c3206cc42b01b1154650f857a814f029c0ed44458ae6183a1fcc4a70af50fce145846b0ac90d4e09382228657144c11242ff86060caa177c05b002d0a0624a8a4a844f198c2b883c283ff125c0ecc0970369073621882ce839712cc2bd40c7818e288a0b8c273036105a629c8578824b02a40f041238ada16fa087c431156d03c618483aa81ab052c0ed406b80c20b4201ec421028900ee02d81d88047017403540198246041400c401f80b60d4a00cc171003227a4011896b132a00ec4ac895b007a03542f58a030832282c07889df003e043c17f8068821f0fcc00f8415007616ac2d485c5099a043c09285a507f20f3c0ff8281039607342f385d5034d03c60b880350bd6280c4ca840b081e190206ac01913d2008c0b4896a807b05c401a801913d22654011896b01e2282c0b6841505de17d450783f101aa280c175803d0aa2110a06ac0f1141605c401a82ef0bea283c1f8801913d21054011896b02da26541ab82c10816277c06a85cb044d0356011896b0036171406a812485df0b64177441b87c21d22177c01913d2008c4b5899501e2282c20a816d007a16a426682278b3627ca078c9950c8205c417784191406008c4b58a5f00c203c44d84171804605c44b5421f805e04ca031c40b0b59006600c8227141500e60198409043e04d200cc65113fa008c4b5899513e600ec01c842f00c62a8c011896b02ee00640348acd0c66182c1e64019804625ac00c801f003a277c4ce840b0bf2103e17686388587102c01b82c287b301a4169cacd0c9d091e55581f88247048c4d840af87ca0f64297403d803600ec0344039844e282c50682d300722b34319841b141a089c505840f015e111201cc03d1362008c4b58247007200fc02089e913fa17942fcc5eb140517961b682ed0bc917ae01180fb12d5091e20d802312d6091c4ba801b015e01a201ec41b004625ac1238975003602bc01e8069083628341138a0b081e02bc56686331402136422245ad806e0b02223c01b0b59106e1138a0b004625ac17fc2e914010b4e26d89f2848f283450083230162))) (q (q (ReplayFast.packedGroup 6 0x10ac32884ce82772c84318409f82f61d8c46e890702c205141c789630c5e191454b891515ce242c038806315a20d2448983f10a02085c28d407582f6011c0b08145071e16d4014827104ea045c2038243165201d446e82f100d60db407c890a80eb10b448887630c7201d405088cd0392027a023c13b008e01c4075404782c205ec0a2838f099a011c059856e808f05ec48380470c6302cc466413b82c205ec0a2838f099a04ec059856f120e011c466456f8b6e013446841fb92120134493413b816615bc0b0817b028a0e3c4b186311556133413b827103b604ec0fd85b7046623620fdc90902c213940fd413b8276157c2ad88cd039224442e8c42d099d15be038817b04ea09c41218828871f13341388275120a10541c78243124a08cc17983510286011448b88cf0ab60bc4330882b096624821c7c4cd152e0e3c48b840788622ca21c7c55b007a0d4455a81bb045a0d7456e8921064a02cc467414582f606040b081170c5a051448e8905071e249420a86131246157c1e684070856248426c8918871f10543098923079a2ca4568891b12320c5c26c8917085a24820a2c62d02f606040b08963121a2c9c4958145071e23dc08288d5064224e20a2c18102f605843168963121a2c9c4958421009a255459581450ba215bc55a835d165e10ac5964b2f92a60c7c49c4b2d8aba156c2a44b2b830225540bd890d0abe156c0dd81c512a610ac2674b298abe157408b840b07d52c9e0c0817b164724342af8277075215741d18271073e09d408b840b05e22a741f58955048610b411981dd12a607143e449638abe157408b896308160fac2168b2292c7258c5914b258826105448349638abe157408b840b07d610342158963079a1394484496392c60f34272893f062e249a4b1cb25009a184c4b18937129213942e4496395a2258c2e484e512792c96494861315a224c2591ca7d127613941e64b21899a16dc4888325120d2c7e19a84750e91061e211842f030d08e61398238963b12a42d64b1b892e13e2512c28908ee1d224cec55b133927be14f89ee8c970a3451289b50991014e029864a88bb13741e841f7809a0714115845d03ed2c6611684cd06a12c5e01f816500d12ad62108ab4962b06ec01e4afb8b7a256a4f2c3b713ca17124c6c097020125e61468127131917560f98a5089cf09fc0f984770ada2942090c4e70b3e1872000c6030242000210ac4870429148e24c8523038d146614285190ba9154613e8afa839706644bc4147853a072a03cca6900f1016602c8146839f0edc2a883c68387070c0e789e09627282c5094afb850e2bea588c5bd12b92c3e1aa8224961b28ec2c44b0b8b7a103c03f828d036a09cc1954a1d8656103c1398a1c961310d41f54b07871221ba1adc3a5073a0d6a582c28f038d27964f2866a8aa3154430b4b03876e1712580c03f0b912bfe1db829915152bf6103847e95db045c576465d853216b20bcc65d02f12bee14587a8840b002c10280cd14cd18de1a0863695c3081c5704af9892a29c232ec1730cb92bce13e810295db046c0d844b584fe12d2575c27d04f61ba2393c3870e4d27f614689fc95d30a3c30581c68af30edc2bc4ae584661d7256bc11715ad2b8e04a80168c6f081431b4ae18a4211fa56fc385071221a256dc521133d262e146898a95b321143d3848f0e2d2b5e08c818295a716f424746eb84fa09ec13f86ea93df25f42c545e18ab6080c2f0438187022152433c3870712219a4f2c5710791070e0e481c313c9073e0e789ee8c4b09fc31289ce959f0e1c426438187022132443c385070e221a565c3b31511004e1c28854801f003c0094a2f891e28bc5284a538552294a564c3af0a3a092255cc28b0b7a2884207856500fe2ae2562c14b004a03524c2c9850755294e2ad8a3514a52b0e1df8ad2957f073c4f14aa99552204a55ec27f0ac92a762188a9c90d70a444354abb852209e206cc2a90ab628d4525848901b12ae62358100956f052c14f845a955f045c08c8184955b04a404c81009553095c42d49cd85462732213c42707d528361508a0c83af052c06a81df04e6075a553c0d504e618d20fec341067e07f211cc23903b52a961048278826b00bc1ff813494730a2c2de8a21081e28e42b24aa3806e181a54dc6630b42031a54ac58d13792a4e14c83f8834b09ec0d2497f898225fa548c0e30c212a3e1478a29038d2a360698a66950b0a3c30582250066088a53dc027030529c61478527075e071a1f2c83710b50f7e1f283df0a9d100620084a083af15f40eb4a6d82960612534c11b02320772533c221146204ca52fc405094129760a781de8aeb157c2ba41d783ae090a52dc0e301be005a52cc05f03b526562ae899482bb07840ed842f02b9295e1d68a6894a70ec4234848701b126c615480e71361294613d82aa843f28c410f82209493265c18d4a318442102411240bd821202f20a8c2a102a125de1018976831b088c13c811f031a0692514c223080a267a513c99704f116fe1d88493038d069e2df81a69433039c4ef44b585320aaa09ec13d027612d2507c3bf0219189631282aa93ab080c4ea4a0d877e039c0864a0b8b4219aa241c4b70905280e13e8a018192288a4fec273043a06c206cc2ef01b203da4e5c9cb10b527ce1468525093608ba4f4c5130445277e10182409333) (ReplayFast.packedGroup 6 0x2344191892e82ef09c413b81db0ab6132c0bb88d302f70c7c46b41778ab6132c1928321127505b616c823080970b64025809f046904de0e2874e813f000c09b404b8096022e01e8117081608ac48680030c0624740b2809e800b146c32186470b3216cc002808a80970b6417482eb009605ec0bb816d022e102c115890482f7045c2058b29045610b4484893b165210340bd843f09b624620bdc03f0c5a1334162817a80970b642af83a907460e7c08b83ed087a08ac54e8909000609c413a806300960d541218ae5129108d601e82d9000622d43018a63046a10f41f7843b116e125c3bd4235822e102c11588ab165210b445c83a3073e157c1d48a9d117a00f445a88b105b2018c1a48b29081a000c551820f05ce136445983551176140428d86450c5e10fc0b388ac803b22e4455827704e207744568167003908c60018658845b136c0b3804507a104de02b8658807b045c1ff8136803b07143a340038006007401e8117006e102c11580ef11e203ec07a892915e22382115c55f0aba2c22001c01d007a000c45784351651007601e8003003a157c2ae840b156222e418f88b0842f0d5c587417d85be24e200ec03d02fa00742af855d08162ac4597401d807a05842af855d05ca102c558801d03130f340aa891914fa24ea0aac4e509b2248200ec03d165210cc0aa81530abe15742058ab102c20b94209862d152e19341ae8633159a007418f832101de235c08288f8803b0104034801d031203a405c88e2831323cc2cb893e83031394458417b923216dc115893b124e008c46941438b522a5c55a835d0a99043e26b83d0813f2ca42168953033a00fc48e83d109ba24e201ec0030312027c13882751652112c212844d0846090c01e882904a2210201ec27504e2090c08b83ff026e00f4023c047126500f616f803d1281027e0878003116a2ca445588ad04ee09c413a84250846090c45e81dd013e22e209bc55f0aba109a03ac40b0aba156403a40499652102c2af83a907460e7c08b8a9d085a01244af84d300310126594842d026e255c48883ef007e17041758049006a03d4473413789a603ec4a2803501ea2392087c0030c7503ae587806280eb0d54295406b807e1702024c929128e10b4594404784ee09c40ee8917120e027c497403d8ab2156c2c7400382c205ec01e82d9008e01ac03a810f000609d413882410746156c1d383790a99000e16c80031652018c1ab8049028623c2024c00306ae2b4416e804b0856012446f80ed11dd012659285590ab603ac266862d087e13442c7804881d703ac47680ed11b903ae02682f711de08ac47c407580d6011c01e82d902f6058403a80eb07460e9c1be806315a20d241ab813711fa03b4475413784d609d4112827104822c9409b88ed120e2374489823506d2085c3f84137846604dc47d88db11e20fc410b85010ba60d4209bc3190b9e14ec09b8369028703b447041378466156407688350fe214f428b88e881d70e8c1d3837d04ea09c412081431252241c478893304620d8c419407580d600f416c83a3074e171c0358057005209dc1d48275074e045c05a80b300fa005c05f8035881600d2035c03d05b201d4075836d00d503ae13a827102f600f416c807501d6090c13b8b29085a077409b890b1236252404f8946826f05ec03a8b29085a00f416c80eb008e0b9c09b41458f721f9c0f3885c826f09dc13881dd04ea090c49f8919121224ec04fc233038a1f3203ac047007a05ec0b0809f05b201d4031836f06ae2c9416c802904ee09ac13a840b00c60afc5688349044a04dc0ff814505ba24fc02581fb1212238c49e82330a020f3c10b85d2828b09ac13a822504e2090c48b89071266238449889270466085c27287f280eb01d404fc09f02870b8416e8936813f24a4173892680eb0b641c8404b87e224f2024c4db12c1011e0c08047125624e4059832111a9011e0c0817b0abe09dc138855b0166076c2e8893911aa0c8c4a9403d8302011c01e8049125500f6023818102c20514266817b121a247454b855b009a108401e8351156a08ac31581bb045a027c1ae8add12a501260c0817b008e2c8c48e4047828a2a5c266817b02c209c413a838f008e090402584150b6e01d4024855d0746156c1d388cb00a2050c47e840711e20de40268553045610ac47c414391ea0e8c1d3853104660c5c1bd814311e2071427888f880eb16dc20a807511960b2c47e823306a2050c47881c505ea008c47c42cb8ab6000c478804d007a2ad411581bb06ba2b7447c4075882a0122025c17b04ea09c40238241028a2a5c2ae855b11da01d459289070096165c165891506ba154c2158911063e242203ac04702f623b413a8271048205840a2838f15ea09dc16a8431085a24540ee8911046a01d417a87c9039218c216ac41100ae157c2ae811707d6102448982f3122a08d4280853d06ba0d8c16a82f512151046208891505e7000c03ac0f31215011e023840d1651011e0b0817b028a0e3c266855d0ab6011c03a85b7079e08b404f82f308620dd42a942f3952e0584266822b079e08b42db83a90aba0e8c1cf855b074e0bcc2a9842b01662992179c35d059604ee05988d0813f05840a284cd05e602cc46c4075808e05840bd8145071e2a5c138827500ea241c165835d027615bc121809e8adf157c13b82710ab6)) (q (ReplayFast.packedGroup 6 0x8b448b40419652000c01983a3074e010402487750ece0b341bb40498082006400e8b2900660e8c1d38049086a0ddc43482b310ea0cb444a404982ea08c2020c01d165201340248041009a05f400e4049885a0122026c019000600cc3b382b30ed20cb43bc404186ba010400d82f10c290106028801a8033007421c801b0006180c0ce8b29081600cc2af855d0746156c1d38a9f05862a8400c8ab1086605541b0837700b21dfc3b98041009a12cc32f40598816006400e855f0aba2ac40be840b00362a7c028c31f064604ea026c92f12be0d7c4a3404982ea010648b892506be246a00cc2c3003a10e40018603003205541b0877b046205d400e40198816006c5508a9f003a2ca4019842b003224a448d890b1292139402640198746102c00d8a9f15420e9c594842b06ee0b0c00e806b0006180c01982710ab609d4121804109ca05d43bd87750eba1e0c24b85390031010648b8905021e249201fc50115ce17ec28d401d8036010417e891d05f6250c00e892b1652102c019855f0aba00fc4868ab10269010600d801d00d62ca40018603006e00cc138827514c60104496892b122e125c2118425085224bc4998243120e13741198826808309dc135807300a207fc11a817a807f058c18b831f12aa10ac4a9401d85e2027a00dc0411652102c001855f07520e8c138839f04ea045c00d88af007a08ac54e842d116a22ac12188bd0466007200dc0410006180c0ce8b29081600cc2af855d003610a421a8ab102f224ac48b892f02aa197c0e488d101de0414478401b8082000c301819d1652006c045892b122e241c2118173007e1174497401b808201ac594840d0066000c21c8179009206ac02c88c3122e241c00d84e502b600fc2e481c5126610ac49740599652000c301819d081600dc019855f07520e8c1cf8117153a10b40aa8069120a244432f81c9119a03bc07a88ed00b22372034c03f0b9224941e8895e8093000c301819d165224b448f890f085a012401f83d112ad01060998041165201a42af855d08162ac4214806b0066000c0bc8135063e255c0d588c7088e062209ac31f12a504ce2af855d08160b9c034cb29026601a4456818109ba22d421188b880d304cc268806b000601a427284dd026a0b7c1998778826b2ca420680330006156c2118951121a06ac462801b158e056a034c041026613440358b29000600cc2ad891f120a06ac460801b026e24740aa82cb00d216a42668b15099504ce5948133026a247409bc42305b504d60198b29026604d4020806b0006156c0a184230856254448689550356059409b80690b52133454b8351156a14e43c1414382ce01ac20580030c0600cc2af855d022e059418f895712a605b453184970ec904d645a8423042d04ce09a821708720b14594843700d6000c019855b00820b2c0b3814300d2006c0bb81ab0265050e2d48b19028505de18f88c682cf0c7c4884135887201ac5948003006610ac09a80410596059c48781ab026e0f620b3c43905960104594842b00d600cc0bb81670b9224920b3c03302ce2c5a0bbc4390066000c09b81ab0b9200620b3c03305a504de019801b05a904d6594842b006622ac45e804d809a1722035cb290816000c08b846b00d60b9409a88b509be04dc0bb88ae826f22b445a827704e208ac21688ab09ee22e40ee8167026d05de001860308d609dc13581b500662ca403582e5026a22d426f83ef115a10342ac855b058a0ba445582e302ce10ac22088bd0c5a025c0bb42e980d604d4205855f0aba0b9e5588216826b000c301846b04ee09ac09a42e58006180c235827704d606d40358b29007a108c171809707f905ee190817a85c722bc10bc31f1171043e0b5831680d711ac10b810f00d50b5646288bf16022322087cb29021e00f421684f6821f000c301827704d606d459482d50892043a16fc92102ca244216ac0030c0609dc13581b500ce0c04087c09714c501ae10b80670006180c0ce8b2900d6022c16f810f06020b52087c423084a10a417182e5021e0c7c48b42e5863e241a087c03f02ca043a171c3a3074e0ddc490892f12be251c488816505c30d7c3b942df89c6135448e8423124101ae10b806700062ca42058033022e10e426f83ef05aa0c04115842d087209dc138855b059607743bf874f096601aa16ac033000605e43b242cb80ce05e210bc2d5059627440018aa304d609d410b82c285bb0d5c11242db863e248216ac46b0006180c1d4839f05aa298a165c46b0006180c1d4839f05960b5604b831a8597298c1c582c280d710d4218891100d6257a0adc165007e056c58b42bf82ea246211ac55f04ee09c42ad84c5099610bc0ed423182d624120bec175124105de54b84cd055a04441a88ab50a6a14e42cc878508de1db20b6c77b08920faa09ac0b5036904ce18f8956809712b4253867d0a2a1dba023c04d0b8100ce16c8a6305b2018c0238177000600cc1ff8133012e05dc00182d902fa1162023c17705b2000c135827508b205f409a822502ee0b6400183ff08ae108c212842902da012c138827506aa090c023823111620b6c459423185be0b8c49b417d8006180c13b826b10d905de0bb816d009622d40be892a82ef012c0b6865511620b94493416d82da012c16c80030c06298c138827700a201540ed826b0ab607fc2658177124e) (ReplayFast.packedGroup 6 0x25f208dc00d0b95046600684b8822f003431c410b801a1832083c00d061d0346006860a816700342d5404b801a147200bc00d07d5005600b800d801a0964356400d82861a0405983e707c6046c1f4811d05ba012c00681af052207040d182a1020e042c263854b02f100360a1804b001a266c16c811713820f741f4852d04321a82006c00d002a0b64068404b80961a04059811b023a06bc2fa81c08097165434080b30232045c0c2818309e6012a10cc21913ed0b66340811b016628b408c81170eb5050e34080b3033a050a16ac477066618f20e3c28d0bc1002e1d881c68013002c00480e885970bac0634003853e06440ed8a55000603540d54247853e06440ed81570ab20a441238aa50b55091e1488559053e064453b824680070a34001426d84fa2a2201cc49d011a00e4080423984da08e215ec58d05790a1e1df828685270a9c165426b8762148a109c26f0425058e1358162827b122c4bd4111822204f213bc00d1509036614880d8842709dc4d14211877a29fc10a828083eb0ef4140837083b316344e141bd852212740ec41af85220bda0d6c097138d050e17d811b022e050c50d82f10d59050e16e82fb0236045c0a181ad04ca06bc0de80b503ea07bc0f58ad70cfd07d634881f515ae19ea0dec11b022e06bc03f846b092a19d44dd86c4835b046c08e81c1035a06f20e0c559157506f617c828d05e106b6235811b022e125433a81ad0d2e26ec332807f0cc606bc2d0828d05b21a820d6c4950d8a0a5c33a827d01fe11ac08c81170aaa199432d86630b420b8c4ad86a10422084c2f381bd038226e427789b6828711ac16e82fb05b601fc0a186b1137619ca0a1c1ad023604742ac82d5092a09e435386ab0526068c35482f302861aca16dc46b05f6046c08b81af05220a34358867305b61a6a17ec2a704f10bee059867904b21a1217cc3e707ba046c08b81af093e2bb217bc49515d90bd61db85f8846f09f42d841798232278c4d489f902f208dc34642f38d561a3c25486b285e3095c35042eb8b7a186413a42e985422862173c3bb0b890b8e146811d022e088c010822085bb046408d82a505b90b861db857a85b3031c33741c3870e0f1a0d1c55b055228d2059c0b315ae01c435a40b38d122b5c05980b5155e046408d811d05c61ab408381db0346090c17041a387c60f7416c84530232045c34981e705ca1afc1c489bf12e2263c0d181c309da27b2172c36f07210b8e08c811d05c60a8412042e38d5a0b8612886a285bf15ec26a83c885bb02a40ed42db9536199216ac49d05222bb2169c59314950af624082d306260e641d08a4b04d20af2169c26504de292c1ce82bc85a325f453c42358a8608d2166c32f05fd0b2e25f858a858b052c539421783c229a40554003840600b42ae8003042e058a161c29703ce28ba10ac19904290afe23e8270850f0d14070837a8503150c29f83ea84eb0e14481427184fe15b415541a183220682123c19114aa06860ed8a33034206ba11ac3bd06e508ce2de8a2112b628ac2b1423188562a1c525422d80ba0b42115ca090466279a113c54f0bc215220bac3b702e9085e42c822283f7064414f827883af16042a441c984e609a41104037806e180c32b8606838b024457141ab8eaa095c3af419f8702067a0d0c4050c81067e424838310a106260608a12826f0a641db8136830302a41528a54824b0a94092417d876e0a0a0bdc29d163905e64c88abf13e905de1438a0082eb16742b2416384ee058a0b9c0ff04c505b60548a0c82cf0a6c2d6416580d6031a090c1210795058e00181b082b717e42474155850e06840814143866a16b209dc27f12dd04de13f8a88826b0e14544413383de26a204fc2a7013d048e0f88a50821f2b4c30c40fb865a0f22079ca47140103ae52380c681af0a4424a822e815b0a44140409f897e0782045c28f044901d6196822680d7291c1e54069853215e202cc47d0245014654183c2809b0a8c0eb404b816a0402024c3bd075500ce019895a808f2c342474041944219942358b0a807f140c19d86430a3500f60f78a6e806b2c4430c403394761992010c513003b0304056401b88c211940f0401987ee067c123802080070e9c1d1855d0abe000c019860308162ca400c801b126e00741a482c3123200d449c8175007a10d45588433124e24ec1b0893f06ee136c170403d807a2a7c07d88b0807b24240ba892703f60c5c2e1893f085624ea01ac0191232006c49b8b29006600f42128429124e24fc3008908803b006400d893716520e8c1388275074e007449c803d084a10a41bb824301e603e447980fb11c61d8c458401d8032006c49b8003003a00e407c88e2803b0064594840d006624f400e82bf0c25007600c80331652000c551820f003624dc49e83f1003a24ec31786450a36140449f84310866249c48480d712310076216842f0856249c0fd803f127d006e00e8019003624e200ec003154609ac13a82f9083203aa00dc01900ea24f41f8843900322ca420680031546102c301803304d615642ad82750a26089401a8357124e0b0c55082ad02f22464221862f003624ec217842b1212011c49f401b8872129426d83610efa012c3bf401980062a8c13582750036006400e8ad105b900765948041086610ac218801d0036000c301819d016605ec4688907125e)))) (q (q (q (ReplayFast.packedGroup 6 0x161c3e140fd8dee2a4c37e40af876a03ec30c85bd062e101c1e885870599012602483b505520164057858d057a057c0fa40af8fb21c7c1fb887880cf0bbc29f854301ee0aa4148808f00ce03641d1822f03c60ebc23380af136a08740db4049876a03ec30c85bd01fa012420ac6f9091e1e3a024c0fd076a03ec30b8a4d071618642de82a9009216341e2c2bd03eb07d4246830d07d1012602c837f075e012453883e880930cf402484630806128a07ec3b501f6185c526838b00b20f1407e83e88813095c37740fd876a03ec30c856b0b7a03f437c8a030fb90f1602c83b501f6185c526838b00ce18642b585bd06fe03f41f4437f859a0bde128870c859b09f450183631119019e04782a90b1a0af421f80d7081207d202cc8450faa019c166871710c201643d342df8c3216f456c42cd876a0b3407d8617143e0b760a38862859b019c166808f05ba0dfc56782f710460c4c16f42dd80ce0b341da83c50c2e29341c583e9011e0c4c16e408f8552024c04780b106910c4e14683dd087e06d4097813103260654189438b877e273450684a508790b76033828d078a18641ee82dd109e0e2c38842dd8e2e0f1430c85bd12ba2182166c3b501f61864510871710c20bc442e4067908a1f5403382dd10c5019e1668066861b0a3c292822e859b163415482bd03ea12341778543041a2b3c1da83c50c3216f438b8ad9018e10543ff406790ba0ed407d861b0b7218642b585bd0c2e293415483bf09560b3404d8611141a036c4c4871715b2208c06387ff00ce03f6538846b0619019e567884d019203f412980670b4a1d7a16ec29d05b9110617780f70a860fb221fc3dd02010dde23d837680a301440a3443d81360bfa011c0e70a8e008a21dc4a702cd0fce51083f2886f0a2c58f43f387e60e2a21ac3890fad10c619e83af07550bfe1da82fe884f0e1c43841e38996199c0f143e1949608bc1d783e081e315a424480f08093156c02444218f021b644ae877087db2bbc1f684c882d727ac0b589e0883b049c4d08a2c88331c54425895d10bd00d601a81c2877b0ef4244849b133a0a0453f441581ae0af411a80d0882706542414411851a25d2206ca0b160504f62be813c8817032443944078e6a0ac439e42198762086209ec13d05010ca61da8303065a0ca2202c14304210ffe13e870487fb0e240b243f784fa0d8a08dc11b002e04c44b643ed832a06d217ec55b03220bf203cc99d00f10fa61f483ec87e326d418443ed85be208a1f4c2df07d10fae0938a1a87d3095c3fa43e784a220ea1f1c2510f99007e00f824a87bb0aa42428491050207d4277898087b312940e7424b8406092a12ac2a504a90a1612882570ff1032e065828487ab0ac440c43d184ae20721e7c7c5062e201a1e6c0c7101d0f2e1c388848787221c44a43bb823213e21d3c0bb03b5075625581d48747126c2448016873f221c1c689f0873b12ac1664395844e09cc325438f879229142c4438b8b7a28721c1c28d044d0e06128879a86f7095c407437187ea146c324837086f3157453b41cd8a0214f429d8370822307340884007839a001a1bbc1cd07a90dce0e6862686e307342884217839a16620b1c251106502661528497051a06444b58657132a058c04c81190bb2085a11dc191054a156c1e08293097e271413c845b0a1e08ec2a7436f896215dc20e832681d3176401680e885ab0acc1c8428985120b521b6c7b3008e21d21adc2b306770e441ad4227932a089a141c29903de285c14140bb81760cea1b5c29904f6051c0f38a1685b707bc16d803c86c707bc14b8a8a8677017c074432f88561564333864b04060f7a18bc32d09661972179c28b05c62bfc26b865c85630ccc253865c855f0ccc51242ad8b76196c0aa866484c30b6c25a410f821e25920e6c2610d5e07341bf82f30d820cbc17b82510d490176218805c84c31b0419d81cd8d5e0bcc15486770d8203fc15882ad055e0ed42f181cd04c21554363858d0d860c5c19981ef03e612942d386950d16026c52a431385020c7a0e6c6770d820ac415780ff0bc60bcc15682ef129a24d418982ed0399098633b827d0d8203fc15882af0bc60984544435f8c3203ea179c6c90d820edc33b82b1055e187c30c855701fe178c1c4832f0d6e03ec1794357823a2b021aac44f09f908361d7804b0419017616b8a8100ba18421a8c2a30a82162a1a1c34307a50af625b82bc8047260419e83c1004618421a5c0a90c210d261df811702190c5e1998316846315f4118433b870a1af2197c3870d750c5e50a8605062d0c9627b856709f508d625d8234863f0ef419e82a9022e2604086802395860df41c5802280eb0ed403a43198552151c4ea4317855a0abc1da8326862724d41b5894c861f0294050801486030c1400b42fb8a4e023217cc0f915f50bde073854715850bce15986b885e311d433242eb81920d2a12ac0ab021906ae12a81aa8117080c04542e385161d22142c387050a146433183950ae2070a16fc24d04a21ffa16ec4b30b5901ae4ae838700d50b6e2f985710bda287c14c83b705be09c2123c0a903bd0036006824683eb00340fa4211801a0842168c00d05a10a0600682808463003411841c5801a071216cc00d13dd08660068ae8835f00344c241a3801a2b220bcc00d14b5050e006897e81570034055411d801a) (ReplayFast.packedGroup 6 0xe141e386170c32287c5268169001a097c410400d876e0e141e38617149a287c30c800d04be1c52006c3b7070a0f1c30c85bd0c2e293450f848f018e0144054825f0ffa1e94146800d1472217a028c3b7070a0f1c30c8617149a287c12f83b700a21f4a087c3b710a61c4c19a896502f6043c30c87d10f46288415280a905e2295442b84a5001a059c40f425f866a097a074ca5901d1097e2ab8303094e28dc1fc832706ca097c27f42ad906a20c421b870a852b226439580470f610146196805083eb07d438b40758dd201d439d41f583ea00fc2978013078e18642de80c701520a9456c819114aa1ffc4b5828d132a04620fac03f0a5e004c1e38617143e0b743ea415b86da226a03cc5ed055a294201fc03f00f202a4506812d857e2112047c71f018e2012044c47903e6022203cc32d00f200fc0548a0d025a023c0ad83b501f6186431185bd0b46123c39a82950e19056e0548a0d0611023e0ad803f015218440728a0d054a0644047838e80f301e40ce818b876a0b7c07d407982b600fc096818b015228342ad87a700f20fa20c5c85d10c20b8c38b412d82b600fc1df82930a8614fc25f82a50152077c09286110c1e06cc109811708a204b4036818a82b7056c01f82a50152283c07280e1141a07d417a844d066a06da17ac03f054a02a45068a0f01c203940ad81f503222954059815d094a28b45088a0d0cba0ef20fac2f503222954059815d094a28fc0fa829103410ef6128870f0ff20ed407580fa83eb064451683bd03ea0f1403880b6877b0ef417cc61906ed07d61db816707921c2407587ec82b700fc15280a9141e03940708a0d02b607d417c832d089b0c24226844f84a220f2226c3b7079218642de848f05ed0be601f82a50152283c07080e502b607d417ac32d10c60bd456c41f581660be20adc03f054a02a450780e501c228340ad832d03e90e3e0ae8a2d07d107d62268309071e07d4454438f876e0e3c1e4861915a61cea226c0a9054a064452a80b302ba1294516865d0509056e01f844d065a067438b804702b511360548a0d065a1e9c05482a514aa12941da80fb104618640b383bc811309ec517825d0111111e25e8a5c88870a642ea4441853e2aca1e9c4bd07a510fe25285ea887b206c2c48798877b16f438d8865018e28e41468802852b0a542ea4079854e17641538191077a195c50d8093026201e2218c0c7091e1e62144c04705162c7c3dc41a7895607a41444089891e02240d3411188e20442213c3b5078d10861c387ae882b1fa42c4878e88170e1c3ee42e388ea0ed417143f18f82031c37b421b8922261a0a0c21b07e20502203c06d016d0f76378848f0f11059637c81650f8a0bc43e043d3889213ea1cdc0c70f850dde1da80fa85ff0cb417f42af876a0aba0ebc42b03ad0be61488a4e858b064406a422f853e0b120afc58d057a0a3c1c580d1073608bc246810b05020f4a01fc03f07ba0ddc0af84070fb21c7c43f88810966051c0e782f90cd10fde13f827d0e41057e01f83dd06ee1c7c1da887f006a21c401182be807f0f741bb803f1422057c1fb8407852e0a643ed43f784ae22041fb87d9100a0dac57c87aa87ef0fdc25987d887ef109c0e743dd865a00fa1e2c32d066220fa0e8c1d3064607421c5c28f01a209221bfc3330e290dde01f832d1089057e2c6815f05520f121b7c333065a210a0e6c46f08f6073215fc251105903f614b80fc83eb1cf43df8047110105c643f873b05861ef20adc84710ca1c643d483b702b501660648236809302bc184403f8092016401f81710fb20ed40fa83c90c2e188c50f85a3028e02bc3d641f5876a0f2430b8619143e051c12c825711061db4404812715721c8a0b8c03f0fb200fc024805902e20ed443f827f052e2a2c0f387aa82e300fc0248059076a023c1e486191442096412b8171157a11ac40289c916161b4a0b8c08f100e1c843b5827d024e0d8c21f887a81fb079c15f403f80b201241ae80fd007e05c41da80fb0c3228840fa86fb0b121b720fac3b501f6186451085bd0c2e293450f8303091e284c50187930f221a0c061865d13ca187c1b78abd095a141c270837682e30a5c37583b5062e2a2c0f387be807f03f40b886f9076a03ec30c8a210b7a185c181835d01fe284c50180c701861fa42aa8abd139e0e5c23d803e82e30ed418b80fb0c32288412c825703ea1cfc36d8707157a05c44e741f587a2010445440fd81fa07d43758297076a03ec545861703ce29341c5830984a21e7a10ec2510fe506de128883881fb0ed407d8617149a0e2c1f183b501f6185c526838b0c3216f40478257036e0a3407e83130b2a110207ec257036e0964047837f01fa10820dbc2510fe903f61ee89c8815f0a5c0db40498092016405787d901fa0874370836b0e45087613e8297076a0f24545861703ce287c0a387ac81fb1c7c12b827d076a0f241b186170c32287c2de81471426202443e8af9081502be0248059015e03f40fac3b501f618642de841481fb0a5c1da831701f6188c2d180fd0dda06de0f38a5081fb0b0c3df40af809201641da80fb0c3216f405780fd092a1be41488559077e2bcc501807f036a064c0ca830908621f7207ec495076a03ec30c85bd062e1cf4579807f04b21e0c4e483d0815f0ed407d86190b7a185c50f8593015e03f450180c70fba)) (q (ReplayFast.packedGroup 6 0x64405480e90c21028601f801302760034146803b029a21541d983c70c2e29340b0812701b6059409383c105520a342ad803f0c220284058836f145a27244d589ad04e6159c1c681410451036e06d80dd0c2220843e3809b0739058641182530ebd0536006803f0276165417780f7027f0f7c333413b801a00fc09d83b3070a0f1c30b8a4d0c3204c4146823b007613440ce813f01ba05340b0812702c605964e9818282c70cb4308809b05fe0ca44d281f7134d053609f82530ec20104368413f8e120104412413b82621c4c1da80fb0c32010442b41318b1a035c15e82ef01ee10ac068412580a20fa2056c819018e1cda028c051007e21541c283b3078e1864285828d001a156c0568977003e064c092884d02d21c5a091c2030546048a092c2030a4e033411440ad815a0e141d983c70c3228842de8203051a156c4bb801f032604c420c81250e3211d44f48560824b142c0b48125109d04c610180cd0441049651085bd133102b609282bd0b1a27cc1ab80ac824b0e141d983c70c32142c101828d003e088c11080cf0a260304092814d0e21007e093801e824b142c0b48ab9109d033e2ad828d12ee064c1518203136a033411485210a52262c08e84bb1301033606780cd02f20c3c308401f8ab60a344bb81930546080c4da8131025e04740bc8981003e1842091c35301a215140a98a72821f16f417c4051821e014208ac0c70e2d043e1d98385078e18642de8717018e1ffa076c3f1066a0592028c03f06ee18642de802d879a1cb2006c02d001a1cf2027c447154e09dc0bc400d805a003401f804f113a0ecc1c283c70c3216f4016848f0f7d001e1d98385078e186451089cf0aaa188c2d185710c2e0a5c53780f501da001a027c44f07a222741d9838504b21cf41e386190b7a080c1468a13018208840938782800f146c32182170402001c13182c9027e06fc027402d801a043c0168115070a256430c85bd00d214e40288309091e1c32028c38512b2188c2d186190b7a01a42988299024a014405785d514a2123c37b81f1045e1b5a028c05102760ac4091413b870a256430b8a1f02fa1ee2092c38512b2188c2d186190b7a0a640348531024a02bc528848f03e21b6411786f8824b134418b80510247080c1c289590c46168c14c81cf094a18640348531041e1bac155825903f2177c3228123045e1b2c3a2812504d20caa091c6eb070a256430c8a2100d214cc3c886dd139e15940da847b0a350146147838512b218642de86e9036a284c02887ae821f00b4006803f02c60454006803f062e048c2f685ef143e16f4581810f0a62096409d412382461f7c396825901f204ec50985310819048e14c806912b214c430c85bd021e08bc0b986e302461b520b9c48f04b21d0209dc22f0ee904a63c687e1008e1bca07ec6e301fa1cba016c115001a00fc094802d02c60e1403485390532073c252813b03021f3209dc38500d214e44ac86190276185c50f817d02f504ee57c870d036a20ba016c129022a003401f8173027605cc1c289590c32185c50f817f02fa15642c98587005a1be40da87dc82ff0e144ac861902f7164c39a8587036a223209dc49515f20e144ac861900d214c409d82590db206d43b8417382e605fc0bd82030ab20a340fd87de82f7080c1db825902f619ac2b8896507961dcc293835282ff156414c8959039e185c2528a1f02f609640bf8ab70fbd05fe016874c82f705f444b417395f212541e180690a6204ec12c87748277049c4e484111202024c069817e8253003401f813b02520a641db8173070a01a40e78539094a20e40c4833502f606043e7418984fe2c7c0db4173876e09441564129822a003409d803f025205cc1c289590c3216f414c81cf094a080c14681cd04b207d40938ab70442062437d41f583021d4a0e6c38512b2185c50f817d114905ce1c289590c3228841db827f163e05d44e7825908d6144c58588ff0dad04a61db8259025218644ac89650bd104ee08a800d007e04ec0b98259070a256430c80690a7220ec510827f139e1594289846b11fe2c2c367417382760e1403485370a66080c4ac86230b4618642de84d1062e09640b98a21051a067413f84b5139e15941f981f90a2611bc23d85df06a619b41b94173851a1cec3c0827d1426040c09380c100fe277209dc163076e09641af8129944216f4101828d0252049c11182210a2603044e78a130e5d04a6146877707e61b5208ac00d007e045412b837b02520e1414c80690a72073c25289590c46168c14c88170fea0cd40bd85d504b21f0c3cc8ab70ea904a61c280690a72256430c85bd0fea04a4218870282530a844ac86190b7a01a42988291092a1c0c13e8103035601fc0944115801a00fc0e6838504ae04541ea895904ae1864510813b102d0456006803f039a0e144ac82570c32288421e800d007e07341c282570532073c25280690a7204543fb82590eae2adc1e74115833a13441c2895904ae0a642b880690a6e14cc2ab827f026e05d4237847b04b2044c10b85dd062e07e2089c113022a05cc33841cd865a0edc4f283c90cba105c30c8a2104ae1a7c408827f04a215940e68562836b142c1c28169866e0baa045c527011504a60da810104e6064c09481790489043e3c6848f0de50036006886280a30304293859a801b07d401f83b7021e) (ReplayFast.packedGroup 6 0xec458282190a4a130c16c409b811221dc1d88123054207cc372855901da0a5c2ea85ed0bde176c2de85d703aa026c506810b01e2280c1478203023e11ac092852703190496310888a81e303c4091c3c1011221dc1d882a10ab22aa414782030bc2265c1d5811300f6039c06f834714e209ac24380fb002e2604217824280f7265c1d8861100f602c4243831a823f0a3c169404b851e0a9c292804a82171ccc08583b90e5104761e08487093203ec16c82ef0286159c105411388360d42087c31b05720c1c00a410b8e660a0c37a40fd81fa121c24c84050502147c1a140fd87622c140e582190a4a130c108404b8a3e03f40a18a73042a0564068400b84d60a9c2ac821503c2077c139814f0bfa068c025833f08fe002c2bf831481fb0ec41188215023903ee2438499023903c612b827b0c422052076c27b0c421f92074ca2f0e61022644f87b701121cc2056c58d046a057a041c2bd0b1a020c5608545015903762b38a28813b0a2c1194021824e28b420e80210391012602482ce80cf0aa407b82ef13e62674033832e809308b42168ad503bd00b6177802d0a9d001e02480070259020e2c682bd07160f5c04e4049800e00fc024808f0e3e21d413a86190b7a21145098a030182020a056c541023a042c186409d89760b42024c0070e3e00fc003805110ea09d4047804910fe186408a861914421eac2c188788093001c43f808f00a200fc003887504ea188c2d18619022a01243d580af00861f62047c03f000e21d413a86190b7a023a043c385053614e42bc4051800e1c7c01f80070092014443a82750c3216f450980c104a2280c047882d0107022c43840518e3e21d444083f704ea094430c85bd018e280c5108385053201a40e782590a6614dc041887f105a1da40288563040626cc3d540838d3a201c0ba856308be0dc2028c299076e2a244ac81750c3216f40aa4049800e2112016c0f7096e26f417782a90ab6142428780d704f2066c03d810e801b041405b40078092001c0168051001a00fc39682510e1a0ecc1c283c70c32188c2d186e9015e0cb437c861d0b3e175c04184790baa07cc12c84eb04ba069436c8439023e29b2041c3b3070a0f1c31185a30dd202bc39a8a950df10126028802d000e00fc006808304ea18642de86230b46012450980c104a2280c063848f010e0964501848f08621ebc1848743015201342c3408787ba1e1c045878a8093284c0608a03091e0124218808b0f5d020e07487b280eb28c408e402f83de1b9a003c02d00a2003401f802f070a01d4028802d007e00340178007070a0ecc1e386190b7a123c043808280870f04021408787820c243de8289008702a425f829300861842041c38507660f1c30c8a210829001e375838507660f1c31185a304a2186451085bd015e095c0b886870dd2155455e840f006a0c0c07f8a1309fe11ec23780870106001a017c3c1076a03ec30c85bd144200bc09480a90c22037437587b507022c7c14a84bf0526010e0ef834d036500be0ad80fc805b00fc0068051005a02b4050804304b200bc04e80db0df1036614880ec813b0e141d983c70c32142c0b480db078e18642de8a13018209443e682a90522080c00f89b50452048c293874a805f00fc0068051005a0284056804305220274204819105fa00bc05480ab85520e9c308402f85220bf40c883c105520de410489c5074628cc0d8802f04aa02ac11c409d801a0f0401f8051005a02b41c283b3078e028402186190a1616f4148855b02d2031c579825100fe053417e809d0fde0ebc0fe80a901b228cc308800f01e102760c882a905220de451989c50745010e1c283b3078e185c30e859f149a176c14b825914220c0c08981ef06c612ac1ce84e90242094412d8327013a0fbc0e982c70085044e12b88170e6a0e141d983c70c3216f4509825101820b340458838815b0284196837b015a1f7c06dc2a90ab6036a076c203136a048a056c89702821cb2050c58d01ae125415e829102620bbc1f08509002e0fec27e40078186001a016c0a1007e0034028802d07660e141e3859502260aa407b82ef085602b40c883830b2a03dc2528617149a049412c82ff0136000a056c0a100a21654006803f005a0e141d983c70c32288408982ef01ee10ac2de8a110836199c2a78195038e03b4056836304ae0ffa089c595005a0ecc1c283c70c3228842de855b04fe094458f82a901ee0bbc215811302c206441c183b3070a0f1c30c827f163e16f439a80c7102d058633380ed0f9606541468976824b049412b8704824b18642de80c704a21fda050c0a1024a0032050c03f001a014401681610e760ecc1c283c704ae186428581691122206c05083e682c300fc028802d02261be41d98385078e18640208385076605361e386190b7a0e6a089c3b3070a0f1c30c8a21157a11ac4e7851304b2095c089870311fe1b62089c3b3070a0f1c13f829704ae18645108abd08de11ac4e783f504a2155428585bd0ae203fc0b48a1315e62c2c18180c50186020c08985e3000f0ce4003414184fa04ee1da8362805b0cb40164125897e0602016c3b5079218642de8a2111362af4235872d161600b208ac01f1571043e007861080a301440c540e9821e123a06ec48f0b121cba067c5bd0229028600f80ce80a30144092800d0552156c01f80a101b7))) (q (q (ReplayFast.packedGroup 6 0xbbc333842b032a089a04dc84d10c2257438b402f802200ba047c3a9144d00be0038863053a12cc0e78389159e008e1598840802300443e18011011e004406b8023005e1c0c40b827d017d00be14b80a102521c0c3cc880b076a079c1c3826c804703640088023005e02c440b809b007902c613e881110320ecc058402f9036039c14b83b5101e0e1413a826d0c32079c2de8a210f32284c4e78097092e0304289802e8047004406b80231036039e0af880a8047004401183e881af035c06cc0110e05035e0088131103902b614780e8814b0294548408b803e0402044c0df13b5020605682ef130212ec27780890a42082a039c5bd14420362008c00700221be400880730102039c3ef87e704ea18642de8a131406094406087dd0f9a035c04587e881af0abc06b878e81cf020413e802d0fbe0ed43f48385078e186401a85bd14421f740818a13139e2af41d680c980fe0304289846b06b60c6a040c08104fa1fac3ef8275070a021c30c80690f9a09642de8a210a62080c3a8810314060d3c0a8807f0fba037c1d68125021e1fa42358abc81031fac15887e680e70044039831907c501ce008807301ce1fac04080690a620d3a040c40b056610d2039c01107c501661e0855b00e5010604b828d05de03dc21583ec805f0acc19d8a74802301640038011005e00b414b8097011a127429389c90072221c1da804104da096436c404183de07ac3bd4039811a025c24e89c9007214941478a53005a0f04154813d0082260201cc0970071010604b849d051e25b409781bd07da064c2168116805f001c0088aeb005a00bc14b80ff028a17a45658896805f0044575802d0782156c14b8319008200bc06487348083010414b808101ff07bc064c2ab013717cc2b88a1481032234039ca71067a0c52008c00701020a3400882a90ab6165407b82ef08560e5407b83c10552156c18c804f05ee0a5c0db81ef046e0324128882e809f295c18281e2805f079c0174041852e032411b825103ce07bc3ce40118102001c1e082a9012e125c0d689c9009e007c03183b502aa003444382f7078e0f9c0208618801b0044159863700e60032031c28d03fe064c24b804f012e086c20981ad07820aa418982810692018c08b830f05da0a1a040c0070102026c1da82970dd61ba439681e70269026e04082970dd61ba41da81e715120e1c033872481030a5c04083b50136221c13683c703ce18643de8b110f5d026e04283ad052e09b41e3809b03ce07ac30c82030f7a1d0c5108abd02a211ac09180c381be18da042c2b315bd02060338319076a09f414b809b0842079c0c780af046e2a2c2f685db03a20e1c05785ef0b7a2bcc04080850bda063c0f3827d01fe0a5c448882f0aaa189413880c30bce0fd4282811081370a5c13681e70611019e1e0855b14ae0c1c18282b705020ae418f4059825a019c02c859310d6001a033c059092a019c003809704b227243c14067852e001c24a804f15f20a3c04b83b1011a07fc10d89c90ae600e428f89fd063609bc0ca82c102360e940338449110e053202cc13b00b2001c04d83b1023e1bb439c846b03ce02bc2f88333095618fa04dc27d052e05040f3809b02b5016639e8007052e124c3df8a7103ce0164449413b82620dac374412d82a61cf40038153025a22a40a7816104fa0acc43788a7066204ea0b0c29702b607bc447815f876a00d20adc27d055608dc2f980c90ae228544474155861e02dc4ec810c822f0d2408b837d068a0c3a0a9c12d0262001c39d82db0e6a053e146849703fe06540a784cf0846164427e414f8b222c6a0a6c3d906c104b6375812d000e1ba414b81e706d60ed454483890e4e0acc38e4141876a02c43dd412d8dd6001c09687bf02630a5c2598114825b0a5c0f3823701920dac44983b505662c1c5444115839e0b8407c8b1281d3149c2c385bf0b2503660aa8abc81af28844e78513157a11ac2de811514262bcc3e680c100fe093c4bc8750817f0ed4058c33306c502b62a28541020e0222049caef07ae290a044ca75056e0c02012c0251395019e0e080670326045a033c0bf061e0432027c093130500960278aa9024e0a4404489f3004a125406b82671392240428f89b5015a005a012caa90112013c03383e5024e0a442ac8203054225dc4da835301a2054c17480250c520612056c44b016a061c1924089809e2aa41f282a101b2164c24a83eb032a09bc57c84951392049c04984111342034c068815313bd020e0f781d2809f1edc1f2808915520a3c02785bf0a260ec42498a710ab2020c3988889112a05dc0648444810725dc50680b101522922027c7b7009e216a016c58d010600b2027c3e5009e04b41f2402d851e03dc05684bb0059013e0448aa9051e156410182a112ee03a43f180a90aea065c02789ca81d30a640f380e910ed04b60448aa90106228a094c4930b1a0af40ec820d04ca12ec2c2842509e904961d784930247071408740fb836626840f2400b851e294c2938a7104d603c4054800a81e3193c57e814280170a3c00540ed94e209ac24380fb002e26042178a7280970ec411780fb00962c12044c85b113e02243db409b8b26161a044c837011221dc04d86e501da03c2085c0a902960354562824703322902078c621114503b615083c115520a3c101857501da03ec11789ca81db) (ReplayFast.packedGroup 6 0x38c00b400f8012002c107800d015226f4008835d0a9a006c570800f15be0e44024805c80370d742a683b3071a221c4c9894b129a27fc50483c70c2e0174017831d05ae0e5c0308367135d004e1ae824b0b5e004a007c3d3020e0d541dd400b800e083c00680a900220d74004820f001a00a401685908013083c00680a9041e0034005800f00220d74004861100c62a9c2a6801300360acc003401b86ba0102009c35d071a221c01f4009841e0034005800f00220d7400a80130036156c07b82ef0982130c2a78521000e0d742a7850d07b6002408482a5075a06bc1ad80b9047a055200dc007002600441ae820f001a002c16a83850035004e008835d00160e3444380270026017200ac14b01aa038c06f819700720052013c00b00220d74107800d110e0e3400dc06300b9003e107800d0152003c308800b05de083c00680f7098200441ae80350986156c4eb82a50366076c13481970036009c003401b8036033403a401b87b62b6c2a7400f841e00340548007041e0034152800f00220d74031803b001600ac00d826903c217fc159804195be0e4401fc9af13f60da4504401b8c6e0d74152803f021a0e841cc80630036080c2ba804108061282020c12314ea055c05a806480370d7400d827303b6057402a82b315be0e444b4401b80360adc4cf401b8742006c53a8359043d00ae1ae838d110e0172007c007041e0034152800f04d2076c02f815d01be005e0e2801f0055003e107800d00220d74005803b004e0eb401f82a5001e080c07180df0aea048c0e2801b14be0acc05b80530451003e107800d00220d740058027007e0a94004800f002e0814533801500be077c51e8359133d009e01f82a5071a221c013894f01c6037c22081c5032e00ae05b802b02f100ee005801106ba083c0068587071a221c0038587051e15641ae82a5076211a4124848700c6147c06889fb062202f408689af06d228240eb80408017002c003403584e6080c055400b841e00342c9834b020a083c00685950b2600d4005801106ba083c00685950b2600d402582a5002e002414780d300b600ea01ac20f001a02a4107800d00220d742c986110b2a0ec414782a5008a149c538826b05f62a3c08e80bb006901162c986110b2a0a3c152803f0076009c10180dc807304ac53d81c8806b09cc103814303b9009e0048a8d002f09cc1d34011800e083c0068017015202640138029005a16441da872d002215441e386190b7a040c03f80b715ee264c4ff805d00ae0112016c0a90782010c04f84bf05261844139826903be08fc2198a61044900a614784930b7e149428f8119042a077c27b842901a1009e05482a5141e283407280e1038a007c05b834900da00a401381c902b9005e0038017005a00e4107800d006a013c031c0a9054a16bc12381db147e28f42168212809f16540548062808b00bc16b403f81520a940c8828d0302025c4ca81a0806b005c01c80348037006c20040398b2a083c00680a9054a06ec01f8a0f141a039407081c5003e0d2402782b9080e019c1ba86530072264c4b98a0913ce08ac03b8045083e17340a440678b2a0ad4433805c809f00fc15a82b9072500b60038017041e00342ca802d015218441778a81009e018e008805d932627ec19089fe809f083c00680170b2a00b401ac2d5071900b6054861105de03dc26082a5007e0a0407280e1038a007c15d8348802f001c016828f041e003405483b1002e164c056811f04920f0c1c68487132600d40684017805a0a3c107800d01520a94529861101b6005c2938a7104d603c408e89810012002c2f280fa802f00b4107800d002e00ee1d88b050396149428f80d10286013a00bc0a90c220a3c52983c1054a159c24c8487002e130c4c082d9086600240f282730075005e1478a530ace126424380a90c22005c103803b00b3025401580b6809f2604020c433048d004e03080128077034c112402d851e083c00680a9054a00fc50780fd076203940708593015a047c0e28249090e034400f8349005a00e615a8866805b02a42c9802d132600d64ff802f86460c84502842d13f500b615280a9007e283c07080e5038a007c1a4839300de02da00fc1970c11004604283c2801b003400887d4801b003400887fe802701742788980801b00bc0088007006a0a340068013014216540468527006a00341468007002602842ca8097093a2724045838d159e0aa41e0828d01421654003808d0a4a115401d885d0ebe07b40b5401380721654020400d800e025c1e082a9005a06b4031801f024e04bc0aa800d002500d600383c10552013c02c8113006a030c033828f01d9019e05283ad0b2a03dc0498122806b0f04089831904060aa42ad8035051e0ec42f0808f011201ea02cc0a5000e016406181c50101016601683190027004c1da83c70c3216f404d404f800e019c058804f0b2a29c402c846b002621743d38333095607a4090404f87820aa42ad80f705de013c09f40b1959e1c5c3d383b5078e18642de8177109900d60588551006a217c42780f3142900d605f83b5034e00d43d040b181621c62033c007005a030403380130e2e109c30c886101930eb42de8a2112b6103c0dc80c90cc903060608719109e15441da80d781e6070a060c717076a00d442640bf82be212a058c715034e1b7a050c2a901ee)) (q (ReplayFast.packedGroup 5 0x16f451080191446103c0dc8181018a129400785770d3214dc29980048037000440b80030002006c15888008037000c000800d003605b419984a70562059c3f6401b8006000400d8385003f0ac43fd401b80060edc00680070036006400083c70c46168c22187fe8033000415887948007000400188030002000c0068259050a042c3ac401585e6009c007401380021c0a008c38504ea04dc039861880030fa412b8001002200340b6819e8003004c1db80190002093400f40138002004c001824d0e1d000601183b7003200340b68029000e003414f8003002a042c00080a9032206040ed8a3f147a1904551898c8003095c1bf80008053095c38940238046004e00980c68047000c39e401981d60f1a008c00300460142006c00d04ae1f54008800d04ae051c06786688023003412b886300070024001802d0782003414984bf006a001c00a80430152091c30881b3002200a4005401184a21fc2001c009000600b440b40038032000c016802e800700c40168019006a02a401b803906660ed4054861103220a9c0ed805f000e00b413f800302ba01ac1e487490c3211ac5568251001600443f7400381520964001403984b2094436682c50dfd00de12c82510eae0b143fb402f805e206a00cc02d102e00c401a8333000e006c016801903e61e6200cc007005a1c0c05483b5079218642de8af300fe0fa40d58a0d003201341cf4035805a1ffa018c00d005b095c003802d0e2e031c2de8619084e2b3c0948a1510b9008e1c48022805b00c412b80cb000e1c5c42682b3005a2102018c25710c100be00482af0f3100b619883fc805700544074029812a101a008c2d50021009e26e8260803302a4308811d014a037c00c401b812e12741488a32802b006c0068009002a010c1f44015802a006c00487fe802b006c0068009070a1c0c40e8087001e01a43fa80150355006e165801a803f095c384401b84ae1c5a008c3ad0022025c51c8ab9013a06a41a08037014e29aa00cc3ad021d005e14b8082802b14c421f40018dbe1c0400086d0802716f41da8a988023065c0518307012201f2007c2990229002e05482a5141e03940708349038a007a004c007041e0034054800f002a004c10180090132002c4de84d100220d741528385002e27c400d8019135e0d74504824b06d216bc4fd401b818602a407181c5003e0ae40bc4017802600441ae82d4802b0054553401380220d74443800b00120e34107800d01520e7c0078203013226f426882a50026005c5538019837625a412080b502b225cc30184af0062281c0b78018802f02a4540805c80270044005820f001a02a4152801301be) (q (ReplayFast.packedGroup 4 0x3c00a801104ae003c00080190036007c006800b0006001414c8079143e001c1b58008800f08bc29882e68007001c00f8043003e004412b800f040626c4004800b001a000400c8011015e000c2f780c90b7a004a003c01104ae003c00d801f000216540108015000e003200ac0010032080c1a9828d024e144c2fb801d0015001e0038257001e07cc00b801501f2008c004822f12ce27c403882e48047000400c829709cd005e15080010032080c31a89df001204e401e818f095617b42ed80168043004412b800f0002007c101801b01ea03bc00a86350046002200ac0010032001c07180df002a003423b80330015005600080190166008400540138032002c4ae801280070054008800b00060032011c0110b2a04cc00340018002009200fc00107c9006e00089ca803300044504015800221da009c00111110046000885a801f0004409400d80021eda005c0010e61002600087e2800f000444f40058002228a001c04705861fa2000c0090006003400380a9000200ac02c800a8007000c009801b0002003400287fd001e12940c08797002220340b6821c800b000c1db801300360034002801902da005400087ed066610ea00cc001003d00160098003076e006c14580d7000e0c2c000800d070a09d40ba86170c3211dc239846d143e) (ReplayFast.packedGroup 0 0x6c00f801104ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18339 : (runProg 6 (evenMask 217) (s18339,get4 s18339 0) p18339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h60 h64 h72 h76 h79 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s18339 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5606 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1278,(R Z7810 u104 104),Z1278,Z1278⟩,(R u113 Z2553 113),Z3672⟩,⟨⟨Z255,(R (R Z5815 u60 60) u124 124),Z255,Z255⟩,(R u29 Z1505 29),Z2762,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z6371 u104 104),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1869 u104 104),(R u49 Z2895 49),(R (R Z5116 u78 78) u96 96)⟩,⟨⟨Z1031,(R Z7087 u104 104),Z1031,Z1031⟩,Z2243,Z3254,(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5659 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1354 u92 92),(R u49 Z2591 49),Z3763⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,(R u93 (R u79 Z1591 79) 93),Z2782,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z894,(R Z6480 u88 88),Z894,Z894⟩,(R u39 Z1984 39),Z2982,(R Z5163 u78 78)⟩,⟨⟨Z1111,(R Z7312 u104 104),Z1111,Z1111⟩,(R u109 Z2319 109),Z3337,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1407 u92 92),Z2651,Z3830⟩,⟨⟨Z459,(R Z6056 u88 88),Z459,Z459⟩,(R u98 (R Z1762 u97 97) 98),Z2828,(R (R (R Z4699 u60 60) u112 112) u124 124)⟩,⟨⟨Z957,(R (R Z6628 u64 64) u104 104),Z957,Z957⟩,(R u109 Z2116 109),Z3038,Z5321⟩,⟨⟨Z1152,(R (R Z7511 u64 64) u88 88),Z1152,Z1152⟩,(R u109 (R u79 Z2424 79) 109),Z3456,Z5517⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1476 29),(R u113 Z2708 113),Z3876⟩,⟨⟨(R u79 Z551 79),Z6200,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1826,Z2853,(R Z5093 u78 78)⟩,⟨⟨Z989,(R Z6700 u64 64),Z989,Z989⟩,Z2198,(R (R Z3179 u46 46) u64 64),(R Z5371 u96 96)⟩,⟨⟨(R Z1198 u88 88),(R Z7571 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2512 113),Z3547,Z5575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),(R Z7832 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2557 113),Z3704⟩,⟨⟨Z267,(R (R (R Z5844 u60 60) u112 112) u124 124),Z267,Z267⟩,(R u29 Z1509 29),Z2769,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z6420 u104 104),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,(R (R Z1920 u97 97) u103 103),(R u113 Z2921 113),(R (R Z5127 u78 78) u96 96)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z7091,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u12 Z2260 12),Z3261,Z5419⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5669 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,(R u113 Z2605 113),Z3771⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z5872 u60 60) u124 124),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,(R u93 (R u79 Z1595 79) 93),Z2796,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z921,Z6576,Z921,Z921⟩,(R u39 Z1999 39),Z2992,(R (R Z5178 u78 78) u112 112)⟩,⟨⟨Z1139,(R (R Z7342 u64 64) u88 88),Z1139,Z1139⟩,(R u109 Z2325 109),Z3351,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5733 u96 96) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1411 u92 92),Z2660,Z3847⟩,⟨⟨(R u12 Z472 12),Z6096,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1785,(R Z2836 u103 103),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z962,Z6648,Z962,Z962⟩,Z2136,(R Z3046 u124 124),Z5330⟩,⟨⟨Z1158,Z7534,Z1158,Z1158⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3498,Z5522⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5776 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u93 Z1486 93),Z2731,Z3882⟩,⟨⟨(R Z562 u76 76),Z6224,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1837,(R Z2865 u64 64),(R (R (R Z5099 u60 60) u78 78) u124 124)⟩,⟨⟨(R u28 Z997 28),(R Z6868 u64 64),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2209,Z3198,(R (R Z5387 u60 60) u124 124)⟩,⟨⟨Z1205,Z7625,Z1205,Z1205⟩,(R u113 Z2519 113),Z3595,(R (R Z5584 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5641,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1310 28),(R u49 Z2577 49),Z3733⟩,⟨⟨(R u72 Z277 72),(R (R Z5850 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,(R u93 Z1535 93),Z2773,Z4406⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6436,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u98 Z1956 98),Z2942,(R (R Z5141 u78 78) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7117 u64 64) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124),Z5429⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5694,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u28 Z1368 28),(R u113 Z2615 113),Z3795⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z6000 u104 104),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u49 (R u1 Z1679 1) 49),(R u39 Z2804 39),(R Z4546 u96 96)⟩,⟨⟨Z927,Z6592,Z927,Z927⟩,(R u39 Z2035 39),Z2999,(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124)⟩,⟨⟨(R Z1143 u88 88),Z7390,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2363 109),Z3373,Z5495⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5738 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u12 Z1419 12) 28),Z2667,Z3855⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6136,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R Z1813 u97 97) u103 103),Z2840,(R (R Z5077 u78 78) u96 96)⟩,⟨⟨Z970,Z6656,Z970,Z970⟩,(R u98 Z2171 98),(R Z3050 u124 124),(R (R Z5337 u60 60) u124 124)⟩,⟨⟨Z1169,(R Z7540 u104 104),Z1169,Z1169⟩,(R u49 Z2494 49),Z3505,(R Z5536 u96 96)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5799 u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u93 Z1492 93),Z2743,(R Z4137 u78 78)⟩,⟨⟨(R u12 Z574 12),Z6260,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u98 Z1848 98),Z2871,(R Z5103 u78 78)⟩,⟨⟨(R u28 Z1004 28),(R Z6975 u88 88),(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z2230,Z3208,(R (R Z5400 u60 60) u124 124)⟩,⟨⟨Z1212,(R (R Z7672 u64 64) u88 88),Z1212,Z1212⟩,(R u49 Z2524 49),Z3617,Z5592⟩⟩⟩,⟨⟨⟨⟨Z35,Z5648,Z35,Z35⟩,Z1327,(R u49 Z2587 49),Z3759⟩,⟨⟨Z292,Z5858,Z292,Z292⟩,(R u29 Z1557 29),Z2777,(R Z4425 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6464 u88 88) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u98 Z1969 98),Z2965,(R (R Z5146 u78 78) u96 96)⟩,⟨⟨(R u93 Z1083 93),(R Z7207 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2313 109),Z3318,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5702 u60 60) u124 124),Z88,Z88⟩,Z1400,Z2628,Z3823⟩,⟨⟨(R u65 Z434 65),Z6016,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u98 Z1756 98),Z2817,(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z936,(R Z6608 u104 104),Z936,Z936⟩,(R u45 Z2095 45),Z3018,(R Z5189 u78 78)⟩,⟨⟨(R Z1147 u88 88),(R Z7500 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2394 45),Z3434,(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5742 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 (R u12 Z1430 12) 28),(R Z2679 u124 124),Z3868⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6164,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1818,Z2846,(R (R (R Z5085 u60 60) u78 78) u124 124)⟩,⟨⟨Z980,Z6681,Z980,Z980⟩,(R u98 Z2182 98),(R u109 (R u93 Z3141 93) 109),Z5351⟩,⟨⟨Z1193,(R Z7544 u104 104),Z1193,Z1193⟩,(R u113 Z2507 113),Z3531,(R (R Z5556 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5811 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 (R Z1499 u77 77) 93),Z2750,Z4254⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z6280,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,(R u98 Z1858 98),(R (R Z2890 u88 88) u104 104),(R (R (R Z5112 u60 60) u78 78) u124 124)⟩,⟨⟨(R u28 Z1009 28),Z7054,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2237,(R Z3234 u64 64),(R (R (R Z5409 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z1224 u8 8),(R (R Z7687 u64 64) u88 88),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u113 Z2549 113),Z3642,Z5597⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5607 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1281 93),Z7825,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 (R u98 Z2554 98) 113),Z3675⟩,⟨⟨Z256,Z5816,Z256,Z256⟩,(R u29 Z1506 29),Z2763,Z4313⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z6372 u104 104),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u45 (R u39 Z1873 39) 45),(R u49 Z2901 49),(R (R (R Z5124 u60 60) u78 78) u124 124)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z7088,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u12 Z2246 12),Z3258,(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1355 u92 92),(R u113 Z2602 113),Z3764⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,(R u93 Z1592 93),Z2783,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z906,(R Z6484 u88 88),Z906,Z906⟩,(R u39 Z1987 39),Z2989,(R Z5164 u78 78)⟩,⟨⟨Z1114,Z7313,Z1114,Z1114⟩,(R u109 Z2320 109),Z3339,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5721 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1408 u92 92),(R Z2652 u60 60),Z3842⟩,⟨⟨(R u12 Z460 12),Z6068,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u98 (R Z1763 u97 97) 98),Z2831,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨Z958,Z6632,Z958,Z958⟩,(R u109 Z2121 109),Z3042,(R (R Z5324 u60 60) u124 124)⟩,⟨⟨Z1154,(R Z7531 u104 104),Z1154,Z1154⟩,(R (R Z2456 u46 46) u64 64),Z3458,(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1483 29),(R u113 Z2713 113),Z3878⟩,⟨⟨(R u79 Z555 79),(R Z6204 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1827,Z2856,(R Z5096 u78 78)⟩,⟨⟨(R u28 Z994 28),Z6704,(R u28 Z994 28),(R u28 Z994 28)⟩,Z2199,(R (R Z3181 u46 46) u64 64),Z5376⟩,⟨⟨(R Z1199 u88 88),(R (R Z7577 u64 64) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2514 113),Z3553,(R (R (R Z5578 u60 60) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5635 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1293 93),Z7835,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 (R u98 Z2558 98) 113),Z3708⟩,⟨⟨(R Z270 u8 8),(R Z5846 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1510 29),Z2770,(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6424,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1924,(R u113 Z2927 113),(R Z5132 u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z7093,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2270,Z3263,Z5424⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5671,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1359 u92 92),(R u113 Z2612 113),Z3773⟩,⟨⟨(R u79 Z340 79),Z5980,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1630 u16 16) u64 64),(R u39 Z2797 39),(R Z4538 u96 96)⟩,⟨⟨Z923,Z6580,Z923,Z923⟩,(R u39 Z2001 39),(R Z2993 u124 124),(R Z5179 u78 78)⟩,⟨⟨Z1140,(R Z7370 u104 104),Z1140,Z1140⟩,(R u109 (R Z2328 u77 77) 109),Z3352,(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5734 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1412,Z2661,Z3849⟩,⟨⟨(R u12 Z475 12),Z6108,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1789,(R Z2837 u103 103),(R Z5073 u78 78)⟩,⟨⟨Z967,(R Z6649 u64 64),Z967,Z967⟩,(R (R Z2158 u34 34) u46 46),(R Z3047 u124 124),Z5333⟩,⟨⟨Z1160,Z7535,Z1160,Z1160⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3500,Z5528⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5779 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u93 Z1488 93),Z2734,Z3885⟩,⟨⟨(R u12 Z567 12),Z6228,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1838,(R Z2866 u64 64),(R Z5100 u78 78)⟩,⟨⟨(R u28 Z998 28),Z6876,(R u28 Z998 28),(R u28 Z998 28)⟩,Z2223,Z3205,Z5388⟩,⟨⟨Z1206,(R Z7667 u88 88),Z1206,Z1206⟩,(R u113 (R Z2521 u97 97) 113),Z3613,(R (R Z5585 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 Z1321 28),(R u49 Z2578 49),Z3735⟩,⟨⟨(R u72 Z285 72),(R (R Z5851 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1553,Z2774,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6440,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u98 Z1957 98),Z2946,(R (R Z5142 u78 78) u96 96)⟩,⟨⟨(R u93 Z1076 93),(R Z7157 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124),Z5430⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5695 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1369 28),(R u113 Z2616 113),Z3799⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6004,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u98 Z1749 98),(R u39 Z2807 39),(R Z4550 u96 96)⟩,⟨⟨Z932,Z6596,Z932,Z932⟩,(R u39 Z2038 39),Z3011,(R (R Z5186 u78 78) u112 112)⟩,⟨⟨(R Z1144 u88 88),Z7492,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2383 45),Z3375,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5739 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 (R u12 Z1421 12) 28),(R Z2675 u124 124),Z3857⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6140 u104 104),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R (R Z1814 u97 97) u103 103),Z2841,(R Z5079 u78 78)⟩,⟨⟨Z971,Z6660,Z971,Z971⟩,Z2175,Z3051,Z5338⟩,⟨⟨Z1170,(R Z7541 u104 104),Z1170,Z1170⟩,(R u49 Z2499 49),Z3506,(R Z5538 u96 96)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5801,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u93 Z1493 93),Z2745,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z6264 u104 104),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,Z1852,Z2877,(R Z5109 u78 78)⟩,⟨⟨(R u28 Z1006 28),(R Z7021 u64 64),(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z2233,Z3209,Z5404⟩,⟨⟨Z1216,(R Z7680 u88 88),Z1216,Z1216⟩,(R u49 Z2526 49),Z3618,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5650 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1341,(R u49 Z2588 49),Z3760⟩,⟨⟨Z300,(R (R Z5860 u60 60) u124 124),Z300,Z300⟩,(R u29 Z1566 29),Z2778,(R Z4426 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6468 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1974 u104 104),(R Z2970 u60 60),(R (R Z5147 u78 78) u96 96)⟩,⟨⟨Z1091,(R (R Z7237 u64 64) u88 88),Z1091,Z1091⟩,(R u109 Z2314 109),Z3325,Z5448⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5705 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1401,Z2640,Z3825⟩,⟨⟨(R u65 Z446 65),Z6020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u98 Z1757 98),Z2818,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨Z953,(R Z6616 u104 104),Z953,Z953⟩,Z2107,(R Z3020 u60 60),(R (R (R Z5190 u60 60) u78 78) u124 124)⟩,⟨⟨Z1148,(R Z7503 u88 88),Z1148,Z1148⟩,(R u45 (R u39 Z2396 39) 45),Z3451,Z5505⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1470 29),(R Z2680 u124 124),Z3873⟩,⟨⟨Z512,Z6172,Z512,Z512⟩,Z1823,Z2847,(R Z5087 u78 78)⟩,⟨⟨Z985,Z6683,Z985,Z985⟩,Z2185,(R u109 (R u93 Z3147 93) 109),Z5353⟩,⟨⟨(R Z1195 u88 88),(R (R Z7545 u64 64) u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2508 113),Z3536,Z5558⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5812,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1502 29),Z2751,Z4258⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z6284,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,(R u98 Z1859 98),(R (R Z2891 u88 88) u104 104),(R Z5113 u78 78)⟩,⟨⟨Z1018,Z7082,Z1018,Z1018⟩,Z2238,(R Z3235 u64 64),(R (R Z5412 u60 60) u124 124)⟩,⟨⟨(R Z1226 u8 8),(R Z7781 u64 64),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u113 Z2550 113),Z3644,(R Z5602 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5622 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1286 93),(R Z7829 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2555 113),Z3680⟩,⟨⟨Z264,Z5839,Z264,Z264⟩,(R u29 Z1507 29),Z2764,(R Z4326 u96 96)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z6404 u88 88),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u109 Z1905 109),(R u49 Z2902 49),(R Z5125 u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z7089,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u12 Z2249 12),Z3259,Z5417⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5661 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1356 u92 92),(R u113 Z2603 113),Z3765⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z5869 u60 60) u124 124),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,(R u93 (R u79 Z1593 79) 93),Z2787,(R (R Z4503 u60 60) u124 124)⟩,⟨⟨Z907,(R Z6488 u88 88),Z907,Z907⟩,(R u39 Z1996 39),Z2990,(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨⟨Z1117,(R Z7324 u104 104),Z1117,Z1117⟩,(R u109 Z2322 109),Z3340,(R Z5460 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1409 u92 92),(R Z2653 u60 60),Z3843⟩,⟨⟨(R u12 Z470 12),Z6080,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1765,(R Z2834 u103 103),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z959,Z6636,Z959,Z959⟩,(R u109 Z2122 109),Z3043,Z5325⟩,⟨⟨Z1155,Z7532,Z1155,Z1155⟩,(R (R Z2457 u16 16) u46 46),Z3489,Z5519⟩⟩,⟨⟨⟨Z139,(R Z5752 u96 96),Z139,Z139⟩,(R u93 Z1484 93),(R u113 Z2714 113),Z3880⟩,⟨⟨(R u79 Z556 79),Z6216,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1828,Z2859,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨Z995,(R Z6798 u104 104),Z995,Z995⟩,Z2203,(R (R Z3182 u46 46) u64 64),Z5378⟩,⟨⟨Z1200,Z7614,Z1200,Z1200⟩,(R u113 Z2515 113),Z3555,(R Z5580 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1304,Z7844,Z1304,Z1304⟩,Z2575,Z3710⟩,⟨⟨(R Z271 u8 8),(R (R Z5847 u60 60) u124 124),(R Z271 u8 8),(R Z271 u8 8)⟩,(R u93 Z1531 93),Z2771,Z4374⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z6428,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,(R (R Z1945 u34 34) u46 46),(R u113 Z2933 113),(R (R (R Z5135 u60 60) u78 78) u124 124)⟩,⟨⟨Z1042,(R Z7094 u64 64),Z1042,Z1042⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3292,Z5425⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5677 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1360,(R u113 Z2613 113),Z3793⟩,⟨⟨(R u79 Z343 79),(R Z5984 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u49 (R u1 Z1675 1) 49),(R u39 Z2801 39),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨Z925,Z6584,Z925,Z925⟩,(R u39 Z2032 39),(R Z2994 u124 124),(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨⟨Z1141,(R (R Z7376 u64 64) u104 104),Z1141,Z1141⟩,(R u109 Z2360 109),Z3357,Z5480⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 (R u12 Z1416 12) 28),Z2664,Z3850⟩,⟨⟨Z495,Z6120,Z495,Z495⟩,Z1799,(R Z2838 u103 103),(R Z5075 u78 78)⟩,⟨⟨Z968,(R Z6651 u64 64),Z968,Z968⟩,(R Z2159 u46 46),(R Z3048 u124 124),Z5334⟩,⟨⟨Z1165,(R Z7538 u64 64),Z1165,Z1165⟩,(R u49 Z2490 49),Z3501,(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,(R u93 Z1489 93),Z2736,(R Z4125 u78 78)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z6244,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,(R u98 Z1846 98),Z2867,(R Z5101 u78 78)⟩,⟨⟨Z999,Z6950,Z999,Z999⟩,Z2224,Z3206,Z5389⟩,⟨⟨Z1208,(R Z7668 u88 88),Z1208,Z1208⟩,Z2522,Z3614,(R Z5587 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5646 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1322 28),(R u49 Z2579 49),Z3756⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u29 Z1554 29),Z2775,(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6444,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u98 Z1967 98),Z2952,(R (R Z5144 u78 78) u96 96)⟩,⟨⟨(R u93 Z1077 93),Z7165,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2302 45),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5696,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u28 Z1370 28),(R u113 Z2617 113),Z3800⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6008,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u98 Z1751 98),Z2809,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z933,(R Z6599 u64 64),Z933,Z933⟩,Z2044,Z3015,(R (R (R Z5187 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z1145 u88 88),(R Z7493 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 (R u39 Z2384 39) 45),Z3382,Z5497⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1424 28),(R Z2676 u124 124),Z3861⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6148,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R Z1815 u97 97),Z2843,(R Z5082 u78 78)⟩,⟨⟨Z972,Z6668,Z972,Z972⟩,(R u98 Z2176 98),(R u45 (R u29 Z3115 29) 45),(R (R Z5349 u60 60) u124 124)⟩,⟨⟨Z1172,(R Z7542 u104 104),Z1172,Z1172⟩,(R u49 Z2505 49),Z3527,(R (R (R Z5539 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5804 u60 60) u124 124),Z194,Z194⟩,(R u93 Z1495 93),Z2748,(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z6268,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1853,(R Z2887 u104 104),(R (R Z5110 u78 78) u112 112)⟩,⟨⟨(R u28 Z1007 28),Z7029,(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z2235,Z3211,(R (R Z5405 u60 60) u124 124)⟩,⟨⟨Z1219,(R (R Z7684 u64 64) u88 88),Z1219,Z1219⟩,(R u49 Z2527 49),Z3619,(R (R Z5595 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5651 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1342,(R u49 Z2589 49),Z3761⟩,⟨⟨(R u39 Z319 39),(R (R Z5861 u60 60) u124 124),(R u39 Z319 39),(R u39 Z319 39)⟩,(R u29 Z1568 29),Z2780,Z4433⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6472 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u39 Z1981 39),Z2978,(R Z5156 u78 78)⟩,⟨⟨Z1095,Z7285,Z1095,Z1095⟩,(R u109 Z2315 109),Z3331,Z5450⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5706 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1404,Z2644,Z3827⟩,⟨⟨(R u65 Z447 65),Z6024,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u98 (R Z1760 u97 97) 98),Z2820,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z954,(R Z6620 u104 104),Z954,Z954⟩,(R u109 Z2110 109),(R Z3023 u60 60),(R (R (R Z5191 u60 60) u78 78) u124 124)⟩,⟨⟨Z1149,(R (R Z7504 u88 88) u104 104),Z1149,Z1149⟩,(R u109 Z2420 109),Z3452,(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1474 29),Z2681,Z3874⟩,⟨⟨(R u12 Z522 12),Z6184,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1824,Z2850,(R Z5088 u78 78)⟩,⟨⟨Z986,Z6684,Z986,Z986⟩,Z2189,(R u109 (R u93 Z3150 93) 109),(R (R Z5360 u60 60) u124 124)⟩,⟨⟨(R Z1196 u88 88),Z7546,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2510 113),Z3545,(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5813,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1503 29),Z2754,Z4297⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z6288,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u98 Z1860 98),(R (R Z2892 u88 88) u104 104),(R Z5114 u78 78)⟩,⟨⟨Z1019,(R Z7083 u88 88),Z1019,Z1019⟩,Z2241,Z3242,Z5413⟩,⟨⟨(R Z1227 u8 8),Z7789,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u113 (R u98 Z2551 98) 113),Z3649,(R Z5604 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5623,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R Z7831 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 (R u98 Z2556 98) 113),Z3697⟩,⟨⟨Z265,(R (R Z5840 u60 60) u124 124),Z265,Z265⟩,(R u29 Z1508 29),Z2768,(R (R Z4357 u60 60) u124 124)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z6416,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,(R u109 Z1906 109),(R u49 Z2907 49),(R Z5126 u78 78)⟩,⟨⟨(R Z1038 u88 88),Z7090,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u12 Z2255 12),Z3260,Z5418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5668,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1357 u92 92),(R u113 Z2604 113),Z3767⟩,⟨⟨(R u72 Z332 72),(R (R Z5870 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u93 Z1594 93),(R u39 Z2795 39),(R Z4518 u96 96)⟩,⟨⟨Z920,(R Z6572 u104 104),Z920,Z920⟩,(R u39 Z1998 39),Z2991,(R Z5177 u78 78)⟩,⟨⟨Z1119,(R (R Z7335 u88 88) u104 104),Z1119,Z1119⟩,(R u109 Z2323 109),Z3341,(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5723 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1410 u92 92),(R Z2654 u60 60),Z3845⟩,⟨⟨(R u12 Z471 12),Z6088,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u39 Z1770 39),Z2835,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z960,Z6640,Z960,Z960⟩,(R Z2133 u97 97),Z3044,Z5328⟩,⟨⟨Z1156,Z7533,Z1156,Z1156⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3491,(R Z5521 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5771 u60 60) u124 124),Z141,Z141⟩,(R u93 Z1485 93),(R u113 Z2720 113),Z3881⟩,⟨⟨(R u79 Z557 79),Z6220,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1835,(R Z2864 u64 64),(R Z5098 u78 78)⟩,⟨⟨Z996,(R (R Z6828 u64 64) u88 88),Z996,Z996⟩,Z2205,Z3195,(R (R Z5379 u60 60) u124 124)⟩,⟨⟨Z1203,(R Z7617 u64 64),Z1203,Z1203⟩,(R u113 Z2517 113),Z3589,(R (R Z5581 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5640 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z7846,Z1307,Z1307⟩,(R u49 Z2576 49),Z3715⟩,⟨⟨(R u72 Z276 72),Z5849,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u93 Z1533 93),Z2772,(R Z4378 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6432,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1948 u46 46),(R u113 Z2934 113),(R Z5137 u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z7111 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2292 u76 76) u124 124),(R (R Z3311 u112 112) u124 124),(R (R Z5428 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5690 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1367 28),(R u113 Z2614 113),Z3794⟩,⟨⟨(R u72 Z380 72),Z5996,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u49 (R u1 Z1678 1) 49),(R u39 Z2803 39),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨Z926,Z6588,Z926,Z926⟩,(R u39 Z2033 39),(R Z2996 u124 124),(R Z5181 u78 78)⟩,⟨⟨(R Z1142 u88 88),(R Z7382 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2361 109),Z3359,(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨Z113,(R Z5736 u96 96),Z113,Z113⟩,(R u28 Z1418 28),Z2666,Z3854⟩,⟨⟨Z505,(R Z6124 u88 88),Z505,Z505⟩,(R (R Z1812 u97 97) u103 103),(R Z2839 u103 103),(R Z5076 u78 78)⟩,⟨⟨Z969,(R Z6652 u64 64),Z969,Z969⟩,Z2166,(R Z3049 u124 124),Z5336⟩,⟨⟨Z1167,(R Z7539 u104 104),Z1167,Z1167⟩,(R u49 Z2493 49),Z3503,Z5530⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5787 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1490 93),Z2742,(R Z4134 u78 78)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z6248 u88 88),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,(R u98 Z1847 98),Z2868,(R Z5102 u78 78)⟩,⟨⟨(R u28 Z1000 28),(R Z6951 u104 104),(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z2225,Z3207,Z5399⟩,⟨⟨Z1210,(R Z7669 u88 88),Z1210,Z1210⟩,(R u49 Z2523 49),Z3615,Z5591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5647 u60 60) u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R u28 Z1323 28),(R u49 Z2586 49),Z3758⟩,⟨⟨(R u72 Z289 72),(R (R Z5857 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u29 Z1555 29),Z2776,Z4414⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6460 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u98 Z1968 98),Z2953,(R (R (R (R Z5145 u60 60) u78 78) u96 96) u124 124)⟩,⟨⟨(R u93 Z1082 93),Z7206,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u45 Z2312 45) u46 46),Z3317,Z5439⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1380,Z2626,Z3811⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z6012,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,(R u98 Z1755 98),Z2815,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z934,(R Z6604 u104 104),Z934,Z934⟩,(R u45 Z2084 45),Z3016,(R Z5188 u78 78)⟩,⟨⟨Z1146,Z7497,Z1146,Z1146⟩,(R u45 Z2385 45),Z3385,(R (R (R Z5500 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5741 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 (R u12 Z1425 12) 28),(R Z2678 u124 124),Z3866⟩,⟨⟨(R Z509 u76 76),Z6156,(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1817 u97 97) u103 103),Z2844,(R Z5084 u78 78)⟩,⟨⟨Z979,Z6676,Z979,Z979⟩,(R u98 Z2177 98),(R u45 (R u29 Z3121 29) 45),Z5350⟩,⟨⟨Z1187,(R Z7543 u104 104),Z1187,Z1187⟩,(R u113 Z2506 113),Z3528,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1497 93),Z2749,(R (R (R Z4179 u60 60) u78 78) u124 124)⟩,⟨⟨(R u12 Z580 12),Z6272,(R u12 Z580 12),(R u12 Z580 12)⟩,Z1854,(R (R Z2889 u88 88) u104 104),(R Z5111 u78 78)⟩,⟨⟨Z1008,Z7039,Z1008,Z1008⟩,Z2236,(R Z3232 u64 64),Z5406⟩,⟨⟨Z1223,(R (R Z7686 u64 64) u88 88),Z1223,Z1223⟩,(R u49 Z2531 49),Z3620,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5657 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1353,(R u49 Z2590 49),Z3762⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R (R Z5863 u60 60) u112 112) u124 124),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,(R u93 Z1590 93),Z2781,Z4445⟩,⟨⟨Z883,(R Z6476 u88 88),Z883,Z883⟩,(R u39 Z1983 39),Z2979,(R (R (R Z5162 u60 60) u78 78) u124 124)⟩,⟨⟨Z1107,Z7311,Z1107,Z1107⟩,(R u109 Z2316 109),Z3335,(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5708 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1406,(R Z2650 u60 60),Z3829⟩,⟨⟨(R Z455 u77 77),Z6052,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u98 (R Z1761 u97 97) 98),Z2822,(R (R (R Z4698 u60 60) u112 112) u124 124)⟩,⟨⟨Z955,(R Z6624 u104 104),Z955,Z955⟩,(R u109 Z2115 109),Z3037,(R Z5192 u78 78)⟩,⟨⟨Z1151,(R Z7505 u88 88),Z1151,Z1151⟩,(R u109 (R u79 Z2421 79) 109),Z3455,(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5748 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1475 29),(R u49 Z2682 49),Z3875⟩,⟨⟨(R u79 Z550 79),(R Z6188 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1825,Z2852,(R (R Z5091 u78 78) u96 96)⟩,⟨⟨Z988,Z6696,Z988,Z988⟩,Z2197,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5370 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z1197 u88 88),Z7559,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2511 113),Z3546,(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5814 u60 60) u124 124),Z247,Z247⟩,(R u29 Z1504 29),Z2757,Z4298⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6369 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1864,Z2893,(R Z5115 u78 78)⟩,⟨⟨Z1025,Z7086,Z1025,Z1025⟩,Z2242,Z3243,Z5414⟩,⟨⟨(R u29 Z1255 29),(R (R Z7802 u64 64) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2552 113),Z3651,(R (R (R Z5605 u60 60) u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18339 ok18339)
