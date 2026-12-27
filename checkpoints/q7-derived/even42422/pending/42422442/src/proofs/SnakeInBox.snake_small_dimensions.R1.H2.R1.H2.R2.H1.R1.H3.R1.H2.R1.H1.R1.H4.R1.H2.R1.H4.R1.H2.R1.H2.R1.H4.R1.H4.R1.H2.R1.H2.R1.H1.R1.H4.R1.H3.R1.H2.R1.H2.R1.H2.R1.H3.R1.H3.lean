import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34327 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 8264852997332330070040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 16846028880) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 7305658333195195957270) (lf 7986798663) (lf 7986798663))) (node (node (lf 83572548509828) (lf 954846689523949592) (lf 83572548509828) (lf 83572548509828)) (node (lf 3154485291) (lf 8265105201110486532124) (lf 3154485291) (lf 3154485291)) (node (lf 5436432455) (lf 1130511270958104632) (lf 5436432455) (lf 5436432455)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 44533509398537) (lf 1008913530458210348) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622097) (lf 7822284277342989189172) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104419557713788950) (lf 7969669054559328321544) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3416479) (lf 9076689888258703278118) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 7822104113566684741648) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703129) (lf 747682759824424974) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 7969732107153134878732) (lf 15101305045) (lf 15101305045)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 126458200121538) (lf 90170355744804) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449976939) (lf 9002983967960930648086) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 878307490923020316) (lf 9731940491) (lf 9731940491)) (node (lf 59926403964941) (lf 7822230222052832739358) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 1130522266879852612) (lf 5436416017) (lf 5436416017)) (node (lf 16577880279) (lf 17181769832) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 98960878886964) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 1008922871206674504) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 7969732104954111623176) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 1071957873766367280) (lf 3277077) (lf 3277077))) (node (node (lf 963857191877664902) (lf 711647910793822224) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564827) (lf 140754333843470) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 101164599672846) (lf 141302345490649) (lf 141302345490649)) (lf 3408207))) (node (node (node (lf 13221798021) (lf 810727102260609040) (lf 13221798021) (lf 13221798021)) (node (lf 319495) (lf 7084261378811794538524) (lf 319495) (lf 319495)) (node (lf 44535120437257) (lf 1130504672680280102) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204107) (lf 783713199668355102) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062952877763674252) (lf 7895990184446622285868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 1130538759688732742) (lf 1744981) (lf 1744981)) (node (lf 16443449529) (lf 1044925280483147812) (lf 16443449529) (lf 16443449529))) (node (node (lf 46730922074117) (lf 954868679756505152) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702859460773) (lf 882790748243132424) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272279) (lf 140746615554056) (lf 15101272279) (lf 15101272279)) (node (lf 3375401) (lf 140751984590896) (lf 3375401) (lf 3375401))) (node (node (lf 101715094462613) (lf 8264925050528321617936) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 747682760361295894) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 82473304375316) (lf 1990885) (lf 1990885)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 702645109250031640) (lf 13355901063) (lf 13355901063)) (node (lf 7046897703) (lf 7895990175650529263644) (lf 7046897703) (lf 7046897703)) (node (lf 14027415749) (lf 138001057775664) (lf 14027415749) (lf 14027415749)) (node (lf 140753462198504) (lf 107764488110136) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 6420178585566483398790) (lf 1008895937332641822) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 7084360467899201519662) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 1130538761970434152) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636552814) (lf 1153056755543883812) (lf 25636552814) (lf 25636552814))) (node (node (lf 117108257235077) (lf 963886874261880899) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396146674166186006) (lf 698136016963354636) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1827027) (lf 7969930263337716285448) (lf 1827027) (lf 1827027)) (node (lf 3408183) (lf 1153030369411907652) (lf 3408183) (lf 3408183))) (node (node (lf 221203) (lf 5829873772398985314328) (lf 221203) (lf 221203)) (node (lf 1441187618913452080) (lf 11006148635) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 140747420860436) (lf 7852564549) (lf 7852564549)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 157232243359766) (lf 774702703623634968) (lf 157232243359766) (lf 157232243359766)) (node (lf 1613893) (lf 15570526312) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 828744798566744086) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 1008889885857701912) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 774706002158518302) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 1130517868027969592) (lf 5436399631) (lf 5436399631)) (node (lf 16443662517) (lf 118761215164496) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605750792) (lf 107214061240366) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 963869282075738164) (lf 4362477585) (lf 4362477585)) (node (lf 122610110881991) (lf 9127198728) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567))) (node (node (lf 5838725143) (lf 6346382602065745772560) (lf 5838725143) (lf 5838725143)) (node (lf 105565532881048) (lf 828747553117241358) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832803997) (lf 972854491231944716) (lf 14832803997) (lf 14832803997)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 684626312694005776) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 882795697320525860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 91270471270436) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 954852741669879836) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 7822284265248361283614) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206673) (lf 1130538759554515012) (lf 15101206673) (lf 15101206673)) (node (lf 16577896633) (lf 135256305746036) (lf 16577896633) (lf 16577896633))) (node (node (lf 12013723795) (lf 963869287243235380) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1130484879457419272) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 7231871349203642138632) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375389) (lf 972885277557686320) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301653) (lf 6420241635954756255760) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 137998641790996) (lf 2056371) (lf 2056371)) (node (lf 141302345474257) (lf 118756785979406) (lf 141302345474257) (lf 141302345474257)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 79169669324816) (lf 4764803079) (lf 4764803079)) (node (lf 95668720124038) (lf 8264852999531353325596) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333810761) (lf 936839992360697894) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 134151559610406) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080514063) (lf 864780749256523806) (lf 2080514063) (lf 2080514063)) (node (lf 26941189349415) (lf 7822230229749414133804) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610181) (lf 1130531063778312272) (lf 64327403610181) (lf 64327403610181)) (node (lf 15638143161) (lf 7969822192339821985828) (lf 15638143161) (lf 15638143161))) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 936833943771676680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272217) (lf 7969822176946659196936) (lf 15101272217) (lf 15101272217)) (node (lf 3391789) (lf 7969876246530466807864) (lf 3391789) (lf 3391789))) (node (node (lf 119309428007063) (lf 7896017190651223769104) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 1130511268676403222) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 3473755))) (node (node (node (lf 1677860873) (lf 774708756306296856) (lf 1677860873) (lf 1677860873)) (node (lf 7046832165) (lf 7822230220953321111580) (lf 7046832165) (lf 7046832165)) (node (lf 15906513093) (lf 114359611818032) (lf 15906513093) (lf 15906513093)) (node (lf 140753327947984) (lf 127555697705016) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 783713206245908614) (lf 878297596391964716) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 8264952088618760306734) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105569) (lf 936839987327270950) (lf 2105569) (lf 2105569))) (node (node (lf 117110136348821) (lf 1008922871206674499) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396180759026647062) (lf 85221546786828) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1728715) (lf 1153040260990173192) (lf 1728715) (lf 1728715)) (node (lf 3522871) (lf 8560262135479863541828) (lf 3522871) (lf 3522871))) (node (node (lf 1269899) (lf 7084252369413516525592) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 16845684774) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241445) (lf 107762206408726) (lf 15638241445) (lf 15638241445)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 6641611576436974796824) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 16846274670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1107967979624464406) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 878288799225069596) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 6641611579735509680158) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 1130534360702631992) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 17181573200) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697059465) (lf 1008901984982138926) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 8265105214304626065460) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 114358336749576) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 1153049059096592422) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 702640711539064848) (lf 118208171548823) (lf 118208171548823)) (node (lf 1414163271698956314) (lf 1130517865209397262) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 14967038111) (lf 82472901722126) (lf 14967038111) (lf 14967038111)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 734173610343907344) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 963853888912949272) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 1062939682415673380) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 114360215797796) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537279629) (lf 963859940924637212) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 963857187447832606) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130522267014070342) (lf 5839167571) (lf 5839167571)) (node (lf 16577798361) (lf 6789149506826970382372) (lf 16577798361) (lf 16577798361))) (node (node (lf 15944596496403) (lf 1008905283517022260) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 738675560167014408) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 1153012773199069192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 140750776483888) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 7822194185559232315408) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 936833944576983060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 7969741115451901263886) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 9597689991) (lf 9597689991)) (node (lf 3288653861) (lf 774704902646890524) (lf 3288653861) (lf 3288653861)) (node (lf 99135164195684672269221896) (lf 1130531060959739942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248936173) (lf 13153894448) (lf 17248936173) (lf 17248936173))) (node (node (lf 3154370575) (lf 86866250981406) (lf 3154370575) (lf 3154370575)) (node (lf 61026184060967) (lf 7822284272944942678060) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632900) (lf 1044953871208480856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153056760108089528) (lf 1153029267752779812) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825623079) (lf 1130531058946473992) (lf 3825623079) (lf 3825623079)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 3457327) (lf 1153035866164822072) (lf 3457327) (lf 3457327))) (node (node (lf 828746454143238280) (lf 7896071233846752313360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 1130517865746268182) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851)) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 783709902542848024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825606665) (lf 7822284264148849655836) (lf 3825606665) (lf 3825606665)) (node (lf 15906611397) (lf 138004279394352) (lf 15906611397) (lf 15906611397)) (node (lf 7986896979) (lf 114362363281476) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854093) (lf 94568939323436) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 8265006131814288850990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 7969633025762309292040) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1107976775717486630) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957885309074) (lf 1008923977362178134) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 936833944040112140) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1153055654153191432) (lf 1663131) (lf 1663131)) (node (lf 3473723) (lf 9076734941847163109446) (lf 3473723) (lf 3473723))) (node (node (lf 10478164998020038606868) (lf 8264843990133075312664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 13153894427) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 134150485868566) (lf 16443547813) (lf 16443547813)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 7895990173451506008088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 2097179) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1153029266813255702) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 783712101566103580) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 7895990176750040891422) (lf 26941055131661) (lf 26941055131661)) (node (lf 1504262754050555918) (lf 1130512371275055172) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986896983) (lf 135254426697816) (lf 7986896983) (lf 7986896983))) (node (node (lf 936828446616682632) (lf 864790095440904244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 7896161332227578953792) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 135249057988616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457297) (lf 891813885987192880) (lf 3457297) (lf 3457297))) (node (node (lf 711652314142883974) (lf 6346391609265000529936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548443) (lf 1071941932995690510) (lf 1548443) (lf 1548443)) (node (lf 193520556802136) (lf 1153003977508569102) (lf 193520556802136) (lf 193520556802136)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 878296495001272336) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 8265105198911463276568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 91262686642203) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 134151425392676) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 1008892084880957468) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 8265105202209998159902) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1071965573368102982) (lf 14295916691) (lf 14295916691)) (node (lf 17248985305) (lf 1153012775078117412) (lf 17248985305) (lf 17248985305))) (node (node (lf 15944596496389) (lf 105557948653632) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916265447589) (lf 85221278351368) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 936823494652854280) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3440927) (lf 140751447654448) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028832560988180) (lf 7084333429808762830864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 1130537656821645332) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 140747018207246) (lf 942183) (lf 942183)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 1008885487810928656) (lf 10134610055) (lf 10134610055)) (node (lf 3825606695) (lf 6641611578635998052380) (lf 3825606695) (lf 3825606695)) (node (lf 876619) (lf 1130538757541249062) (lf 876619) (lf 876619)) (node (lf 17248936145) (lf 15570108464) (lf 17248936145) (lf 17248936145))) (node (node (lf 96216999387271) (lf 954870333990141982) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142049619144025096206) (lf 1008900880974020652) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 119311307530437) (lf 1071984265065775208) (lf 119311307530437) (lf 119311307530437)) (node (lf 208914994790460) (lf 1153040262869221412) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 86321931657349) (lf 117660831105096) (lf 86321931657349) (lf 86321931657349)) (node (lf 7986421799) (lf 1130537656016338952) (lf 7986421799) (lf 7986421799)) (node (lf 1810643) (lf 7674737322161552801800) (lf 1810643) (lf 1810643)) (node (lf 3424565) (lf 1153049060304551992) (lf 3424565) (lf 3424565))) (node (node (lf 972878684850667656) (lf 1008885487811231760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 1071941933532561430) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 738671705970737172) (lf 7852597349) (lf 7852597349)) (lf 3490145))) (node (node (node (lf 684626317392527492) (lf 864774695835664408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606016802824) (lf 963856087936204828) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1062963874826322060) (lf 138005084799024) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9224480056519836713138) (lf 135253084520516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 954857689941966892) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622125) (lf 7896161322331974303790) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003799) (lf 6124985639985762959368) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 6420151563962208682000) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 1130485979371716622) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 9395634188) (lf 6510321693) (lf 6510321693)) (node (lf 3375425) (lf 1153049061244076102) (lf 3375425) (lf 3375425))) (node (node (lf 121506572181645) (lf 7084261376612771282968) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 13288824902) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 7305649325995941199894) (lf 7986815079) (lf 7986815079)) (lf 3342701))))) (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 6420241640352802766872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 14496235547) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 7674593214670058078230) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 963853888912908312) (lf 1006739467) (lf 1006739467)) (node (lf 3020251147) (lf 6420241643651337650206) (lf 3020251147) (lf 3020251147)) (node (lf 7449747531) (lf 891813891691561016) (lf 7449747531) (lf 7449747531)) (node (lf 7852433461) (lf 134153707094086) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035244958226898321416) (lf 810743601377476654) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362477613) (lf 7896071253637961613364) (lf 4362477613) (lf 4362477613)) (node (lf 12618104419557713690646) (lf 1153003977105915912) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3449251) (lf 1153030367398641702) (lf 3449251) (lf 3449251))) (node (node (lf 1677910023) (lf 7895891089861657165840) (lf 1677910023) (lf 1677910023)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 747674507178983436) (lf 1843421) (lf 1843421)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 117661100425350) (lf 137999715532836) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315742763) (lf 9076770944255903072278) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293049483) (lf 89620667236380) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 7896017198347805163550) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 1044942876092203076) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 135255768875116) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 107214463893556) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1008923970718318664) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 9002749773083725561864) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375385) (lf 1107986671322202160) (lf 3375385) (lf 3375385))) (node (node (lf 963857191810515078) (lf 7822131135164449013776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 9932333076) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 107761669537806) (lf 141302345490641) (lf 141302345490641)) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 864780748316999696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154436103) (lf 711654507863588892) (lf 3154436103) (lf 3154436103)) (node (lf 57730333745221) (lf 1130511269750145062) (lf 57730333745221) (lf 57730333745221)) (node (lf 909419) (lf 114360350015526) (lf 909419) (lf 909419))) (node (node (lf 1140973579) (lf 783715955963707422) (lf 1140973579) (lf 1140973579)) (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610195) (lf 140754334302278) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248887001) (lf 1098968476816900132) (lf 17248887001) (lf 17248887001))) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1130511267736879112) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 7231952413996934955016) (lf 14564384921) (lf 14564384921)) (node (lf 3457321) (lf 1099005860212703280) (lf 3457321) (lf 3457321))) (node (node (lf 119307280507029) (lf 7084360451406527102992) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 1130494776001740822) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 7969669061156398088212) (lf 1876163) (lf 1876163)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 878287699444989976) (lf 13356032135) (lf 13356032135)) (node (lf 7046750217) (lf 8264925057125391384604) (lf 7046750217) (lf 7046750217)) (node (lf 14027415693) (lf 138001863180336) (lf 14027415693) (lf 14027415693)) (node (lf 130857723298000) (lf 108863999754296) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 711647915559436422) (lf 1008893184392585246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971431) (lf 810743595270570030) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 140754334580840) (lf 121510330671253) (lf 121510330671253)) (node (lf 3129462) (lf 828753594659766310) (lf 3129462) (lf 3129462))) (node (node (lf 117110136316053) (lf 963886881576763476) (lf 117110136316053) (lf 117110136316053)) (node (lf 1396180759429398566) (lf 10403020812) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (node (lf 3424567) (lf 7969930296323065118788) (lf 3424567) (lf 3424567))) (node (node (lf 1286299) (lf 6346382606463792283672) (lf 1286299) (lf 1286299)) (node (lf 1441187618913452080) (lf 11007123492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 90170020102166) (lf 15906709733) (lf 15906709733)) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 157232243359758) (lf 7822194189957278826520) (lf 157232243359758) (lf 157232243359758)) (node (lf 11953940565910847266882) (lf 16846225512) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 891795194289455126) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 1008913529116033048) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 7822194193255813709854) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 1130522266074546232) (lf 7449747471) (lf 7449747471)) (node (lf 134706483601589) (lf 127557308317776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10035389090457605734408) (lf 954858784151855150) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 434227) (lf 1008905279020531764) (lf 434227) (lf 434227)) (node (lf 135804250415303) (lf 101164197019656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 8781623047872106397734) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301523) (lf 6420169578360718196752) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 1130504671069667342) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 7969930265536739541004) (lf 1810589) (lf 1810589)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 878285499884830736) (lf 4630618117) (lf 4630618117)) (node (lf 3557138469) (lf 7896071238244798824472) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 891802896575283236) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 11006246948) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 954848888547205148) (lf 95117487743109) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 7896071241543333707806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712273) (lf 936857584546742342) (lf 1712273) (lf 1712273)) (node (lf 17249001705) (lf 17181868148) (lf 17249001705) (lf 17249001705))) (node (node (lf 14161207443) (lf 963869282075697204) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 1130485978969063432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348761) (lf 7674593206973476683784) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391773) (lf 140750642249776) (lf 3391773) (lf 3391773))) (node (node (lf 48929945346069) (lf 6641602564839673528336) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 1130504671472320532) (lf 1400987) (lf 1400987)) (node (lf 141302345441489) (lf 135249460641806) (lf 141302345441489) (lf 141302345441489)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 79169669586960) (lf 1543626759) (lf 1543626759)) (node (lf 126455515504802) (lf 6420241642551826022428) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852041) (lf 1130517866820010022) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 135251071254566) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 864777994370547742) (lf 3154255887) (lf 3154255887)) (node (lf 26941189349391) (lf 7896017206044386557996) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972254741) (lf 1071971070926241872) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913527000) (lf 8560118002699601379364) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 83418980840614172431630340) (lf 1008911876090232867) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 1130517864806744072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638552) (lf 8560117987306438590472) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440941) (lf 1153029269094957112) (lf 3440941) (lf 3440941))) (node (node (lf 101715094446217) (lf 8264952072126085890064) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 891797948437413910) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 114359142055956) (lf 1892515) (lf 1892515)) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 774702703288090648) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 7896017197248293535772) (lf 3825508361) (lf 3825508361)) (node (lf 14027366541) (lf 138002668585008) (lf 14027366541) (lf 14027366541)) (node (lf 1990771) (lf 135252279214136) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855780147877691534) (lf 864786790799114286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 7674476113383164837896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105537) (lf 972868784883105830) (lf 2105537) (lf 2105537))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 882790748511567884) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1153049057083326472) (lf 2056403) (lf 2056403)) (node (lf 3359035) (lf 1153040265016705092) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 702645109585575960) (lf 1286173) (lf 1286173)) (node (lf 141300197728441) (lf 1269808) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 108861718052886) (lf 15906676933) (lf 15906676933)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 7084333434206809341976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369674949) (lf 16846323828) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 140747555078166) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 774708756574732316) (lf 24740152582155) (lf 24740152582155)) (node (lf 8633859947400709554314) (lf 7084333437505344225310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754050588742) (lf 1130537659237564472) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 134705544077493) (lf 127557845188696) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697043081) (lf 1008901980485607470) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 954868679756546112) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 118756383326216) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 1153052357631524902) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879239) (lf 7822122127965194256400) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 1130522263255973902) (lf 1564861) (lf 1564861)) (node (lf 123160269340830) (lf 6124994650483552600078) (lf 123160269340830) (lf 123160269340830)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 711647910458277904) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 1008889885857742872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 1071946881670430756) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639370194860933164) (lf 118758262374436) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11611021453) (lf 963856087936163868) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125925) (lf 1008893184392626206) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 1044943975603830854) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577798329) (lf 7969741127546529169444) (lf 16577798329) (lf 16577798329))) (node (node (lf 29138736029715) (lf 1008905279020490804) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 1130493675550572552) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972287513) (lf 828737101985349640) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 972891874627551280) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846101) (lf 7895981161854204739600) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 1130522263658627092) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 1153012773601722382) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 963849490866135056) (lf 10134560903) (lf 10134560903)) (node (lf 3825524773) (lf 7822194192156302082076) (lf 3825524773) (lf 3825524773)) (node (lf 99135754527527676485877768) (lf 1071947981182058534) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960209) (lf 13288128560) (lf 16040960209) (lf 16040960209))) (node (node (lf 87420906365067) (lf 107212987498526) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 7896071249239915102252) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 1130531064315183192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153055660596461752) (lf 7969885242734605287460) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 99516339626131) (lf 116553870278723) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825623063) (lf 1130533257969762312) (lf 3825623063) (lf 3825623063)) (node (lf 614427) (lf 7969876220142187741192) (lf 614427) (lf 614427)) (node (lf 3506479) (lf 8560262128882793775160) (lf 3506479) (lf 3506479))) (node (node (lf 972861642219094152) (lf 8265006115321614434320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 1130522263792844822) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 135249863294996) (lf 1990819) (lf 1990819)) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 810737553325326360) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897713) (lf 7896071240443822080028) (lf 7046897713) (lf 7046897713)) (node (lf 15906414733) (lf 129752774836272) (lf 15906414733) (lf 15906414733)) (node (lf 7986896947) (lf 118760409858116) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 94562832375852) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 954858784151896110) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 8781289765007005958152) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 140748628820006) (lf 3187075) (lf 3187075))) (node (node (lf 7822230218758660702340) (lf 5756068777307456864272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532537) (lf 1130531059214909452) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 78074720927756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506491) (lf 1153035867104346182) (lf 3506491) (lf 3506491))) (node (node (lf 10478164998020038606860) (lf 6346391613663047041048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922748) (lf 13154607172) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 8264925054926368129048) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 2097307) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 7674737329858134196246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9887652990688889487364) (lf 810737553593761820) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416811) (lf 8264925058224903012382) (lf 59926672416811) (lf 59926672416811)) (node (lf 1504262753647902734) (lf 936856485035114564) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 974963) (lf 17181638744) (lf 974963) (lf 974963))) (node (node (lf 114358941237388) (lf 864790088998453300) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638579221) (lf 8265096213702441074752) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 17180983304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490065) (lf 936849882931986480) (lf 3490065) (lf 3490065))) (node (node (lf 7895918115861830975622) (lf 6420178585559972954128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 1130534357884059662) (lf 2056381) (lf 2056381)) (node (lf 193520556802128) (lf 90169483231246) (lf 193520556802128) (lf 193520556802128)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 783705503086960656) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 6346391615862070296604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 91269867372582) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 135250937036836) (lf 1941733) (lf 1941733))) (node (node (lf 11611119757) (lf 1008913529384468508) (lf 11611119757) (lf 11611119757)) (node (lf 846771849111306380) (lf 6641611587432091074604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 1130534361642156102) (lf 16309215443) (lf 16309215443)) (node (lf 17248985273) (lf 828752495148138532) (lf 17248985273) (lf 17248985273))) (node (node (lf 29139004497941) (lf 107215269199936) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 137997836484616) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509781) (lf 972852292208689160) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473695) (lf 1044953867785797680) (lf 3473695) (lf 3473695))) (node (node (lf 10330573028832560988168) (lf 783705504831881232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 10066550806) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 7969930266636251168782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 1008885487811190800) (lf 11208351879) (lf 11208351879)) (node (lf 3288653833) (lf 7084333436405832597532) (lf 3288653833) (lf 3288653833)) (node (lf 614411) (lf 140748628738075) (lf 614411) (lf 614411)) (node (lf 17248919785) (lf 16375513136) (lf 17248919785) (lf 17248919785))) (node (node (lf 96217938927759) (lf 963857187447791646) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328842871013457958) (lf 7896161321232462676012) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134704470319301) (lf 1130534363923857512) (lf 134704470319301) (lf 134704470319301)) (node (lf 208914994659388) (lf 9003056033251550101540) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 99516339658901) (lf 123151745351715) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986421783) (lf 1130538755527983112) (lf 7986421783) (lf 7986421783)) (node (lf 1810635) (lf 7969885227341442498568) (lf 1810635) (lf 1810635)) (node (lf 3506485) (lf 9076897063737167347768) (lf 3506485) (lf 3506485))) (node (node (lf 972878684850651272) (lf 7896161305839299887120) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 1130534358420930582) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1153011674492731412) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 79174032212100) (lf 878307490654584856) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940896786848202760) (lf 1008892084880998428) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1062970472298791052) (lf 17180262427) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2007157) (lf 17181474884) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 963864884029186092) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 8265096203806836424750) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 82472499068936) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1153022670817132582) (lf 3293443) (lf 3293443))) (node (node (lf 17044108140563) (lf 6641512492847125954576) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 10403037198) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 114358605185036) (lf 761941) (lf 761941)) (node (lf 3408193) (lf 8560262142076933308496) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 711652308840333336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 16845946950) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 7969732112650693017622) (lf 7047274567) (lf 7047274567)) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 14496784472) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8781397859094644441110) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 1008889885857439768) (lf 5033271307) (lf 5033271307)) (node (lf 7181033515) (lf 6641602572536254922782) (lf 7181033515) (lf 7181033515)) (node (lf 5436432399) (lf 1130512370469748792) (lf 5436432399) (lf 5436432399)) (node (lf 13724904574675183108148) (lf 135253218738246) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389073414974177288) (lf 864786796906020910) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 8265006135112823734324) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419007622332438) (lf 90169080578056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 7969930279830390702118) (lf 3482023) (lf 3482023))) (node (node (lf 5838675991) (lf 8264825971336519286800) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 85221681004558) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 828739301008605196) (lf 15101304989) (lf 15101304989)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 126457193447558) (lf 828752501791981604) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 1153040261929697302) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 85766739353628) (lf 10537246859) (lf 10537246859)) (node (lf 59926672416805) (lf 8264952079822667284510) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 1130531062973005892) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805928259798) (lf 135255903092846) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3422724115) (lf 954862087988478004) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 8265105231896812109908) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 1153011673687425032) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 140749836845104) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 7895918111459421437968) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 10403086356) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 108861181181966) (lf 123709890961617) (lf 123709890961617)) (lf 3293523))) (node (node (node (lf 1006706695) (lf 864770297789153296) (lf 1006706695) (lf 1006706695)) (node (lf 6912598055) (lf 7822131141761518780444) (lf 6912598055) (lf 6912598055)) (node (lf 48933166948361) (lf 891803996086911014) (lf 48933166948361) (lf 48933166948361)) (node (lf 909415) (lf 118758396592166) (lf 909415) (lf 909415))) (node (node (lf 1140973575) (lf 810737553727979550) (lf 1140973575) (lf 1140973575)) (node (lf 1062952877763625100) (lf 7084360466799689891884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972369429) (lf 1130522267685158992) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248886969) (lf 1107975676205858852) (lf 17248886969) (lf 17248886969))) (node (node (lf 29139004465157) (lf 963875879145439267) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 891797947497889800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 7305739390291907379208) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 140753058463792) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462601) (lf 810727102596153360) (lf 101715094462601) (lf 101715094462601)) (node (lf 499757) (lf 85222217875478) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 9932505108) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 711652308504789016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825606693) (lf 7084360458003596869660) (lf 3825606693) (lf 3825606693)) (node (lf 15906463941) (lf 108862053597232) (lf 15906463941) (lf 15906463941)) (node (lf 140753462198480) (lf 114361557975096) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 783705509597364358) (lf 1008913529518686238) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971407) (lf 7822230230848925761582) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 1130534364192292972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3129454) (lf 882796790993518630) (lf 3129454) (lf 3129454))) (node (node (lf 99516339626117) (lf 1008922871206674467) (lf 99516339626117) (lf 99516339626117)) (node (lf 1396180759429398550) (lf 738675560435449868) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 2056415) (lf 1153035862943596552) (lf 2056415) (lf 2056415)) (node (lf 3473719) (lf 8560226106682844512324) (lf 3473719) (lf 3473719))) (node (node (lf 1302683) (lf 6420169582758764707864) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 16845668388) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 10066722838) (lf 16443580645) (lf 16443580645)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 7895981166252251250712) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 15838961772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 936831191234248726) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 734173611149213724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 7449698375) (lf 1130531062167699512) (lf 7449698375) (lf 7449698375)) (node (lf 16443547861) (lf 134154378182736) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724190736521) (lf 963865983540813870) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557187603) (lf 7896161325630509187124) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 107761266884616) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 1153040263003439142) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 6641530507245635469328) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 1130512367651176462) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 8707800028486463782924) (lf 15101321431) (lf 15101321431)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 8265006119719660945432) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1130512369127571492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 101166076067876) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 954870333855924252) (lf 9731940485) (lf 9731940485)) (node (lf 90673421238059478307651620) (lf 8265006123018195828766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 1130517868967493702) (lf 15101206673) (lf 15101206673)) (node (lf 17249001689) (lf 17181884534) (lf 17249001689) (lf 17249001689))) (node (node (lf 7748434236364146507923) (lf 963877534721294388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 10402988040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106505241) (lf 7969741112153366380552) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440925) (lf 972886377069330480) (lf 3440925) (lf 3440925))) (node (node (lf 48929945346057) (lf 7084324422609508073488) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 1130511268542185492) (lf 2056363) (lf 2056363)) (node (lf 9445746397716005191888) (lf 17181032462) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 107212047974416) (lf 2617368583) (lf 2617368583)) (node (lf 126455045701766) (lf 6641602571436743295004) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 1130522264866586662) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877742) (lf 17181229094) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080497675) (lf 878307491057238046) (lf 2080497675) (lf 2080497675)) (node (lf 61026184060971) (lf 8264952087519248678956) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327403610133) (lf 1130534362313244752) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153056760913395896) (lf 7305793448880598712356) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 86321931657363) (lf 1008911880586788928) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1130522262853320712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 9002839845076273135624) (lf 761931) (lf 761931)) (node (lf 3457325) (lf 1153030368606601272) (lf 3457325) (lf 3457325))) (node (node (lf 119307280490633) (lf 864770298124697616) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559197) (lf 1130512368188047382) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 118757188632596) (lf 1990891) (lf 1990891)) (lf 3539291))) (node (node (node (lf 4899086345) (lf 878296495538143256) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 8264952078723155656732) (lf 7046897701) (lf 7046897701)) (node (lf 14832771213) (lf 138003205521456) (lf 14832771213) (lf 14832771213)) (node (lf 7986913395) (lf 17181376568) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 7822284274044454305838) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1152998479547695112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1044926379994775590) (lf 17248821441) (lf 17248821441))) (node (node (lf 6641530511650192507012) (lf 1008923970718318627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 891797947766325260) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1153051256106614792) (lf 1728667) (lf 1728667)) (node (lf 3391803) (lf 7969930297422576746566) (lf 3391803) (lf 3391803))) (node (node (lf 10478020865789331144716) (lf 7822122132363240767512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 2056240) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 783709902878392344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295801989) (lf 16510050422) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 9076626829067826954262) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 878296495806578716) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 783713201413275678) (lf 1417261) (lf 1417261)) (node (lf 1504246260973486094) (lf 1130538758749208632) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1103514964915290292) (lf 129756868477016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 79724123619464) (lf 1008913530592428078) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 963875879145504832) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 127552476479496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 1153055656166457382) (lf 3326221) (lf 3326221))) (node (node (lf 118208171532435) (lf 7895909104260166680592) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1044920335231418382) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 675618012652552206) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 878288798419763216) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 7896161310237346398232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 140748494503963) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941739) (lf 127554355527716) (lf 1941739) (lf 1941739))) (node (node (lf 95118293049477) (lf 963877533110681628) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 7896161313535881281566) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1130531063107223622) (lf 14430150867) (lf 14430150867)) (node (lf 16577667257) (lf 8560036937906308562980) (lf 16577667257) (lf 16577667257))) (node (node (lf 46730922074131) (lf 1008913530995081268) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 747682759421771784) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287234073) (lf 882780298319101960) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359007) (lf 1044949469739221040) (lf 3359007) (lf 3359007))) (node (node (lf 10330428896601853558792) (lf 8264916043329066860560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 1044920335634071572) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564909264) (lf 828740400520232974) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 963849490866397200) (lf 11208302727) (lf 11208302727)) (node (lf 2617548809) (lf 7895981168451274506268) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 1130534359494672422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17248936169) (lf 13959299120) (lf 17248936169) (lf 17248936169))) (node (node (lf 96216999387275) (lf 954849988058570782) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 1130537661385048152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 1153030367264423972) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 116561319460936) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986421811) (lf 1071941932593037320) (lf 7986421811) (lf 7986421811)) (node (lf 1558296054108602394) (lf 8560172030501967134728) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3375413) (lf 9002983986652628320312) (lf 3375413) (lf 3375413))) (node (node (lf 972878684850667668) (lf 954842291477479440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864795044384964764) (lf 1044920335768289302) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8929278100447367282850) (lf 17181081620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 810731500307120152) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832137) (lf 8265006121918684200988) (lf 7046832137) (lf 7046832137)) (node (lf 1062970472298791108) (lf 130852286480432) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880275) (lf 127556503011396) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 107213927022636) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 963865983540854830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1152999579059339272) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7231952430489609371686) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 5829855753602429288464) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 1062934733606715404) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 7674512144379207122956) (lf 6510321749) (lf 6510321749)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 6420178589958019465240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 16845930564) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455)) (lf 3260781)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 2097403) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 1153030366324899862) (lf 1908967) (lf 1908967))) (node (node (lf 86321394720907) (lf 864780749122306076) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 7084360459103108497438) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130517868833275972) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 134155988795496) (lf 974951) (lf 974951))) (node (node (lf 114358941237384) (lf 878307492533633076) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864371) (lf 8265105220901695832128) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 738665108900970504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522833) (lf 972878680487821360) (lf 3522833) (lf 3522833))) (node (node (lf 963857191877664914) (lf 6641539514444890226704) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564851) (lf 1107970730014720014) (lf 1564851) (lf 1564851)) (node (lf 193520556769360) (lf 91268994875406) (lf 193520556769360) (lf 193520556769360)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 878297594512916496) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 137999849750566) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 17181212708) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 774708756708950046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 7084333445201925619756) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 1130537660177088582) (lf 14430134419) (lf 14430134419)) (node (lf 16443580633) (lf 891802890870849572) (lf 16443580633) (lf 16443580633))) (node (node (lf 46731190542357) (lf 954868679756480547) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 828747552714588168) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 1044909887320358920) (lf 14564384981) (lf 14564384981)) (node (lf 3490079) (lf 1062968266563715120) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028832560971784) (lf 7822203192758487072784) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 10403102742) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1153035863346249742) (lf 1892581) (lf 1892581)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 7046832167) (lf 783712101901647900) (lf 7046832167) (lf 7046832167)) (node (lf 1925323) (lf 140748629696550) (lf 1925323) (lf 1925323)) (node (lf 15906709713) (lf 16509747248) (lf 15906709713) (lf 15906709713))) (node (node (lf 96217938911371) (lf 963877533244899358) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328842871013457934) (lf 8265096202707324796972) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 117112149942421) (lf 1099005862830047336) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914457788476) (lf 1153049058962374692) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 117108525703317) (lf 123151745351747) (lf 117108525703317) (lf 117108525703317)) (node (lf 7986372631) (lf 140747891343368) (lf 7986372631) (lf 7986372631)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413)) (node (lf 3522869) (lf 7674737355146901635140) (lf 3522869) (lf 3522869))) (node (node (lf 237595) (lf 8265096187314162008080) (lf 237595) (lf 237595)) (node (lf 105565935485086) (lf 1130537656955863062) (lf 105565935485086) (lf 105565935485086)) (node (lf 7852630117) (lf 747678905225494548) (lf 7852630117) (lf 7852630117)) (lf 3539297))) (node (node (node (lf 83572078723204) (lf 83567716098072) (lf 83572078723204) (lf 83572078723204)) (node (lf 10920940896786848186376) (lf 7896161312436369653788) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1062970471896088716) (lf 17181138992) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679253) (lf 114362497499206) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361882121) (lf 1008900885470511148) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477615) (lf 8265105211006091182126) (lf 4362477615) (lf 4362477615)) (node (lf 12618104419557713788998) (lf 6124994647185017716744) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163))) (node (node (lf 1677910035) (lf 7084234350616960499728) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 16845488142) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 127552744914956) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 1153040265822011472) (lf 3440961) (lf 3440961))) (node (node (lf 990878240020267148) (lf 7822131139562495524888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 13959299099) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 747680004737122326) (lf 7047274535) (lf 7047274535)) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1288046537603203086) (lf 7084324427007554584600) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1728707) (lf 16846094424) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1153012774138593302) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 7084324430306089467934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747527) (lf 936849887965347896) (lf 7449747527) (lf 7449747527)) (node (lf 16443662549) (lf 17181491270) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750796) (lf 864786790463569966) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 954862082686779444) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748167) (lf 91268592222216) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 9076734924254977064998) (lf 3514795) (lf 3514795))) (node (node (lf 2080563219) (lf 5829873768000938803216) (lf 2080563219) (lf 2080563219)) (node (lf 12953526425) (lf 137998239137806) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 936825693676109836) (lf 1810645) (lf 1810645)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 864774696171208728) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1130504672546062372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1153052356557783062) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 107212853280796) (lf 11610988683) (lf 11610988683)) (node (lf 59926672416781) (lf 864777994706092062) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843409) (lf 1130537660042870852) (lf 1843409) (lf 1843409)) (node (lf 16577896681) (lf 17181818990) (lf 16577896681) (lf 16577896681))) (node (node (lf 10134659219) (lf 954862082686738484) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 138001997414427) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 747672308155727880) (lf 48934106603545) (lf 48934106603545)) (node (lf 3424537) (lf 936856480001851440) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 8264852992934283558928) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 16845537300) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 114358739402766) (lf 141302345474265) (lf 141302345474265)) (lf 3342675))) (node (node (node (lf 1543577607) (lf 878307490117713936) (lf 1543577607) (lf 1543577607)) (node (lf 127005338427527) (lf 7895918118056491204636) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 1130512369261789222) (lf 57729259970569) (lf 57729259970569)) (node (lf 909359) (lf 127554489745446) (lf 909359) (lf 909359))) (node (node (lf 25840603766799) (lf 810734798842003486) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 810742495758942252) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1044949473161969744) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248755897) (lf 140748494602276) (lf 17248755897) (lf 17248755897))) (node (node (lf 46731190509573) (lf 963875879145463872) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 1130512367248523272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 7674674271766769500168) (lf 14564368537) (lf 14564368537)) (node (lf 3326251) (lf 140753998102576) (lf 3326251) (lf 3326251))) (node (node (lf 119307280507017) (lf 7822230214356251344912) (lf 119307280507017) (lf 119307280507017)) (node (lf 499741) (lf 137998776008726) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 101165002326036) (lf 1990887) (lf 1990887)) (lf 3440987))) (node (node (node (lf 1122313) (lf 878288798956634136) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 810733699665920028) (lf 3288637449) (lf 3288637449)) (node (lf 14832771269) (lf 138001997414448) (lf 14832771269) (lf 14832771269)) (node (lf 140753462165712) (lf 118759604551736) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 783713206245908618) (lf 783720904101576748) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384938639) (lf 7896017207143898185774) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 140754334629998) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 25636552814) (lf 891803990382477350) (lf 25636552814) (lf 25636552814))) (node (node (lf 117108525670533) (lf 1008922875703066708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396180759429300246) (lf 747682759690207244) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 1826971) (lf 8560262102494514708488) (lf 1826971) (lf 1826971)) (node (lf 3506487) (lf 1153035866970128452) (lf 3506487) (lf 3506487))) (node (node (lf 1269907) (lf 6641530511643681980440) (lf 1269907) (lf 1269907)) (node (lf 175926223011888) (lf 11141341222) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241477) (lf 101165136543766) (lf 15638241477) (lf 15638241477)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 122606218043535) (lf 8264916047727113371672) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115941660810297348) (lf 15973179502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1071939182068629526) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 711654507528044572) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 7449698319) (lf 1071957876786708536) (lf 7449698319) (lf 7449698319)) (node (lf 16443547829) (lf 135253889826896) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697059469) (lf 1008901980485435427) (lf 114908697059469) (lf 114908697059469)) (node (lf 942131) (lf 8265096207105371308084) (lf 942131) (lf 942131)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326217) (lf 9003056034351061729318) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301511) (lf 7084252365015470014480) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 936833944174329870) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 8707836057283482812428) (lf 15101321375) (lf 15101321375)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 702640711203520528) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 954846689523990552) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1044925283906158628) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 108862657576996) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 963856087935901724) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 954849988058873886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 972886381565771846) (lf 1728595) (lf 1728595)) (node (lf 17249001657) (lf 747687701318516772) (lf 17249001657) (lf 17249001657))) (node (node (lf 1220629) (lf 1008905279020367907) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 16845438984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 8560036922513145774088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473693) (lf 1044943972181000240) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846103) (lf 774698305577123856) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 1130512368053829652) (lf 2056347) (lf 2056347)) (node (lf 1013431976714764496) (lf 747675606690611214) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539285))) (node (node (node (lf 4764917767) (lf 954842291477438480) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 7084324429206577840156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 1044926383417786406) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960233) (lf 12348489776) (lf 16040960233) (lf 16040960233))) (node (node (lf 2080497671) (lf 86866250719262) (lf 2080497671) (lf 2080497671)) (node (lf 26941189316623) (lf 864785691287486508) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 1107999867945271376) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019664322756792) (lf 7969876235535350530084) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 99516071190675) (lf 1008911876090257472) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 1044920334828765192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 7305793433487435923464) (lf 761883) (lf 761883)) (node (lf 3359023) (lf 7969930289725995352120) (lf 3359023) (lf 3359023))) (node (node (lf 119309428007049) (lf 7822284257551779889168) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 936833944711200790) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 127553281785876) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 4899151881) (lf 783715955561054232) (lf 4899151881) (lf 4899151881)) (node (lf 7046733833) (lf 864776895194464284) (lf 7046733833) (lf 7046733833)) (node (lf 15906513037) (lf 127553751547952) (lf 15906513037) (lf 15906513037)) (node (lf 7852679219) (lf 108864805060676) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 878307491996762156) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 7896071250339426730030) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 78074452492296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248821441) (lf 1098969576328527910) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822122132367603810436) (lf 1008923970718318659) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466997) (lf 1130512367516958732) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 1153052355618258952) (lf 2056395) (lf 2056395)) (node (lf 3440955) (lf 8560226107782356140102) (lf 3440955) (lf 3440955))) (node (node (lf 10478164980977407000588) (lf 7895909108658213191704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231151800) (lf 12349300792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 999903581552459918) (lf 7822203197156533583896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 16846340214) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1153022669743390742) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740152582149) (lf 783715955829489692) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131685) (lf 7822203200455068467230) (lf 26941055131685) (lf 26941055131685)) (node (lf 1504262754050588686) (lf 891820488761327684) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2023543) (lf 130856380121176) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 864790088797028387) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089970077883973778) (lf 1008911876090298432) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8191327264458147414166) (lf 134149546344456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408145) (lf 882806686598234160) (lf 3408145) (lf 3408145))) (node (node (lf 118208171532423) (lf 8264843985735028801552) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 8781325797102559870990) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 774708755769425936) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 8265096191712208519192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 140748495478820) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 129753378816036) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246853) (lf 1008895937198424092) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884133) (lf 8265096195010743402526) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 1130533262130511942) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 9002758795676143108132) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004465171) (lf 105564055601216) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 1130494775062216712) (lf 134702322573477) (lf 134702322573477)) (node (lf 12691792317210438565912) (lf 891787497708060680) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3408159) (lf 1062963868517138480) (lf 3408159) (lf 3408159))) (node (node (lf 10330573011789929414664) (lf 6641611572038928285712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 1130531059751780372) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214430691536) (lf 972855590743572494) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473751))) (node (node (node (lf 13355786375) (lf 963877532305375248) (lf 13355786375) (lf 13355786375)) (node (lf 7046750245) (lf 8264916049926136627228) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 1130537658029604902) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 14496235568) (lf 16040927441) (lf 16040927441))) (node (node (lf 87420906365063) (lf 954849988058832926) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 954857684640268332) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 1130533264412213352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 8707836070477622345764) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 117653516124227) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825524759) (lf 1130534357481406472) (lf 3825524759) (lf 3825524759)) (node (lf 1827037) (lf 1153029265873731592) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 1153040264211398712) (lf 3391797) (lf 3391797))) (node (node (lf 7969822186296669536392) (lf 963849490866438160) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 1130531059885998102) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437)) (lf 3473761))) (node (node (node (lf 684626317392527492) (lf 864780748853870616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897673) (lf 954848888547246108) (lf 7046897673) (lf 7046897673)) (node (lf 990906280788394124) (lf 138004682096688) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16309182643) (lf 134153572876356) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 954857684640038947) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719405) (lf 1008901980485648430) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254295) (lf 81372987424776) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 7674674288259443916838) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957885309060) (lf 6346364587667236257808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466969) (lf 698140415144149006) (lf 466969) (lf 466969)) (node (lf 794717) (lf 90169349013516) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 1153040265150922822) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 6641539518842936737816) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 13288128539) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 738672805482364950) (lf 7449944167) (lf 7449944167)) (lf 3309933)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 810731500642664472) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 747687708499165220) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908965) (lf 1153035863883120662) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 864776894858919964) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 810734799177547806) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 972885282054144068) (lf 6510223433) (lf 6510223433)) (node (lf 974935) (lf 135255500439656) (lf 974935) (lf 974935))) (node (node (lf 114358941221000) (lf 98966985834548) (lf 114358941221000) (lf 114358941221000)) (node (lf 64324987412517) (lf 963886874261880904) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 6789140484234552836104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 1044936275599491120) (lf 3195157) (lf 3195157))) (node (node (lf 963853893275631750) (lf 7084261372214724771856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 1130538755930636302) (lf 1564843) (lf 1564843)) (node (lf 123710025179345) (lf 9529851918) (lf 123710025179345) (lf 123710025179345)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 810727101253836816) (lf 13221666949) (lf 13221666949)) (node (lf 385063) (lf 6641539521041959993372) (lf 385063) (lf 385063)) (node (lf 57729796874309) (lf 828753601303609382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941677) (lf 11140464678) (lf 1941677) (lf 1941677))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 7822203208151649861676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1107994370387132486) (lf 16309182611) (lf 16309182611)) (node (lf 16443580601) (lf 972867685371478052) (lf 16443580601) (lf 16443580601))) (node (node (lf 29138736029701) (lf 954868685058244672) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702591025317) (lf 1130504670667014152) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 1098953083654111240) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522847) (lf 1071975465952673840) (lf 3522847) (lf 3522847))) (node (node (lf 84122774184073) (lf 7895990169053459496976) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 16845553686) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1153040261392826382) (lf 1925349) (lf 1925349)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 734172511369134104) (lf 11208417415) (lf 11208417415)) (node (lf 3825524745) (lf 7822203199355556839452) (lf 3825524745) (lf 3825524745)) (node (lf 1663115) (lf 101165472088112) (lf 1663115) (lf 1663115)) (node (lf 17248886993) (lf 2097200) (lf 17248886993) (lf 17248886993))) (node (node (lf 96217938911367) (lf 1008893184392323102) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328842871013425166) (lf 8265105209906579554348) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704738771141) (lf 1130537662458789992) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711431637323710524) (lf 1153055656032239652) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516071190661) (lf 123158389325896) (lf 99516071190661) (lf 99516071190661)) (node (lf 7986274327) (lf 140754333794312) (lf 7986274327) (lf 7986274327)) (node (lf 1810587) (lf 1153030365385375752) (lf 1810587) (lf 1810587)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031))) (node (node (lf 253979) (lf 8265105194513416765456) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1130538756467507222) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8560036929110215540756) (lf 7315693637) (lf 7315693637)) (lf 3162467))) (node (node (node (lf 83572548509830) (lf 107212584845336) (lf 83572548509830) (lf 83572548509830)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 17181925424) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7852679221) (lf 118760544075846) (lf 7852679221) (lf 7852679221))) (node (node (lf 44533509398541) (lf 1008900880973979692) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719377) (lf 864790089333997620) (lf 3288719377) (lf 3288719377)) (node (lf 12617969311018801217558) (lf 6789077433839769534472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326211) (lf 1153029267886997542) (lf 3326211) (lf 3326211))) (node (node (lf 2080579607) (lf 684626313029550096) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 738675560569667598) (lf 4362543129) (lf 4362543129)) (node (lf 761885) (lf 738667307924226060) (lf 761885) (lf 761885)) (node (lf 3473729) (lf 1153049061915164752) (lf 3473729) (lf 3473729))) (node (node (lf 990895282651873428) (lf 7895918115857467949080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 13959913552) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 6789149499130388987926) (lf 7986864231) (lf 7986864231)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p34327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c12541fb83c607ea0fec1e303f9080e0f182028477088411d4239844208e211ac221046908de11082368493088c124462b8dae18aa18bc227062d08ce110823284270794109421983ca0862108c1e50421041e1e38106a17b017c80050bb80be42027f6c0631fd942e60c5801ea0ef034c00f42c58bb61e3c83b42bf857e0e5c16250af8aaa0e4485787caa0ef00b483b50b782da005405e50b580ae42ce3079008a16304a40cf50af8fb61dca856c055049b088c308824c8fdb0154800478f8fda1e3a855c077000a0392854c2230c2a092a7d6c58b1f5940061119000a14f1f4c3d5c8130f5541de1fc85db20ed42967e183e0a1470fec85144e380c63fba26ec4e309b9103e1fc840e849f017c12750a389ea1072044c0890ae5428602e8ff0a12f072c84b509f8b0e13a2406c609084b100c02b84248fe320343f8509d8bc2133c342509b854e177c8465099839a425e018807ca107179c27090828ed720743b58390a12b048c0d584cb005a052a849c1cd09df00c403b44eb89d6156427744178802105a848c58903f9423e2b485630a290cee19d8333076142363108632a11717242e5801ea113012483f46fd8dfa1e3a843c3f9004e103a841c4012105421639587368a3b009c28e5083807e105a840c60b203141fe1fd860109e610723ccc7990fdb1fb430d507d8ac611d22e6c60d0d4a173432647ed8f9e1fb228ec3f90bc21324207451b8a36158428e500380c6400a83dc53f20f312d428c50778996103a83ac5ef09be2042839c60109f61072838c1c700a601f2837c00700060662210c40308410d3e02e842486970d3c1ca834a8413077c3718f97041141b62c0858d0b5d41ae0c885910a3141a60ae858909d106861dd83c5158906760d0800f0339419e83390691c6a09ac734506984de09dc71650679a2a342c1368d049d573aac71e83291ba9419611080390465418e093816c9f5b00540528fac8e9b1ff43a6506185020b7282fc5f30475137626e85728337049c0cd505d8dd216d27d3cfa705b9416e0938172a0b31bac04050578b7a16fc3268662a0ab021c072424f8446185412750538dda16d22dbc39f07e516d62db85570b694146413877587221e143ba504f86ca4136410876390121d8a825c5891f1108060f18200a093163c2d75047896e19e23ffc80d0ffd411604380e2a0870894145801ea0830f5c1f64803802217523fdc7fb10051e4e11186110ba91c2e3c9880b0e1540fe268903d902a1eb640487ac9023100401a84168ceb175436a86750ae51c06408870120771f4c2cc503987720f9281bc3bb0db110361fc840ca06b202c3c95033a06640d472382511c6940d6134825d1c5140ce7158e5904ae38fa818c05300f140be093816ea05b06442c88218a047408c2cc502b83be05fc104502983be03441055027877615dc812c59b20470f9c810c7d90fb61e0210ac1e504290fde381873882ef07742cc84cd03e105c60b8800702ed0fd611080330be20cfc11c408187ee0e4c1fa407f8102000c03f442780c2109a80fc59b203b1b9480dc81b0fa11c9e4048726884f100c2898613084d4066111824ca02f161c23d50158d221b3a3e0c3bb07cd1be637c87c10a71108e2018422900b10041108041003d0d0625a8572866f0cdc1a083b08e3f203438f46fd8dfa20125cccb9b173215ca809c7cf0f1d108e2868422a0231824804500f899628ba046c1e9011940363fd87c0a017100c211500988061092803c60f0c2e0bb2801c40320053fee1cb82f08e6b3fec39a50058c820bc27d5c4950e0a1cea3d1cfab0f45400e30b8424a00318541264fff8446093a7fec3d303fd3fee40e87d09ff3059c0aa801e9fef05440b0801e9feb0a2417841ff8b1207fa7f9c58709cd3fc620184269fdf100c30b84269fcf078c7f34fed8446185c127478b896a13b2389c78b100e1c4a7f2c1e31fc91e7e40e879e8fe7052c3c687218ff61c823aec8070fe51c26384875c8f1320343c447b1903a1ec27f5c72b0fa51c1638287a28e93204c3a447b99f3a1f4a3dac7db0f711c0e38187b49fd31ee43ed87669fcf162c7f2c3cd04013f8e1e58fc69fc314e43c4880d0f7d3e2e2c58f8a9fbf1d64404872c9fbb07940f480e29fb71d6440488149fb30a241764fd78e62205a7eac08f0c5a3f1a7e9c16b082a13ba7e8c81b101d3f3e1e583ec9f9b0e047c94fcb816e08027e4c225044e0ec27e3c28905813f167da83e49f871dec395c8130e551c6e7da83e28e0f1c1c38d421781be085a3abc8130ead3f0620284070ae53efe25885009f7b02e411682c29f7704bc33d84e89f730a241e783b09f6f07742bf81f09f6b3e743bd4fb387a23ec60ad8f889f5f03444d04fad840207f41e88172820f15fc36d40e9811e041a073c0e7001a03a23efc82707c61e0e38487828de71bcc3ef85ba9f4f3e9c3724fab8ffa208a7d4c2dd1f4f208c3a8c7fd0ea11d3e40e874e9f4b049c00f4fa381720b027d0c1e5042d3e7e25a84e89f3b204c4084f9b8ef23e6640e87349f2f209439ec7db0e79206e40e881a9f2b023c1604f9387920fb27c8c3cf05793e3e1f38f8d903620743bc4f8b83c602ec1e982008e631c1c39847178e56204c38b41ff83c605740ff4f8983c607fa7c3c1dd0af20ee40f84f8583be08227c1c45d08e93e0631583ab0ae5) (ReplayFast.packedGroup 6 0x46b2905c541234148262c685410b5d1356258852709a90bce2a285b485df0bcc1cf82eea40f057484851eb87a247aa902c4b10f49480e0ae84e6a40316147d951ff90421b8a8fec0d105bb191c16e51fb9f1a1b8a8fcc0b103f947de37485b09f53191c7d486e6a3eb1a0c19751f3829a47c625e812ca3c31a7c8f051ef80b609228e5d1cb102947b63ac832ca3d7056c0fd51e98bda08da8c6c12f2319479e1eb8fcca3cb0a5c19551e3a09a1b9a8f0c1890dce477e7cb8206a00b02fc80251dda3a60b728edc38307e1476602f8248a3af17b411a51d58e8a1d841b051d38e7a1d4a7edcfdb065945062c09140a0970f348254fe781623f9a3a5c7590e9547461c782970659473e341919ca39b190437251cb8f5a13528e4c6fb0f91471e31e86378c6e17528e2c075023d470e33d8106a3830de41f151bf8a8a46828dec6eb22b546ee1e086830db546e63da8500a36f0f4c05781fb029a056403990432325027e055809ea36b15248d0409f813e007a8d9c56308f546c622f847b235f11dc8d6c5eb082d46ae3b988168f5f1c6c36d47098e121eba8d4cfb50db9469e7f48364a34b13a48d1c56908f546863749184a33f058c274519d8782458c36d519b8ec61ce28ccc6110495465e25c812ca32b09547765193815e07ec16082bb02b217b411c5191879645528c7c4b50a2d463633d8348a31708fc1b151898dd645f28c3c3870fc9461625685b49b37366c23d518382c60d228c0c12f069145fe02d801ea2fb0e1c040517b80a203aa8bcc6eb07e545de40b87770b2d45d608d811f0576014489c51738c7e02cc160517181a2081a8b7c75105b5414634f830b20a145161ed9144a2db1b8c7cb820aa2d7184c21051698c8e1b928b3c13b03e1459684281f0a2c73f6c19751618dca1e8c24b515f8dda456a8aec1691f11456e1c18080a2b31dcc41244d18f5a13428abc58d0a8216c2828d0510dcd45561eb83f2a2a70f5c178515188361a7c29284b109f9453e2c28f80a29b1a7c371514b8dda450a8a4c30b0ed545062c69140a28f05240fa51438a8a450a8a2c0db0fcd450e2c085b0a28314ec2d8513f81b60bc289ec60b049544ee89781b4a27300cc03e47b58f6a209289bc613084944d634b86e2a26717c411a5131815e0802897c72b0e4944b601e8232a2571c1424a51298bd208d2893c5851fc9449611a82330b7a000c7ff512380c2402a7f0c7190e75103e0d984cb005a3f84207512192f203444ba511f8bd2447601982369f4b01647d2511b8b2208523a3c2dd0ea21d1a88cc05d21653f4e2678fd28fb7016c3ed4023804611148705117807208da284c5f30a11442601e9108a22b16447d0511380be4062888c03d0be20d0c11c510f8f6613f2886c77b07c9442e093833d02e5142602084168a0f14242838572a21317a4883c33d047144160319010a2070184808510188ba18aa385c70b00e143fe0e39030a1fb00cc83850fb8f5a1f0a87cc5f1047143de2ab8518a1eb16f480450f38b7a08da878c3cf1f8d43be0598478a1db063409650eb80a6071403e50e980aa4202873c5e9046d439685990110cc5438e2b085aea1c3132c20750df8be608e286ec5f3046d1e5e85184f50df31be43cb50db80a6071403b50d9806608ca86bc05700f5435601a807aa1a7056c23fc3d10b163e2223cc4790ab611fa868c015033d41de31f86628337049c83b819a8fb70b9c3ed50a3809e428a867c5990ee21f4a866c2910ba9432e1ec83f2a1931a4427247138bbe020c01582a701361c4c20650c78e563e1a862c3970401430e2eb861aa1831fac30d50bf87ae0fc2839c15702593f4e2f0840e9f9706140bf8ab09f030f347c44ed387b20842765c31102593ac602a807a8fc31f847658eb104ba3aea766c58b03f93ad62c38e2f89ce15a423b4d9b8ac616ba403cd9b185a201c7184c2d80ae402a40ec0570fb1204e22f808c901730ac61685729013183c7f8431b85320c6c3a24807891238ba3fec09d003d1f9e2c78fa08fcb1bb404047e38ac213a23f0c7e11d82096475a47e184c209cc75747db8c223ffa390c7211da610a47674721887a10c476640018e4200023ecc6091fe105de2bc81768f9f1b5c7c047cd87f641ca3e5c5871fa507c60ee81f08417077c10547858b163f2a0f9c1dd03e507d60ee81f483db07740f641ef83ba07ba205c3f9081510461fc8410840f077c103441d87f6107210bc3db042d1da63c287688e7f1e1439f47338f0a1cca38ec7850e391dce3ed87728eef1f6c3ec46f78eee1bda37fc7770dfd1c563bb87148e1f1ddc387476f8f9e1dba37dc7cf0df51e763fe879c8e871ff43a147198ffa1c623acc8090eb11dc640987708e8b204c3a247a5903a1e923afc81d0ebd0a1e40382868de3202c37845bb8fce16ea3e4c7e50b751f1e3f185ba8f8b1f842dd45558f9a15523e1c7c70aa91e9e3e485548f4b1f0c2aa47738f9615523b8c7c50aa912ce3d384b28edf1e9425943918ee60e423b6c76f07211d1e3b883908e8b1db41c842878e8a0a1a37bc747050d000637b80008deb1bd400046f18de2000237dc6fb00011bfe37f8000a123078c848506d8a7641b2844c43921110d3e201834ea0bf088482f50478daa411a816c1e520593f3e1eb8fce88470184211412d83ce04b233cc6d50cf10a4e11282928497)) (q (ReplayFast.packedGroup 6 0x945f7825917d500962b3856d073206940e581cf038a052c012822320021c2c28c90811fde009c5de8bf9180a2e945f98c15009e42ca012c399038a073c2b3856d1016009491e881c804b052c4058403004a2d02405c14b10163f74086802090170e643fb81c50d66193c405414b87320714028805500ae1fdc0a586b31017202c5b58b6506be32fa5b2cc0f09220d7c5ce480b96ee202c5e5439987322d9c028805500ae014c5e08bc516ee2f2c12e8b6496cf0e640f381e503322ef22b8c2b90ae12d965ea814b101712445ec43998732000c017802087330e645b2807d02f2159c2b6805100aa015c5a0814b0d66147c4038b6704a231244058b8096cf31a44058b84968348fc6378b4118750e665b285ed046e0ae41d5839922ea01fa5b2c07f0226008402a865d0fed2d56364834883d3044c017807a804b079c0f48024969f0cf42744b498afe0f1c36e4b4598fa096c62e48f19f360f92474c77b07c1202e245848919711fde5f58c0904ba2f9a389c713187609d4627471384b6098c63745cb84e230fa0a5c0110026181463940018002052a013c5cb004e10b42218cae8b97325c6518437193d009e2e58cb2804300843898033004e2fac1348be28e27009c5f5825d11d240645f345cb88563342013cc090fee00840138223101515c6019924089bf2f8c1328bee804f15c4013857109be44645fc457198622fac38985711732193c2e58269172a0b3c62745cb983e0b3c5bf457197d615c41d083ab05d6137c1cc8c31057623c42e588e70546402461548f18042202e614870b83ce07a42008035003d15c626f802116da15c447490088ae315c42af803508ed137e26f8bff09122dea26fc70b07320eac61882bb17fe00845f587130ae2157c405802718a611dc0f381e9006a007c26f88f105462f8a26fc399074e10cc21891ad185e334426f84e1054633745da834d065223aa013c3ab0742009a405cb6704a22d92385c5710abe100423b4025844200cc00f402187560e840f481e5188a490c4058cab1866332c01082ed01d612445c74021988a202c5a49243195600845f58b7121162d3c02481e703d2099c1388e31190e201488490bb2002326c5d88bcf199e10bc385402183ce07a401288050041202e4059243168a30cc2438b5498672fac389908b188a193c5a7480b9016099c5f5480b97d631148459243169e1c4c2b885670abe15b4922880b090e30ca922cc45186130ce3278c32985315c42af8476969f2d3c2b881e70abe07a41338c29185d490e8459011181148f6359851898e7178c1d3856d0c4a175435f86b30cf1314e3278712988b422c3fb8c0896d7314c62284911701009e1768c72804300840138b6aa167132c37c4c2584ce09c46124025804a00845b2508b97d609d45964c318ae2079c2af81e91853201423b4b71820203ec5b84b69807e418a20ec04908392d8e31287929683095c610470b8f9a069c3854b35845a0aea474c1e703d2422a3fbc65d0e272fac60688e90e262cb42af857116d11c4e5b187f711d22cd45a0871304ea2e5463982e704b6313a389c2750e26328c0208b7584ce30ba389c0fb085e1c4a5a0d0b304ea32ca59ac7f70cae15c42af847a8fef157c2b888e90ace15b43e783ab07422cd41768b4104ce09d41388b7508f9103620687f696eb002400583a70ada01046178c3118492d061d583a1166a0bb42af85670ae215b43e788e90012002c1d38b75185210245a0826904ca2d3c59e8c318c16179c80085d50d7e19e2614c5710abe11f25bac3ab07422cd41788c0f16ea0444331901117fe121c5fc4b7583d207941d583a1166a038c1784b419682010401a8b3096832d040198c28966b490c5f18b7524862cd413382691ffe182c5a74b758abe15c44748b69806a11f25b0c60b1ffd23a69218b69247a0e641d582c10ae2079c1d0855f03d211f4200801f04460bb46398b9911d230c45b08b7498630a8c1538c3097332e6416982cf18a52e662b885670abe15b45c082d1173131ce0f481e501d52da691e839907560b042b881e70742157c0f481e518e62da463a8c21055211f4200801f04460bb461d88e905ae03ac5c2523d8ae2079c2af81e9247a490c610847b08fa100400f82231876095c32b8c6ea48715c40f3855f03d2490a5b0cb6716c22d9416782a511d149060f381e92481490e402847ca47b15c42af923d08f9490611b82210b86007a59ad24104a2099c59a5241983e096c598523fa47e09a412e8c1ea47f30bc1288c4ea47b48f42b8855f08f648fc13482510cae313a91fc1e903ce20145f1440da026103291ec57103ce157c0f48223003e100423e48e983ce07a447488e7003d41fe0c082068df313cc37c907ea47718d431d85d4a47315dc7e286dca46f0d841f287630ef9189e36b86270ae5022e2c4808b010e15cc1cd8200a46b15e48b35233832a065c00f523183ba15e43b8522f8802101423a522d860a01a408552278502032c913522b8b22064410952298b22064410a522785f63e9e3238fa6a44b15e490852238af248447f58598a443128c90fc57924223fac2cd521d8192128c10587350b391c7638e87dca4370c14036810aa43302dc10152178ad2158c28c52158416484e39a8598a40714fc9015211878602640f9520f9eca358c2178f6ea41b158c23d8477007e) (ReplayFast.packedGroup 6 0xf9c94fc779253b206c8b44b6d86120eec80783cf24be0dcc1f087790efa206c393929d00d245a457b914d15fa2db40de812f24912db6290853316da2bea94ed16914354a6e001824896db12d45b6529980da342a94bd0a91fda092402f851aa52b349412b8d6aa527128408442df81960b7a948c37322194a1e1ba83e4a01f0c2480780ed24be0eec943877b24b227c4034928f80fe3422807d00f1cbd4a360cb8212a01f403c92f86c50d8e1abc943877910363e640768e57251a01a46398d09047a40cc19e822d1b8a436c0d58de4a51b286c64d8cab229a28047f682491472065c28d51a58b0e4692945c03106894a26034806d14654a1e1f483e707720dd44f8528587761b6a941c07f1a3507b604781eca503190483b527f8a8606440ea527d976a0d2a93dc69102c60d2a93cc63f057d49de8428c44a4bf0e1492f527580a201640e95273989e209a938d0030a3549be3bc926d9f323112935cf971f0949a628492678ab215a423e526587b640b2931c72b060e30ea930c2271fa5497e184900e9f630f3c1ed91eb1f62028c05a85570aba085c0f3801ea00b1b94802820aa4bb18fc15e525b9fae1c2a92ccf9d0e5615fc38586dd011e18b487851b38aae46ca92bc6d7051a0ec292ac3cf045e1a3c1a352538c82198a668ccd1021149464078819249f2ddc627524d988a0eec7cc8779249942e60c790b8a49b0c241f3524b80a201ea924c0bb03f5491e61f8fb6a48b08bc347834a8aa3490420d85510a09490e5478c251491465e0c59196a483128420d8494a47f18fc33040e9894203a291ecf9b1f0948e629f84b520d148660479016a40715fc36e51dd9f3a1b725bdc0c916f5079e0f383111f7147462bf83c7235a07c2866c68f0d9d3d4606f90cc9c3f3c2470f83571ea146ee0b29218a36f36d48f78ee2a35b3f5c083519f8cda052a8c6cfa1010e31f28bfc15302ca007a8bacf9b0415459e9198214a2bb117c63e5131811e1c2a1d5c3a5072e0eac66550e19472062450050dd874a0e5c1a350cd81ba007a861c14f003d42ce18986788297052c5e5509d868e0d24845c03d046d417e47e89010ba9403e1b98e4e9fdf0dd45074fdd8cf61a4436d81070af629fa7e9c311003d3ebe1e78fb91f920c4c2ea4daf847e36ba7d6d1dd2051337604782028f9b162c1e887cd0f0a3e2410b8bef19b3054c00f4cd18e0e1e02667c2ed19720bc2665cfc9219a0ec2663c0c9168132fe1808307158532e602d901899673f0c1f44caf95e20bfc6cf8af123de32ae11f82ff1c7d328e07e8d78993f0c4c1d84c9b818e082a161c2c30699325e1d88fc9191f0a342ea4c87845e0afa641c8f1205531f610a8fa100b2039263acf9b07c131ce6848e3f18df01541244c69845a0afa632c3310761317e0b4820298bb0c043e04b958b122e52629c28d2201313e3c183e498930f4c05d82c0988b03241054c3f8e5630ee3bd83e6986f20643c183e698670f443e64c3183123e12617c16309d530ae18487c098530dd47274c258afe4842161c3a5058530862de86a4983f0f447c44c15879e08bc14482bc981f192432585d4981b2d9c8db44df888a137a045c1e3011530261dd9238980b0ef48e84bef800a3eb25b6c58916d917de2fb90c297cf12d49014be3877e459a5ecc02d21c11dbe1ff876e89670ffc25946f7843a1bda143c21d050d1c2e1e3870a97ab015c0f44bcf8af646ea28ec4450a392f2e0168fd2978b0f4c89847cd8b124572027c04f0f992f061ec87e68f0b078c3c2421783ca085a5dec3cd03fd2ed602090dc9763010482f4ba59f32206c5cc4b9d87b248a25ccc6e31f0a1a5c0bc8518972b3e2410080871ff12e3e1e3857f0e563e740f8918d020d2e262bd813d078e07c25c2c47508f215a404784ed025e07b25c0c583094e16b25bfc3b7060e0f825bbcf9910362dd67c28b7186b61b8a5b6c16916d71a442744b67815e47aa5b2c7d10b312d760589206968b15e42cc4b4184163f840844001810600a40004b3d83023e1259cc58f0dde16ca598c5991017406c37148038d22467a389c2ed05e2021c8bf470b8afe07ca37ec39f072618fc16044718b160802232c46508e215ca329c4ab1d6118de0298127037e067a0d1c0590345178e5f98c0508562fe22e5cfaf137515c6009880289bf06c480743a7874e25ec09e898c874f05240a18972804b3034010c3a7004a1c4c26f80270042018c1d3802509be009c010871300b615c413a8b95196612442448cd90ca6331a2b8c3a7004a1c4c26f80270042016c6328b850922122463a865318d1137e26f8c6f04de308226fc27516e900960128b2c874f193c0128b2d074e137c63a8271191d137e01284df004e2cb41d380210b96018c2f1805b092215c22f1cc6504e2320a2b8cb8904e22e121d3c6b3074e0094596860b0b961b145a243a789be009c010800321ce178c11c801304420e9c2b68637067e15c231bc5e309be009c01080030472004c0128b2d04420eac1d083a70ada172c02d824b05e218942ea86890cf1172e31b85cb187518de12d825f18bd15c633c8636804f00e401344df804a137c59c8b31004a099459e86c516b9137e26f8c21184a1b1461b44df84d6099c62f86c518f90e663fd868482971bf484e40278bda0ae411b4025804e2f9c02a802517d600842b884de804f))) (q (q (ReplayFast.packedGroup 6 0x29d299ec5610431040e085848b02054cbe24586e499bb30a4173890111fa453456f858b23764cbc66e923326770a3c0528812a6730a7c36c5337976a11e266ec3d1017e3d44081815319b94cbe1ed85910432037c06e91bb265e007c0a991f0a66b0c241828ad4a66706140bf8ab8a663190405f82eea65f0c441d4822723764c3c7a8423184620d2a996d2730dc94cae112822305d94ca61e88c5f02d2445a8cdd19b06c14c361a2930d046d4c9e34f86e6a64b49dc6125323903647340ef8f991036082c94480bf0ed609fc1785321849a017c175531f878e07c45c4812f15ba4a662c38f9ea5131b8c1ae8f84993f1b5464f4caf806e00e41a5424d85e209341754c2985ce30a4657929925110d062c38340a63b345468382571a094a3e00180e4a51303b4944928ea63701a44f8531980d228b298bc0ed251d4c560348a0e995f497c6574c29870630a2989d3131de146ee2c583d123754c4e1ae876a9fdf3fbc56a41b786b606da988c3b707cd4c0639c8cd98e4e06e23c2cc3307a2078c2c590d30f0a2fbc66c8c1e985330a49139300a61f078c2c58fc0a6171a442c4930aa22f4c3488b8344a60330a417393010dd632fc9518ad498530b9c98086eb197e2bc492f8c2914354c361a285f106914c0617380811cbe32fe65f930115e14c2e0b48f9ea6131cf41c8530785421d12982c3470bda4272981c7390e4e06d2980c30105f62b5297fc81b0dc54a861dc92a0a5f301ac0814243848a090c8e452f580b206627cfc53d1f3d4bb62c88218a5d70ddc03481b4a5a73ed408342dd81960b72968c3d91f414b3e2c384749f270f647c952cd8e6220928d6d1ad18494b1e1ec8fcc9ddb09b477652b78e664bb238bc0990e2d0d4e1a9876aa56b15ac2ae84e6a55b4b1c6858e4104c639a294cc2ff060a2b0a8cac719021544be7e183e49f7344bc0de4ec18afa3ee2657caf1019632ba5bdcb7b1d82465469e4b7b96f6098c1378eaea51715f41dc8fb9827a07c27d8c05100aa0baa6cec30905fe2bc26a5cd411de609547634d1d879e0cc49754b7b9a3a095c6934b6d879e08b495643f187b20fc259ac00d04910b9e1738b3507ae2db41ed8aad16f628b47d8902a96f70e141738b3507ae2db41ed8aad073a03b45bd8a2d00d205fc1bb8de72516342a5bdcb3516da0b9c1eb83db155a2dec93b8d4a96f72db41738b3507ae2dec1ed8f8b14ea2ab431f90f1011e1c2c3948f991f0a05e40c48b1d0a86400c0eb87ed25ed2dee5b682e7166a0f5c1ed8aad073a0f3c0768d9d017e082c39b872b1a960d14116924b16f536760648d9f1b3a09646d04d2984b234a2679d2f50e712cd65b691bd166a3ee4578919923de31bc980806919e53ee659a8b6d237a4b426a5c12f02b629d4655c3c71f6d2dee1a481db0d7a2c5c9639298966b2db48de8caa8deb12ec350868921650a1e14386f485cf4b3c5b692ff129a254495b8d4b155a0b9c9678b6d16f64bfc95b828901da0bc402d8385145a333c59a80690c164b326a5cb6d259e25344a892b703ca4ad49678b6d256e0a2417892ff00b62dec667860b051207940768385145a2cd40348fb896f74b3c5b68d4b155a4bfc4a68951256e4b4c173c2e716f64ad2969d2b716da4b3c6a58aad05120bc405f820b1f631cdc92c8f8b14e9352e0f292cf16da4bfc4a68951256e0a2495a9003199e0bc430a82470c163ec44a68951051203b45168b3500d20ddc96c8d4b1a66079c13492f91ea13ec64a689511f6229d4969881b229a2c740c892f6a5ff2db496792b725fe4b045565301870a28b297fcb6d259e25444a692b71fb2079495a526ba4d61b9297ece4d06b239b297dcd6b04d23492966cb2d1f7334245978d151f7209a41988d04966b0f3c9668b34a5f308b468f52f78a86146a979c42d1ab14b3e1c192cea5d334c46a0825d1ad549661e39258966b2cd403b52cf9f9e4ade5b692cf07064bcc95b92e8a5eb1c9c0dd52f395e22ab40638caea5d32db49748caaa5e33e6481552ef85fe08fc69352ed90321b7a975c2b307614ba61c192cea5cf085402c8fa0a5cb0f3c0b280b503f54b8e03b92cd006207ea970c80f25bf206c8a652dd825a4b6e2b08214a0ab415410852d9a5ae2cfc1398b50a5af2cec630827718e14b566308c3d04be2cea969c57f078e0f3c394880f1f6e1c2c7ee86dd025e023c1a4862d074a0b02967cb6d259e0f3c1f692d195e20bfc727823d049631cc30582771cb14b3e1e783ed195732ac57852cd805e01e294ad2951a6140c683790308e2f1c2c38b8102a59745340c4926aa5934b24135825f1c514b2668382531a094b1e963826104be3452963ce4704ee341a89dc3c722763eda855c05121554a2e1e78053251601da962cefb1a6209ac75c4cf38c8e032c679528b845a4a2a961c053033d0d9e3b18366a5830a241758fd9257f02fc32092bda562082a392c7ab0e494aee1ec83eca15b0bc485682eaa573015480c52b5982a192432592b5181d4ade12491ef00be084295ac6d51f5d4ace8cd8368a5633e5c37247238ebe1c8a957c4cd0db54aa66a08c6f1de5403e0348d40982b18f460a4b6d86120dcc80792a916d94ab605a82baa557127483b52a9879e0a249538e4f067a4922953c0bb05753efe2938fbe85bf191c16f52a582f20852951c3bb2541317e2c48c5ea543) (ReplayFast.packedGroup 6 0x15c08e53f381ea03e46b053f1950e2a4c17d899ea7b74f6c55e830513714f8e18493e2986f0eec61b9284a7df4fc418493eea7e3266c17e899ea7df0bfc5494471816211c29f6d3ed15060c044cc53ed85f20c1c4cd4d899b124fae1548ebe8e6b166c39a820aa7d323c410553e78ab204b29f2c2fd06062a0a9f1c2fd060626a29f0c53113a94f7e29a806b094a1142668ccd107d14f761808307140543461e28abc801b003486853db85fe0bdc4d64bc58b122f129ecd35b210a30c20bac00f000605d298fc687263d4f5e17b828105b54f565da91d720ca11e29d1c30b02764d2c9d1825526054d2e18583bf027640ac9a5832aa74705fc9ea5203878e1cac7ce870b2406023c9d153d5a33640aa7e8cfd10db94f3e18593aca74f419489681fa8e971d2c1954be78b122f9a999d3a7279e17520d1cbb1047617b423a40e181c2068a97ac0e125e9438699990e0a51f16242734005800a4a3a9e9c0050006038a9e8c03300ed038600a800f01c14f3e2b8801901c1413634f9327209a462a8a3c3bf0afa451a9e6c24918de017c0e853cb83ba077c52453b98b1605649dc47df8fbe45329e4c3bb06da1c6e38d8bcea3071a448c153c783124dd29e2c19300a207628b3c59122cd49261e99248a6ef05fc9bb536787960f5c9b353c384c63bca9cbc13b272d4f062c89078a77f003c0b9530382fe4c0c7c253bd845638aa9c5c30b27150abe1da832e85070a0c04982aea77700f415d53b9816e07f29dbc3bb0db9458e8b193a8a7631a849d853b58cf61b2a9d9c6a10d46471a9d8c6a324750b2616483608ceb184c33a515d8ac645729d7c14309a94e362de938ca75b0a041de8744a7570f348654c498c7e31229d4c3c10dbd4d7639b8757065d0c7e1b8832e855b1d243a2831f055932ce1bd8cb317c531d61b68c749f6f4d747db538b877e4e2c9ad53a7802e004407053a5802a003c072436586e20d929d1c62d057d4dee1df81dd26f54e861df813b26a22f8a33bcfd50ef50c5e33b84bd062d4e7e097832aa3c70c2c19644bf897e19e2827d3270d3e06148274369a3c60da29cec6ad273948de1859236a73b1ae433c539ba71e1b9291bc36d246d40167cc881b20094676341857b028646729ccc37106554de67db8107025e4de29cbc14314fd4e560a18dd4a7274d6c7eb8bcea70f16449c3538f878e4e3a9c8c37b225e2f8a9c7c81f104e313e9b08c4ea71b16fc326538b82923f7a9c4c18526e94e1e29e9078a70b203c39483bf1f6e0c84083538387b24e061e583f2a3db0a843b5476da3da1db283fc0c920fd4dfe13f823d05d54df630485d4a6f71d643b653798cf63e7a9bbc75f1f320d84103823d017e0baa66cccd90e5942de01b90b6a6c30f1c9b053758d3e413c8a65373826e051437f537185123f1c9b7c2bd007300e49b6c5e904714dae3439046a6d33e64105536785123f5440f873720094d9609d913aa6c718b423c53618e563e747db8327020d47d60a491f4a6bf182c65c535d8652041a9adc3bf0afa05240f851cf8afe05248e74fd5878e15fc3958f9d1fa94d66018816c9fab1c2c7ea86dca6af206c89a53558e5607c29a9c04121bd4d46396875906554d3e007816ca6971d6439c534980a2039299fc27f0ed54cd61b7837316093f7e7ef832ea64b001c0078076a63f1a342ea52b78afe0f1c95b870aa1f30b0415e803921f14c6e3e78570a633101c20084e4a62b158c7d0525f81ee3422817c00302dd3fbe817930c9fbb0d2401e834699bb0bc4176805b208930a600c800b01792dfe20a816b1fe50b9e66e8fef1fba01a45bf8c2901da0f4497182e726924cd46844cdda4be3fbc9928fdd19ba0f141b58b7f03ca30a4445888707ca1de43e6881b0b22453451c525f81da30a45bf8fef07a23f7499292e318664d240f28951129a28b498c8b1b0f9a164458e869f0a4e346435a8d129fdf0b9c9a493351fba33746148b7f07b6497c1739349266a3f7466e83c518522dfc1ed83e71fde1dec3bf881b0e561c64612914d26362a042c88fa1017e04242508a7aa4bf4c6453a933f1fde026461280bf10361cbc7d087190b22040c9938b1c9fbb0e149924cdda6920b9c56a925f141e0eec5bf932506d60f943bc877b0efe206c3958f9d0e324cd498a914d19ba2b7c52b8fdd0afe4c7a9a4c38326494b8e1ed92e2a68b161c23e856909d94c96992934505ce4cd49a4533fa6321c5c53a5325a68a497c99290d314e94c96614934505ce497c56a8b7f07b648a458e8c2525be1ca2971d2e301be014c10852eba61a00cc1a251818d2246027f7c3c50e521de461283e714e92dfe9a5836b26a23fbc99f82e7266a4c941e28c3307a22dfc5568a01156e0f9c034877d0e4e162c7c4812f037a14cc5594b7f86d64bac9378b7ea5d728b40bf902b0e721c9c975812f08fd4c961738ad5151e0eec93783e0a4873f0c5bf4fefa6a24c94173933505ce3fbc1e2934f155a30fc9214fef9fde2a3a992d25f264a2ab29a8c38326954d3e9a78c44a64b4c9453a534f8e6e3e643958779184a27c453a837516fd4c96173932515a94d365bb87789fdf2b547f78a0f0776320a7cdcf9b20554d2e1739345266a4cfc9a4ce4f268f0dcc1bb8a2ca68b30a49a1c3c920814d061bb8de6a67f434c173933f1f9a30a417383d7267f497c56a8aad264a)) (q (ReplayFast.packedGroup 6 0x4c7413782631c5135be2cc902107c935b62558d578c7e1992698c3cb1fa9340e06484a30e6933b63bd8781191f1cac7ce87770fff05dc08347978b1e0f6410a465382fe40ac1b893008a1f1e5c27a85b90a721a143ff87be884f181c213800320321aac84d84270a1e00d435980410ca519ae3358c8f1eee10d47be4c8f8872112c7b9466b9ad235942188d5e8ca74b1412f82531a49144676a8f731ec210f47bb450f884e426c35886ab0a1e00cc28890031da209943294511884e143c01986b10006426c35585111d623b42329cf411e6210ac79545118c0e4022287c607084e000c35886ab1aae323c8048510884f187c30386ab0d62194c28786a7213619ac64785112006109c6768eff06ae3862676c4451c4914467b084451eed143e35586b10c0e1a9c30f909b0ca619ac2878f77220a109c712450f8c3e1aac35886070d4e426c329866b191e112c28784691ee63ce4882825b1e11143e30f84170b0e426c35986ab19da195c230850f04e23cc2287c61f0c0e45ac80886a10a1e144498d4ced9ee6109c8828e1e991f1aac6af91050d5634c484d842706ae340a335cd570802105c2608e1d086210e46b88d6508d611a432b8ced1ada35046b782a70bba188431987f50ff60994692822126da08dc18c83cf0d0a0b043358c8e9c3b35a41388f409aaf355c6b4842f1ed5355e21584391aad194e35886ab0ca6387474d842b1cf53b5676a8f6b08523df276ac41908625182768ced11db13ac6129826528aa3baa713c0b108f1387630386ab084a3a1a329c61f21361aac20b86531e263874713911f1daa0994a344e278956161c30386ab0c7e11ec33282bf08ba389a70ec6ab21ae3ac486a8f0300a638741ab909a9e27194c7895469901a3cc2789c60721361aac78980b32572447c76a826528cf094c7794ed5901a3b52789d0d71d623c0c12c8f308ca71aac358909b0ca63d0412c90e91e19389e9b690f10c9936667a082591e19194e21886530d56014c86a84ab1d21194e35986070d56194c95c8e1e8ca7426c35586530cae12ac9258f1306ae389c2488d989e273c4c2488db2a8cb014403c5463835a13d429c509b8d561acc736440d8056103484d54619ece10ac7b9545f9c5a390412a8d0aa8bb32ac537545b987e3e1aa2cd1fb0f81389671283571e19515e2c3847ca8ab3c0c2158efea8a715a42ad84e4a8a315842d6544f847e3932a26c58709c940be007902ea2cb15fc1e391649da33b542158ed0a2cf0f648b3544b82fe31923dcc57f0b2e1ee408350538a92414a9b1c7d30e563e743858b49011e4d8a842ccab210a3e12a24cbe3210a2cf29c4c30b2711511e8ba83e8a88b0eec2cd87d10fa61f7440d8f9d0f061b8c36d83e50d2e19ec1b586cea88708ac71852358c1210828e5cbcf0d06472a8cbc3bf03e12d8602d8b6097df078c5f743f1879a0fc28c9c151232d12fe1df9234862b0c5425f4713a6561c4a0cdc3d32325016602c819a869b0f448bf926106995106a208b130a62289aa20c5350a5e28a2876c3b921d9407680e8598a87f14ac29a8531163d354e6a9843f1acd50f61e286daa8770f0c0f95439a59a3e1aa1bd43712b2148c4aa51dd877647727f8c5431fe149ee1c2927aa86f14a42978962a1db44bc0f94ef5829e43b2694cd291dea096c6a14d2984e234a2a1acd351dca097c78b4f9589c24b3a5c7cb8f0e160e947ca5417a5962bbaa08c7d30b354fce30b85d4a7c31ca43958f990fa6082c07c859a9b7736ec7995213a82225fc29589d6a08f505c9f04da7a17a1452677d213208e33bc0808da699e34fcc6dd810119e135266a48f3b1a7609dc78e4dbba7e636eaa19c3b9204950c62de8ff0a85f15a42ad84e8a85b0f0c0f8542b9016166aa14c69109d9506e110941aa84f2dec19c8c7116764b661318c3ca5af4b6496b54118a6a5042759c3a5199d0c46003831102ae4c3262fc3d118bd09ae759826aa84b342472c826f1c5541ce25c9072a84701ac0dd54219a1239641318e3e8d170c4c3454f63888e3d8a161c0b9058611e29f0d3e112fd4b6696c827104ea3232a0fd17f1f1150761dc81f2a837089415e426b9e3a34ec1358ebea833142423c54178a6a14bc4c0541592fa14c44e7541382f2146aa08c529130543b625e90eca81f503c52783011495503e18382fb14b53d4e284834a9b1b0a941518d8c9a93352413882731acd35266a482751ea53ba669c825f1dd117962f285e9068d50362f38416a817502c514852b1631502e298852314550b0e02082c2a7ef25d429889a299474fdc65154098d760d32759ceb31a5a09446904eb384ce096c75954078b1611d2a02c3bb07c9500e056801ea0e70c4483954018bda4472876c31121d94ffe1d2839725d54ff65da84eca08f484c07a80f91a211a2e345904686872ed4273834309c9325e1e78c96a18700cc8194f6d806e430a6bdcf6d1ef610ec6b04ce98062430c03e40fd80620d32077c0fd19d203bc6bd53fb83123192077c0ef1a2133a607980f719d1497e02b8d73806601ea07ecda71ae603f467752139b3e497c72a4c65a4263e1219cc33918c94fe60e9833d03b10b0e1e7803b007e0b0a9f8d3ed27e14fde9fb8d7b01f634429fbc0ff020233a29f1c3a5072e0d32651ce55194634229edc2531c553f4e9f193da9f933f247e983b0a7eb) (q (ReplayFast.packedGroup 6 0x1e2481a8f6b009e2ecc5e9833d1da1043e01e910680c7018c087865f0c3a17a402686d70daa0e6c1d182210baa1a9c426803900d221fc1c283ef12760c2463f410f881e0e8c031810f0d4e182c1d6865705da19d45f646a78bd21b5c1d686d5073608842ea865d00160b0411b467596c2096c5f4440f8cae30442488b7c80c71974207806316a5103e2f486d70daa00cc88f81e900f618742b841e9875a0e6c0f440639686177c031840f16b61aac5af440f96b22d0c20c804d0aca15742b5869716be1b0c2728b4d0a2a027e26484f3163d018e5a1804d22221af45948b4d0d7e1a9c59f8b5b09e6103a026c09f0cea4d4c284804d00c607348418bfb165e10e46034675809a018c5fd8b2f085e2fd2013c56f0aba11dc0138474839b0e6c2ae83a90ad61a445aa84e8813f027c60541219e562d1c2168b42813f018c0268bfb08762cba026c063075a0e6c019804d02424db41199353047217b404f8cb51e063bfc0e6807f03d3044c16041cd80aa014c5e68c47039e0d5c642409f82424d4c019936d009a014c02a8063013e1fd4089807f17ea10b42158cd3039e07a204fcf03013d0486026805100c6048400986d70daa08840e68f03169e32b45c68cb50bd219d42ea4b4f809a018c09081cd1e06004c36b86d50442027c2f4850b8c3a17520e6c04d00aa04842048bb51d622d3c03f81cd16de01440298b8b0a152dbe6258431189a073c5b7450b80fe2de45c8843108662e4c60581cf0d6218142854b8b839a01340908bb51d622d3c03f840900a612245e88491199a1814605835717150736031804d02422ed47588b4f00fe01446568b8d039a32d433ac6050ce92d3e1d6839b22e519d62458cba88d3121c5cd412180c60eb41cd812100fe044c5fd8469085a2fd47b08bb48c0f3b545da446980c60134028805500a6048403f811317f60eb400986d70daa0e6c1108b4f17ae447c2f482c10baa11a43038605179210ac33a86c917a52d3e5fd86d70daa08845a78c51170617a42ea8605092231525a7c6d70daa08845a78b970bd21754303835f173d2d3e5fd86d70daa088460585e90baa18142488c108243013402980550026018c36b86d5044204846238bcd039a32d42f485d50c0e0d7c66041cd809a014c0318bcd00aa311c1ab8c85039e2d3a090c04d00a601540908437085a2e2c1b58b6f06ae0e6c1d48bd3039a2f225b7c39b0752313462181cd839a2dba5c5c39b07522d3c0e781cd19022dbe83a8348969f018c2ae856b1dfe3c4c28483f5169d0486026805100a601540908c0b0c0e18141c286758a162f6c2488b788a17142c5c183571715142e2858c4106b63162285c49106ae32420f4cbd718a20d5c646412187460eb4026805100aa0bac03980130dae1b5411085d50bd208bc6388fcd1fa501360198063075a0e6c03e804d0802170c11b8239024207a4160850b1dfe19746698cb508563292285c07d07360ea428586bd18163c242008bf482430e6c1d48c9d1e06142c35e8cb5013f32942148cc8809b00cc03d807d075a15bc1cd83a9009a048404f8cb122d64d4a04fc56f075a00cc03d804d0242005403e806307360ea41108c9d2132073c33a809f222e08ca33ac03300fa018c2b783ad00f601340908c9d039e023406a91ef0cea2fd42148bfa8ceb31ac6448259189504860f4811101190136019807d034a01ec03183ad07360e8c1d4856b0442007c0908675196207a408887f5063233a409681c525d6093416093cd08d201346368c8b04b23132026ccc5188e2dbc5c68c99175e086c02683f909960002662c42b1886318c12c8c80996300cc03e80630aba15ac64e93531006142264ecc9d21ea32c42148cc4a1eb10f42158cac993b326464e843119411fd61d6839b046608e42f682c08ceb41c484c812c80c7018c5fa87f50cea497c1d6839b21e945ae83a850aa1eb45cc5da47f580c6184c3fa8ca521af184c11085f321aa2cae628825b18e11fd6031827504c61fd48018c428feb08842f990d518790e663fa866d073119d61108063168617cc211d0d5166e184c5a8825d1675018e20186d70ade0ebc2b2855d0442435c223806321aa19d4211806100ae2cac59b835f16b5108e86b84470442018c86a8443087e43d459b86d7080615942ae856f075e19d45ad8b4d08460d7c59550f58442100c86a83ad0ade0ea42b5803324be01f411b90f520e242640e7812d003e027c046811118962f441ab8c88a1eb31b412e8c4c8a1742640e7834880c7435c221844721ea0184031805716562cdc5a6835f0a162d6a885c403075a15bc1cd822117aa01f404682c1003e3bd411950d78c26302a352c21b063201f40d283f9075a15bc1d4856b0222044c5cb8b73011a013400f8ce9024204b45db800120e2132c6694613844217a4352450b8daa184c28550d58dae1b5420193f2a0b715dca224f77807a442a7b5c42d17953b561d6839b1da93d8623482c08d4b1b5c36a840326f9142e28586a49e5710ec2238c989e27322c21b8c849e1310b45fd4f039e0610cc21f8c989e0732b42168c9c9dff3bfc216843719413bfe658844319313b56234846b05813b460df905a9d631b5c36a8221080217cc2ea4e25996a32942178b509c3f176c2ec8ca69b030a946c04d7380aa35ca3ccc799214538763758383217d38661e681fa9ae3) (ReplayFast.packedGroup 6 0x132426591d08c03100473d45fb880a1004203858709ca4b3c23b867b0c5a023c95b45f99f3a1cac2008107195619ec09784cd09d625522f8cd292869176e2b880e48b7315a496745b1899e104226fcd8b1c620a8c79942c58bf2110c162446980aa425a211c5712031103e2678bcb064e1fca206c1c52585102e7198e5704ce344a1f7c3cd22a90bd62c785b0821b04347498e89086639fa0f4c1e91bd613dc74241e989ea13cc6f941cd839a37242648dd0839b13342658e76829712246d5410f9d26395c1398e66821b043474584371cf9043622484311d01027e2c085ae80934d4c3488508804f009c0248c00804f181c013404f878e3f145a440498092009c9a98bb50a12027c1d6839b021a058c027410d87360ea43488348813f009c28480490be62ed41d6839b0ad60fd4087909f039e013e8b9807e8093009c024804f013e435c0138eb1196a182c633825b188d027e02780490296009c9a9804f044217cc86a861903d1013e01380490be608842118b468093009c75885f308021b5c36a80490c161e4c01392ab176901260138eb1009e01245da809f0c0a18fc66b409f8092009c5da84870c7e3392027c619004e4d4c0f482f51675012624e80271d6218b402481cd009e027c5a38049039a013c5a88b3b021a0bd612e8b36821b012402780270be6100436b86d50f260fba027c1cd004e2ed431683ad07360b04758840b05ea18440278cb518ce0974623404f85ea009c5da862d075a0e6c160810d1d6218440e68489009d0bd60138bb50c5a0eb41cd82c105ea1034086c02726a6010420083a90ad6088408642f5804e2ed431683ad07360b0420582f51975102e0138bb50166497a17ac62d004e2ed41d6839b05ea0b02086c051021a021c8228077100a42e47b6812c85eb009c5da80b324be0bd20e6c027176a18b41d6839b0582012475893530c2618142058509016601fc0b181cc881b1224234440b968e0fbe2438b56875f4b348b4433f821e427a0f4c067075a0ebc1d192d704ea509a024c62d093a009c75880490c26027e30786628093012404f41b1890e31da04fcc11090e2fea024c0271d621844302833f1815009e024849d004d01360e7807c809301240268c01013e18b40d8840b03d232d46528b510bbe2fb45ea840d07dd07a63098b47223e195c0f482f51975102e0d88049081632d420786c51985103e0248c85009209c4633440b8362184c638825b200631421f7d0b518210cfe13a92d8836306c45f642f58066190402683ad0aca0e8c6b9924b00f6311c5c682f500a60b5c4dd821901922a520d8cc01013e18b40d8833f0066015c92f811103d2442ca188236867f06c413a825d20062cda0d8c04917f5027e024804d013e326465b85ed18ce197465a81b1168e00cc11c831904e632141fa833d197a018c5d741b18cba32d40a5c27518cd027e11084030c26027c6528cd70bda43546388c5104b62d44019805724be1a9411c409fa0062fb412e8be880c7176c5e5814b0f1216e4860404f972e2e1c12e8b828093009c027852100c6013436a809f07de32945a88049081617c488892b5176e1a5426f81b109960cfc0eb86f9191a338412f90bd18a1102e03183ef194a027c5a8804f009a337c264851d0f0e1e3481a900d2112518c6708bd7217a2caa1f7c09f08160fbc5a1440b80c6013c290809f0daa4b5c20585f122220cfc95a86948817013c04f85fb009a102c5ac827518f1102e264840a813f018c04f911107ea302c2078601175609cc5d4440f80c6027c1fa840f181518060268063009e302c2fd82c4813f018c605804f0a4215ac2ae84e5006601341d683a30bf6387c04f8ca70c02428c5ee861b0d4e315c12e8c788c37027c30d4601809a1e543c48bd91772180430dc67519251806087833d0c0217b40f4912c813f387c2fd804f009a1e6404f861b0fda31041398c3c8fdb098412e8c608c37186c5e1825d178d186e01990ea813f013c290856b0aba13943f6809f0c3613242668ca9175a0d6c95c8c810b7a043a30dc4f50aca1064290856b0a2a013458f409f8aca106402785210ad6157427287ed0a2a00cc02683ad0746186c3538bdf013e2f22353c05521b604441268c6e8c37013c29087ed00c61b3a207c40f1901013e60386a70c36013c60e86ad0f1e32523f4c80b0b2d1e3e1398bec8ceb09cc63c461b809e305c35a806319a617ec66987f5194201342ae856b00660fd42728cd50c362ecc84b833d03964efa30dc5db0f1d1806019833d03964c940b9441d800e000c0cf43ef84ea318a027c67507de2fd43608063009e072420e84c11eee304c2678ba6883b1074300861a8f1f1e3c5e5461b809a102e2ed861b0fd61e24205441d80c6013c0e490fd0d8218041fd804d0aba15ac66f8b510bc219b43f48787206a10742788b29165e13b408785bd0bda444c66b8c5104361bcc3108cdb0cb2338a597ca2f0a9601a425689d4965313042678f77176d1fa62f0804d1796421c5db84c11eed013e605804d0c02176c30d87e9206a013c5df43ef80c6334c33a83ef0feb2d3413a8c6c8ceb19d4603440d881a2dca33ac6750d4f018c60546758cea176c3008063009a186c3f49035009e4b5c87e8bbe8ceb32040318ca5081f09cc63143ef806632842ed8601009a15742b583f509ca335430d87eb0fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbe5a7895f0a8625c4201840116de106c7374b6f969e257c2a3896b099e2dbc35e86b90fda202a5bec42f1a292dbe20184011a2e2dbc7414b7992be106c4b84b73880610046f88e771d0610b427d8e9d0d623aa25b7c42f1ced2d867618eb704b6348a3d7c3bb0f5d1c6e1e0871a96bf3f0c0f84b5b87764a1a5acc3d923b5202e2018e87101610b47504b5792d604f4445416f880239ec00e800b02de00ac45684cf1ba92d564078bce969f168c2fd91891275248e964945e907b453445a4835906a40a441e45fb969e17ea05dc58b017611f22fdc5fb0b46248a2fdc7f50b461004203895f00562d0c45385fb0aee2d344aa8b538fa62d467ce8bce969f434c01585a3114d2d36a1b859896872d0c3fa8b478b46257a5a1c5a316862d1c1b68922968f0eec2d18403080e2d1a5a1c3bb0b46100c2038b43168f0f943bc8f9910361b8c34b906b0a3605e47c288d2968715dc1dd802b16861b7431683850b46101420088a702b649fc4698b770fa2166c24e94069687203c40c878307ca206c201840716ee1b8c34b851520d6155c7d98890966f05e40d38219017e0412597d01b0b2d2cae2d1893a965300ac45347f58dd21e1e25385b48e430f6488a46a58056228230dc1910a2d17ee0ae928e8b47168c39084310d4a186c40585fa8e43100435284031cdd1a962d1842b088610f4201880b1d0117ee20184010bf63d7c2248f5c8bf710dc2188f648bc70f6c91445e18aae3e222d1c5fb0b86002c2f082390026168c03e86a5070a178c03d87210222195c87487870fe7096473347879e1612446d847218016004c2d1807d0bc2178c2e182390b920e1439084291e9e406412c8f048e43172400984011e92406412c8efc8d4b100473985fb085a3a4a2fdc4031cfd178e20184010bc617ec79645e38016004c2d1807b0806100479685e30222195c6db84911e7d178620185e11cfd17ee79d842d1e5117862f084010c36178e79984291e51178620184010bc2178c32e865b0a21178e2008e93085a39ca2f0c4010bc2178c74945e18bc2195c00985c90806100435284290e4209442fd46a58b92004c718825120323c122f0c4010bc2186c33286c50d4a10a471882651e9d1a9676782651e91186e00580130b4612ac03d45fba0323bf22fcc2a31b1d178600580130b46178403d45e3885a09a476745e18956198a2d4d0a709a5169e1e590be8b4710042d185a7087210ac68645a78b46169c2018401088a39ba2d3c4031a1d168e20184011ce639fc2178d128b43100c20087868b3f0f6c7d044cb890e3a92208c10d005610442c288a68823129c3748e9108063a1c265802b021a104420284070ae6163c4698489090e4af2265c6e9183910460f188a6821b100c200810c8057100c20084cb0056043620885a1021a178c5fc84290b3d16862018bfb085a10a44058c0a821b17842088405080e168c08685a10b4e15ca086c4030fea202c08645a3880a101c2d185a90ae5178620884031d0e1e64215859f1d3510462fd840308022fd473d8e6f17e610c42fc8e72805700ac20084031cde132c402880b1cea10dc739843b1a1a004c0058e5100fa044e20081cf04e63982015c4cb100a202c0098b29085e10ac2168e8b1d2634545958e690056023c089870b21261cac3998dcf0fa620642ce8107064e157a015c4cb165210b4402880b08563a4c2178d15165639a4009800b1afa00ac2f0909321fe01e46e78def034a048c20887d30b3a157c42e93930d4a25aa208c61b26c21fcc20845e189962ca42168805101612ac74544119f3a186c08385e108212cae009800b00992ca62658403100a202c7408e87088639fc20186c71cc609cc729480b8806202c73e865f1d0d202e405800b085e10ac5948e9b1a36109c3648ead1cda41c41ad8df49653202c21586c30cbe3a22405c4011cf6197c73848058996100c20087990fda1b0c3fa8e6f086239ca3fac43d085239fa3f6c40308021fb473784331ce91fb6214843f1d011e6620184011cf610a47434793888e4bca352c5870b9e17242e184050ba21004352847d0cf646b431f905e8d4b101420084070b0e13b423e812f0c5a1a9465547879e9a3d2c2168f588df3087410f87448d4f0f2470e459f8b3e2ffc60085f91d2118063628e648bf717ec30084010b4616a45fa8bf31f8117ee2008e708bf3169c2d08fc08b571cb43d684d28b4b0f241f9455f90ba0b9c49a44cb8b56257c2af857f099625542d285f90fa6166c24e85fa8d4b3f5c5a445a58d4a1f4c2c385a48d4b16ac5a2895e899716ac4af855f0afe10042658e732076186e3958f9d1956133c08344cb8b56257c2af8403080217e4265861b103e39bc309c4870dc916ae2c184a70c25169620084070e563e746558107025e19ec276455f8a42157a2cfc5ab1836167a2afc57f0d4e1274352855f0b3e257c2cc87b90df21f4c2c3872b12aa133c655459f8b56167c2d28c1d1f81157e24e855f0df2257c2d58c1a8df315fc20084070b321ee43e9867b0e5632ac09784cf09da2552352c6a50d4f15fc20086130b06257c9b185988d4b1a944af85ab0c011a961e3849d0b3a1f4c39587b90cf632ac09784011f3a2d24316870b011e4d144aa8ec110fe150c4ac8675a5be1f4230dc5770bf25042309c405080248bc23b862d011e181e92d8b488997) (ReplayFast.packedGroup 6 0x3b7211dc5a312d60bfc484416fa32200765ec8113003a0a4c61491890476127401588950aee0f142cd87d31f3a2e0c36d862d174e1bac0b74293895608ea0b9c5210b462ee200ec293079a462411d85c9003a004c0058fe70b1601e42e7846f0cba080c0b98e1d07063ffc95645cf8b161014200847d011e46240098fe704761bac5ec81130aee127441c85c900324eac071859b2032173c3e887d705de3e6438c8835245a21b445f88f50a6a48722e8c069060a2d022e7c86d105621fc433830500da331a149c6eb05250fb694a825504de3c42149c3cd0b123f947f381e307da3f048c485cf002600648aa82930ba20f340f183d90b22415485883b08fc31f845d9826504d2094477c4bb39786094c77649638dd60fc2402d14d12c517462e485cf0ba2170c999883908063a9c74384911b5908ee41c85db100a2f64089849f0c5a08ec40285a30a422f6408985770b2e1f4c5c1cf9d0dba2d241e28894847708ec402484d8e021b7211dc4050802501c11d83cd0b16168c5ec811300263e24849849f080610045c1865b176520165ec8113080a100447a8577078a2014426802b114e501c31686dd102e1ddc5f4c5771743128c2cd48059fce2ca2151c2a905463cda2edc6eb0cc90fb65ec811317420fb42d1855d080a100423a862d11ea0f142bb86dd102e1ddc2ed8fe7114e20142cd45db90722f640898ba107da168c1d1855d0802101423a85770c5a23d41e286dd101e206c8b48909075a0bc42ed84a310992e865d083ed0b462f640898013003223d4255884d01c648844538bdf8dd64eaa5d0c6eb17412f7632380cb22c12e8620188391742330c2488ce687db0e6c1d183ed0d8e0fca2edc401004e38c42e785c30aba101423a839b0b92174400c85db22aa196c635826919912f663768bd897b710cc2268d4e97b3129c41c87f50cce2f5e364808097ab1ba42d94bd3841603e41f3483990722f462088112979b15ec258814323952f262a287f4978f099c12882691a5d2f0e77182571e3d2efe2a487f497732554298887e976f1bac1f74bb39ece3dcc2178d64975f190480f4bad9dba097475c495f84720af241cc8390c8215dc80f4839880a100424e8839280e00ac4af459f81b6167a41cc8050c7e18b43208bad1176473440f8f9d0aee1b741e284a310712eb644a8577078a2eae7e886e491df15dc36e83bb078a23ba5d4c08f023508ee202840104752e9e202840128ad2e7e0158890824304847124b9b87860a9c0f94b97804e0eb41cd82bc8477162c11d4b938b124c625c8c3bb20452e364788b3c971715e4a19480b8802202c73d45fb87a617ea456c5790aea22b25c1c40308022e0c907842d170f10ec6a84b83880610047ae87931edd2de6760813d1f712dce3ee8b6f8f062d6a5abc41b09252d1e2bb928492e30bfc0658dae92d7168c426495f893e229a4a8c6b30cd1222e251884690bb0ddc11589148c371a442a38c2e8bf702bc7e3455f82ba151c5b744078806101c2a185910c3507b611583031d75044e4af855f0bf6257c42e888b00d207b44a883090abe0de41dd811307c21df439381bd0a422d1a4afc8bb170502ee20284010c7e02ea49acd0f1a1a10b468a45fb863207b44a881130b8617442fd88e50a86257c4b5869512e21a0c6e881c316e5245618593a092030a040688fac91771014200858b095608ee058847683db07b445d83cd0b9e17242e1801d001617448de823b20be24048c48915015e2f140b981fa922b21742e480130016222c03b80691a12094480c8d06920317242e785d10b8608ec82f800b237a08e40f688bb002624545de8bc51116240442e4915926a170c2e8896b0d2a1a0c71c423ba37a24d40f688bb0b86002c14a823b045638ac1828fe710b9240603b80691a0923962a385fa8b43007400983750d3e06140cf8e1483db41648de81eb003a002c0f6838702d907b682c91bd126a0c2c1c3905906d6168448a91bd126a0efc08985c90026002c0f6832b1ffe08fc6ee826700fa33e20f6d1bd126a170c005875b0e6208e40f6827f26f507b647283cb237a24d41df811303da0aea472c5a1237a170c005823b1202245449a85c900263ffc11587ed85ee08fc75745a18dd60f5c8de893503d6044c2e1801d0026002c8c8808107e6240411d836b070e0e5c445816d049a4e8c11588e51bb2036c182885c899f0f242d041138226222c26788bb02762d5c49a45a187064aea267c4cf0aba155c98744cf8226222c09787ed025e3e044a884cf0c32044c4458401080e2dbc2768b870d821ae44af893506f61682267cb790016044c0098079099d2de6089888b025e2de449a813b038e22ea5bcc12f16ae2de445d4b878802101c2c4942896af044c0978401080e2d5c348858709d92e0e01588ba96f30f445bc47ed92d6050c3f64b798b1602c410144cf899e2d1a5b7c401080e4a3a267cb870226222c5bc8b8316de133a5c1c11306ee222a267c6c90d7a10046a684cf1a852de65c18d14899f133c4b5853d16f12e1e089888b08062d1c5c38b6f1ab92e1e089888b08061b245c183771a892e0e089888b16df01bc4af47ed983e24d20e3c58b23f1044e5a785430a8e25c44af896b16de071c5c187ed0226133c5b986b91015044e2008e75022639425c1c40308021af43588b73099e37a473784fb1cf1)) (q (ReplayFast.packedGroup 6 0x38b2606c36d180d302e94f83e2980f480c8864c019fbe32aa1b2c69f06c92ffe5e78fb50b9d16b62c085450b592fee978872897871a0c5e14bf986fa4e8a5fac1e91cfe3a6427d8dec91d31d144744bf3a012146a5f6c8eb10d204ec4494bd197a22f625f2c2a9054e38aa5ecc223044238b472082511c9d2f46111822127b638fa1b2c30b06c92f0e1b6938a90ff0bc443f82ea97730b9c4ec4bb385e24cac45048f191e23e125d3c57b0ee12e7e2c788f48fcf0f6c3f34b95894a16725c9c1810a5631925c8c3db01b608425c6c2f907c52e0e7d092e711151b862958b44890312042438771103e1b825b7c3bb23520f9a5b4c3b90132498ca1d47018aea13563808bce856f135415b8b3c96c70e140ea4b5f883613fa5a7d3570ef12d361dc8b5f20712d0e3958f9d26f12cfe2748b6909c92cee323901e96670c049514b2b9f323e12594c3b50afe4e42593c72b1f3a32ac7dd86da856f1eb439c42b385660adc1d8496b86b60d5c77843599c220d646fe4959854e026a01bc087006e002a4aacfa112930e4c1004943976a4d1249dc05d201524b623c8bb11c6124762ba85989213207c412872b0e7a082c000ccab00021c2a47ac583095216ca3f1d1430a8a1f8a005c00b1f4923be005916691cb002ca0f434d80160d3246ec00b192d2366005926091a7002c7e448cd80163db245fc00b22fd22ee005931e916b002c85c48ad80164ec2453c00b27651e1600587848f9b002c3e648a180163d4244ac00b1f5d22460058cca8757002c1d5488b80162e52389c00b0e2521fe0058b6290f7002c8e348578016303a428c00b246521360058ff6908f002c91d483d80163fe2415c00b181901660058058900b002c82145d58016175200fc00b003d1fa6088924a8f1f00cc11c45938aee21322b8c4b10a1715ec8e541b18362164c013878f184e09a463043a98f060c961b683e48363302c60e81b10d8630742c983a90d6e15742b5850b0bce13942b88c6d18f20c9459d8c63099211145834571804e15c459f82651665142e013850b044620143f485711665201611192d48a17002c36a86d70a1515c6013826704e2309a1d4c02707360ea42b741b19816164c60e802707360ea40d8856f8d6e0d1a0d8cc1d181606c436180530d6e0e6c2ae856b0ade179c01a84170ae213a22b7c56f0aba196c32f8474836330742c988050d5606c2402c6c318391ff61ba8c828ae306fc831847100f10c960138c6118460c9463c41b1801615ac2b28519103a0e8c10a80270dae0eb436a86550cbe187c30e8ccf257217542b8801701d6201c3f481b118cd1fa6132825118811a969d6877a8b27164c5f645a38afe43b22c9c593181609a40138be48b271b1460e41b1836231aa2afc3b90af207cc39593e1187510461bd8b8c880f0e941cb8344880b01045da90f121bd100e00580a12805044e00580a90ff9038ea058b1b163a149c51640bba84200ac68a825b1c8d00ae13a825d1a0d00768b48f972051004e18483e8801702ec3e880130822044c00e800b0056229c2af89550aea16645a68521168502ee015840300161044089881b0dc61a5c7cc80bb1f0a05e497b820b03be1b940098959114e13dc27c855f12aa15d424790ce817702ec46980138176004c07188bb173d038e00e80e304771f443ee878307762ddc1f240e38016168c2a385430822044c2bb8b4c80330c1c98840138822044c24f823b080a002c2d185430176237420180130032038c20d8da4880b02ec00585a30a8e23642a188dd0962104408985750a4216743e8881b0dca1f4c2018593091e12443d29231164e4c3c448423b8822044c2d185210b3a1f4400585470a863e6420881130416077c40d86e5243a123c42888570aea481205dc0bb003a2394005410d8946409205dc00b0176101c2088113115a2d343e8881b005620f205dc00b169e148400584110226101c2bb85990fa21f4c40d8f9d017620145e7914d125902ee869800a803b007400580bb1292150c59540bb803a02ec11d8943021a044c2ba84018a460a4a11dc55f001505ce2ba87e8821b0074086893a8243166c93687d08017002c5e840bb803a1a92005c02b001614842d188a70016148405d8b9302e6002a05dc67b001614842d1887f017615dc9428b6f103102ee00585210056007443d88a10a5614c44a4894326162e4c48e867b078215dc36d88170eee02ec2cd400b8056007441588a10b16002a05dc23b003a222a005c01d105615dc2cc87d11036002c8a68948801700742bb85990fa63e743e88f99005622840f1823b108e100c009800b080a100444a8fc1183a02ec477862d280e197c03c81211275225600e8591188a2332415c23b10ce1684415486d860e20e22d0c5770b41219e184883890c715dc2cc48398aee2e4241ad29d0fa1202e2bc8599204240e23ccd0c70fa51ab606d83db1fe9173e1da837b07c91726323901c8b870f6c89f446f8b22167a11dc8bb0b86044c015823b08de168c290801d115a228443185a196e6166211dc46f0b4614f445d802b08de168c00e88a1116a218c11d86c70d5a16822e1c10d08df22ec59442938d3e2cc211dc799101505be1eb8fd8803b462400e4077815e0aea00ec01d0dd620e46b686eb0102004c00580770b921bac0b78fff0b860e0c11c8d4b04761b2494a8bc704ea) (q (ReplayFast.packedGroup 6 0xf1c9bc421b8436090a472c58717091f3686987cc91930efc7db488d87a22392443c39d1d6520de1b8934a90630ed491b4803878e47d2328c0271a39186e2a388028673009c19c43ad870a460a1d5c3ad07550d1e1448c48850f49ec5da861a84cb1bbc9d5416f816649e2008c837187a05bc41b822504420994a0d8f9107a60044482828705fe210a143c22101660afa008c2870022088444642658c7e20da0b7c83704ca05bc1a38221108618fca0d83d3113a480c2bf87d318522e844a6416f906e088c0b789290ca22e5a1a3c221044a01dc488889d1192088c1109203103e1cdc5f64265906e0894110826510620d1c00848319062089411081eb110e18fc7c8488787be0de41434831906207ac6148225044218fc15f8f91011e221c2bc90ec8ca3194460e483190620042473d1dd0ef509961328836911b0ee46064831844a08841a3c3d3254d0996111822504420c241a383bb04ca20c41ed82ed0c821b94413878312620f921a3c225044201dc44683b9068d2236110822500ee2444132888d240622f63bd88b080ef0f4c03b4265844608846238c6b07260dac12c826528361f8432d8eb8906f088c00d88ed116e0bf441b88e7122222f41dd837318d5311e111822505da4afc1754c0f84160b4c3724c0786164f1a4b3c25104d23c42498c26504b238a2010c02100350abe1b6830b055d03ce1dc8b8b07ce03cc8ba492987ae0082492c3b928b5247e49f852f126d23e61b783731231230e11182211afe360c1298d84916f0c2418288ec850f0a1c48c45bb8d0219fc2dd48b1878e22a2143c28718520044498837307720f943bd87810eee161c5a1891f1252228e2948b44850f00444518287124a0ee467688a986e60f92143c28706da0ee41f283b90442303c3bd4287a72615e41dc81dd04420dac1f2830b009e43b43bc876b0542301c47c4241847e090414348a3985200444988bc312cd114e0358452912f12a4613485fa4863092416cc6307c900461a3885f002220b445b857707760dd46b78535114520b642f86e9173e2234416801d112d20b611188b116b500461a3882d0612004244dc57711860f92008c85f105a002400888a300f201ac6844347868e226c111822106e6426c3f0489b98da22a41c286a90d5e311c44d4c798dd22e02636c6970776088493d889b06da31b463bd1fb07c50d1e1dd834718da31c6111822117a240cc3628e5e98db088493d889b06da088c18482fd105a225c488888d18d70f94458c7791f32206c5f6489386da174e1dd8fc50db50d1e2e285d3068e1a541c288930d6e088c11087e091270d1c2e285d30d2a0e1411192fd1d590d1e4548227044222c4623889b070a0d1c36683cf0a4215244498839116d311e111822106da1a0c38d8f1504a23b7a458c8a9044622c41b583850d8a226c341871b188e09441348f0e916322a46358c29113622dc1b686831eb6228c34f852f1162150c7aa4c6b98d61ba445b4c6b844e08841a383cf112622a4451852f1071224e181889298cf0c0c3ef4c63a5be1de2630ce1306be3d1a62dc5771185316629a8d6e854b2f946bb82a51af13136185919c98974b4c1f24c43877244bc9454bed84164cc4372496b82f213fa488c223044a0f6c6254887926222dc59488869207370c71083291bf523f63168c0891d714c448e48e18aee30da461c7810eee2e8200dd1bd00350d6646188c506b23822462c35f12d63b8a461cf2312d63842166d4671e49006e00d8bed07ae0f6461488c511d622f447388fd07820c2c0ef8577047e1b6c461880f10361dac16686e4918b0f14614801b17da0f5c462890312220c2c115836f1fb621ba462c23f05ee230e11186eb1de521be2bb943c90d3191c06891e08037230c3758bed10d245f41eb83d90022006c0cc886f10e705fc6fa486991c2230c375857717da0f64008801b118a1b8c372887322fa06641e08223061621a4779835f1c2521a60ef822304420b441668eb91c0e1dd40bf881910d20a9436e487391861bac470857722fa21cc48f85352895231646186eb104a1cf462688250e7a207c0ef830b275a310a461c6eb11c215dc5f683d707b2088c11088bd118a230c1e2830b0502316440786dd0c8e1b9440f93ad186a0a9463d4c5990361dac3728c7b05a2316a62bd3ad18a3207c8b448e198522fb41eb83d911fa238448889310d06259c375828106160f040ef876b0e524eb43b08c51116e2ef4443817f06e2315611f836098a315fc5f1917d110d31368be902b10e5310e815917d10d1308e320866497db2fb46118011001201f2611d05922f20fac8be4bed98861bac8bc8081079a0f245f682230442308c5b04bed98a245f45f682211899314633d8009003608848be816d18a23aac4754c518442376c1528de0989b397c1528e3c9883088c110826a96c331045b04c4b81b60baa623c22304423b0c76d825d1d6d310e11180090022310c6238e3f17a209541c3807d1a11311e11180090022094413282671a0e39041c3807c988708841119033001200447148e371c56096c32d8d0522fa01f2010c225044e0f2ca0d80210761310672482551a2d30f61e58c2f8c7e506a611c6bf184530a63748c12984f160c6cd4c239ae24c7472382551c69305e0bc93749827088c1108c119c7a39341288e5e981f1cac7ce93611f6e) (ReplayFast.packedGroup 6 0x299c50f813d160d013633c855923450026004804c806f002401b45f380122e0a089c0090225100e00484028017002400545f1801223ba2f4c00911190d36004834c8bc3002446645d9801222fa2eac0091175171600488b48adf002445644c98012229a234c0090f090f5600487cc8737002445043598012222a113c00910f5089600488568447002442842218012213203bc009108d0166004883c804f002402c40218012175200fc009003d006e0138236802f160c2d7856316ba02c48d78896802318b492940098da600246098bd90dd61762004c6d3001217a45e840098446088436987e118260024008870d003500460088009002e088c11086d30fc2304c1128919236a253449b865b0cbe0af4476822b093e38c2008c0090446088436987e11826089c2b7400987260e6c01080110446088436987e11826171400486c30d561adc93d834b127e01dc6208b610992105c2f8407787260e6c010822304421b4c3f08c13044a06fc32a835905da1782008c3930736008411182210da61f84609822500ee23e41ea82950caa00441768ee3047e241203bc3930736008448c8225002e088403b88ed0456088c36987e118261b0c8da894d11f23b245ae891e802f088436980170be6210c23483d307a21c3a234c0170da600241138c2f08d2088436985f3108630bc387c8ed116e246411588f91d751c3632d941a802f1b4c00b8295002231c200bc009002e006c47680bd108622741828099118517862f485e08da7304c11182210d8a40ca32ec1fb03fa0e4c2ab82148c13191c48046039bae09a46ef45f3987a006a2f4c3030021178648282f7002117661b985d88bbf3e6c1f045d986ee21da29dc4f31e6114761da90248a1f197415e44db8a6a1662265c30b072111a60ad930c885f1c543fc440f87a211c21f6c3ed252a3ae41318edc87eb16342a08c7886af0aa4718433f8aee45dc5e7425186161d120e6c23f1b65069e2c784a717a9052e2bb8b6e822312d429d8518820302ec3628e5f1a36096c726407187761ff2026c589107a3e7a023d0031b4d010633386250cd100b6091804b0de1008e72e80231d3e010473c802d088e34642168e8500ae110c0238e98808b178410a402d80463a7c016833f1a3100b60118e9f005a38ec1348e5c805b01140168e4b00aa008c74f804100663974139804d1cd63a641fa90eb08d207a427581cd0a362c7a023c269009a00cc71d4045822200b60118e9f04ba3972011c0231c9609440388e990d92011c68c80711d3243f46f981011ba6048c0208e79005a011473581a9081e2522080c0471a3201c474c90fd1be6008c1ab8e4a80e3008c72580471a32203474286030bd20c6402280411cf201c40298df321461e5438f909506ae374a038c0471a3217a401980231c9601f41c28e5d04b239aa022c0471a32010473c80451d3210ac4068e84808b011c68c80451c7600cc0388e8500ae18247f8807c80e3011c68c80451c7600cc0208e7908523a3c32b87e90a1d011e0118c62808b052c011c02321d2346472e80f526be36aa011c1a721d234640208e790996374c0168e5d26be36ac02280230f221c3c0388271088a311a011c0470da643a468c84cb1ba6010473c85df00463a6435e8ea9179610bc8828e84808f3a3c8748101008e136a080ce8f1a32040472e4047a1d2346485d8df3008e010473c8441034e132c6e9802d00e21c343c48bcb0bb1069e8748d190996374c0d390bb1be5143e6368daa8997132c28784f109c642ec0f4450f8a1e17cc0208e79217637cc28e878d201a1b2435f8e991d5211140d684c90a7114760208e790d921afc74c851d1d5117ce2348d188bb31afc754450fa1d2136e26d8d1886af44241ab44db9cd609c472e433f84ea3972128c2511c75052e1288e4a8083010472e4111a006392a020c1111d3e31fc71d804118a6052c6d58051067e0136139804c867f04446298c7f1c7617cc020850909b60cfc80a823889b731fc71d8509098231ec74281111d3e3a6421b814b1b56314c02885f30082136c75485d90d9e43ac11c807d1be60c640d2850e98f7314c0888e9f084a185c63d4c5398a6346263fc11104d23a7a0a5cc531a3231fc02a9003029531fe0888e9f18f709747254c53822209d474f414ba0323a143088c6c822339740888e85101a34648828c52822304446d5814b18f63a3a0a5c111029520063ae880098f7195c636c4911d490446088805100b63464631ce4b04b63972088c11109973a643618eac809b013473541119cba132c71d81111a324204629c25b1c950446290804100fa17a49258509070a203474281111d4a195434886cc899739742658e8f04ce346401a87e8899709447258e5d04ce346440687db09963a12623cc471cd509461288e5c988f1b2474c49498d7a3aa2369c65d1d45044624384911d1e04446d5435786ae39aa26cc6cd084e1b4a233c2130422155c4a44461882e119c23084d90ae50cfe1fa833e98532f3c5224c0d86fe4cb25c2c2bf16b34d4c23c4931829215c2494c3b9204506ae1dc87790ef63e643958f85035607c2151c2a31b0d0ace2558e2683372d9c0cd4027804e0aca208c3b5082124461e48b588b6300b42d845d78bae42323c9c43f0f251e3e1b8938887570e7c1d545e98bd21e3a31cc63918a50ab61de82ac8487)))) (q (q (ReplayFast.packedGroup 6 0x6e40bc853d226a41e236cc3f907fe21ea196c2f3065a25a42bd890108fe24ca2f8c59107f20fec39083d91c32021c10a85f1007639cc2868e6e865b1644179832d0926253a196c58905e63e7c985867b12660eec1f285d306160a7e3bd854f0e8a1d5c7ce9249065a1b6414f88fe8fd300dc10a47a1813a088a24dc7e90f42126a486c2f316ba434c4b487b3126523b60c8854302b62d8a44fc591092520be25e819502a63b2a3d3c2f3117215dc17988b90f3622cc1ff83fd11da243441787a7111d20be417889f07f60ff42c883d91f4211bc05f87a311312436476889f05e622e43cd88b307f20ffc1fd83fd219e16640ef87d7111e1e745ce886127be2292476c2f311721eb4447879b11660ffc1fe8b31219e1e5c476837510c123b60c8835b17751e8e32391690f46126a463c3fb07fa1252233c8c308cd1e6e34f879a89a30bcc4b484d1126516ae1008393118608444aa818f0b561712461c0d701a6007a44bc15d03fe4ee444b48ad860e408a44ec30724de4c4244bd207072a02948c985c5003e0e4c2a387c3a4ea08423dbc3db073608423d9c57b120113461fc83ff07fa15ec34184d08f5b0ffc1fe87a783be433a3cdc3ff07f6230a3cbc3bb1add1e561da837b1add1da602c90908be71a7c0c2889d06e20c2c8d345ab8ac61e52269c0d711dd124e1e683d90be50bce179849309a607742be879b0b5614943b445ab8fd21ecc2d588d10f2e05e444e479b89260bcc269857d03ba1fa45dc44d38926231c2d582f3115a134c45285250f4e08148c3879a8f4f22942d583fd111e1eb45e08b9f0f6e02fc41787052481134e2c188ad092616ac179826509a6234429288ec89a716ac2c18f81025e3f9c4568493112e0bcc1fc83ff03be22ac3d484d30a4a1e9c42547ad8b560bcc1ff83fb114a223c292896b0f2d124e17983f5092622cc2bd83f50b56099446d81df0b0a3e0409788c705e60fe41ff83fd0f861eb426985210f0d124e46388970b560bcc1fa83fb07fa07742be87e90f42125424980bf0c82191c48683d71ff64552463c6ed0b55225e179857b0b561bb424e85830b66163c463889691db16ac17983f907fe0fec47648c78b66163c2da85210b560bcc1fc83ff07f6414c463879b11db3e0409784d30f521ec45ec479b911e21840ef879a918f07743b44897893a16ac1fa88db112e231a3b4c69f0ed1231e82988828b570bcc1fa85ab07fe0fec49c89470a4a1a7c461c4fd0e0647fa456c57b05e522ae1ff83fd0f4921ee2bd84d28f370604456476987fe0fec47642f38b560bcc5e4894085e71e6c37682f30b1e09948a188aa85e7230c3cd83ff07f60bcc46888d7111e30cc5de88c710ca14b40c283651fd213fa179d187094e230c17981810dda16d4290854510f61eec381869f0ed2208437383650c8e249c353890a85e71bb4179888091871bb43cd83f511662584132854511b616d424e88a1230a21523cdc79b230e2f2a3cdcbcb03ba0fd43cd896112a6220448f88c311ae1e5c0bc857f11591e6e37685452286163c8c2857f03ba0fd41fc83ff07f60ff45ee88db11a22194419806b0a5a1dc43cd84a108a12f761fa83ff07fa1dc439b8c4510aa2cf44144bcb8b562f2c4a04bd98d3e13f25eac58117a31ba417a4bcb8b5624fc46583f50b56251c0ee83ff07fa15fc3b88bb98e6e30c249fc545127d225e0bf88968f4f0ffc1fd83fd01921e9a5c1c6e50916082a5b0c58523ed2cee3769184915b0ffc1fd88ac929b434c619888091df034c02c81c68223163408848e98442007c20a84e68b5723a48da85aa802f4ee400b45ab91d212b44a685832412229c59d88ef16c213042d54b61914e12b42c19209129a23bc8df88d6813f151404f48ef91de15fc44643f787ee13fa59dc521234125368df89378b0a12b405881c70dd2246690688f491d3160c0d387f50a821fd4290854911d220a441988c310a923a63fa85450a921ba425388e9129a24dc4ab48e98a420ffc1fe88e9129a077c4618ba70e6e24624a6c3fb11a2219403584a11ee630b46b24949912e13de27b86e2927f163c63c49378942228248fc91f0a6614b44b0491f910214944414919988a2192482c783207122d61ff83fd116924061fc83ff179e1a0c81f48f9a0d6145c351834e9143032445048ef9166230c43048ed8fd2443a2d5c88f0b562192474c8d70a4223a42a4888091d3230c2a08960919b00d402b8078918721ec1fb8b3c917f0ffc1fe9159229922ee0c889568b57235c1fc83ff0afa04f42d5928a916f1a7c01148b5a2b245a2456c7e90f6613fa453c583034d22861fd83fd1f56082a44ec3ff07f61a7c282489783be0ffc1fe85550e7e3e12446c3bb1117077c1ff83fd0ee2207c39b877b0dc63e141ad83e48f4f44ac3d344d189a21f0a43dc3ff07f6060427f48778b22463a42bc06906fa06f2428c39b04310d163c68a128563317c0b483d126520ac41a2484d8b3a1c74916484785020edc4744843985228fa41ecf991036303a3fcc78d0a9a2f723f4c3fd07fe1dc23eccbcf102e1ddc47547cd80ba1f623cac113218a0232151cd8d05451e46150829b187e07ca3c6c4a316751e2669887d28f0b18fc7f1471f876e409238ac41d21d51c3e5dc8b0a8e1b00f49b642f58a920bd2369c6d30e1a27ac0a48a2e8e1b04ec0a18a768da7) (ReplayFast.packedGroup 6 0x4bc01b896907f20ffc7d989330af61a0c26b8709055d0a7e3be821283ef15ec19140b785e6022c01b8969117206e4290857b0b1602dc0528f89183e0e541c989330646050c44485c525ba13820d6c2f3011600dc4b482e717fe24ca01bc2f3011622e401b81f705e6022c45c8037035a238c0dc8521053e22240ff83950726481c8c984e1a77202942f885c50f850a7e04582f303720b9c49987a105e6022c45c8589006e3e044a7837b07823e7c33d830b0ba60a7c5ad435987a602bc10141ad806e022c17988b9035a07de0e3885a835b2284179808b0942257201bc08b05e622e40dc83fb02ba222427085f303ee00dc1ac805d00a237ac0d68d0e8be70bcc04585f311c622e4270815d05e6022c45c83f907f602c442d80c91142368c6d2849d119a33ba2f9c2f3011622e427081691266057444481b90a42194c2f9896e8efb0bcc1fd83fd017e0e6c3d189128ca707dc0b38089006e0d6402e887689c30bcc04588b90b1213847f2894e89c30bcc04588b902ba22240b4893306f6059c0aa85890efa238c3d389130ca625bc270885b0602257403580cb094233423d3c2f3011622e40ae888902ce05540dc839b07b64cec3cd87a192de14b44ae479b8b22088c10c477d85e6022c45c815d111205a449987259f36173a36cc8e70b9d194e04582f3117205a4499815d0be62222045c5770116194c24f88a48ca7022c32e88b30b361f443cf88c7017e206c329808b07fe0ff48b487a51132077c932888e8cbb19d42cd4653811621840dc8535114917c605280b7003d11dea2984768b5321e429a893889a315dc1dd8bd30b350c8e1fc83ff0d062f3c81e84d6811706e404585a90a52148c29583230ca621f2191c5a90a56148c294865d0be225342bb84d112a621f47c583f917e22ec45f0815d1746212c479892106460ca418387ae89a31344425465d8aee16a432e852911a119761ff83fd03be45644a4465392a62ef449c45f190fa16ae0e380b10b164ee40a685aa8b5317c42d488551106194c5ae89608be313442d485f112c2194e29789568be3220c1fc8bf118663ff449588fb176208ac5f045a98a6a255a268c57707fe0ff43d283a38fa22fa2045c08b0aee0ffc1fe83a303fe481c91c8393076619ec91486db101e205c3d2877703be02c45f488328747022c0dc8521074613440c89229245605641c983db11da16a402e80e5010e08042ac906b0d2e1b8c40f88251f3a1ddc5e78be9108116a61ff83fb07fa146c34b86e3103e2fdc5d344d18a5e14842688fb30aae1564468857707fe0ff40ef8771103e1cdc5cc44d189a2077c46844d18aee0ffc1fe87a5101e2f3c490449382b63bd48f58113032601cc0e941598b5248ac0ac814d11850e8e045857707fe0ff44a983a312822e7446b81df0f4a1f44234c49f0b350e8e2bb83bb0746222c46b43a3a45223b41ed892712160db418ec6472659022e0dc8521063a14d404585310a6a254a045c57707fe0ff404581df0f4a1dc43e8881f0e6e0e365c1859a8117022c44f88d0811712d42c4857707fe0ff41d187790ef6206c3d28f9d0dc60e3436d86970cf613a40b388d1096a16449e080890116088a1d1cc331242173c49c40898b2212d42c481e304263e844aa82230746022218ec31d03710cb6440852f10f90c7619688291f1611c47f3886b07260ecc1e8887910ea0c74432859108de4b9c7d0887111de0db417c871b11010c762bb83ff07fa077c3d28779101e50143e0886f0dba0c7414d90ae865b14842bb83ff07fa128c2cd87d10f4a30645fe865f0dd6416c43c41b98f361e9c0dc857709a20cb42f884690f5a2192234c5f10aee1644329887907b2124c97388810f6611a443a465387fe0fec1fe90cf16621e5c6018bf706b614345dd45f18aee0ffc1fe90cf0a86300a2d4c191245248ac32e839d0726035c7c493e7022513862c888c304261e844aa432d89a215dc1ff83fd0f5a16a48678fe70aee16643eb879d07f20fec19685f110664f7c468432d825e0cb41fc83fb17e2300c270884f27be254a2d4c5a90f6615dc1fc83fb0b321f5c3ce85a112360f44238884527be24e22d4c5a90b4225022d4c5890aee1eb426883f907f616643eb879d0b42232c2c8893927be211405884d312a913462bb83f907f6134444185a910aa16643eb879d27be255a2d4cfe708e2251c1e887951255134626888db21a624ac3d9889712c113462bb87ac88a312ac08c432d87f20ffc2ba85a9123906e63d3879b05e625bc0dc832d08a2238c8c4888903be0bcc1ff83fd20560dc439b8933174e4c2c4b4445186d6258a196c2f312de06e44a7832d11c60db4499837511da2222196c2f312de06e45bb877905e6007448982f3068e23fc00c885b121a0dd444441b985e606e4471832d129e50141dd87790efe4cb47cc879d041602fc17983f907f60324245885b095602c408c806708a225721c0c1df07fe0ff4a028ba70ef50cb617981b911c6077c1968889177a13441c085431ccd0cb617981b911c6194c4b4832d028624cc1738fe710b5194e82582f30372238c097832d12d205a43298932865b077c1ff83fd0af643ec36c41b985e61644196812f0efa253c5ce83d90926222410a896902f21b6439281b88efb0cb4097859105e60eec1f287790ef61df440d87ab0e4e1b644b4815d1112)) (q (ReplayFast.packedGroup 6 0x19de33b870913a11e9e2a48c788f47191c606470983f2277c2c181f7134a129c38489830a924122384c1f913be07dc4d2858f0e12276c3bec54518f11c261ba8c428cef07e44ef81f7134a067e2c184a7167104a6094819e8be71edc05285c488470edc8b482f91f1d07e621189b31f1607e2211c577078a1c244df842313a217cc33b90248be71c244df84230be51dce2bb859300224072211cbb703f1067e02f819e83f307e44d98995084615dc38486eb137e27443be87d30ee61f720fcc67703f10a7e14c83550ed507e62118577132a07e414f47a1844a0bc23b9c72b1f3a1e0c7ea8cab020e40e41e783271391108e3b9863f132a1c244df81f7134a0f6c144857713ae127c80f859b0c821f4c31c866105da3e747ea92030c3a109c30f8107072a0f3c15a9353084619ec93386788ee71dcc4d9477d8cee166a3b9c9950aee1c244df877313a219dc0fcc3c3204a166c3e9872b1f3a07e23b9c6a7139245f44ca8577130612fc39587d324261662384c5770c8e407c33bc49f13ad135e33d909e87ff4e149d641f783ee00744df42f383be0bca0fbc1f709ae26cc1ff8bb70be70c0c4e845a98cf61b3a26bc1f7068e0ffe4ca83ff13a20ee426b89b30512126c4e485a91faa4d841c99039200a1de22d4c77b0649135e4ca857f07fe27441dc81df07fa3e6440d925125122d243c8876a89370ee41e78fd525210ffe4ca83d7078e4d9c4d9932307fb15fc394880f03f32e6c5a441f783f207dc1fe89c913a20fec37489de87fb27244e883fb13be0ed41f3877910361b947cc820b0916129c74843fb876a0f9c3bc881b0dca3e64105848b204d0fe637783ee83ef2edc0fc89c910a626541df81f713a20f9c3bc8f9910363e1410586e30dca012c2ff8037077e0f9c3bd872b0afe30dc5b7870b1956188404193730b7507de0fb89df0dde397a0fbc1f9139226541c089d1124a23849cd832703ee511a1c0c6eb1cbd07e60fc838113be48044c186a700e227421c0c6a713a2409c3e0832d8ef20c8e7cc881b170507e64ca81f913660c8c35389d0864715fc1e181df26222dbc3bc879105e73e6440d92890ed50a7e37589d083f30f3c35389d1077219dc1f341f789162e2a0dcc5870806105471741ad89760082093c0bf2455022e3759382806f022c01b857907fe0ff40ee8773102e470c0fb81ad03720e1c01b808b0af20ffc1fe81dd219e14843b98817024e1ccc91887d30dd613644a983c70ffd07de04580370af20ffc1fe92310fa6166c24e81dd219e14843b98817024e1ccc0fc81f103e604bc04781f683f30f1c01b41b9806e06e41e381f883730ffc1fe808b006e06e42bc81dd065a433a0fcc037011615e4093873303e6023c0f8812f07fe0ff491887d30b3612740ee90cf0a421dcc40b81f7820e1b7433d862d234906e61ff83fd011600dc918881f0dc61a5c2bc81dd0ee6205c8e1808b006e15e41ff83fd03ba433c29a81270e662f8c0d685210dd61b341c18920835b022c01b857907fe0ff40ee90cf035a07dc2d441ad835a06e40fbc3ff07fa022c01b9231117906e604580370af20ffc1fe92310fa6166c39b881f1706232a0d6c08b006e15e41ff83fd24621f4c2cd81ad1742127c42541ad811600dc2bc83ff07fa48c43e9859b093e077445a88bf035a241c2378946835b00dc045857903ba22fc1ff83fd219e1484093873324621dec1dc83e51f0e0dac09788bb03a9049e01b808b0af207741ff83fd0aa902de35186a10041022e01b857f05e600dc0ee83ff07fa1dcc41286e50116191c489408b85e602dc47183fd07fe00dc0ee87a50ef21ca4045894f077207cc1f2808f024e24cc173885b01b612ac08d412785e6022c1b6894e816f0bcc045888d129d022e179808b05e602dc4b780370afe00dc0ee88be816f0bcc093803703ba0ffc1fe857f0aaa02dc39f902b11c5049e179803710b615fc0934153882a05b2093c2f307fa0ffc01b81dd0f4a1ca41739211126623fc1df81f3011e1e1445a8912816f0bcc01b81dd07f60ff4390846f017e244c323849a81174624444403787fa0ffc179808b016e238c0ef803712d2049c4b78ba71771049e04582f3037200dc4b481531112049c05b88e3035a1bac4a7415385e6022c01b89690af602dc47181df07fe0ff40a9893323562f3a0a9c2f3011622e40dc852109260b9c42d412785e6022c0a9888905e6022c01b89690af602dc47181df037214841ff83fd024e2e9c407881f22fa253c1dd8bcf0db61b8c499867b0d2e0e14366415381160bcc05b88e3006e25a40dc8153126606b48ad894e835b0ff41ff81df174e1cdc7c281af0701054e2bd83f907fe050c34184d70f52049e0ef88aa816f0bcc04588b9016e3b34179808b117202dc01b8969037204bc0938393073e08042ab855b03ee24cc0ad815302ca222414f8527041a25bc0468222824f04bc179808b024e253c01b8969117202dc2bd832312660f440ad815302ca080444485571f4206b4461885a824f022c17988b9016e00dc4b483d91c323f942ab8fa1042a049c097857b05e6022c45c8323126605943be40b785e6022c01b8969117206e405b812f03f217cc4a7857b0ca625bc29388891f660c8c499465387b216443f487208be70bcc04585f31112022c17988b9035a02c442d45f385e6022c45c80b703f2) (q (ReplayFast.packedGroup 6 0x31c3238f8b141a0f1414082fb1f521d1c16e87530e7a0d741034065820604cc04b86ef00ca129c197819f03ee0ab435383e90e521cbc7cc8719188a07dc5588a8d0132128490d43e98afe2f8c6128aca81df1f343334065812e0ab40cf81f70afe00e403280c904161cdc3958be3184a2e246558acb15b604bc348877d0a8a158484f4039894e067c37785830071019654c8ab1151a1ecc065806b0e2d00e607383cb0c7e1994334819d0c0a1934210824b00fe18a47c1806501de0af405c80a700721424839801e8703199c30e8cce855b025c0fb86ef033e129c52382ad0d4e29ac1e0832f14aa0e0453c43998af61a0c9d44381988a1cf406481df00d612845a081a70532132a197c6a7079618fc144878526de19a2156c1f7033e291c253858314c240a439d87190e0a0ab43048a54855b18fc53c806b09420ab2186c6b501010ab60658647020a125c047845708f5079e1ed81e50c7e0f3c1448c1521e2327c5cb80b9044a079c5d9429d82fe0a0e09e908484fb01fc6894103812e07dc0818133224e023c1fc80e71f1609f454c8a8d0f66032c14082dd0ea61c1c97c8ab084fb03240ce81e182fe36420d3c20b1fc20412099c09703ee129c58a84a103ee1ba458a807f00d63592081c1a7012f07dc197827d14722c741738b110702025c5948a80812f2c741738b1106f60eec1a38adf060e0fa43bc881b265a1b8c321864507320b9c588837b077625b40f0854f026618c41f88037060e0fa43bf87190ef2334408180c3018a025c150876b0ce60c348e44133806e0b9c588837b060e0fa43bd8f9d0e920eec4b6903705060ab433f86810f920fc401b838f06f60c1c1f4877f0e321dec3ab8cd10206031404b829d0df604cc19541e1806e0b9c588837b060e0fa43bd8f9d077625b436c943d0c6219fc3e4830b07e200dc18383e90efe1c643bc8cd10206030c062809705421bec0f0876a87a715fc5f1438184fa0cbc58e8afd03ee28e41c0839989422c8a1c0c2e716220dec18080cb07e23342156cf9d276e40dc2a782ac84fb0cbc1c081f7073215dc13e8a2b07761fa450c84a317d21f743c183d30e8228321e9c2a9064a288a13ec27d0b4e07da13ec399065e07dc414827d068e2b4a154c28907a60f6c0f28c15193e2db411282f11766037c06e855d03cd09f601b8577078a2fa43e98f9d0dba18bc36d87d50e4e1f5c3a187190946251418282a9160601a41be822b245a042413c827d0126025c06285fd0b762c5437f853502fa508a154c3050aee0f145f487d31f3a1b6c36e86310c5e1f5439387d70e861f4440d803700d20c642518945203e1b8c322869b0f8e1fec3428531109a0ddc0dd82a910ab0d7c13c485387364cea414c84103ed1d06183871e8abb15742f444559fd62fa21ccc32f03ee0e6451589ef0aee2da4506845514322fa43e987dd1faa1e0c1e7903926c2288a22ac3bb0aee0c0481284a514610e6619781f708aa1d041cc85a710522fa425f88530fa50e6614a8841061215dc65983c7186e20e43e0945b029614c43bc81b30bba206c996908d07321b8a420c5770f1a2bba414c5770e561f4c41485988e83169c539445588aa488456985a796e62fa222ac57714e62954183871f094a29e21f8c06b16450cbe22a832f07020fc45ef8a8087e328e40fb857f05ce2c4437583f107960a242d3836b06164e84114925c87e307dc51c82e71622217456f432f8702115457e832f147207dc7c58adf078a2b7c14082fb079a133c3758b11274e0fc41b5806904560c2c11f82790e8230d43b5432f83ee28e454082e7162215fc5f1872d0eb21c9c39787430e521d7c09d83c70dd602041b5806905fe215c11f830b231609ec290832f0d2e18649da47898fa62fa222ac841070207dc22a885524422fa43c48a0c88ab21041c08bdf03ee128c35385770b361f4c3958455243e12fc6988aca88ab15dc2cd87d31f3a1a9c53583c10dba18b422a86a70dd60f2c9b885b1975e198222ac0370aee166c3e98f9d0d4e29ac1e086dd0c5a1bac53c853500d61b6c33f85dd115e1f5439387d70f3a2954317901f0c82191433087c90c32404c22a85b110ad216e29a8af490830e040fb88410ff2286242acbdf13dd21060fb84cf0dd62f7c42084a515ea07dc03f806905fe3502420c5770b361f4c39587f914c212fc57347f989461fe21c0c381108228e455c80711639214e92c8b02900342344008684908307dc1c08841109f128c090c577024121062bb8aab13fe0eec184837f181a2dbc8128e5f1c9e1904316849d0d8a198a419c30709461c7a414c53516291fa662d8c5c81e303c407f8734870307dc1c087e910522edc5404829957228e41738b110276438484247e983ee2bf455c82e716221fa464d460985f618221c0c84103ee20a44198381176e27ba1c0c57726ce283461293e10701212e3759190908307dc4208828908b3f543e948418dd646441f78840905320a40fb484193fe291c54692230a6a2ac2414c8291082007450c4841905220ce375819d10e520a654c86eb05fe397a3f4c7390ec628e487087c386e20c2c62a47b3951a0bec54c47ada3de092402f8ed28f530f6c3f3821503160e6a164c7370e721d143b182c88e1308fc1b982fd1dc519de1c2924483f316145e841f783ee26940fc89df0cee26540d3c585034d) (ReplayFast.packedGroup 6 0x146c02e922a8c0315dc31f88990c0216c40d6c61f0c3a109c32b906b0c7206b20bac1910b2241ac28b86a30d5e44dc804817503ad043e0798f8b0d72510474d865f0712043a35cc1710aee180474d8dd50da62e8429a852f0fba27b4510878306da40e2300c65f20b5144693482be844f16441098fa1032a065c1c9839f1f462102079cf8b044e14442a1817101e6372c35c86c71d1a39941938b0114ca04f450e45118c023e2c11392290a2118062bb901f0c8222e483b4511a882227a113cf8b0aee089c2a180f30d861346940901e844f16447c5860101e6064444c8227205a229425e84d110a220a428844d19f1618040798227117640b2113c5910c023e2c0798191044e0f6c61184d08c033e2c300922b0bc622ee45280050ad2156431f905b281a11d245cc63f073e0e4c30f88ab12bd22660c885770776226480f859b060219043e887dd10361e0c37183e50d2e146c80188b907b63f6245cc36d15c518060b8889f1b961b4c297853514420db4300905a916b2c4c537935b15fd22960c8859111f119ae20b8f828a2319ac01a85109133409428e83b914cd14e62bb86e5203a14bc4c9938f138d13467c580f3034a15dc14a84f1203e1b9480e84a5103e206c29c8f9d114a133494240f382e23a4444c8dd481e30eec07984d1272633b454f80f107cd134653384d1148503ce53b8aaf01e203ca459cb1314de1efe9c98afe8a7312942bb8b0714ee2bcc29c83010f7e30dc9cd868116de1fc484648af953a2aa43ec89f8915702e45c248a58e52203c7c38a67179e29da450caaf0a6227ea44fc1711b9a3a2444cc4a50da5225e11084e8911f26444ea939313892236446888f085a2df2447ce81088e343a446ce6f1cea10ec68648419082029c00f43a7874e264c4c0813b138d222e6a38ef704b63c6a444c0d1242900f616082bf007a2012441c01d137922062e58535224121f62cc8d6f16ee1f4243dc5770a4221e62cc87dd0f0621de1dd88a890eb203c40b838d9f32206c3bb838c90e7268c5e7899c90e3122c2cd486b939e2f3c4e148658ab243da430c62b00412106420801e8d2b14f443b44c98c8e127c80f43498d721b1c1a44407a41e1e4c5c38f5c85770aec1d29409080d089e31e84c90a3212ec11386950c3a1b2a428c3db10a1189e313863890bb12d42ea80b7109b104ca264841900a204a2adc55b011920a680191191fb11fee25d867889a32f3c407881710323e643bb878309a10c961da83248e8f064c3a347e78ff22a5a20cc4190a351f2611d859a8f8f14c474d47c586ea35ba3d9c30127911e363c68aec8f4f0e7c97388048ed31e34575475d8b220f6c7d08215032a0e6a3a9c36d0d06174a3a4c4b50b0e186a3a3c18d003d1c1e0c6814d03a916ee972815b1dea47ac051801f032613862a18b62826b0dc46264065826a0192094c12905d50ea62bc8d02856b1f741da83a881d30f5407481f7056a13848c38309060a2b4a270c2b501d2461c1ea81f706120ad407481f70a9217cc5558c451f161cdc539872b0e16023c253863f184d03c62bb93e101e21c2a15ac5bb056a0f540fb830909c1169e3e8924f0fb913862708b1c856b0f5407481f7056a169a156c5dd05590ad618482b48dff1f4c3ee936112091bde9b090388b4f0c242d342b5856a2c72022c18b029a01121b3c3671041157e1df81f281e703cc2af46f38c5a499a1eac3d5177e03a22f9c58f0f4d05860b081d487ab07dc1ea86f30be61bdc55c46fba4de1f0237bc2e716220eec63a8c448be71bcc1ea86fb01d207dc4b683bb058e0b9c3e08b110ef21dec40d872b1f3a1b945e786450c862c942f98a8103ba15fc5b4870b1956041c048832108ae1bdc3b545f383fe481c1ca9193277217ca37dc6f307aa4a8c57e46f387aa1a140fb46f1893a11ea156c2ad21191a161dd8c5b07cd19ce1c3896287ab03a48c483d48c130f343044629879618261c3904087ab2c741ea80e903ee0ad4270c84f15550ad62bb83db09462e843e98f9d056a2b4c90f943d14e619ec8698b03179e2c642a3815d240e41a425c84e0856b3e7439583db068e18fc0f38a7324063f545818cab020e0ad41ca9393025e19ec58c8547268a464c84f8413082a0e6c25b82251fe917f63958b8e8b77462407445a790822c721eac0e9231220a458e40e98b4e07dc04b803907762ccc50c80e913fe49b4394877907ca0f5400c8a0c87ab18fc1a389ef0e160db404790f1144503a60f2858f0b76283418393110ef61dfc3958f9d0e3230944f783d5042e1f9c51180bf01ba2f3c51a876901d228c22ddc58f1f1627bc0f38a2327261df451a45a78b4e00e404b85fd0b7607dc18393110ef23e642538c450dd207dc55884a11e7116ee1dd85ba8bfb229c04b45bb8ffa2a322d3c5a70c8200e41dd8c0c8b4f025c253863f0dd219922aec5dd02671a143fd8132899701ac94144978c660ab63ae82ac806f01ac949402d806e00b222bc0370b75090601b824087e300dc4844001806e000210dc03704350fa601b86fe85bb00dc37842ad806e1f12132c0370f9104ce01b87c6820700dc3794065806e1bea01cc09703ee0194515803907f2067c4f789ff188a1cdc395870b184a023c3c28a0c807301945158097143207dc0cf89ff018e040c4f7820b0e6e1cac61280391419040e13289ff03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c05380f91f8e11ac25a853d2191097e26e80e5807a001437a841f00aa3e2c072898f1372273c117d169035b0f1c2fb40e58aee00f402a80a701ca150c1a284cb0ed10396002803d00aa15dc3c681ad070a0394854822f1b323d5a117c5770acd06b63e38344814f039c2708dac807b00f40028c15014e12d437a86910a7a189a053c03d000a015405389cf1f16263c2bb83cf1faa1f4c2cc852f1399029e02a8005007a079c7c5863f172e0a2412f90f1182a0f3c37a82250aee18e466e8021073a0e8430e86630946105c23684630b361f4c39580a7045e141c1a4888d025e5172053c055007a001460a86f5044a18e425180b70c7e43c405382891f22097c14a81ad0e8e4fe492f851a835b510413e403d835a00143a481ad00aa00142a185cb1372007401e899e8bef207c64788248b9700142bb81ad0a8601543b485670b9603942fb45cb894a16749ab87d08acf1da4297878c835b00142e584b50d2214f40d6909f0f961e9c07381b102ae210403f85668b9701542e58577137250542e445f781ce13846d445d791d63fac5c445cb8c7e15dc02a829528821da4252827d0d8e1b0c11792ad20ce01b47f68509126909f67448e950cb2197c74b8e930bae1fc43f585f700da09f2270c0c901962a4a20fcc15066b089415dc63f0c72198430e802084bf0f3c7de405580aa001460a8f8b05ba15dc37a82250c7e079c31c90f10042023c30e9077093a166c3e9872b283a08ec4c3405590f60152117c54300fd0156002825f070a01541b98e6c80ab001412f803d070a3bd437a82bb01ce21040c984e103b206c402b805507ba4bdc35186ab0fee1f84117833511b900f631f83851dea0f3c0c8922b09c24f140af801f014e00f212fc00505ba097c073841f096a1a4484f87a70f96055c0d8807f1082159c6d68d1b224201bc2e5456787ba4a5c3358923066a159c35592ac8acf1bd40308567202a187446e466b8d8a02ea20fc25f05ba3e2c2bb88790aee107c3358531099a25cc4bc82fd1249097e00282dd035a097c8238e9a84bf411c12f466b91064fda20fd3f7250a203c40c8f990f063e141059405035e448212fc07f252e344c722825f04c6399c3628e9281cb41ac25d81910a36219431f838501ca1b34368868f0c3a404401080030c72105c32b8f8281cb064428d886520d60aec25d863f1dea19ac2de841f082e210407280a724cd19ae1c2834f0cd640b41ce925485770f3c11680b902be0aea335c63f0042402431c80030cb219aa3e4c65b0c3a218207cce5f183630543328e910c92192c07c889505d236b23d3c6931099018625a851500c241e2313c2250c7e513431c90f1004211ac30e866289bb00140d6c59103ca14f434884b5213e161ca2687cb0362137431381ac8c030dac2fec63f0bf90b762bb8ba10fba1e0c6154085856a2e82002cf8b000a15dc04289cd1386263c24f859b0fa61cac9ad89cf077e161c5a140859f160014042851109a215dc30086b9064a0a543bc877b1f321cac7c2820b283a3e1c0258083028a04dc24f809b10920b7438846b9893e2682300c005010a13447c586010ef60c92300c4d10a221cac25f859103ca127c447897f096a06442c385738c4e043a288c49f1321134624f89c4810b3e2c00280850aee166c3e88f991f0a1f743c187d30e560c940bc898d07723e1c1f2812f0a220dac0d481d512f502167c5800509a2021429cc57701e1144629e8543074d02160ee8577133a166c3e9872b283a3e1c09785770b361f4c7ce89c5250a4edc33d85dd0a224a64014883f138a15dc14a89c7098e19f48678459010a026c29c87110c8a040a288c5910a4214bc29a89c712f6064483d842720b513462bb898d01e30ad42cd4005894603c47c580050a22161c2bb8d030b361f4c7ce872b04861342288c5770b361f4c68185108a3b155c12145119f3a1cac52085870485134651f82278612147207dc5790aea29c2078c4a31f1615dc00282270a42150c26885110b3a1f4c7ce872b0aee407c07888390c82340c180863f0aee210ca0e8f87011e03ec15f85090ae60a247e3839305e23f644148d731a36197c4464573952204ec4fa44d19d221b0c2bb84d0844f3e2c2bb80050ae6089c45986010a5e3a6c32f8e571d2609a4719806d04ba344c6b98e448c03340c55442278aee089c2cd87d30fba1e0c078852f0f920eec5508a450b634d841f245738aee3a242b98baf0c7e22ac144907711724db466e82be8ae715dc2b988b30a5e340c3f345738aee03c429787c90fcd144668188ae844f0c2472b41ad88be088c087c53d01e64f02002c005096a14f42c881e5021e0f6c7d088290a2a161c31380f2821f14f425a859103ca06c42c386270ae6117c63e8393073e03cc9e08223082a02e49dd84e681e714f4351885c800b128c079863f0b223e2c2bb810f0a8606b4459800505120f6c3ae8fa1017220a403f82bf0a12089a002c5210b3a1f5c38c8543036200142658344844f2234106c61d0cae333a0d6c52110cd001631f859103ca1b0c11380bf274a00143d381ad042a0e4c15e82c10a12023c231846d020a141c033888c835b00142c8850d041a43fc8c6888d02eb142415f410f9f1615dc079863f021e180445981ad0b623e2c2bb810f0b361f4440d863f02ea12f428880a70172007c0c886e30d2e) (ReplayFast.packedGroup 6 0x24ce25580b30c7e2d640b7492b89560472493c4ab0162046a490c30b077a1dec490875723c523be185902b11de1cda491c57f0356013c8f690ec91d3161c47447f387b21bac1f983970fe524863bc877b0ed63e7499c491f89564f5248ec1df0dca2eac40f829b0e89246e11a938d1227475c894866091c7238c75d861921b24494956490da25243648928f4527864ba2485ce3123ae24b2484c62d2365241e31692188113134c04446a58d4a119a47fc03d11fd24161ca812c807b241401e8866920b10f4224844b1aa924066b18d7b086e356247fcd531ac123ee547822b154923e68f78c6f022d1ed641f87b5264d02ae0558c68868b1074831422d800605b210fc2bf058208b41cf828b0b8a0854108856101ae087c1a248f3a4563bd446145e18b8a15642ab821504260e7406b88c30bc204b2465c3bd0502232a0f6c37903d923be1de875723ca1d12473c189256630c2471cf1f22523aea46ed16f1045236e5d891d708f91f3e22e87ce91af0dd43ef48d1914a48aa466c3a5062621fa465c64720a1231e144819a918b0c2c1b693c6917f06442a181d88f8f4d5c3e348bb80e6007a10fc14f02be007a10ec21d043e1daa45cc3c7078a278a091c6ed024522ce14082f91f4d22be30f82248eeb30143ba45178b22145a44fc6470616413244cc69f1431223e3698caa9117163c8a548838e6e2dd2414c829186118f630f863d0cd122061e38b2690f74f4ca32486590ca108243cd38f22d1211e17c836d0616211a439d2730dc518069968601103d219e7b28f7b088a358a1a7d009069e4fd2432c93b10c3183c80182ee90bb0f0412841238a8216d2000c123000121064208be2909b15dc9db47f7a29a06143fb47238e461f9a099c69b0d3a04ca424c5990b261f4c3958b9a90870a3c00f47eb8aee1faa420c13b19b120fe0c2869f1f7d20f634193ae90531cf441293268f8b14ac3e2426784ce3b62195c38f0655156e338855a8fff0ddc62a47f78d3e46e23f9c0db26422e423f8c5610cf1172629585c88fd714ac149479183560eec92882f30f222d220d5c77907fa4c420d4c3b90af206ac2cc8d6f03523192187c7dd0f060c3a3f3c06906ee06ea289c22b060a3b1a286c5130a1a1b2a3f1c3b7076a26aa2dfc3750b7d1f1e40d8f991f0a1c545f64247848e0bba0d7c0d501b2007a0d5c3b90f8e06ac1f28729035e2caa3e3cf87077206ac0d983e48f3308fc9eb47978a6a26423c6c2f727791dce4fa853515291dbe34b92708e2b400ca0946938c7a321a118c69302d608c218bc3170a6a14c45794239847214520d4c1a90f310af625282bc865f1bac19745ed838a1c5200dc5ed003506ae2bc81aa8ed31a5c4624055877e015238ec52312390ac61d282b08da3149c5e646a3800a03a205cc0ed0171090610e82408cd70f1c5a1465f8772312a0b9c52302e519661e38cec86cb06141b246278b021f8a305c5770f2d00461bd80110db117de1dd8772861f0dd481c42db8276421210dc62f0e8a0b6c187821a85b3086c16d848b05b1172e1bd83b5265916fe2988d6e8b6f0f3c2fe456d85f24c422b5c66d0265156e3b782648a2f088c10a4467876e2e32044c5890b220224054895482cb16444178165015202744618223042505962c8882f02ca119c11188c30a2d146659f821483f72cbc8b4416587a205940fd45179f420e7c2ad89548023004499642c59b8a394472c82c51cad13761e081a0883f0f1c0f9431f8d5e1b1c28d4005800a0c7c20f9190863f00148c485190a7a15ac20f80b90a2e01fc073831f110213722b5c41f270600122b3c5fd0fa5146628c841f22fa001228cc005237a001420f938107b2020420f80b90aee14642b38599203a1f443e986411f3a21cc41e8f410d9248fa2b3c0b9003a4fda13bd1ef04ed114e22980ba8a3325e44de87d9136d145e29e929684df09bc7634277966a09da12dc27504b63c42287c27504ce3b72283c5870826139a07bcdb701ee34ea270c24b2332182c33044dd9b7233d412d8db2899715dca2544bb9c8a1fcc72b4453a7a240ca221c55720f90d161d2812d100909de94d879a84e709cc13b8d38820b167438e8104857b14d42294079896a0aec1278078857700d401884e6849f014c02b918e8473093c28b40e590ca13a205cc005083e4644072841f000a2f5c07285430a7a148420f8005079602041c180b90b8e16f411c9199057508e603f834500d24ba2072c005083e039404040f9802a001c9d2879a81cb00141c38383083e0f2c03f82390c3e187435980f907e60394073839f26da143c67740f9879607942c883d901f2110c28c423987060f2c05c86a30d9618fc2db90f8817318fc330864d0b7e0a3416082bd017208e2236d36f058109f64458ee904e209f212bcef31e8a095c763446381963ea2221d1030a29107e375800484c33a2c73282611c85097e2b6825e87631cdc7cc872b1f3a1f443ff43a180d24c721a2c34500da4bbc50b870114210d1650f8701145d03d67a08d6901ea36fa18fcf411ad2096c7864317942e14bc50a427d84b234aa12fc56b062e0ec207cc4bb062e495c01040e5800641bc5f940a79fb64ea202ac30b02760c7a01ec44f08863542002cf8b00aa03940028577131e0f1c2c389cd093e166c5a187d2800b039401e8055000a0f3c31f8587183a)) (q (ReplayFast.packedGroup 6 0x1ac49b5854a8903128c26843fd85ee0bfc4d543498ff2270a0b9c8d9261902ae3858b49011e1bca026c0a3009a02ac963848107fa087c143916910461d4441087030c8e1a7c0b9879915a105ce2bc81dd0962148c1a481728903191c8b488230ea2087c337879915a50ff62f0866f14e6191c99388230ea2087c2f08799149d0d2624084fc8157133c02680a301560d2407485790ff245a44128777139a0e7e24f85290b2d0d2600287f912be26b2055c4cf21a602aa161c523043714a4589404d8146013410d84cf0586103c4f442c3881e29bc29a840f0aee45a441287770b2e0a9624f8a6e8437028c02684cf043627a44be8f8b244e281a10dc4cf0156086c98585770ff2273c2989169104a1ddc2cb828d893e273210dc0e90a561fe461989cf09621fda055c7f9131d02562c58f810ca60802026c0a3054a025426783c70af245a440f8f9d0db619ec36e862d03ba12ac4af8a07079e16a48b980b301560b0c34983a5073e0a348d98a2b047e1a7c28f804d001e0d242e69199101228a47838f010962120204ac57903ba1654267864722d2407440f8823103614c429585350e563e743a882ad01c60f1c3858cab0dba1b6c09c81310c5a17740558ad105020ff404a821a855b161c3358b14854b028c3fc8647054a133c4be42a58af2407429a84cf139906e62bc85990fa63e7480e81dd078e164c36d86f9055904962bc829281a7177424b40a3824a06e40698ae701460a942d58a591266257455d40d3824a06e405182a50b5629641dc857903ba24cc55d84ab2452150c915839d01a62b9418183730f8224944949433265a1e0c26284830aa90a960dc81250146284442d8a5907be3e2c0d08abb038e02c425585bf15ce14ac2c985f70e1a0a922dfc1b9024a028c2bb83df1f16068404485bf15c9216e0dc81251422255c42d896186fe202a4abc5d715ca161c33587d315c614d45a241b98146255c2d58125126606e4526895fa2d2191c41187510f3106e617e92a081a7035c0699193044206e4461495792ae0494051895f084645a441288270eee1e0c4b183df12c23e2c0d0928692c329ac295886292bf257c2119169104a1ddc4b088eb12c7279c7c58a0492c329a47c58ac892bf02241dd8647265a0dd44f34957824a0ee42bc8647203e06cc4a6c49f143d136e3e984da8c1f02cc31f941902dd04b63958f9d1299049609280a30c1e19bc096840f14c245344108703081e087c1438a5f22a22972096c66f070a0ee42bc821f09560a1c4ab8b450fa61cac0f98f87011e04bc08d811f01a6035c03a801f11b21714986812d07264b6a4abc9570a462afc4aed14d103606aa4abcaf912a714bc57a460f8146103c092860f13ca103c1ba88a98c1614d452e460f824a183c1dc885b11522d1242dc85b143214a450a485b8a56216a4a7d07302ae04ac84f460f824a253c5a2860f025e251418b494f877222a63ee87831151193624f94108c1f0ee47c3872b2521183624f8d7a8b530f3c25ec63f095645cc6b68669051a1874326421f81660f3c31f821e81571bd405983cf22e61a4c1d2828d051602dc010804d0c1e16441e782c101560e7c25e451f91860464961821886931a4425c81570692427a25ec79b0446147c25e88c2824b049405180b3077615dc1e791730d260e94146804d0c821934372901d265a1834302881f0a420dac7ce85a9168d180605983b9079e45cc34983a5051a013432086010dc9013605984ab0c7e35b483b861d0d561adc026802091e714a44f5466f8a860b62092c0a3024a19bc2f0cfb323d602a404e85e08cdf028c21183bb0cde15dc323901f093e2942337c57922d2191c40f932d0e563e741b58f87283a21345a3812f011e18b433d866f06950b66479815f05b119be255933685b323cc0c8807503a50496051840f024a108c4f185770c8e407429a8a50824b0eec2bc812505b2191c80f849f14110b6632381b2824b0be4140856d124a1de4092856d05f224942bc877b0e56507404a80290ef21d3c14081dd186e2dbc3b585dd0cde18bc16c9024836715e480e932d0dca06cca1c412583ba04943b5494d9736213234cc2fd06e61f7a0a5c57916d102e60d6914c814702e40a580a30d322aec35180b5129a3e2c52c494d936e1a8c2bb87e9a29a1a7c40f942b0e5603fca0e4699829602e40518577106626da051c699070a028c1e786a3129a1fa44c5494d8d320e1405186a3070a15dc4a48a5d0d3e1294a154949879e1fa2400c81f22991fa68a685fd103d1a6616e89a90d3203a48a6881b0356434c4c5469987be23b44c58749137a19647e987c0816b15dc1dd90230a4602d20a5c7e90aee1a8c20085770d460a5417e80b587760f9c61b814b0ef2206c34c40a382b647ac60f80b50146155c2e282132692074234cc5dd28b21b9434c88008fd31fa42bb92a305f2191c80f8947893e26ba4a2c691253124a62bc892892830eec2bb87c491370eec44d40b981720dcc1dd85770b2a30241f285d30c5a1de43c0867b10361ddc372914d0b36190404b86a3093a1bd4331861f0c3a00848808665074a0e5c362909c9273161c33549358a6a2e5205cc59512720dd4508897b18ba1de440d914d126a02e404b493987760f943bc878110361ddc2bb9169174226da49ac42314090b260ef817f0592081c16782cb23a9) (q (ReplayFast.packedGroup 6 0x1434286938a5227ea342c3730c15093e0518653004e27e4002824f0a52289a33bd2cd0001194e00285c9014518ae32088288c1f15dc5c945c98aee17220adcc3113f1044e7f380e88153047408d80730805027677a815b23d6027405481130e8e01cc0e84607a2020082300c075117500168de800483f7127c0fd45fd8cca199c2fbc61d00ed17d6097894484733fb411c4555878e15521d8c3c70761159e8e98798800b028c00e80048a2f0074051424f8aee2222002c0a3004e001455582fd0aee0eec812849f1561001601380a3000a1a4429e87cb129e093c2c3930b0a2e4a7c2b3424f879e1a8c31f91730166201425591b3049e047a2b3c56d22d228ec335881e8a2f4c2c3a489f914822a9c2b385350a2d17362978659148508be450852f0a6a27f20ebca8b0a5e2a22002c027014608bc0eb800509564a7c307856d22d228ec0d68a8a800b00149f692a283af103c0eb45bf8956183a0ebd1bb0b160f441178577000a4fb43e087790f02206c3bb85bf1dea0e142a1815b040602942f8874703ae015c89a92f68b7f16645d093f6845f08bc554456b9ea611e2117c5670ad608bc520456b89b627e441a88ea8acf1fe44cf45178956124c1e7917301660a2e145811b22f6047a249ca8709560f1c2bb8599093e1f4c3958f9d0dba2e6c72a42998af215d452240a382ee0a6449980a28533009c0bb8a91109e26da051c17705322b848c480a28533009c0bb8a9115760a6452c82dd8aee1e4214cc177004e2a442bb83b703be028c14c89b716ba2b941819311204e238481183730ef6130ca238485174d0a662bb802702ee340c54841778146462401380a302ee124c14c84d116ce0b741c285672596145c5304567879e17f440f87370ef6147e7c28b712809145e5b3874914bd134696586a285bb0b745b383bb0aee13442d38a5d0a5e1662268c3cf070a06b432c94050bfa220a14cc027014605dc24983bb079e15dc4608299152e058c2a38691075a50bc33b83a506260dcc60485d307ca4cb431686210bba1de4320862b1036008437185f50ad50a661c284d116ce28f414c852f152913464cd93ef0d09124e549849315da1d24a0b449389262d9c52d81ad0dca0f3c2bb83850bfa1cdc3e984d089270014a0b42dd89261a8a14cc3cf0ace218a0bbc0a3050e0a64051851f05ba05dc28b92cb15f1145e24989530425124e2bb851682ef15dc2a1849302ee2afc3c88a5e82ef0eec2df8a4b0b4e494432c9039168e2ddc39481768b7f15dc109852f0f22297216ec0a30532147c16e8abf0b5226f216ec51f0b7e0b744d445bf842614bc4dd85a9860e1a12109c3bb0425147e28f828715d9147e8688abd03be15dc28f8aef0a461c74258901d242a1f442cbc48f0f49147e28f85430926296c2aa852f15d515562bb85930b321f443e982f30e560a84385451f8aee340c4dc4299804e028c5498a830a3e0a641438a968533009c2bb80a30532100454c42998776150c2498a3d03ba06b432c81ab0dc640e498883550531147e549899b27e21a1228bc52327f50a663b5829b0532181a26dc54309250006025800103e1028e0518a11004e2a442bb84db17262b9a26dc0a30a2e28442bb851f1fce29642eb8ae50b0e19ac26d8ae28a3f028c2bb80271522340c4db4517804e028c5488ae100e22842051d1bd01451346438820a8147009c0518a1309a2145c4f244f79f32206c27b8f848a2f15e44fa83a912f218043c88a0289a3009c0518a1309a230cc18b44d1877627d4109c5a710c5028e013821301450d2633584da8147028c5498a3d0ee62582051c0a3042701c42bb944b0a6a2baa051ca9312822d6c54c87810eee4c2c4758a96809b128c4dc40278146009c0268213069246243378aef0bc2296c2bc84d1229a20943bb859709fb127c57544d18cde2bbc2948aea8427028c013804d04260d268c48ae08427133c86989b914b615e49108abd0d461a7ca1584a515d501360268213099e12ac01386eb1d22127c5714213809a009c0518ae11426084c3f58aee8427103c52d85790bae2bb42c38aeb020b127c2cd80978cd61f4a026c027009a133c508809714b204143f58ae6820b009c4db800524422aea04bc02714220f3404a87eb01d1013601380a315c2284c2ca804d0fd6025a026c9b91426001455e90d10b2215dc9108ba114b61f4c3eb87d526163e7438c872715da1b742988105017e01341094105a442296c9858aed0a62128c575806b006f00dc1538104809b05e43f3402786920134499802723120134051895f1589009e01386eb0f5a513a013c04d014628740138f8b14ca15e4323901d0a562c0c7c58a6522d2175c40f89391601009e1a4804d0146009a24bc4d302aa08449618116804f12ac50e9169092e207c4128b031f3a1ddc3708a6508e2071c058858b07260ecc2bb86dd0c5a46cc1598955042a00fc0134497a2d2191c40f872b1f3a2b142558a1d034215dc43786dd0cf618b424b8a651d8250ec80e8cab1602023c290812f2349125e23881c7056602245f78393007e145a1a4c04d06921fe405191891385103620d93de87fb50f40838a4c8693028c02683490116028c0268349092e1eb420683fc898b14d453343fd8dd60ff4262890d07d9103685593251da61c8420644c5a25201fc6a54497809a028c82c83488907) (ReplayFast.packedGroup 6 0x8c411dc5a708d108c61dd8a0924a2169c36e859b0c5a1274118897f1c4e105c2f386630c820c42118c019269a226a109c20f0632093c0b980630aee1a9ca2082190a5e084c505421994121e444f542138f2227b2107c173001608ba0b9c0630aee0c6412786a7001605cc10785990fa63e7490a87d1203a08ec50383c505e6340c24586dd05360a844be84ab0162361a107c9f313f206de181883882e715dc0b98213140e15544f44173917227cc4fc89e10267212441c406380c605cc1dd87fd001614c429a88cf0aee0c641ba8b5b0ba6302499687790bba188440d81330dc5018e0b98063036e30cca2041b780c605cc295853500162a9c815873728820ab453741738996018c0db85770b321f743c18b5b001611fc09785990faa1c9c18c824f166205ac033820f011a02c425581730231083e4cf806b154d06de03185770b321f4c395800b0b422a1c5209225133e124c553417381b217620b5c1b7037902869658a2a811b0a3c06a845f014202320b4c6150a35055e2c58bef0bd1040612b81571759038e11285fc80c70c64353824e8037095471f400b8632093c0f3800a801b15dc0f4400b8632093c03185870d220f6c0f2800b0036036c19c84ab069a0cc40719073043209342b08565048e0404274800d0f4e0ccc19d83ab26d61abc35982750cce11cc1718119100e055e4b3825682031b1c35a86c90cd21a2c03b40e383ca0f6c34880db06720d34255833126424f8c31b892a801b161ca269453001a11d200dc00b00c6161c18c824f0d220f6c0f2801b01c60e6c83984b902ae253c10784ed0d8e1b240d8841308c2119433440e38b0e10540b5878b09da107496d401b8632093c1ed82110632093c03186910016038c1ed90db0036253c126805f0201006e18c824f00c61a4400580e321b60f6c990828f074a079436386c902e605a49f1801b0cc20b8c12d4173817a397c75083d104d238f2071c587082a05ac3c580e280170c6412780630b0e1a9c34883db03ca002c06d8c33067205cc10c856104621e9c1a190dd05e242b4320822506264dac64f83b305620b9484d842706ee20ba172c2e5093e0c46417932d144d0b966a4852b0a6a2c540d98a7885631a5c2bb942a84630c64127859500c6002c06d83db0d2208c40b99073049a091c10c856109560ce4158863b23d201dc46690dd273a120c856850e8563158c2218f9524f905ce18c824f00c6002c1ed869101b608c419c9321072e1794188824d2586017c956400d896e01da005c5870d220f6c005816923760ac40b9834b26422ed4172400b8b0e1a441ed8453001641cc10a86850f6d002e2c383db083a003419b80bd074a0e5c86e930d260a2ed4005931508f9114e29e87cb0eb9102e9aa87d28663161c198833d00362ed42dc84ec87a30cc419e801b12850d362c3841502d61074172d33d09d908c62c3841502d608c442d82e509da12dc43f43398a7a1f2c3cd43378fce0e6c25c81570de50b9620a816b195e4d1213ac6af12a107a6290829281fb4ae408c40f78aee1972071c3db083a0842031c063081e12ac18c824f01b6079c1ed80e303d203dc85683a5072e03f48758b9083d307a403e902f27fe3ec20f4c4ab015a046a094c4351ee903de34786890d761afc112866681c70c64127806301b624aa031c07f00c61654071859101ee03a2071c319049e018c07183db1f42085444190bb020103de2a581291d35038e031807f1cda397c1388d1a80c7018c1e88319049e079c071861f0c3a1b1432a86b7110e4272071c319049e018c3cc80e90d4e16540f486c70d7601fc19b80f701c6148c295905b0946260207bc319049e1e6407481b110ca0b9407b860d04e90b968dd83d103ce0d34172863b0cc50cde18c824f0f3203a40948319049e1e6424e80e90cea167213ac7eb12fd03de67880f71b7507a618c824f00c61e6407481e907a24b8a0f4c5950a963524094c52b0ca5018e18c824f03ce0f6c031861d0d8a195435b85e5199d018e18c824f03ce09d403f80e90632093c03181290d5e22da094c0bb0252419c8798cb880c702ec80183db03ca000c20e9019042208542de861505c2159401181e900c61b1c19c840a84eb0c641278591042e0f6c37a888908a6400c80c81b10b7a01fc18c824f07b6164410a821708a642f40118fa105c2079c35381e500c61b1c19c840b2882411c184942480c70c648338bb52116223419b884304ea018c67b427584e209d473448898c3e187432a83ab199d0b961ed81e501ba037c17288d29107037c72f83db03ca3a84229826905c20ce471e486f8d7a0d2a3f3c3db26420842094c3db1f4208442c89321072e04a2133c2671e81143e137850f25f509be7a2826f1a8103f601980fc84b74ba412d93c31e891e6e06d83db25da065c0ca879b08061f9a0b9c3d101ba037c2ec81728bcb0e941cb85e490b70e941cb8fdc8bcb179484e40639a2a345c0318d0c9087396c728919f1b8920be1b98a26869b037406f82370699099e1338d68849b210c12642478c96091a402c3a5222d1fde25189cc8a773d0429d8f46825310747f783a502511f9e14788128f9712d45bf479987b620bc8dd839b26761e6a2e0c5c118411c3696589fc8de74ff41a546858ac205ac20a84ec849f46f400292cb049d194e2918529145d093e3298027049e)))) (q (q (ReplayFast.packedGroup 6 0x6e605c807514a6264c0dc8b9d14e200643bc878110361e7c3bb86e30d2e098c0c8899307b640b405f84a3174216742a68521083212520dcc0b914fa01d44c9810d8cea2fa205cc075021a06e49c980b9000a2e744e1825ba4422b1205cc00504b602e49108aca84b702e40fb41b9821a01d49c985750372128c1849432837300140dc82098a5e27120edc3b903ba1f443e987dd10361cac3c186e303e640e414f931083730dcc405410d821a06e4013857500ea076c12d8b9d04121352134d169229a29820edc575131e262c3238b9d04124072086c1b9004e0ed41ef857500ea076ca07810c83b72624211898a837301d42f180e90aea178c03a82090525061e1b6892280eb06e409282692312077401381db00ea061c5764075804e0db4914839d032248ac2bc8b4d101604bc29091f100ea074a0edc02703ba09c457681db15a109c60ee826d15b6211c57c426da29a3e3419242698372049452f8a530846462453841b9824a06e49c9802680eb01d446141b9a31204942ba81b914b6191c152901e8373049401385750372292c17e826883730494013857503720be4134c683186d098e9138a5e84b7293c9138a5a84ab0be4126c36d0fbd08de8c489ce8463128c4c642098a4603a20f4c5230ae1061e0c38c5083b7232c58c41d786da119a0dcc0271496297c0dbc36d06061c6a0d6c523067d061e9e78ad0824b06fc5c880db031e062c09241778a6a14a4515412588061142054c3672299003604680a901b2100c8e2801e800b15dc0c381b7035a0c64031800d000a009c0bb8125050e148c0dc412580c616643ee87830ada04948698a40837314a455741b7835a0c640068005004e05dc03181b7050e2a2a0dbc8350e3906b618c800d259600120c3d18900c500062bb81ab16563e640ef820b043a0002006c063050e018c869800c82d30f0c2bc887c828f15e42d3804b8646166a006c00d0aee012c0a38a8b147606b437286e30bfe075c51d81ad0dca0f1c2cc85930fa618847ce815f0cfa06e20a3c04b0aee018c0a38a5323ce293c1dd85a70b3214bc5284147809615dc18c8063034a0f1c0a380830a4205a447b82090d2e0e1456b852915b61bd492886db0dba19ec316824d0d9d05a60258147035a0ec432c851e828f018c8f38ad1035a0ec43718bed1f0a1a5c0bc8c3103d22b4a099c3c70e563e7495781f081070f1c0ef8599242a31943e9872b1f3a1be40f881f300021b6c36e814701061774263802d174e1fbc22c863280970034031804b030e04cc8f381b7148104ce09980630786061c0258577001a12ac1c285930b3218b43e9872b1f3a50eca16815f011e04bc33d856a82670f0c0c3804b02d215dc00686a70266267a0c3c04b0aee018c0ef85990fa21f4c7cc8f9d03b60f1436e91e7030e16643e8881b1f322cc47c293fb17da1a5c0bc8a7303d3400c97b41db809615520c3d0230c16076c7c2404b801a012c0f4804b0a4205a40068063030e268c8f384ab155206ac40d83850dca19045578529156a1bd42fe8231093e416a118c65b0d6e09320c3c0630a5e479c55385cd046d012e353804b0aee0f140c38a71047629da0c3c3c500c60e1402581df0a4215dc291852f030e29e437a85a724a2166ca1e86dd0cf6130c316824d04621b3a126c61f0c3a1794112860684631a5c8b686e3090a45620c3c6a714dd012e0b486a70aee08c412687910d4e0c640318385078614840d2893d09562c4c2948b1900961cdc3958f9d287650b40838b49011e04bc33d862d0ad5012e10486971f0a082c0bc804b030e146c1f8900317d90826104916d0cee1b8a126c791139d08c629085230a5e06b41d88659046208de181931084631a9c58a82138dc63e145f686970e29076e14d835282d3213c0ed8169001a48840f4ca450a5e290a0edc00d03ae05a6006816914761a9c4368a4082d31a9c91183c7001a15dc5438599166240742c987d30c4217fc7ce81b90cda4a120afc107287a28ea0a7d00302d24062006c063001a06fc1c28b91031e062c1ed80db029e076c0af824c829f018c00681bf070a2e441ed80db03864c841cb814e837f2e440c7818b01b60f6c03a824c829f4c844028114801b018c869806303d2053c00683db24520e14118868f042644747368e3d04da094c75090e91c99053e0a7815f037e1eda109c06307b648a4074838503d20034143867b0d6e1a3c88e82131cce3a4c1368e32842714a4109400d80c60f6c914800d01d107a603183db245203a41c2857703d2076c0ec814f02be063c1cd824c8427148c1094231869600cc11b90e70b821b3a10cc6751741084e4ea8a77235a2b5a107c8650a75056e1398f3504e2358a05aceef1a7e098c7a140638016018c1e78319049e0a248b9400b8016018c3518173016a30cc2bb84010e1902d60b980630632093c00582950d460f3c353815b259615dc4ba89e10fd202d20adc15b13d23f5439b417380c60c641278289079e45cc050c7eb0d45018e0318173041e002c18c824f0d4e30cc1188577048e028410c85290425091e34989fe8463018c0058319049e1a9c1078c330b0e05cc29084b50aee08c412a824684af0eac8804255917208ec10c424793d2041451342318aee27ec4f088810c99084e4f787911419083e18c824f0d4e05cc1099441077646ec10780630aee) (ReplayFast.packedGroup 6 0xee405f820b1f321de41f3812d0e6d03ee03a857900b603ec0b487810eee166c24f8a8882d3016c002815f864a2a1207dc0fb00b60c943bd872b1f0e3e741dc857903ba4d84126815e825b15e409640fb80b60ee42bc800501f61e043bb859b093e2a7a07dc30307cd01d600080fb017e082c7cc8779000a01d41928a4c80eb082c7cc877926220edc1f287371f3a077c8b683550e8a0a6c426404b800a096a000c05b00ea00040258119028f0ea402d81190af200144e181fb26b6273c2c38547021a127c3fb410d8af2086a025c98f109e2902000c05b00ea051c2bc800100960ea400289ab128e0432025c005150a02144cc4001828e061c03a800502d2069402584c1077215e4240859b1fd600020b4c005009605a207bc57901ed05a61d489c7041205a20c3c1472442016c0a38075000a061c4ce424d8642248a0a3c05b00ea051c4c4884f1475051e03a8147113a01d40a38005131a0c0c1fd414780b616a44c34119950e48844cf408386164c24618407b8af2161c00e8aeb093e08dc2cd809715dd01d603d8075010604640a385790b0e151c567849f0437166c39a901f0fa6123c44084af2461051e255821b028d08de29493fa8437127c96582ad103e1cdc5c141478af2166c3e9872b04c50466002807b14ca0a9411b408380b601ec520857900b62a1c0028a9d09562a9c24f859b0fa61cac7ce943b1192023c041404b8af2012a07bc59b0fa61f743c1872b283a3e1c0ee80f680f704640a38579095601ec0fdc72b0fa6166c1918728828f001408c84dd028e15dc11d414783be00145288a6707f60c94185836d0ef61d1414d8c08823312ac02d800501f615e403d872b0ef61f4c2cd849f064a2a7a07dc05b000a28fc521849f0a71020e71890d9023101d603a808301f6051c0fd824d04362bb458980d1093e1cd210dc21b16322c4c134c49f0b361f1c3e8424d83f6020c297824d000a1efa126c1fb0a5e020c53741fb810603ec03a80050b321f4c3958f9d03f62c045388ad1077e247c11586dd17363afa0fdc08301f616643e9872b000a07ec9ad8ac52876023c00284ab123e020c56280fb0b321f4c395807509be127c45a41fb81f616643e98f9d000a2f3c532414780b600145208a9d27262aa2041c1fb049a09a40a38005159206942bc8005010614bc563404b83561bfc025414787720c940a3877884d30b74126c005049a29345298b551f32206c1058a530aea09a4997859a84d300145a98a4c849b15dc134859b049a127c53b424d8ea60932134c2b5049b001453482691f320932134c575000a1f442cc852f14cd09362ba81df000a082c12685990b36122c24286e5103e3e745d384c307f909361db85a683f701d40fd805b0532093413782b5272609a42cd426f85321d4c5224269893e2aba126c05b000a2a842978a9e83f712ac02d8299049a016c14c8005150a28fc1db85990fa61cac7ce943b011e046436e90d917364faa03ac521000a01d407d84ab0b321f4c3958f9d04d207ec5e78a7084d329945628263975250ea03ac075056a1484431424d856a166203ac521095601d4290800514d229341dd85750606408a03ac5790b321f4c3958074848b08ac4854237949e12ac48f944283f72ea42af407b8af201d65d4941c80b7016c03d8075024e03a20edc30b06da4dd20ebc30b06da305a086c3bf0af2075c4d6407b821a01ea0ebc59b0fa6313c3ee40f7877a1c7c18d83e480f7462403a80f7051a03dc03a800504da1202003c2150422158406f80dd044223a40e9800700f5070e3db815103a9049e29f81fa820745a40ee881f10360ffa03ac1270b56001402d8043004e040c2a381fb231201d452a887915a501d6185807503ba315a03ac26914e601d4413412780b6151c0fd8103000a15dc02185ab14c22b048c48aef15ea076c2344103800a016c02180270b56049c8c483c10aee0c2c34f914d103e20847ce87630dba1b6c340867f0386075c0ee86f90e8a0a1431987ef020609141b7836283af075c52841c3a29a208c382881f279e154c0ee8255054a29bc3238b56831f0dbc826412780b600140218027231215dc8a688250eee09b41cf8aea8087161c2cf8b91037e02340938563031e062c2e281c30806105446d804283f712d446841d78a5207ea0e8c1dd1195049e2cf8b91011a15840c7818b11d101d63c181d680b7049c03a81d100b619cc12684a304e206e62bb8740824f01d40e8802700b608dc4d889bd22d2191c41187510ce6273c17c81b920c2049c074424d95da489c56841d1808a01d202dc23700ea00142c5804500b648ac91493a5072608042f8805100ba48a41c98191173a22fc97b831f0d663f4c9d3826e80b701d411b80e90962148c0228027067e016c097850a80b7127402293b90b1600147668f89014a0e4c2e2915d042241540d1805b00a249d40e886c70d920fb2022d3b9008a062c42985c4808b0f6c3db8215029a01142b08904846f16ac03a41b985f202e61da824c80eb08dc5ce81b9017201d41318579000a052c0428ac880eb08dc5ce8075037202e400289b1138e273c0c3c3c303ba0c2c0c34237837202e411b857924422e8433a8ada84c74884568423784c602e403a823684c701d413180e884e31fe455f4263837202e40028263029609b45644263817201d4002826d138d)) (q (ReplayFast.packedGroup 6 0xc4600086a30cea05ec1728be913350bc62bb8975133a12fc39587d30b3214d44d042e58ff205ec2bb84c913410b8e0fd84be82f70b8c00e8311109e0b9405184c103be20ec4bc89a905e215dc1e089bb0a6a164c90a8c6516624074317863102f617fc247855b219d0c4600e82e50d46213c178c60f12f10b96268800085c715dc68182e3003a028c4de939313150b8e42782af003a028c4de87d912f10b760518a130fb22bb2138c27113450b561bd8577076a0f9447886d90c161e040bc862d0a421ddc90b86f10b350ad67fe8000856325f43ec89ce855f3e2c00042ad800227ca152c6a30001042e182810a8017002c4bd42a38f3e45242a99240853f106c75e41a78192069a14cc22b1a09080e832912d04050a3e9ea8e2a850b0a048a4426f85aa09ba13ac72d0e4e215a138c0cb152d020e0ef808284df0c2c47342478e461ffa0fed065225a07f211bc3d92235038e283909f0d0e038a110c74723e6007a107c29b1c55068e9a89196822f0f2c25e4103a016448c02e8210805f1fac017410188e20e4c0e380b1092d00be12d802f0aee040403181030fe627dc11b8a1e8207096c08092cb0441040608083c1095600bc7f38103065e1bac12d857709e2045c0d185210a5213dc394880f270a465c36e86db0c5a0c9c33286690c82426c504891d041d045e08b81a2820700bc3f984f104b6091c12d84ab005e0cbc3f989f31fce2784375857709e2164c5a287d30e5627ec4328b9b08363cc2080c10104b6018c0178fe70dd624cc1e085770206068c27b8729101e1b7408b88c91736061c763410384b60074501410184b6018c0178fe7126604044f089f5020627ca080c02f04b6018c4998187020107a62948a1e805f096c031802f04de07a408c827083d3096c0f4426f84b6018c017826f04e34b2c4fb426f84b600bc0318a1d13ce09bc07e895d140909be12d802f03d3145c110402f805e096c13689f90aee08dc51341a38aee4fea07ec0db07b612ac35682890166192c07e82ea822f096c479402f895600bc08b811981b6249a017c25b00c612ac27881e901b6167c5c8811d0236155c2b18179005e02cc1378275034615e408c880083d307a4138825b050a27a40e88a12850b07a4138825b050a03dc211825b051b127c50a428588462792138c25b140e278c43c8a0283d3096c25580b30c7e46cc37e821502f209d413888a304da289a080c6eb01020dac27887f30f5a227c5018899045604043598ee082c74a7c0b1411788e20e4c0e3812f1f1602c4278825b03d20a141088637022d0a1605f84d3141628a44598a1684eb076c4f44273943209b450942718fa2206c8b487dd0f061f4c1e08a130b622792137ca0d03b6281a131c0d71da6014c08e4221829a009c4fb41d983aa0764039822084b7000412d83cf22e60e941d685be84b724cc000424f89922a7a067c48f019e03343d283e909f219c4259424da0064ab20b1c3b505fa4702024c63f02de061c2df80b3095643bc80b804902c6151ca17423b877608ea10dc63f02de061c05990f084132f3c34188150eb20aba0c7c30b031d02a634f80a8828f187c0a341af876a47020abcc3302ad00f6290803c830f24cc48f41738af620f204ac3cd012905a60518ae882bf06940b9414d8632093a0a3c6550f91005e254801682670a8c718411987861cac7ce943b17ca1b7208ac49f021903c65219221134103661df80d881d707ec9ad40d98aea052403d40d581aa36241538d8081ab3b5c2fc8f3c80034624000407b8816166203ac3bd045601ea02dc32b0555000606a8075000226b41d180d500b60004543807524da26b2000c00101aa001402d807501b22fa406c87d11f3231143e98f9d0fa2206c54e8577179e50f4554867b2472453455540d9933e15dc43a857710d650f433d89cd247208dc07440d581aa2fa406c40d58fa23e6406c80d500b6311400287dd0f06057a06cc07501aa016c4cc80d90aee251c2cd40d9800a1f8c2d340d581aa15dc18183b726220cb481240d580ea16a402d8005133a15dc35c80f080f70dbc8f140758002016c0028b5d038e053403d857700ea2a1c5628ad1179e203c40b8f990eee40a42cd8abd093a003203ac00116ba01ec02d8471072e071c0a693b9016200142558075123e02fc0d780d501b203ac00e8aec81d72f3c9b4880e81b31e3454940d58a2e2a7203dc00108e20e5c0e3814d277202c45ae858b00b601ec2bb80d5017e06bc39a849d023e01cc8d880ea81ab204c00f8073022901ee0008b5d00b600142bb807b150a1d4c545407b80b600045ae8471072e0ecc0e3814d277202c42558075017e06bc9f2807b10321e0c1f188b306f2028a03dc8b3152e2f3c0514075902622ec08b4001800201d40b481470231000603a8169023204cc03d800102d204640998587095615e405f80d501b2088410592150e6e1484395841f011e3ad420a801f09722202099c119000a01d40b48001017e13742bc81dd000a082c90a87371f321cac7ce841f02664d6c5689385260e1b72099c1331601046603a805b02d215e40028a9d150e04641df84ab154e127c2cd87d30e563e74a1d86dd1192023c316892c82d3016c03a8a41000202fc15285770e6903ee35c859a80eb01d400080fb017e082c39b85791f321de439a81690dee001424f8ac682d3) (q (ReplayFast.packedGroup 6 0x6b431686dd25e2203a0d6c4b5095602c42c582b308f646cc209845d174a02dc407806105761b6a0bdc08902670694a2040f9804e02241a383c10aee057c2cc85930fa218b47cc80f9026602c4017811905662ec40a98aab150e14f406a4153a0560222099c0f9078215dc2cc87d31f3a1b6c33d85930c5a009c04483470b16057c4d689cd0f1e03a429e84b509ca127c5d880d508d63a22090c22b1a3e34943638d2081f30f042c9862d0aee16643e8802701120d1c3ec815f034a0ac456880b1095604641598aa917620c8c0994089804e0224157806301f215dc0908a1d068e20cc50241218112128c15780f900c602240908bdf13ed03e6044822701f1041613680e881f3022425183c10aee0abc031808901da009c2cd87d31f3a1b6c5e7867b0cea1a8c074858b109e03e41e68095055a028e37580a281f3162c0f18a2913f23e7c2c881b102aa059c1a0885108be088a075c39b2676088a051c2030a250226013808904b6028c03180b109560d1c08c82ad13ee27ec24f8244814715dc044825b00c6028c1dd85a701d625342cd40eb86da169c996887127d1028e05180891fce096c0138a2b0aee11bc4fc80eb0a7a09a451340eb8aee096c0318a1d01d628a2051c02f0113009c1578089014607dc04a89750aee03e429e826912fd03e62bb800b130203ae43a8bce8147022415792cb17be25d2044c2af12fa0224351897712fe127c181902681130abc4be826d0015013696582b4804f028c013810502f604540bd80ed0112028c02683d9020a06940758027063215dc3ec83c117d2297c3e985871f3a1b6c33d81ad14c214f407c84b51f3e054ca26417b809a028c01383190dd60b94082817b0af2028c01384bf0e561f4c2cc853501d626ea0bdc089009a041407580a3004e262c01787d914c20b5452f41018cf62cfa044c0a3009a04140138fe7012a1e3c074404d820a03ac0518027009a02241bd85cf0ef61cac25f88a88113013408280eb0146009c52d8579097e1cac3e984fd0b35013608281a50146013418880890956040408281a501d60c5c0bd40898146009c082837b01d6182c29a89ba809b06b4082858b034a03ac051802715de0b742c88089096a15dc02689b90b3614f43e887d500f22bac40d8727047214d403586e306e234b41af81ba835b0414051878f004d05ee08281a501d6028c013817b05b9041607580a3004e06b415a8a19041202544f285792726285c2c38105142908260d682b501d6028c0138a13041227941528a03051a03da152c31b0549082607581ad056a284c50c80a3004e0a9404481c7142e04bc10442a581d606b415a8a13054a1a8c25193dd204d0ad6000825b0d4506b6075802f035a0ad48c489e504e625e215ac0a317be06b60d6802f056a0b8c188c0a3004e089e2518577044d0b8e07580a3004e262c37f88a313750ad60d6802f01d6296c4dc82738af208620d6c0a309e203ac01381ad056a09ca0d6c02f01d6028c013826d009a06b457642a581d60a944bc40eb8ff203aa15dc67b001105363e987dd0e561e0c25f85cf0fb229c2075c14d0146009c07582e3062200bc2558263063a161c41a9169103e1cac25f85770b3213242908a79046e12d439081951186100c15d811e863b15dc41a88eb0b3214d48b4881f0e5612fc53b43118aee20d42cd9169103e1cac25f851085c7053407580a3012a3f9c2e481f681d70534051802701d60b8c41a88630a6a45a440f872b097e29ba075c14d034a028c18880eb029a028c01388350aee166429a9169104e1e0c2e789cc862305340d280a3004e20d44319169104e1e0c2e79440849f0694158817b8aee1e520a6c7f902f6028c0138319049e053437582e5830e1eb4608414d8aee0532127d18902f71fe40bd80a3004e093c1728311063621e421189e28637028c013831912650c4643c897285cb028c013825b10f215dc2648990849f093c4f485790992289a127c25b0aee13244e6417b8ff215dc1278fe702f5093e0518027049e096c0178f8b09560b94188810181120402188d1690846207c5a88a0a85cb28ac8b48089103e2d44514424f8aee05ee157814d899225fa08ac455097d03ae04484ab0201028e0bd825b01d6045405189f5029a28f42bc84bf0e561f4c3b98598829b03ac08a817b04b627d40518fe715260dec3b9860a822b03ac0bd825b029a15dc127811505ca15dc18880eb0992290a188c0eb02f6096c0a683110aee093a188c17b1fce045407583c1062215dc2648aa686230dec18e42e5875e0f4a171c6470b9508ee01789fe822b05ec12d80eb0aee13244fd40eb82f60074051857701d60b8c0bd801d022a15dc0758b93014608ec53082d514b6173c3bc838d0f010b56255853d0dd6297429a849f1ef908ee0bd801d022a161c07580a31fce02c411d84ab05ca173c5a782d485cb12d405183c10aee2bac29e85350b26166431682e50fa108ee0bd8fe7003a15dc0758b9301460f04577837b062104562bb80eb01461f641e081fb17c6297c7f387fd15d903ae12d823b13ca03ac2c3802f1432285429e81148477096c2bb8fe7142608ec50a431198b22bd2075c5790146096c0758a1685cb46cc5d2417b85ca05ec051831113ea1f6454b899b152a1dcc49a806b0fba1e0c2e78a930dd60c6c074853d00fe35a218dc78f13e9) (ReplayFast.packedGroup 6 0x4e4c2bc852100ca009c04480e9014614d425f813b16521cac39991d10fa6206433d859b169212743169047139a161c25a86eb167e19940fd8649021e0bc2051c5791302161c335864d12fd02262789212810b000403d852100ca15dc1e08085011203a40d880cf0a6214d453b8587096a2fa468187d30146290a067c1b10aee148403289eb0a5e12944f6859b109e161c25a87d313c2028e7ce81e50b221b6c1a0867b08ba2cfc087408980ca14ac479408580f60004032879712e500060008085070e028a042c07b010a033c2bc802700020a2431f808927364e3c37f86e30c82166c34b8639093a199445590770c3a187c35b846d26da00841c982bf062a1c4a044c001004e01ec2bc82b50a520a2429080d50b0e0ea40448aa681ab0b0c15a40cf856a14a400080270c520ad413689cc815715e410c82b481130f6c5d087d30e563e7444080ab097212dc20a841307361e82042c07b056a14a400080270c5215dc0328089010a29ba062c06514ed0226032899080f7009c044807b019e07742bc83bf0b321f443e9872b097e4d6c185901d0ed6190413f85c30189033e04480d50aee033a06ac5770112096c03d80d506e203c401383db0fd6036406d92ed00ca0f042cc87d3029a3e742c384b50a7a040436d40f180ca182c52040d980ca182c53940d580ca27a41b6860a80f70224265807a819f407432083c10b2618b425585da80f701ec12d8065004e15dc2cc901d242a0f043e885a70c8202fc17989e904fe454a03dc1df0af20efc06c807b0b32051409b80c30fa103162bc85990fa63e74395825b13fa161c121823a8187206c7cc820b1f0a1b94371821d019d02f612d8065004e2784017846f13dd022604480bd0af216643e887d31036453449c80e8817b022406180650aee0f042c985990c5a1f4c3ea8f9d0e4e1b6c33d813f0d4603a425a85870a7a3e7ca268b3f025e2ec401f816d002a02f406280d5243a0dc459881bd0d2e01ac9e080f114a1035603280d51311031603280d513c5030e09f82b48127024c01340a39f9e009a04ac161038502262bb85990fa2206c04a914d0111025603285770b321f743c187d110360c948a6901d056a1a8c32080950e0227b44c98a530dd6244c07c409580ca05344f44093879621145a240898d460ad403285790b321f4c39584bf232e4d6c1d3922314150196013808902be024c03280a3012a0eec08c87fd0265025604a80a380ca3f9c049808902be028c0328fe7012602240af8577004e16643e88f990232054c54e40a38a6a2bfa032c0930112057c013834700ca028c29a89c5090206e456340a380ca02562d0808880cb028c049808902be0194295853501d2025457f406580ca03d40518089004e0d1c09083db0126057c0bd80e9012a2b14251859d0fa61f5c7ce8719034215dca1e85930cf62bfc01b80bf25da065c00440658146024c044815f00ca14c45ef8b0080cb03d40518089004e0d1c049815f02f603a404a891716022b140d0857711d6128c2c987d30fae1f54318862f1f3a1c64393943d0cfa407c598864504ca2bfc035803702d60314061814100c903d605180930112057c5ef89c28147024c044815f004e0d1c05180fb150a04cc07a886d153904ce29a8a9e81eb009c044834702be024c07d8a85078a15dc09980a3034a164c2cc87d70e3205ec0748a9f006e02fc375853d00fe03d20bdc7eb011104ce051802701120d1c049815f026603ec5508a850aea14c41db88ac8267028c0138089068e024c0af81a501f62a7454286eb00fe0c1480740fb909e028e0138089068e024c0af899d0146270c3f187fc814702240af8093004e0d1c4d583d70aee0f1499187d10902166a049c0270112028c09081190266024c1da81e30aee03ec07485910a7a06c41a0928708ba1dec0798f9d00c20aec94240fb8aee0ed43e240a38266028c04983b501120dec07d80b1005e12ac2e7932d0ef2190440d86e30d2e182c60485210a6a18b480b91b30cc62ac48478061202103ee04980890b9e1e043bb8be9012602242e787810eee028c2bb80fa8267009c0448093026604642e787810eee2fa41ef81a5208e093a099c0a301260ed4044837b034a15dc1178d6e8243037499d40a381121c94049c0890b16057c0d2802701263f9c1e683470242028c0bd8113012a1bac29e820300fe04cc1338535151201a414c4133834a01fc4d0853504cd028e09080890fb2024c0138347079a3f9c2c5815f0fd6044c04a89a301462a2a090c5771a06009c04480930aee2e4c08983c1068e0f347f38121096a1bac29e90bf0f8e0dac3aa87d10b32166c29a849d135e038c185822b273d04862bb81a5208e512a07cc07f0241024e044858b004e15dc1e080f901da024c290852b0a6a03a409984b517d2340c3e98f9d0db619eca2684e9154e10540aa859101d703ac428417b8f1e0222090c37d00d20482049c089004e0d1c07c8093078215dc2cc87d31f3a1b6c33d87d50e4e03b42c5813f01d23e7c0978856827f15dc149403780d6128c01b4093878215dc2cc87d31f3a1b6c3ea87270fae1c642c980ed0fb2009c49e8ad10c5e487455483db09461e3c074859106e2407c3228457162601aca1181bd02fa060c09f8b3701260fa207cc3c1011215dc01380f90a4214ac29a89cd011a04640bd8b15154e))))) (q (q (q (ReplayFast.packedGroup 6 0x2943a340d58002272c4e987e3136a269c01c89dd03be205440c871b06161d643ba40cf82ba481c29f870703aa064c2f8403f80022b6401f8b0a807b23fc01e80cf10ce11047b440cf889a3d8a062c00115aa08ac58240a18142000465f40ab800223ea051c00115aa0c144e940a18002274c4da82f91381025e1dd8c76812716345b0408980022c141e0830b014d01760c9805d25ed00e60008039139500de8698bbf006d01162c787a8807f0c1c0314037800200fc01b8045010b4b2c552403f806e1824000803f078200dc0428045068e0224547836d060e1f7a044c8c5007d0216000803f006e0c2c1b68045278e269a032d26d101d018e1e083e30f5e153c490403f800200dc4e98045155a0624064820b0e761ce438287030d3e154458b4037977e000401b803f02d22704026c00105cd00fe869803e80974b8436d403f800200dc4e58f8b244e2b3201bc03703f2000401f89c100962bc405c914d060e207c5618f9d1ffa2f3c57d404b8ce600da01fc03f00960c0405c404b800200fc1e0869f04aa4bfc4da880f1ffa00e201fc001006e19cc4e9869f1f162b5417d828108c500e65e789dc806f2efc000803925962a6c01b83c11ffa2a3c1408ab30002269c18081af01960a8c3bc403980024b2c01b89a700022adc3d98a9a806f2efc8c48001155a274c0008af1018e077c1e08f8b15aa0a041288737041500be381848d0a09009e1408fa880170dbc603400587b6084410a80dd01be15842ab88968003009c000800503ce000403182b5000a009c1e7800b1faa2002005c00b0002018c032825b0aee0ad44c3865d094a290a005c001009a018a000c027001600e43f98027001600e400884ab006e15e400083c7009602140178a85153e14d424f85990b261ee43e9862d0cf61cac472803f0e1500be01b802f010a161c013853d0cd6207c39b8212810b00dc02585d7078e15e40ee8001154207ec0f881390262030c3e885990a6a2c1a017c0370096175c1e3800b005e15e40ee8001154607ec0f881390262030c3e885990a6a2c2201fcbb106ad00e60058027007e11bc01b80390bae0f1c0058027007e03f4255802f00022c0c5658b0d036606ac320881b0b861b8c1d282910d2e4dac03d861d0cc60dfc47e407b80ee008430f86628073002c013803f005e096c0008038807f002c017803704b6000401f804b0bae01ec0d48aa10b0e19ac54f87d30a6a218a03dc0370002012c2eb83c70af2077454e81fb03e22bfc09c81310a6a030c5b2404b806e002c000825b095615e44fb81fb0e16023c08d80bf129a1cd201fcaa3144606a4581403988de288a01bc00b004e0004032802f14d600dc2378a3e806f0004032800b04b6279c26280650002002c12d84cb13cd004605987848017000401b800b0022120490f401180960f7c01f8085007200dc03d85d7001600440008ac90b0e2b1c04b8934810b00dc03d85d700160f1c2bc80110002019429586e12446164c3e987d7159218b43958f9d0f3a07c438583fd025e023c33d934508121034563407b806e002c008803f00024884502400b806e15e402583df007e000400585d7138e161c05180390692271201bc011009600fc0008065131a279c5268577078a01ec2cd87d30fae3e7438c879d0dba18b43758a67203e14d401b86410922198430c82bc80f7000403282308023012c01f80010d460214049801103d1012e01f8001011215e405580c5014201ec02540c5815602242bc803f0002002c4e189ab0bae271c2c380c501d219ac2409410818b14ac3708839025a1f4a055c0890d4609cc05540bd8aba041a055c6a3014700fc00087eb0015012e000804a814328740a58a0481130004032898d14ca15dc0428a4d0e821294533408580ca000401f80a113cd01ee1878ba0807f00fc055803f056a000403d87d11146271203dd2df056900fe00080650aee08c432e82b480231a8c295809280030194013807b0a42000412d80110af212ac0428587011214d425f813b16521ca4395873323a23e6440d87d3103219ec2cd8b490c5a028c25a821309d2139459f803f0f3605b4553800f0dd619a433290110c9203cc28d40a3805e009c58a83230fe62ac2044c5210b0e009c2bc825b011212d4440881f0e6e1f4c2cd8213093e11bc4fd40898a42161c01783bf0af2096c0138a31093e166c08687d30fba27fc9b087830fe60f940bb40858002009c00893930af2096c03d8089014612fc0fd8084814700040089393095615e412d85bf145e282c24f859b01ee1f4c514872b1f3a1bac2af8b49054e3ce2044c02f04b650fc51a408588de08ba008c00100f6148403280270aee021429585350956022453c84b5002229bc19786eb08de29440718a43025e061c0ef837d045623bc763401189560f041bd80110db24cb431686410436061c3328a510d8a07b2044c5350a620312008c3c10021021603d8001078215dc12d852100ca009c01789ef010a1b6c5e7867b13da161c25a89eb1f3e513459f849f007e166c3cd87d113c23e6440d8bed0ede1b8a042c80f102e1ddc2cd83230179000603d8001010a022405180e9019e161c3358788819f028c3519393022a033a051c52b0a52028c9108a08819f488450540a38a5214ac5f483bf004e1f4c3ee93611faa1e0c1f283cb144d0226042807b0002) (ReplayFast.packedGroup 6 0x354173816105e2057c3f9808104a20dac11f830b020214b41098591096a08dc0bc864706c20da43b086970eae145402a91030cf61432178c16d0202033c09d852d00d6084c2c8815f06e244ec1ec92a485cf0c2c1b891ce85cb163c07e852118f10b8e3768b8084eb26c4035913a81fb229c17180fd019e035409d831902be09d40b687f3010209443d686c9047e246c3018ddc85c703f418c81a5019e05c42a2853d0202084c0af83d904ea05b43f982510f5a0d14081823f030a106c7004275827609d4655415f82c62ca406740fd819e04ec18c81a51b9a05c449f80cf1d3603563758b2902c500c6018934f212d033e06789e302be035451d858f0dd203f2067c2e502be035451d82e32456033c5e842e394aa035451d815f05c6453440f8f9d179e2f5452942e582be0b940af854105c60b9c52986d114a90b9e2a2815e85cb15244f140fda2860694171831901fa294a171c15f0dd20b94527815f0776035451d858f2286294c1738a550a820b8c06a8a3b14a245a452585e313c614cc74d42e38af6207c4138f9d0f064a14171928713c50b9e2bd914d00962084381883f05c6278a172ca4d01aa28ec0af80f78dda244206ac15f01aa278c07b8a4f236a49344c442e382be152433d8683149a0e1426c8a5085bb33cc7c240fd82e24e5206ac1a502be1ba40af89e301aa29548a08a5301fa262410280c90a8226244f18a5100d614cc689887b1b510356528852d01aa3a6a07ec15f095a16d407e80d514a903f6905815e81ab057c0c08b3d0e721c0c2a28a5301aa294207bc15f05ba081407b918713c503de51d8a55030203dc0af86ef0a8a46144c4907f01921cec39c87050e0603f452840f782be03dc0cf8a3a81ef294c17280f705c6292a07bc9e302be1bbc0af8a510b06455c52a818101ee45c2172d18702bd0b8e52989e305ba295435386d114990b7616e84a702bd0b76091815e80b71cbc396874d0eb2016a16acdc71a160b0e99293588557129c33441ff877a0a0417b822b0e960aaa0e6c1ad079a073409f8f8b03fe05b41138683179e20543ac8074839b06b409a81cd044d0afe3e187670e7a45c20e6c1a517be074c1e682b301d214f43759155252e095407380d103990af61b8830b0d06458a15dc245244e099215ac69f0c8e3ea41c7904e856704fc3c781ac85630f2c92e42af861604ec9cc42ad83a601349c981e8854b179c2f58668854708fc0984049809204520ecc53f03b10a7e74984f51d010a6632387b485070604141400180024e5a149c0010e1d0a4600090e0851b000499a427380024f2a137c001268d09a60008d9c84cf000450042658002283a12dc00110b1095600089c084a30004561424f80022a6a122c0011435090e000890e847700044e94239800214da118c00112c908be0008b20844f00044ee422380022ada110c001146d08660008b1a842b000457d421380022b7a108c001164508260008ab884070004540420180022c720fdc00111bd07e60008ab283e3000452441e980022a920f1c0011559074e00089a68387000451641bb8002252a0dcc001162d06ce000892e8363000456641ad8002272a0d4c001144906860008b0e83270004588418b80022c120c1c001110905f60008a3882f700044f84177800228ca0b6c001136905ae0008a8e82c7000456a416180022b720afc00114ad05760008a7482a7000453d414d800229b20a5c00114fd05060008996827f00044c241398002298a099c00115f904c60008af0825b00044ad41198002276208ac001161504360008af68203000456c40fd8d3e154207dc37502fe1ff4815838b233503e62c28fb300b903de39c870301a9008636a86d7004103d61dc90a5251503ce00089d306da272a06ac4b10a4a2d7a052c80d1cc5020e34f808304de20a204bc00100862c74092800115e224cc0008b0514ea07744658ad48087010c06a80f3236a02945e1800102c612ac04b8afa814b00048da8a7f0af60292079c001077646d45888933159a0c0c99a87de81ab46d4021808501e64e4c0008b25156e24cc06a8adc81e7000454088c51491029600083bb150229fc341804a8093000453d93931641010e00091b5014a4cd400083bb01e603d40b1804900862bf207ac0010d3201240218c67158503ce0008b110092010c34c8168814b46d405280f304da00042bf83790092061c876804f17ca2b7a079c00116222a9402480d5159902960008a6d150224cc0c3816314ae29ec0528a62810b00040428b1081e33b8c8018f1881bb02fc10540d583ba15fc0d58f9910363e1410586e30dca13e42cb40a590ca0c0c115829e812f2e440c5800c81270c0c9de4065806e03a42a180930073000402e8f8b006e03a40328039101e206c8b489c10bc600044e589dd0d060db406a405d806e03a42a1806501260172032c54301490176000805d1f162b5401b80e900ca178c9138af080cb037402ec03701d2150c049803701d2150c7c58065245648a42f193a5072602842c582010be24f1402e836b0d2e025a067c559114901967c5803701d2150c03280a582ba48e40ff920717ce0e5401d80a501b208843a38057019e1aa497b40dd80022c6c5568b05188a2d4439b4065800201945478aa5156e0c1c9e44065800201946228f990ef200645668bcf15b903669dc81d31d9a)) (q (ReplayFast.packedGroup 6 0x126022804305262f0c1178547009203a4021826d052501260218293178608bc1b6857f096a2d34449812f09ad010e02481f9025a010c1c2813504220274022857f0f2204040acc5b7117904d602492cb03f101260968125008604b4337821107761a640864043825a04d41ef80490b56010a024c159024e012209ac11503f20de409a8c07042104d61bc812d0a860eec1f287790ef61cac7ce8bcf045e2d7425a80450a3a2e92096c177025a06640e0837503ae01142378165021a04548b48135104e08bc3c18bc508ce04020ebc37507760a820e0c3bb042220b41ba8176833305dc1dd87fd03f106466308ef2822305e434b811101d1054e097914f0da503660ce837719fd02b62c0854516d602a62ac9450810f1b24333405f86fe0df40c54001800205ec0d48149044100060008321029901160228a6f02a602b4521805f008a29bc0a980ad148602a453c914d103e3e745e78086815b02a49658a788153054c2a0804514de054c2c682e2810f222c53b405f81ee299a022c15307ea29e402292cb148501160a9858f00be021c4c883df0c7e129c5998a5d03ce299c455804513d61df4198405f810e2644067830726221de47cc81530b061ba405489eb05ea017c52140a982a6021c4c88a79019e0c1c98887791f322cf44538a42810f054c1dd80871486451452e80a90f4627aa054d1b502a5021e1dd81530ffa46d44f5405f988a2642023c04704b602b408f80a9031a017c20140478152011c06c80a9015a064412d90bb047a05e41b580050332328c3a3808703e9036605681c104b603640544199800a328c01d803d03f20a4c7c2830b2335011e2c682f9008d02b6056911281f707ac44740ad84b602a485d805f047a0dac30b86150c2204a407d8591032a14542ac84b50332075c5ef92d105f2001446180ad023d075e33380ed17be0f642c892d107d60be4651918d05c2075c12f41998b2216bc0bb812b837208bc0958bff052504ae0dc822f064e0594621815281f705e41b58199025614542c681f902ee40ac39c876306c20c2c08a838301f606e212dc0a9038a096c023859120de43aa12dc05f015231bc0e2812b033211bc03f41f5823a33bc00240a989c607d411e817906d64174054821083eb42ec2f6812883af013400241cd839a00120a0c1f1228e088a061d169049d012e1df8c00800b030c0fa808b04760dcc0a080c304b608ec15381ad0616473c113800504aa45a4413878304d206ba002c57f07720f6c002867b00960d52002c5470bc6075c00242a78282030c0fa81e704760ee412a9169104e1e0c13483e284b707d4061808b028204fc1e3825b04760dd4150cb290cbe310c9968873009e19b4310869d0ab907d60b6814106a204fc0fa823b06ea2ca42d1804f035a0a9c07a41f58186133c0b68351028204fc2bf83c303ba06b409d830b04560abc3aa875b0eb21dac398881503ea0a8436e41d783ae07da1aad22901d10d468c4823b06e6030c1a89189047605040b683c30bc6319c0fb4351828205b41e180c303ba09541a883870dd6133c0d687ad047e0dbc77d435184aa05b4140823b014245a440f88270e8a1e0c1f1835506a2191c46e86e681e74d6c7eb839881870d9c0a081d30afe0e3412a91890476030c079879102d903ce24d823a818708ec1e3857f03ba06b49c980f30b4640e45a68779005204dc061438d803a074a1b3c1d3028204fc1e383670ffa08ea1b3cbf9035a0e0c1b3838ba68609521b3c383058e08fc1bb817f1c8247646f34363833a4d021abc23f0271085e20780f482af0eec1e2816281eb013411d813f06ea0eec07a85df03a503d6026823b027e0dd41dd87df07c603a43bc877b0b22206c395916904aa085c09f823b02ae050407a8cab0bea089a1a9c2ff02710d361a6818b077205321a6c3b5077e0572065c0c90196093a1a5c1e3031605749ec821881cb12d4350868701c90d260658130868b0c2405140d78b22035c946434382d62f7c06740d581aa06c21a0c1df0ed609fc9bb42c39a120b0c6e2433f827602646e290b71af102561ed92290402151c00280950d5222da003c54707b6001a19dc219067349dc9ad431d8b1608ec2c38315809a0c72188c86108490bee376807682530bec1888129062a356a19bc6bb213d01de04083d707e60e5425691a10d6a1b2436086670cd2192c47a87f100ed08ce0108890806708cc8328033023d016e1de805b03e90cce01b88ed01d10cc65378bff14ed0cb60c5813504310cae0bb811506f606e2193c11503722ffc117432382d20c040c54321827a0682142c10d050a0402134c26904760bf412a431d831605749c98218828f485c36781470d990c6e11f8168862f0de40d44237962a08dc5374315862210cc6b3431185f604a422484311ab904a6226844b02510c3e0988071049d0bee4808d7b089e10e47b742f98ab2438a179ce651b42122473142f186e60dbc50e427584ea101c3c98bda85cf0344103864725610b961dd924684eb101c13a84410852357213acd55086a3d7a0afc6910c4d03f60d881631652099206ac0d501fa033c0af87f50a4215042a28a8d12622a2a0afc6e902be15143c3415f819e04ec18c81a502e2057c56b817f06e237040ce920b04e908de0c0908482bf2fec9ad40fd81aa033c5fc816a81ab033c07e852105ca) (q (ReplayFast.packedGroup 6 0x3b407c405d81da0172095c5e7102104a61e2891c814f0f04053402180422252007c00f0459049621e8008824307c41568222823306a40f68264822b0cb40e141138af615fc0a5411186060bf4128410f861e0912086c533001101ae03580088203128400440fb82720bf40ae40f7803e4464333403d807a0022044c18b0d0615ec1b583990112205406287591f16200c0ae40db8522383206cc5eb102102b627190a105d5021e20d8008808b021c022804d015a022c0f44087809a06c40438008815b011462287370e7a1cac412804d015a30940d840ad809a1c2c047878522d205a2022c04d008a062a043c06b034a03b403f808680df01bc004409f8386168c0bd408380be0c5c0e140618b82433202cd32d02b90156094800880a70a9420b403f824a11bc06d8b91083a00fc49540458366075a021c14d02ba076c101403f9722014c0df807c803f09d40044019809a001600c801f070600fc163800517be074c3759189027e05fc1bb823f1c2e476477d403f8716007a00cc019000a007c869801f02da08ec18180f48033007c002803f0b76006201fc23b0776007c002813f01ea1ff40e982a904d1007e00f8f8b0009007e00281cd047600e400f82b303ed007e0e68005047600e409f81ad003e2ffc113401f839a08ec01f81ad000a00e409f837b076a12d4021817907ca1de47cc8f8503a6065c0ca8121003e016420a853d1fe5010e00281cd047606b401c813f06f60ed41f2877910361b8c34b9387039a08ec0d68005007204fc1da87fd03a500fe0b68255039a08ec0d68005007204fc1bd802fa53e119a00cc005006e07da00bc5870afe0f1c3958f9d110207cc5a48569120d00260048043037200bc2a2803f0cf600bc021800900aa27340dc8017008a1df42b0858f213e00640979164807f005c022857f078e00bc021800900aa27340dc877d094e163c00c87370e563e7438586df011e2422017c043001200bc0308aa6805f010c004802f162a0024021803e805f010c0048b130962005c022857d03ba1a7c618818910521cdc39c802f0ee101560218009013e2a9c04180551629027e02180090372163c25680ad013e2c4a056c043001206e48a28aeb01062c548da8299144d020e0048043241606e202ac4f1002e01142bf8009008606e425691b50dd2289c11b9449050604bc57f80ad1625010e021808300aa462400b804501ee222c07d4083820201540219189002e0114376808301f61514385808f01b22b1c08684a7008503660218017008a02648c289c48107020c02a801707a60112041c10101b2462450f9189010625fc00b804500aa4d6c51780430dde129c3858c25011e2824086c63f236616b2041d189002e011402a935b145e0efc02182fb095228548368083146104068af804281b301540219189002e01144fd83d319562e2454f812f155e1bb40af405580aa1ca47cc918901b2287c8c480430dda03dc08089fa81b3010c37680550e523e648c48017021a30c406c8a9f1116054c0b88dd481b3010c3948f99021a30c43d880f701b2151441f8aae81b30e0c07b91891676268403f806909e2061406c410d80aa010c0878b0901ee0432087c3f5008504368c48b0907063f2c1b14101820227ec622897e8203010c8c480772052285202ac0430dde1ca47cc9189020201544458545230a1d7c7cc83f501d230c41b289fa82030c2c00b804506de473a02ac043033e0fd45578c31163d010e8c48017008a07740bb8043022a0efc08087290e5a1cc47cc8759055e0154185902b045219ec341839103f208bc13f918902ee04543af8365042214f425a8591002e01141df81dd0b0e0ac459f8285021e192431a87ce8203005c0228043022a46241e98176810f0c1468440438dd646240bb8017008a0f2486581f902fe0e0c2d2829d210a0e748c0822e802f005c2c58f81025e3f9404780431f1604047f382930dd60fbc086836f061607fa021c0170b161bb48ab81130d3e008c253830d0b69005e004801702322c4a00bc009010e2a9c0dc80430952162c9048b15038e04bc2078aff0af61a0c15b8111002e289a08cc009037246fc0214111801206e42a285491626289c2bd82b6810f0024030c8a70371010e00481b9114e00244e680190e721c0c39b8aa7037203e4513804301d2060406481df257a2f24589852709622e9c24684fe8087002401fc3f5037100660048c45154d0026088803f0012046402180871512018400c40878086227402183df001200fc043804501f204441dd87fd1411010e08c8111007e26bc4d08043008a01962bf8790808700fc00489a100862714900807112fd010e01f83bb00120f7c18c806512fe2ffc02189d48233229c0044111810e3e2c022409d8712342a043c8b1001200fc030c779103645341fa80e8809318fc15540438b9e1de440d837b08221b8c08888f0807f00248d08009007e010c02488a713f5012600484ad06fe002437483bb265a39b43208086808700242a286e900e200fc2df8a090606397a01fd1b500130274021829307be0464026804900ba05dc2e7877910360cac1da826d042216448b4932d0256043437186410a7a12d41ed869700c214548018fd9007e19ec0908008813b010c14983df02320134024805d02ee173c3bc8f99188a07e2024c04500860a4c0248b2902ed) (ReplayFast.packedGroup 6 0x281a024c6c90d6602a433c4021824a129c6778123014200841c486e907ea01243e680e080431ba401040e19cc639940ca8d0a8043129c6ab8641009218140928cef014203b41fa863d01d2051403580e1165a0082070c0ed07ea03a40d6806b024a129c677812301c2061467f86c91a0100861748020828b0c2417f8a1303ce20a44fc4123814203b4091812d0612051417f83051426281c37484a707ea079c6ab80e90c5627e207bc5fd115e03da070c3f5114e03820a2c123024a01ac3748d1a825b0ddc17840f781ee199c1528224824b03b4050807e824703fc13740a181fe02843fa410585fe0c141284103860a033a07fd189002703b407f80e90612004c96581e281ff0c2400980ed003201740f1815d03160cec076801900ba057400981e3063a311433587368143462405040ad9d16073473840a18a92151c076801300320174050854301d10286076801906120d2a009c5f3231202b4180864701da004c0508f8b0692057407f80e9024e0c5207fd327103e208c39587050e1603fc0438498815b004c07680a1009a0c8c7c581392726085409881270209004e5df8012805709b40a6401381da0f6c2f18103231203a40968289015a048c3f380df00261acc45b4013800e004c05d90bd116d004e0038bf50026400401541238bc6462409680ed003203a408185e307b60a240569189051a398c73384f509e6379c01190bd1fb2048c32b81771cc9048e73381971cd1040e2f180ed00320f6c0749189020601b4146812303921ad40e7802319f613ec6874123810e398a00dc1232006051400d8e2a801300240dc81251a69002669c80091e4d048e0918199028b1b146a041238d8a3cc207ccd4103723ce2001c003082d0396616893b0239030611f806f19f902ae0d184b10312021c1fb820a8147028c05582d3059e3812055cd9305a2365a051cdfd1c1e0b5c6ca4095850245c48e991fc812303541324089878e1b7c40788171f321cc45c4902b01250086324802080e704340378b7880cf088c03989fd0776019c1fa88d71569019e033809080e70f7c03389a3044603e45228067134601cc18380891515024e11186e900ee2aa403389a30446024c07c89fd061201a46a0807700ce268c111809301f201fa049c067134601dc554830900e6291203bc2230dda019c4d184a720a627f403480770c7e0cbc270807f25de2a5a03bc0671346088c253905313fa01a41fa8ab515160c141bb8093148a0264612872f00ee4652049c06704460fe454b8271056901de03381011345019e0498aa1044601dc3f28aa900ce27f459489371489024e11180770fca024c554407780ee02541c18aa8812b01dc049c8d5081e291403381d713f901de11186e9154201dc55482230b0612b48da89fd165229140588919038d01de5508223095a01dc2da8a9702461b2455a86670c82063a044c073011202cc048c3091345022611184a70c7e05d423c40738afe0eec111807313462da41f38b6f15161de43bd862d094e206c395870b011e45a423c8a9721e24d4c9014073844601cc46a81d680e746d44fe4067a36a088a02dc3c7078a033a027d1690429004e14f8dee800f0e1c003400b9dd63b9c0b68ee4800f0e1400380051266001c002836b002600fc1c290d90016058c0c580c503c6055c1858e2b03be013c10c868301120a6c3b6404f839e072c04684ab0c0212e419b80e280170e140098007000a07140e5804f001606c40e380650299002e0e781c5000e00140098385009e4364039809307760dac0058213029e31aa027d0d9007e019c055816b03d20c0c6fb836b035e3b1c3bf86af0e8621547624013838a072c1c28c6f00ce436400981110776013c0d88251047e377475783291dde1aec779404f86d6013c1158169047e0a046fe8c3907c64aa43bc86af2625013e6fb8eaf06be3b143578ec68027058c09880c50fd9001e0768013070e02440b1800718de04c41c280c521b21fb2003c385070e03b4009809102c6013c0e281cf06d6019c02e818b018a43640ae8099037603b40d2857f00b605140a48219000e078c38b8e331bc6030401681890f7a08e2048c04f070e03b4009806701220a8c6394091809e0e1c0768013038a073c0e5804d00ba062c0ae80ed1b8a37940a48219012a078c0c480e901ca12d418e84e709d217bc35d8334809f0e1c0768013038a072c1b5826901460c747c5815d009a062c18591cf043202540f193c701d203947cf86bb0d1a0cd2009c013000a013401c40138122001418483df06d60134009834d0ef21d3c0e981dd009e1f7c0c985e3166605a20e9c005009a0c240a6826d01d2178c1ab82df0271024600283df06d609cc0268013069a1de47cc8091026f31140f8409186d6001400987791f3201340278c4503d1013e1b5800500ce0c2c009877f0e861dec7ce872b0ef20c24027885f19561c2c464876b0c46051409b8091048209e2004c44500110736223800880db01b400441c1888200220dfc43f001106e62258008835b14b400441a38a4a00220cfc43b0011066621c8008832f10dc0044195886a00220c0c433001105de218800882e310b4004416d885600220afc4290011054e2268008827f11240044117877e068a056d00701590046008811681cb14f407241358bc20cca096c0ed068900e61ef803881f3)))) (q (q (ReplayFast.packedGroup 6 0xbc047812f1c3104562558005022601ac24e8305198d044e2558019000a077c24e81a9019231141e0830b0e6e1cac3a2827f00560994089806d168100ae31f83cb18920b04898802a82270c140024111868605ac0f584cf01a9030e3fe816a816b05fc0f1409380d606f2042c57d22d2207c7ce9285276e177441387830e560ee40ee842319561c2c1f38029098e1dc422c845b0c6610bc4ac407187ca1de440d804f188645a4122405da1a601741c290d3005e16dc10f821b103e030a02ec113005e017403881ab10360e148a680850cde150c04983730606174c78e84cd16990216104803f084604ca038c3bb02d600fc33782510d32084a02ec1dd070a0eec032925125964a1410986f50a86049201bc005006e006402e80710352017c0914071806e0174038808504422ca4050c05f005d02162bd875280e3006408a805d8032001402e80ff005e0214038821906160a348e74071800a006407f805d005e01c4042c1b30316034c3e040718032001402e802f01fe2f0c3e0823101a500de00c8005006e03a40388121005e021410c81a11652088407f86fa810b00bc2be80850316048c0d480ff0a8630dc17284cd1cad021619c802e80e301c40c582190d060f04002805d0386050c0f1808320560c2c9ae4071800a01740384037810a00dc0508071816a07a403881a8816b02d40498bff04cd02d603882210af61a0c7c58145186d02860c5821903c6070c59e87370f5605ca042c4f1014209b404240a180320d2a02fc8a700be103c00c405f914e2f7c088808300be3e2c05a80a0829b00145ef81c3068e2ccc1224119835208ac132401b9a4e38ac5bd82531a661b2400d8d3a80bf229c088805f17be0e2202fc58b1f1607f45ef88a7000a00840888e4f1c56017c08c80c482232f7c2d5805d000902d601f81110169052e01f8111029606c49e48160829700fc1158169051a040a05acbdf02c600fc09882f7016a178410b40b582c604c417b818b018a38ac89481fd226643648928589016a1a0c10c414988e6007a02cc059005d051e78b8f1902da3c7209cce571caa05dc72941379a1a06fc68a4107838239d2081c3bb181503ee364886e819f48f41f34061a1b2447c030911c815b02b4688400980123ca479981c11a75031e08380c71cea057c74040c7837e0604737405b822204c417b816280b304ec022402f80b605741dd80c703e21ff40bd80fb040600bc0bc8059019e1b8c34b835b25ee400c63540cf904e1e0c02d887702b900be06381f1005e0b9c09c402f805600bc10d80ce81f700ac06381f1005e033c434821b0271031e015803f00b304e48b488270f06016c0ae83bb06e603ec1f14043810e06b4281402b80b60014026834d029a00bc067815d166604e4015836d064a080c43980590ef21dec34b86411f323e7409b8bcf07b616440a58fd90a7a08f483c8179106100be063811300b60574021802f03e20edc3fe817b02060e1437a854304e6494436d81258cf60dcc4788873280a05e434b835d0ef24cfc0a340c78206016c0ae802f03e20edc3fe80c702f5040e02d815d008600bc0f883b70ffa05ec1398103000a0534185836d024a052c07186a50271049602d81b702b9038e25a8543095600340a8818d01c60cdc0ea40a9831202a43dd873f186102a625880a8808700bc0f882030312016c0ae83b7052a1ff4021869f229a05ec41082870e06052c25881a30a0100be02d815d06e6016c0ae8103000a00fc01781388207016c0ae8307009a05340d787791f3204dc026814d00b60574183836d00c619ec38d814b0b0e053402d815d060e489c081813904060f6c2c881270a7a12d428c410380b602e40ae40c7852a0a1a04ec6b30d7e187c3fd822480b7040c09c805b0d4e053202dc05b231205ea02dc30b013a00140818139007e07c413983d7018e016c1b8817f20561cdc39c873d0e8a1d8c412827f06c208f48e682ec8207031c06786eb05ee397a063d1bd231205ec045814d018e04e40f88125057d031e04e8005007e07c48c4817b024a0f5c0a68371061640ac39c876306c208f4960409d818e212c02686eb20b20e1c0bd80cf029a040c034822b013a38aa063c04d029a46240bd80c703e20f6409c830b01da0d4c1ab806902920f5413b8d27215625c20a4c185035a091a063c04d029a0f048c48139018e0814026814d061603b40bd812506e20b246f292f51b3d0516002830702d601c4132412582fe07c2091c0450299041e73e8e7102e23a2a07bc6eb020e09940be8123048a1a9c07b412390d2099c1ec8bdf0b4a05ec0e881a881ef048c00280f717be05ec04c81a904ca08ac1828e2b20ca35e207bc123020e03dc133412387ae16940d4830b02fa1a7c0838265078a3f9c01f827304ce067414881230c8247848288369017e4dfa091c4ab035209940be8667010e2194894822b1bf1041e0be808b2596099a07bc00504ca0814148819d060a3792069c7790ef6206c3958f9d0dc61b9434d85ff0c86041c5a48c2501a503be0808b408153068c04384fe81430e24727409da1b23502024c2ff049d00860918125014203b4010806d00320272010c125094e33bc01091190dd20fd4077402181da04940108fd3094e33bc37480f7024603840928cef0b8e32e437480a107120c4c3448049003e2ed418483050742) (ReplayFast.packedGroup 6 0x7401b8013001e001418182fd007217ec0874037803a00647c5803e803b00ec00780050956004c017804504ce00dc00e816f21de02cc202810e808b00bc1dd87fd002607ec0eb403b8c7e006401d803f8606099201dc63f077600e418180188073004c0614019801e001425580188047004c05a4019802609bc00c90030076070c13383bb00461f7c1f1817d0ef200fc01c881b02f21b9418f84871e7100ee00c900304de004c01d81e3004605fc01fc039007e121c24491df0dc900fe79c8e0d0d8e011a01dc019200609bc00983bb00460f8c3bc881b0072184c79c86c70d5e011c28d80da8073004c79886c70d5e011c28d82911c15008e11e8f1b01e2121c2448f210fb636d200cc26f1c9e0e2400780051caa2fac00c90331cb2008c01c86c7027e395a01cc013001e001433386690ca20ae41ee82e90235008e0118038803318741a78018807319a405d94012065008e36286c70d5e40cc0118bb5067a0b1201bc0130386099c03282648017051c129800a805744f4022402185fa040a009c013099e0084015803b007100ae01b8547005500ee2678012807300ac01c86c7001e0014255803f04de393c7328e6904ba06047208fed1cc500e60078005095600fc3348e5f0c7e016a01bc02b0026003c0028039006e00bc0b281350a9500e600991bd004300ac36486c3004209bc7364021801e001401586b1004600fc30e824b002646f4364866f0d3e008201bc00f000a004c8de84ab006e19bc072803b018e080401c84170d3e1704011403b801e0014009820500b900de0078005007e004c8de8037038609140428220806f00dc00991bd00760dd410c403b802646f401b8b890e52206c1ba8048806f0f1c0f58013237a00dc047809f0e161ca440d8073001e001401f804e806f003c00284ab023e003c002802b0a96035c01f8249218601f2015c0130056133c01b4039806a00ea015c02b070a004a01bc0390092003c002805f005e00ac1b583c7006d01260078005007e45a40984039801e0014015805f005e0f1c1b584ab103e209c395878319560f940e1813d002e086201bc4ab007e0f9403880170ef500ae015800f000a00fc0098f930956017c01780450fc24ab401b80211292018201bc02b001e001401f84ab008a00e40078005002619bc02f802f1f2600fc0248131054645a47718037103d01260078005007e1c2412181d7048901167f68c6f00a900e6015800f000a12ac01f803911f246647f68c6f0292198a01cc00f000a004c7c9802b095609bc16c84bb04c205dc09f80e51d0100de2db805a8057003c00280131f2600ac13782d9001e00140098f93007e44f401080370d5622da01bce4d04b2397a015c0370056399a01bc00f000a12ac732402b82ee06e40528d0a8043003c002803f04021c2409940138026003c49980048027017c0078005095600fc009805b0042025c09380331c56052c0624021801e001401f801300b60a3425583891e36238c08c802101e212248db4021801e001401f805b00be00bc2bf80c519660c6a009d189001e00142558033007e098c124805f0dd602041b58091002605a481982f72022006636481388027017c017800f000a15fc01f878d04562454122400f809a004c07f800f0031004e0099189006d00660099189009a008400980ed0032016401c83cb0dd6455402280490055011602680210032048c017927707a500e6010804d003200dc18280d4806f008400c8059009a03b4015c069058500860098bdf0042032c07680e72312006401b802b19de40c40f0403780262f7c01080cb01da039c0248d9e80432edc009c06d00260064026828d0042393c0038d08802700dc00981e3009a0a3402f80ed034a01a402c838905a9004e0648039002601b40774039803200dc62287370e5601340c583d3005e03247c581630202174201bc0210776013414683e101da01140178039006d01163bc83bb03ba0874069403780320c240349316801f028400c80ed03ba07ac022813b078e15fc1e9830b06e2012c08b87290e5e1cb48e787190e4e00dc00780fd0ed60a5c19f400f803201141b8830b0276077407683d9001e12740358113036a06f407481790a424bb405f807f021204143b580df04fe053c1068bc6801f04043af867b003201141b8813b03d60794076808300c602640b083650b0e03a42c880931f3e12d403c8477001e2cfc0358b4b08ca439434a408381da42dc6e5406381da35d400784ef00d633aa01bc019008a0f4c396872706e204ec0f280ed00c600dc2c3806b022606d407481790b2212d42b94063803201141e9857f06e20c2c09d811704521ca41e381dd056209fc8a440198032099c031808b0032099c0318bdf02f6099404c857f24221cbc38c810100da042a031c01904ce03b40e180370b0e0454132830701ea06a404180630172217c33d80e9005e3e7c2c8815502ce03ac15d41158032099c0e180ed03060534026817b0352034c1924019803200ac10280ed0dd601b408080c91aca21ec6de401981da070c00c81a924de0c92089c06b035a06f2049c521012503e607c8f40807700ec08f402ba31212ac00c800503be081424e811300d6311439b872b022a00ac13f828901962d0442e82ff02d1045625580050226311439b872b00d6006424e811503620f4c0d383712606)) (q (ReplayFast.packedGroup 6 0x743618001246a1ac435e800d00364164005800f0ac2110c2fb90b3025a005c732401d8002006c00e801f09c64ab200ec01b000230b4063401b800e000c004850920b2002c00d812b210603ec09680e080370014001801b006a004a00dc0050012014a00cc0ad02a6041a009c01b002600640ca8d6a80373dfc7b9819f1ac900660c08012802f39840af8e62802b202433340038002002480584210b7a000a009cf7902a6357a000c541000100462da8000801f16cc000400d8b060002005c549000100262a28000800f129c00040058dd2000600391bd0dd6003c0028011001e00148c484ab0dd600243328667001600540098001001a005c0b482db1fce00ba00bc00f000a12ac37580090cce4624332800b002a0034009801705ee025200bc00f000a12ac37580090cce4624332800b002a00340ef806f002618640d883c106fa08fc18587c30ec21d943b387450e861cf413d82cb040d0056000800f000a12ac122863f0bee099437a82f702320a3a009c00b001e001425586eb0012199c3329189000205e489e8013048a18fc2b7826505ee0642009c00f000a1bac0bf91bd0022003600981e90002093c007800509561bac00486670c3e08d43c6811080171bac00780050012462407b800b035a12ac33380130522067434f80810d661b24711400b801e00148c480f709561bac3338001002604cc148819d227a0304051823f06ee20740288e031bfe380484b9139237a1afc36481771206064a004c641237a003c0028fe70dd6462400081870022002412281a90f1a0992004c02f000200240888bf903610026017800b02d2159c004400b80261e341158837049d000600780050956004c000800b000e462435386eb07de099c0d481870cca24cc017830b0c82099408c857f025238aa005c00700160004007800509561bac3348665010245541ca809c80170694009800705221a9c37583ef001600bc1b8806f26c9000600780050956001c8c4800101ee004c0ce82910dd60fbc017857f0d4e002c1b8884126ca21940dc81991c35002e003918901ee004c148819300121a7c39c87030085000600780050956001c37583ef005e1a9c8c4862d001a000435f86670082192c0054001801a0dac00780050956001c1eb86eb0c5a009400080150702199c1d283970c3e1874359936b04650056006836b000214f400780050956001c37583ef0d4e4624312864f0d9602dc15284eb006200f2000c0070d4e462437583ef000200bc65587291f3218b43998819002a00242bf83c707ae004c18582bd068201da00ac1a907320882006d059000d002e2bf80130cf61754044822101e606a2004c013205607a2003c00706e60072003c00b001e0014255801d07760064004800707ca1de408e8f9901b900260058009001e0014255801d07760f943bc8f99041602fc08e831105e5002e009801d0776002400783730016001400c8007002e0824255800d002a00bc2a18706801b003c0068004802b004c0078005002a3bd40c681e903b20c2c8e78066802f004c00780050fbe0c0c10d816a801700741b9800f0012001400c821b00260eec0b5830307c61f7c3bd82090e56003c00284ab0026047c006808f01623bd40f480e30281002600e80130012093c1b980208013077c0078005095600741dd80190046002414a8027005e15fc17280cf07ce1de43bd8f99043a1cac105941d019a00a4016871101350026011800f000a12ac00c8009000e31bc00587e1223a500482b400b801e001400c80070956007488f880d1c56002c36182cc8017003c0028e2b000e0eec005812b16ba00bc00b8c3a8013008c0078005095600cc015803701f200243628bb504fa09ac0dc801a806f00f45da8b7a8067008c0078005095600642a180330d861b1c01b815b1e3500de0078005006e34f40c080e51a6d00de0078005032a054c0728f2e80673ce46a08153032a3d1491a8f308047016c0078005004624ca013c0af1056047a011c01d0032003c0028b67070a0564017401d801e0014255801303c6007401b820b017e07d401182010026078c0c4800f000a006401380370956082c05f811b011e151c43481310d3e0074017857f185a021c0199327103e208439587570e0607bc282812f095e161c10d909f0c36058c33d8075031500de01182010d3e1cf441286e28067190405f848b05de386c85e8f70804f004c0f18023040202a410c4023801e001400c801d00660864255802f0afe009c0c58933051a0c2c3418022804f003c00284ab0a860e1477a86f50b7e009c0468601006e093402a40378c3e18742fb822504ae01ea013c1630026078c02d8131005602540688769004d00ce3a4800f000a24cc25593d5018a38ac071805a803b00640078005003a2d7410c401d803a0064009800f000a15ec25584db03160a3418586830046231c0cd80af0515008e007818b0782004c0f181df000a058c0628033014e083c3b6401d803a086400981e30402003c002803701550076007800516ba0066009801d03c600649658200803300740e180230026078c0dd801904de01bc815926b26060b7439b873d0c8a190c097810d1f3a209410c86e30d3600e40178bf9017a2d2201cc7570026078c0ef800f000a4c2c2c4818b06b23e7c42e81630cf6301201bc0bf124d007601d83bb0032) (q (ReplayFast.packedGroup 1 0xc003800b0d921b1c004800f00ae0052004c00b0d920034001c00700161b2400180090d8e004c06c8668801f02b400c8136801b001c063400b800e) (ReplayFast.packedGroup 0 0x1400380110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34327 : (runProg 6 (evenMask 217) (s34327,get4 s34327 0) p34327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h62 h63 h64 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34327 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4932,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6320 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z7323,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4095,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u29 Z1044 29),Z5178,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1978 39),Z6496,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u62 Z2964 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z372,Z4352,Z372,Z372⟩,⟨Z1209,Z5601,Z1209,Z1209⟩,⟨(R Z2212 u47 47),Z6772,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3331,Z7603,Z3331,Z3331⟩⟩,⟨⟨Z519,Z4744,Z519,Z519⟩,⟨Z1451,Z6118,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6952,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6354 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2682 49),Z7380,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4148,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨(R u39 Z2037 39),Z6544,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3028 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z406,(R Z4431 u100 100),Z406,Z406⟩,⟨Z1317,(R Z5769 u100 100),Z1317,Z1317⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3417,(R Z7639 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z563 u91 91),(R Z4774 u100 100),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1491 93),(R Z6168 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,(R (R Z7071 u16 16) u80 80),Z2467,Z2467⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 (R u20 Z944 20) 27),Z5062,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1831,Z6408,Z1831,Z1831⟩,⟨Z2787,(R (R Z7412 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z302,Z4197,Z302,Z302⟩,⟨(R Z1145 u88 88),Z5425,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,⟨(R u124 Z3094 124),(R Z7506 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z474,Z4527,Z474,Z474⟩,⟨Z1351,Z5990,Z1351,Z1351⟩,⟨(R u124 Z2274 124),(R (R Z6828 u64 64) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3508,(R (R Z7672 u64 64) u88 88),Z3508,Z3508⟩⟩,⟨⟨Z594,Z4821,Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6242,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z998 20),Z5109,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u102 Z1951 102),(R Z6452 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7434 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z347,Z4234,Z347,Z347⟩,⟨Z1186,Z5510,Z1186,Z1186⟩,⟨Z2177,Z6668,Z2177,Z2177⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7566 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,Z4651,Z500,Z500⟩,⟨(R (R u27 Z1381 27) u31 31),Z6030,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 Z2318 109),Z6856,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3574,(R Z7740 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4904,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1627 u16 16) u31 31),(R (R Z6293 u16 16) u80 80),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2530 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4956 u100 100),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1712,(R (R Z6326 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z7332 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),(R Z5212 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),Z6504,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2976 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4384 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1218 20),(R Z5611 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2220,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2220,Z2220⟩,⟨Z3339,(R Z7611 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z531 27),Z4753,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1460 u84 84) u91 91),Z6126,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2362 109),(R Z6975 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3975,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z5005,Z883,Z883⟩,⟨Z1819,Z6362,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z284,Z4162,Z284,Z284⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R u102 Z2071 102),Z6564,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3082 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4446,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5964,Z1327,Z1327⟩,⟨Z2247,Z6808,Z2247,Z2247⟩,⟨Z3451,(R Z7645 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z568,Z4799,Z568,Z568⟩,⟨(R u93 Z1495 93),(R Z6188 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2475,(R (R Z7075 u16 16) u80 80),Z2475,Z2475⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4009 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z5068,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1835,Z6418,Z1835,Z1835⟩,⟨(R u120 Z2817 120),(R (R Z7420 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z309 39),Z4210,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1149,Z5436,Z1149,Z1149⟩,⟨Z2150,Z6608,Z2150,Z2150⟩,⟨(R u124 Z3098 124),Z7515,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z478,Z4532,Z478,Z478⟩,⟨Z1356,Z5998,Z1356,Z1356⟩,⟨(R u124 Z2287 124),Z6832,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3528,Z7690,Z3528,Z3528⟩⟩,⟨⟨Z601,Z4832,Z601,Z601⟩,⟨(R u93 Z1527 93),Z6256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4062,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1002 20),Z5120,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u102 Z1962 102),(R Z6462 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7438 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4316,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1194,Z5516,Z1194,Z1194⟩,⟨Z2185,(R (R Z6716 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7570 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z504,Z4655,Z504,Z504⟩,⟨(R (R u27 Z1386 27) u31 31),(R Z6054 u88 88),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R u109 Z2322 109),(R Z6868 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3579,Z7748,Z3579,Z3579⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4910,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4966,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z6336 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7341 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z4124,Z249,Z249⟩,⟨(R u93 Z1083 93),Z5222,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),Z6520,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z386,Z4402,Z386,Z386⟩,⟨(R u93 Z1286 93),Z5638,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,(R (R Z6785 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3372,(R Z7622 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z545,(R Z4758 u100 100),Z545,Z545⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6140,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2421 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R Z5015 u100 100),Z929,Z929⟩,⟨Z1823,Z6382,Z1823,Z1823⟩,⟨(R u62 Z2752 62),(R (R Z7403 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u102 Z288 102),Z4166,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1127,(R Z5271 u100 100),Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6576,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3086 124),Z7490,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z460,Z4450,Z460,Z460⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨Z2255,(R Z6817 u64 64),Z2255,Z2255⟩,⟨Z3456,(R (R Z7659 u64 64) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z580,Z4806,Z580,Z580⟩,⟨(R u93 Z1499 93),Z6202,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),Z7100,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z990 20),(R Z5092 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1840,Z6428,Z1840,Z1840⟩,⟨(R u120 Z2868 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4215 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1155,Z5457,Z1155,Z1155⟩,⟨Z2157,Z6630,Z2157,Z2157⟩,⟨(R u124 Z3103 124),(R Z7530 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z489,Z4536,Z489,Z489⟩,⟨(R u27 Z1362 27),Z6008,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3540,(R Z7711 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z612 u80 80),Z4853,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z6264,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩⟩,⟨⟨⟨Z163,Z4067,Z163,Z163⟩,⟨(R u20 Z1006 20),Z5141,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u102 Z1967 102),(R Z6472 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2907 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z356,(R Z4330 u100 100),Z356,Z356⟩,⟨(R Z1198 u88 88),Z5537,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨Z3317,(R Z7576 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z508,Z4676,Z508,Z508⟩,⟨(R u27 Z1416 27),Z6070,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2326 109),(R Z6882 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3594,Z7774,Z3594,Z3594⟩⟩,⟨⟨(R Z694 u16 16),Z4916,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z6309 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,Z4973,Z776,Z776⟩,⟨Z1765,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1765,Z1765⟩,⟨Z2628,(R Z7361 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z261,Z4135,Z261,Z261⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨(R (R u39 Z2002 39) u47 47),Z6536,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u63 Z3011 63),(R (R Z7472 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4426,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,Z5732,Z1307,Z1307⟩,⟨Z2238,(R (R Z6791 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3395,(R Z7634 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z559 u91 91),Z4769,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1487 93),Z6154,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7067 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z5042,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1827,(R Z6401 u88 88),Z1827,Z1827⟩,⟨(R u102 Z2770 102),(R (R Z7408 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4171,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨(R u109 Z2116 109),Z6586,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3090 124),(R Z7500 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z470,(R Z4515 u100 100),Z470,Z470⟩,⟨Z1344,(R Z5982 u88 88),Z1344,Z1344⟩,⟨(R Z2266 u60 60),(R Z6821 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3463,(R (R Z7666 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z588 u16 16),Z4815,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),Z6224,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z994 20),Z5102,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6444,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2874 120),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z332,Z4228,Z332,Z332⟩,⟨(R Z1169 u31 31),(R Z5468 u100 100),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2164,Z6658,Z2164,Z2164⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7551 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,(R Z4568 u100 100),Z496,Z496⟩,⟨(R u27 Z1369 27),Z6020,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3566,(R Z7722 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z616 u80 80),(R Z4863 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),Z6278,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z7203 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3762⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4079,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z1010 20),(R Z5151 u100 100),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u102 Z1973 102),(R Z6484 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2942,(R (R Z7451 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z363,Z4342,Z363,Z363⟩,⟨Z1203,Z5566,Z1203,Z1203⟩,⟨Z2205,Z6751,Z2205,Z2205⟩,⟨Z3324,Z7582,Z3324,Z3324⟩⟩,⟨⟨Z512,Z4737,Z512,Z512⟩,⟨(R u20 Z1424 20),Z6108,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2333 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3614,(R Z7786 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z715,Z4926,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z7311,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,Z4952,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6321 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z7324,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4099,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z5208,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1980 39),Z6498,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u62 Z2965 62),(R (R Z7458 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4370,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1212 20),Z5602,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2214 u47 47),(R Z6778 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3333,(R Z7604 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u27 Z520 27),Z4745,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u124 Z1452 124),Z6120,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6959 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6356 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2688 49),Z7381,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z281,(R Z4150 u100 100),Z281,Z281⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨(R u39 Z2039 39),Z6546,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3033 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4432 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z5774 u100 100),Z1321,Z1321⟩,⟨Z2243,Z6803,Z2243,Z2243⟩,⟨Z3432,(R Z7641 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z564 u91 91),Z4777,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1492 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z7072 u16 16) u80 80),Z2469,Z2469⟩,Z3684⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,⟨(R u27 Z953 27),(R Z5063 u100 100),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1832,Z6412,Z1832,Z1832⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7415 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u39 Z304 39),Z4198,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1146,Z5426,Z1146,Z1146⟩,⟨Z2139,(R Z6600 u64 64),Z2139,Z2139⟩,⟨(R u124 Z3095 124),(R Z7509 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z475,Z4528,Z475,Z475⟩,⟨Z1353,Z5992,Z1353,Z1353⟩,⟨(R u124 Z2278 124),Z6829,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3512,(R Z7675 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z595,Z4827,Z595,Z595⟩,⟨(R u29 Z1508 29),Z6244,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z7181,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z999 20),Z5110,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u102 Z1954 102),(R Z6456 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7435 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4235,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1187,(R Z5511 u100 100),Z1187,Z1187⟩,⟨Z2180,(R Z6672 u64 64),Z2180,Z2180⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7567 u88 88),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z501,Z4652,Z501,Z501⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R Z6042 u16 16) u80 80),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3575,Z7741,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4906,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u31 31) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4959,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1733 u38 38),(R (R Z6328 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),(R Z7334 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5215,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),Z6508,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2982,(R (R Z7462 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z379 u16 16),Z4395,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5612 u100 100),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2223,(R (R Z6782 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3351,Z7614,Z3351,Z3351⟩⟩,⟨⟨Z539,Z4754,Z539,Z539⟩,⟨(R u29 Z1469 29),Z6128,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7009,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z894 20),Z5006,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1820,Z6366,Z1820,Z1820⟩,⟨Z2731,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z285,Z4163,Z285,Z285⟩,⟨Z1116,Z5262,Z1116,Z1116⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6570,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u124 Z3083 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4447,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,Z5968,Z1328,Z1328⟩,⟨Z2249,Z6810,Z2249,Z2249⟩,⟨Z3452,(R (R Z7651 u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z569,Z4800,Z569,Z569⟩,⟨(R u93 Z1496 93),Z6192,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2478,(R (R Z7080 u16 16) u80 80),Z2478,Z2478⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4011 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z5088,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1836,Z6420,Z1836,Z1836⟩,⟨(R u120 Z2820 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4211,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1151,Z5437,Z1151,Z1151⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,⟨(R u124 Z3099 124),Z7516,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z483,Z4533,Z483,Z483⟩,⟨Z1357,Z6000,Z1357,Z1357⟩,⟨(R Z2290 u100 100),Z6833,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3530,(R Z7696 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z605,Z4833,Z605,Z605⟩,⟨(R u93 Z1528 93),Z6258,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,⟨(R u20 Z1003 20),Z5121,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u102 Z1963 102),(R Z6464 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2893,(R (R Z7442 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z352 u103 103),Z4318,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1195 u88 88),(R Z5532 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2186,Z6723,Z2186,Z2186⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7571 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z505,Z4656,Z505,Z505⟩,⟨Z1413,Z6062,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6873 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3589,(R Z7753 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z671,(R Z4911 u100 100),Z671,Z671⟩,⟨Z1645,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4968,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1755 102),(R (R Z6340 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2615 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,Z4130,Z250,Z250⟩,⟨Z1091,Z5224,Z1091,Z1091⟩,⟨(R (R u39 Z1998 39) u47 47),Z6524,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2992,(R (R Z7468 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z392,Z4403,Z392,Z392⟩,⟨(R u93 Z1287 93),(R Z5710 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R (R Z6786 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3375,(R Z7629 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z547,Z4761,Z547,Z547⟩,⟨(R u93 Z1484 93),Z6144,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7055,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),(R Z5016 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,Z6386,Z1824,Z1824⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7404 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4167,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1128,(R Z5272 u100 100),Z1128,Z1128⟩,⟨Z2107,Z6578,Z2107,Z2107⟩,⟨(R u124 Z3087 124),Z7494,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z462,Z4451,Z462,Z462⟩,⟨Z1336,Z5976,Z1336,Z1336⟩,⟨Z2257,(R Z6818 u88 88),Z2257,Z2257⟩,⟨Z3458,(R Z7660 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z581,Z4807,Z581,Z581⟩,⟨Z1500,Z6208,Z1500,Z1500⟩,⟨(R Z2485 u80 80),(R Z7106 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z991 20),Z5095,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1843,Z6434,Z1843,Z1843⟩,⟨(R u120 Z2869 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z328,(R Z4216 u100 100),Z328,Z328⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨Z2158,Z6632,Z2158,Z2158⟩,⟨(R u124 Z3104 124),Z7532,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z491,(R Z4563 u100 100),Z491,Z491⟩,⟨(R u27 Z1363 27),Z6012,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2310 45),Z6841,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3542,Z7712,Z3542,Z3542⟩⟩,⟨⟨(R Z613 u80 80),Z4854,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z6268,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,⟨(R u20 Z1007 20),Z5142,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u102 Z1969 102),(R Z6474 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2908 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z357,(R Z4331 u100 100),Z357,Z357⟩,⟨(R Z1199 u88 88),(R Z5544 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z6744,Z2197,Z2197⟩,⟨Z3318,(R (R Z7577 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z509,Z4733,Z509,Z509⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6080,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u109 Z2328 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3595,(R Z7775 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z695 u16 16),Z4922,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4974,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7362,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4138,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1099,Z5230,Z1099,Z1099⟩,⟨(R (R u39 Z2003 39) u47 47),Z6538,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4427,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1310,Z5733,Z1310,Z1310⟩,⟨Z2239,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2239,Z2239⟩,⟨Z3397,(R Z7635 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z560,Z4770,Z560,Z560⟩,⟨(R u93 Z1488 93),Z6156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7068 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z5058,Z934,Z934⟩,⟨Z1828,(R Z6402 u88 88),Z1828,Z1828⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4172,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1142 u88 88),Z5418,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z6588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3091 124),(R Z7501 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z471,(R Z4516 u100 100),Z471,Z471⟩,⟨Z1345,(R Z5984 u88 88),Z1345,Z1345⟩,⟨Z2269,(R Z6822 u88 88),Z2269,Z2269⟩,⟨Z3464,(R Z7667 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z590 u16 16),(R Z4816 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6233 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),Z7145,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z995 20),Z5104,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6445 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2877 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z334,Z4231,Z334,Z334⟩,⟨(R Z1170 u31 31),Z5488,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2170,Z6660,Z2170,Z2170⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7554,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,(R Z4569 u100 100),Z497,Z497⟩,⟨(R u27 Z1370 27),Z6024,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2315 109),Z6849,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3569,Z7730,Z3569,Z3569⟩⟩,⟨⟨(R Z617 u80 80),Z4883,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6280,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R Z7214 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4080,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1014 20),(R Z5152 u100 100),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u102 Z1974 102),(R (R Z6489 u64 64) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2946,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z365,Z4347,Z365,Z365⟩,⟨Z1204,Z5567,Z1204,Z1204⟩,⟨Z2209,(R (R Z6764 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3325,(R Z7587 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z513,Z4738,Z513,Z513⟩,⟨Z1425,(R (R Z6110 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6938 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3615,Z7797,Z3615,Z3615⟩⟩,⟨⟨(R Z718 u80 80),(R Z4927 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7313,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z4953,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z7328,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4101,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1057 29),Z5209,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1981 39),Z6500,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2970 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4378,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1213 20),Z5603,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2215 u47 47),(R (R Z6779 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3335,Z7605,Z3335,Z3335⟩⟩,⟨⟨(R u27 Z522 27),Z4746,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u124 Z1455 124),(R Z6122 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),(R Z6971 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6358,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R Z7382 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4151 u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨Z2048,Z6548,Z2048,Z2048⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4442,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z5838,Z1322,Z1322⟩,⟨Z2244,(R Z6805 u64 64),Z2244,Z2244⟩,⟨Z3433,(R (R Z7642 u64 64) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z565,Z4778,Z565,Z565⟩,⟨(R u93 Z1493 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,(R (R Z7073 u16 16) u80 80),Z2472,Z2472⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z5066,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1833,Z6414,Z1833,Z1833⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7416 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u39 Z307 39),Z4202,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1147 u88 88),Z5432,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2140,Z6604,Z2140,Z2140⟩,⟨(R u124 Z3096 124),(R Z7510 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z476,Z4529,Z476,Z476⟩,⟨Z1354,Z5994,Z1354,Z1354⟩,⟨(R u124 Z2280 124),Z6830,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3521,(R (R Z7677 u64 64) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z599,(R Z4828 u100 100),Z599,Z599⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6246 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,⟨(R u20 Z1000 20),Z5116,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u102 Z1956 102),(R Z6458 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7436 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4236,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1190,Z5514,Z1190,Z1190⟩,⟨Z2183,Z6676,Z2183,Z2183⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7568 u88 88),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z502,Z4653,Z502,Z502⟩,⟨(R (R u27 Z1383 27) u31 31),Z6046,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u109 Z2320 109),(R Z6862 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3577,Z7742,Z3577,Z3577⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4907,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,Z4960,Z767,Z767⟩,⟨(R Z1735 u38 38),(R (R Z6330 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),(R Z7335 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z4122,Z244,Z244⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1989 39),Z6512,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2986 124),(R (R Z7465 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z380,Z4399,Z380,Z380⟩,⟨(R u29 Z1260 29),Z5632,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2224,(R (R Z6783 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3352,(R Z7617 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z542,Z4755,Z542,Z542⟩,⟨(R u29 Z1471 29),Z6136,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z7011,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨Z2734,(R (R Z7400 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z286 102),Z4164,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1117,Z5263,Z1117,Z1117⟩,⟨(R u120 Z2076 120),Z6572,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3084 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1329,(R (R Z5970 u16 16) u80 80),Z1329,Z1329⟩,⟨Z2251,Z6811,Z2251,Z2251⟩,⟨Z3454,(R Z7653 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z574,Z4802,Z574,Z574⟩,⟨(R u93 Z1497 93),Z6196,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2482,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2482,Z2482⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z5089,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1837,Z6424,Z1837,Z1837⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z315 39),Z4212,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1152,Z5438,Z1152,Z1152⟩,⟨Z2152,Z6616,Z2152,Z2152⟩,⟨(R u124 Z3101 124),Z7522,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z486,Z4534,Z486,Z486⟩,⟨Z1358,Z6004,Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z6836,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3531,(R Z7704 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z606,(R Z4849 u100 100),Z606,Z606⟩,⟨(R u93 Z1529 93),Z6260,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4064,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),Z5122,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u102 Z1965 102),(R Z6468 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2895 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨(R Z1196 u88 88),Z5535,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,(R Z6730 u64 64),Z2187,Z2187⟩,⟨(R u124 Z3309 124),(R Z7572 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z506,Z4673,Z506,Z506⟩,⟨(R u27 Z1414 27),Z6066,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2324 109),(R Z6877 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3591,Z7769,Z3591,Z3591⟩⟩,⟨⟨(R Z692 u16 16),Z4914,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),(R Z4969 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1756 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2616 113),Z7351,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z4132,Z255,Z255⟩,⟨Z1095,(R Z5225 u100 100),Z1095,Z1095⟩,⟨(R (R u39 Z1999 39) u47 47),Z6528,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2997 u126 126),(R (R Z7469 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4404,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R Z5711 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,(R (R Z6787 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3380,(R Z7631 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z551,Z4762,Z551,Z551⟩,⟨(R u93 Z1485 93),Z6146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7056 u88 88),Z2435,Z2435⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z5036,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,(R Z6397 u64 64),Z1825,Z1825⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7405 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z290,Z4168,Z290,Z290⟩,⟨Z1138,Z5292,Z1138,Z1138⟩,⟨(R u109 Z2110 109),Z6580,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3088 124),Z7495,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z463,Z4452,Z463,Z463⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨Z2260,(R Z6819 u88 88),Z2260,Z2260⟩,⟨Z3460,(R Z7661 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z586 u16 16),Z4808,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),Z6210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2486 u80 80),(R Z7107 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z992 20),Z5096,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1844,Z6436,Z1844,Z1844⟩,⟨(R u120 Z2871 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z329,Z4225,Z329,Z329⟩,⟨Z1161,Z5459,Z1161,Z1161⟩,⟨Z2159,Z6644,Z2159,Z2159⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7538 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z492,(R Z4564 u100 100),Z492,Z492⟩,⟨(R u27 Z1364 27),Z6014,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6842,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3563,Z7715,Z3563,Z3563⟩⟩,⟨⟨(R Z614 u80 80),(R Z4861 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1552 u126 126),Z6270,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2521 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩⟩,⟨⟨⟨Z178,Z4071,Z178,Z178⟩,⟨(R u20 Z1008 20),Z5143,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u102 Z1971 102),(R Z6478 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2933 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,(R Z4332 u100 100),Z359,Z359⟩,⟨Z1200,(R Z5545 u100 100),Z1200,Z1200⟩,⟨Z2198,(R Z6747 u64 64),Z2198,Z2198⟩,⟨Z3321,Z7578,Z3321,Z3321⟩⟩,⟨⟨Z510,Z4734,Z510,Z510⟩,⟨(R u27 Z1419 27),Z6082,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2330 45),Z6909,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3596,Z7776,Z3596,Z3596⟩⟩,⟨⟨Z696,Z4923,Z696,Z696⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6312 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4980,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1789,Z1789⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7369 u64 64),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z275,Z4146,Z275,Z275⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨Z2030,Z6540,Z2030,Z2030⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z7476 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4428,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1311,Z5738,Z1311,Z1311⟩,⟨Z2240,(R Z6794 u88 88),Z2240,Z2240⟩,⟨Z3399,(R Z7636 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z561 u91 91),Z4771,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1489 93),Z6162,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7069 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z5059,Z936,Z936⟩,⟨Z1829,(R Z6404 u88 88),Z1829,Z1829⟩,⟨(R u120 Z2773 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z294,Z4194,Z294,Z294⟩,⟨(R Z1143 u88 88),Z5420,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z6592,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3092 124),(R Z7503 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z472,Z4525,Z472,Z472⟩,⟨Z1347,Z5986,Z1347,Z1347⟩,⟨(R u124 Z2271 124),(R Z6823 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3465,(R Z7668 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z591 u16 16),Z4819,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z7151 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z996 20),(R Z5105 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6446 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 Z2878 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z340,Z4232,Z340,Z340⟩,⟨(R Z1172 u31 31),Z5489,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2171,Z6662,Z2171,Z2171⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7556 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z498,(R Z4571 u100 100),Z498,Z498⟩,⟨(R u27 Z1376 27),(R Z6026 u64 64),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2316 109),Z6850,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3570,Z7733,Z3570,Z3570⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6284,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2527 49),(R Z7215 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4083 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1015 20),Z5172,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u102 Z1975 102),(R (R Z6490 u64 64) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2952 62),(R (R Z7453 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z366,Z4350,Z366,Z366⟩,⟨(R u20 Z1206 20),Z5572,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2210 u47 47),Z6766,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3326,Z7590,Z3326,Z3326⟩⟩,⟨⟨(R u27 Z515 27),Z4740,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u20 Z1427 20),(R (R Z6112 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2336 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3616,(R Z7802 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R Z719 u80 80),Z4930,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6317 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7320 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4955,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6324 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7331 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z5211,Z1065,Z1065⟩,⟨(R u39 Z1983 39),Z6502,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2975 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4379,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,(R Z5610 u100 100),Z1215,Z1215⟩,⟨Z2217,(R (R Z6780 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3337,Z7610,Z3337,Z3337⟩⟩,⟨⟨(R u27 Z524 27),Z4751,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u124 Z1458 124),(R Z6124 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6974 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5002 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z6360,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),(R Z7394 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4152 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1111,(R Z5258 u100 100),Z1111,Z1111⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6560,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u124 Z3080 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4443,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5918,Z1323,Z1323⟩,⟨Z2246,(R Z6806 u88 88),Z2246,Z2246⟩,⟨Z3434,(R Z7644 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z567,Z4779,Z567,Z567⟩,⟨(R u93 Z1494 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R (R Z7074 u16 16) u80 80),Z2473,Z2473⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z981,Z5067,Z981,Z981⟩,⟨Z1834,Z6416,Z1834,Z1834⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z308,Z4203,Z308,Z308⟩,⟨Z1148,(R Z5433 u100 100),Z1148,Z1148⟩,⟨Z2146,Z6606,Z2146,Z2146⟩,⟨(R u124 Z3097 124),(R (R Z7511 u64 64) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z477,Z4531,Z477,Z477⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨(R u124 Z2284 124),Z6831,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3525,(R (R Z7687 u64 64) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z600,Z4831,Z600,Z600⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6248 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,⟨(R u20 Z1001 20),(R Z5117 u100 100),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 Z1961 102),(R Z6460 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7437 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4314,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1193,Z5515,Z1193,Z1193⟩,⟨Z2184,(R Z6700 u64 64),Z2184,Z2184⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7569 u88 88),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z503,Z4654,Z503,Z503⟩,⟨(R (R u27 Z1385 27) u31 31),Z6050,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3578,(R Z7747 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4908,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z6298 u16 16) u80 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,Z4961,Z768,Z768⟩,⟨Z1736,(R (R Z6334 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z7339 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4123,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1993 39),Z6518,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2987 124),(R (R Z7466 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z383,Z4401,Z383,Z383⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5633,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2229,(R (R Z6784 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3359,Z7620,Z3359,Z3359⟩⟩,⟨⟨Z543,Z4757,Z543,Z543⟩,⟨(R u29 Z1477 29),Z6138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),Z7017,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R Z5014 u100 100),Z927,Z927⟩,⟨Z1822,Z6378,Z1822,Z1822⟩,⟨(R u62 Z2743 62),(R (R Z7402 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z287,Z4165,Z287,Z287⟩,⟨Z1119,(R Z5270 u100 100),Z1119,Z1119⟩,⟨Z2083,Z6574,Z2083,Z2083⟩,⟨(R u124 Z3085 124),(R Z7489 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z459,Z4449,Z459,Z459⟩,⟨Z1330,(R (R Z5972 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2253,Z6812,Z2253,Z2253⟩,⟨Z3455,(R Z7654 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z575,(R Z4803 u100 100),Z575,Z575⟩,⟨(R u93 Z1498 93),Z6200,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2483 u80 80),(R Z7095 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z988 u91 91),Z5091,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1838,Z6426,Z1838,Z1838⟩,⟨(R u120 Z2867 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4213 u100 100),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1154,(R Z5454 u100 100),Z1154,Z1154⟩,⟨Z2156,Z6622,Z2156,Z2156⟩,⟨(R u124 Z3102 124),Z7524,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z488,Z4535,Z488,Z488⟩,⟨Z1359,Z6006,Z1359,Z1359⟩,⟨(R u45 Z2301 45),Z6839,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3536,Z7705,Z3536,Z3536⟩⟩,⟨⟨Z611,Z4852,Z611,Z611⟩,⟨(R u93 Z1531 93),Z6262,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4066,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),(R Z5138 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u102 Z1966 102),(R Z6470 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2902 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4328,Z354,Z354⟩,⟨(R Z1197 u88 88),Z5536,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2188,(R (R Z6733 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u120 Z3310 120),(R Z7575 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z507,Z4675,Z507,Z507⟩,⟨(R u27 (R u20 Z1415 20) 27),Z6068,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u109 Z2325 109),(R Z6880 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3593,Z7770,Z3593,Z3593⟩⟩,⟨⟨(R Z693 u16 16),Z4915,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z6306 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4972,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z6344 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2617 113),(R Z7352 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z259,Z4134,Z259,Z259⟩,⟨Z1096,Z5228,Z1096,Z1096⟩,⟨(R (R u39 Z2001 39) u47 47),Z6534,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2999,(R (R Z7470 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z401 u80 80),Z4425,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1304 u91 91),(R Z5712 u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2237,(R (R Z6790 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3393,(R Z7633 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z556,Z4763,Z556,Z556⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7064,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z5037,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1826,(R Z6398 u64 64),Z1826,Z1826⟩,⟨(R u120 Z2764 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4170,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1139,Z5293,Z1139,Z1139⟩,⟨(R u109 Z2115 109),Z6584,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),Z7498,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z465,(R Z4514 u100 100),Z465,Z465⟩,⟨Z1342,Z5980,Z1342,Z1342⟩,⟨(R Z2265 u60 60),(R Z6820 u88 88),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3462,(R Z7662 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z587 u16 16),Z4813,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),Z6212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2487 u80 80),(R Z7111 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z993 20),Z5097,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u120 Z2872 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z331,Z4227,Z331,Z331⟩,⟨Z1167,(R Z5466 u100 100),Z1167,Z1167⟩,⟨Z2161,Z6656,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7547,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z495,(R Z4567 u100 100),Z495,Z495⟩,⟨(R u27 Z1368 27),Z6016,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2313 109),(R Z6847 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3564,(R Z7717 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z615,(R Z4862 u100 100),Z615,Z615⟩,⟨(R u93 Z1581 93),Z6272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z7202,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3761⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4078,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1009 20),(R Z5150 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u102 Z1972 102),(R Z6480 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2939 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4341,Z360,Z360⟩,⟨(R u20 Z1202 20),(R Z5546 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2199,(R (R Z6749 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3323,Z7580,Z3323,Z3323⟩⟩,⟨⟨Z511,Z4736,Z511,Z511⟩,⟨(R u27 (R u20 Z1421 20) 27),Z6106,(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3613,(R Z7781 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z714,Z4924,Z714,Z714⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6313 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7308 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,Z6350,Z1811,Z1811⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7376 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z276,Z4147,Z276,Z276⟩,⟨Z1102,(R Z5237 u100 100),Z1102,Z1102⟩,⟨(R u39 Z2035 39),Z6542,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z7477 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4430 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1316,(R Z5768 u100 100),Z1316,Z1316⟩,⟨Z2241,Z6795,Z2241,Z2241⟩,⟨Z3413,(R Z7637 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z562 u91 91),Z4773,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1490 93),Z6164,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2466,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2466,Z2466⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z5060,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1830,Z6406,Z1830,Z1830⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨(R Z1144 u88 88),Z5424,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z6594,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3093 124),(R Z7505 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z473,Z4526,Z473,Z473⟩,⟨Z1348,Z5988,Z1348,Z1348⟩,⟨Z2272,(R Z6826 u88 88),Z2272,Z2272⟩,⟨Z3467,(R Z7669 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z593,Z4820,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R Z7157 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z997 20),Z5108,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6450 u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u120 Z2883 120),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z343,Z4233,Z343,Z343⟩,⟨(R Z1173 u31 31),Z5494,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2176,Z6664,Z2176,Z2176⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7565 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z499,(R Z4572 u100 100),Z499,Z499⟩,⟨(R u27 Z1380 27),(R Z6028 u64 64),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2317 109),(R Z6855 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4889,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z6288,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z7221,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4084 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1042,Z5173,Z1042,Z1042⟩,⟨(R u102 Z1976 102),(R (R Z6492 u64 64) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 Z2953 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z369,Z4351,Z369,Z369⟩,⟨(R u20 Z1207 20),(R Z5598 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2211 u47 47),Z6768,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3327,(R Z7596 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u27 Z518 27),(R Z4741 u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u20 Z1430 20),Z6114,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6947 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3617,(R Z7807 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z720 u80 80),Z4931,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z7321,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34327 ok34327)
