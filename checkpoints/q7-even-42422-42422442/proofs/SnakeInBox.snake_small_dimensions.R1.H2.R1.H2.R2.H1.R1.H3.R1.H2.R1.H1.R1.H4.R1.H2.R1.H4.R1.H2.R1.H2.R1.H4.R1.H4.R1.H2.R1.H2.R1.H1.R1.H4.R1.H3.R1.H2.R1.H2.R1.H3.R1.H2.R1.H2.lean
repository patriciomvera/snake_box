import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918820090991370268) (lf 57349) (lf 57349)) (node (lf 990895282651873420) (lf 918833291707645998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118761216065672) (lf 107762206408726) (lf 118761216065672) (lf 118761216065672)) (lf 140753462198480)) (node (node (lf 80396297311661228071944203) (lf 1008911876090257472) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884478223274941366282) (lf 137998239596558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309199059) (lf 140751984918616) (lf 16309199059) (lf 16309199059)) (lf 2105537)) (node (node (lf 44531361898505) (lf 7896125277042280857616) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 138001997414448) (lf 16308936883) (lf 16308936883)) (lf 15101272277) (lf 3506497)) (node (node (lf 2080563219) (lf 7527055294175667142684) (lf 2080563219) (lf 2080563219)) (node (lf 4362575901) (lf 140746616209416) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3285391))) (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 963875885453852736) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531386436) (lf 101166076067876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443662549)) (node (node (lf 80999653353768227677749252) (lf 6346364587667236257808) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 1130517865746268182) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308436063486623812) (lf 90166933192740) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293449)) (node (node (lf 936828446616682632) (lf 7084261376612771282968) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 1130522266879852612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728715) (lf 3539277)) (node (node (lf 963857191877664902) (lf 810742501530239006) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1441187618913452080) (lf 78074720927756) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1892455) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1008900880973791267) (lf 11074183301) (lf 11074183301)) (node (lf 3154436103) (lf 1130481580922486792) (lf 3154436103) (lf 3154436103)) (node (lf 5436432399) (lf 13153894448) (lf 5436432399) (lf 5436432399)) (lf 17249001717)) (node (node (lf 112711552835717) (lf 8264843985735028801552) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 13959913552) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 891813885987192880) (lf 65426915254343) (lf 65426915254343)) (lf 3440925)) (node (node (lf 15944596496389) (lf 7895990173451506008088) (lf 15944596496389) (lf 15944596496389)) (node (lf 1396180759429300246) (lf 1130538760359821392) (lf 1396180759429300246) (lf 1396180759429300246)) (lf 1585337444088873040) (lf 3473751)) (node (node (lf 10330573028832560988168) (lf 1008905283181477918) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 90169483231246) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 878307490117713936))) (node (node (node (lf 13355901063) (lf 112162266251331) (lf 13355901063) (lf 13355901063)) (node (lf 7046750217) (lf 9395462156) (lf 7046750217) (lf 7046750217)) (node (lf 53331750395921) (lf 130855037943876) (lf 53331750395921) (lf 53331750395921)) (lf 8658002029)) (node (node (lf 87420906365067) (lf 810743600102359056) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 137999715991588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076770979996205891734) (lf 936857581124190278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3506477)) (node (node (lf 99516071190661) (lf 6420178592157042720796) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414163271698956314) (lf 6124958618387998687240) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1153045214430691536) (lf 3490145)) (node (node (lf 253979) (lf 8264925065921484406828) (lf 253979) (lf 253979)) (node (lf 15503909063) (lf 1152999578522746894) (lf 15503909063) (lf 15503909063)) (lf 1067481769849749676) (lf 864774695634100248)))) (node (node (node (node (lf 548871) (lf 963877533110681628) (lf 548871) (lf 548871)) (node (lf 157232243359758) (lf 7527136368864564609070) (lf 157232243359758) (lf 157232243359758)) (node (lf 614411) (lf 130851950936086) (lf 614411) (lf 614411)) (lf 7852679251)) (node (node (lf 13624270987) (lf 963882476215304227) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 137998641790996) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 17180917864) (lf 16309182611) (lf 16309182611)) (lf 3187075)) (node (node (lf 44533509398541) (lf 8265105194513416765456) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 10402725936) (lf 101716973740181) (lf 101716973740181)) (lf 1843417) (lf 3227973)) (node (node (lf 5838725143) (lf 954862087518715932) (lf 5838725143) (lf 5838725143)) (node (lf 499741) (lf 747672308155727880) (lf 499741) (lf 499741)) (lf 7047258181) (lf 3277173))) (node (node (node (lf 1409392645) (lf 963857187447791646) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1008918478797406284) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 11006705700) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16443547829)) (node (node (lf 112709673787531) (lf 7526956208386795044880) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 11007123492) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470319301) (lf 972867686445547556) (lf 134704470319301) (lf 134704470319301)) (lf 3244301)) (node (node (lf 114358941221000) (lf 8264852997332330070040) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 1130537660042870852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224371956932425629850) (lf 3211601)) (node (node (lf 31337759301653) (lf 7895981169550786134046) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441222253865271344) (lf 9396092940) (lf 1441222253865271344) (lf 1441222253865271344)) (lf 7047274535) (lf 3473791))) (node (node (node (lf 1543626759) (lf 98967723819043) (lf 1543626759) (lf 1543626759)) (node (lf 126455515504802) (lf 10402988040) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449698375) (lf 15838576688) (lf 7449698375) (lf 7449698375)) (lf 17248985305)) (node (node (lf 7527046280383705464964) (lf 7084261372214724771856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842871013457934) (lf 16846094424) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 65426780905495) (lf 1153022668266995760) (lf 65426780905495) (lf 65426780905495)) (lf 3359007)) (node (node (lf 10182981046451145187346) (lf 954862087250280472) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4362543129) (lf 1108004263508508699) (lf 4362543129) (lf 4362543129)) (lf 1585337444088873040) (lf 3277145)) (node (node (lf 119307280507029) (lf 8265006123018195828766) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940561512599404548) (lf 108861181181966) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1941613) (lf 954870333050617872))) (node (node (node (lf 1677860873) (lf 123157382692931) (lf 1677860873) (lf 1677860873)) (node (lf 3825508361) (lf 1130522263121756172) (lf 3825508361) (lf 3825508361)) (node (lf 14027432081) (lf 114362497499206) (lf 14027432081) (lf 14027432081)) (lf 208914994790460)) (node (node (lf 96217938927759) (lf 7895990169053459496976) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 1130511269750145062) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332287348821) (lf 9445705857616602398800) (lf 53332287348821) (lf 53332287348821)) (lf 3506479)) (node (node (lf 117108525670533) (lf 7822131141761518780444) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 81372987424776) (lf 1548443) (lf 1548443)) (lf 843843) (lf 3195235)) (node (node (lf 1269907) (lf 963869287847215148) (lf 1269907) (lf 1269907)) (node (lf 14564253893) (lf 9932505108) (lf 14564253893) (lf 14564253893)) (lf 909415) (lf 918841536568459288)))) (node (node (node (node (lf 1138821) (lf 774706001822973982) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 7822338317239982850094) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1053954476615417994) (lf 891795194289455126) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662515)) (node (node (lf 24740957888523) (lf 1008918479804039244) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 1130522263658627092) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 747687701318516772) (lf 48933972369429) (lf 48933972369429)) (lf 3318163)) (node (node (lf 10035389090457605750796) (lf 810733705034432536) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 138005084799024) (lf 103916265447589) (lf 103916265447589)) (lf 1827037) (lf 3260743)) (node (node (lf 118208171548823) (lf 7822284264148849655836) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 891787497708060680) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 7822338327135587500096) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132676) (lf 11140464678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543)) (node (node (lf 86321394720901) (lf 5829873768000938803216) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674276) (lf 2056240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 1062940778772693030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457297)) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 7986421811) (lf 108862053875782) (lf 7986421811) (lf 7986421811)) (lf 14832804045) (lf 3342675)) (node (node (lf 48932092846103) (lf 7527055295275178770462) (lf 48932092846103) (lf 48932092846103)) (node (lf 140750441922744) (lf 828739301008605196) (lf 140750441922744) (lf 140750441922744)) (lf 16577847527) (lf 684626312694005776))) (node (node (node (lf 9597689991) (lf 918829986595848227) (lf 9597689991) (lf 9597689991)) (node (lf 3825524773) (lf 1130504670667014152) (lf 3825524773) (lf 3825524773)) (node (lf 1504246260973486094) (lf 114361557975096) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 140753999134936)) (node (node (lf 1171471) (lf 8264852992934283558928) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 15838961772) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104419007622332438) (lf 1153040260453302320) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3490079)) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 138005084799080) (lf 12953526453) (lf 12953526453)) (lf 123709890961617) (lf 3473755)) (node (node (lf 119309428007049) (lf 7896161313535881281566) (lf 119309428007049) (lf 119309428007049)) (node (lf 13758931077) (lf 135249460641806) (lf 13758931077) (lf 13758931077)) (lf 7315693613) (lf 1008885487811190800))) (node (node (node (lf 10268778631) (lf 954868679756480547) (lf 10268778631) (lf 10268778631)) (node (lf 7046897713) (lf 1130485979371716622) (lf 7046897713) (lf 7046897713)) (node (lf 15101206673) (lf 13959495760) (lf 15101206673) (lf 15101206673)) (lf 25636634734)) (node (node (lf 783705509597364358) (lf 954862086713409552) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477613) (lf 91269867831334) (lf 4362477613) (lf 4362477613)) (lf 1549287205854937112) (lf 3359035)) (node (node (lf 7822122132367603810436) (lf 810742501396021276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056383) (lf 9127198728) (lf 2056383) (lf 2056383)) (lf 1990885) (lf 3342691)) (node (node (lf 1279038238836817932) (lf 7896071249239915102252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564335813) (lf 118757188632596) (lf 14564335813) (lf 14564335813)) (lf 131407344877742) (lf 1008889885857701912)))) (node (node (node (node (lf 1204359) (lf 864777994168983582) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8265096203806836424750) (lf 303139) (lf 303139)) (node (lf 59928820162629) (lf 9445561710542689075222) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 42333143965709) (lf 1008923970718318659) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 16845553686) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610181) (lf 747687705076613156) (lf 64327403610181) (lf 64327403610181)) (lf 3449251)) (node (node (lf 114908697059469) (lf 8264843990133075312664) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 138001058168888) (lf 134702591025317) (lf 134702591025317)) (lf 1827027) (lf 3391821)) (node (node (lf 711652314142883974) (lf 8265060165114212745244) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575583) (lf 7674674271766769500168) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 3416479))) (node (node (node (lf 13221568645) (lf 864785690951942188) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 8265096213702441074752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 11140923430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974935)) (node (node (lf 112710479126669) (lf 7084252365015470014480) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 16845930564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 9076689888258703278118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 1220629) (lf 810743600639229976) (lf 1220629) (lf 1220629)) (node (lf 7986372631) (lf 1107994367903711259) (lf 7986372631) (lf 7986372631)) (lf 15101321431) (lf 3473749)) (node (node (lf 48932092846089) (lf 864790095105359902) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 8707800028486463782924) (lf 581699) (lf 581699)) (lf 15503777959) (lf 878288798419763216))) (node (node (node (lf 10134610055) (lf 1008913530592428078) (lf 10134610055) (lf 10134610055)) (node (lf 3288653833) (lf 1130533257969762312) (lf 3288653833) (lf 3288653833)) (node (lf 1712209) (lf 140749837434936) (lf 1712209) (lf 1712209)) (lf 140753998905528)) (node (node (lf 3154255887) (lf 7527046280379342618640) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 16846340214) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 936856481612562500) (lf 135804116066455) (lf 135804116066455)) (lf 3457321)) (node (node (lf 117110136283283) (lf 8265060162915189489688) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1130537662727225452) (lf 499755) (lf 499755)) (lf 1013431976714764496) (lf 3375457)) (node (node (lf 7969822186296669536392) (lf 7084333445201925619756) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747289221) (lf 747675610448707598) (lf 117111747289221) (lf 117111747289221)) (lf 15906726061) (lf 774702703288090648))) (node (node (node (lf 10268844169) (lf 963875879145463872) (lf 10268844169) (lf 10268844169)) (node (lf 10920940896786848202760) (lf 137998239137806) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 5839167571) (lf 14496366680) (lf 5839167571) (lf 5839167571)) (lf 1056833)) (node (node (lf 1187857) (lf 7822284257551779889168) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1130537658029604902) (lf 1466419) (lf 1466419)) (lf 119311441764505) (lf 3375425)) (node (node (lf 2080579607) (lf 7895981168451274506268) (lf 2080579607) (lf 2080579607)) (node (lf 2056363) (lf 118756383326216) (lf 2056363) (lf 2056363)) (lf 1892547) (lf 3178861)) (node (node (lf 121506572181645) (lf 7896161321232462676012) (lf 121506572181645) (lf 121506572181645)) (node (lf 118761216065732) (lf 7231952420594004721684) (lf 118761216065732) (lf 118761216065732)) (lf 17248919761) (lf 783712101566103580))))) (node (node (node (node (node (lf 155653) (lf 954848888547205148) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 954862088726675502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118761216049288) (lf 108861718052886) (lf 118761216049288) (lf 118761216049288)) (lf 17181819088)) (node (node (lf 9597722763) (lf 1008913531800387648) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 1130533258372415502) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 15972810856) (lf 14295916691) (lf 14295916691)) (lf 17248821441)) (node (node (lf 44533509398543) (lf 8265060158517142978576) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 114359611818032) (lf 16308920467) (lf 16308920467)) (lf 1777877) (lf 3522881)) (node (node (lf 47830836371475) (lf 7895990175650529263644) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 738665108900970504) (lf 532541) (lf 532541)) (lf 1876069) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 954849988058570782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008911881727639616) (lf 1368227) (lf 1368227)) (node (lf 12248998395249496195084) (lf 108862657576996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16443662517)) (node (node (lf 81000834017446539126980612) (lf 6420151563962208682000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 1130522263792844822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544182333624451366932) (lf 1071946878650023972) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3358987)) (node (node (lf 936828446616682632) (lf 7526983234382605828120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 138001863475268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056403) (lf 3359055)) (node (node (lf 963857191810515078) (lf 7084324430306089467934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11806492703664571351088) (lf 9395634188) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7449944167) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1008900885470511148) (lf 13221666949) (lf 13221666949)) (node (lf 6912598055) (lf 1130484879457419272) (lf 6912598055) (lf 6912598055)) (node (lf 7449747527) (lf 13959299120) (lf 7449747527) (lf 7449747527)) (lf 16577896633)) (node (node (lf 112711552966797) (lf 6346391609265000529936) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 16846028880) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 936849882931986480) (lf 48934106488855) (lf 48934106488855)) (lf 3473693)) (node (node (lf 46731190542357) (lf 8264925054926368129048) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396180759026647062) (lf 138003205652568) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 193520556769360) (lf 3490135)) (node (node (lf 10330573028832560971784) (lf 7527136360068471586846) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 91268994875406) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 918813493921603600))) (node (node (node (lf 13356032135) (lf 116560312827971) (lf 13356032135) (lf 13356032135)) (node (lf 3825606693) (lf 1130494775330652172) (lf 3825606693) (lf 3825606693)) (node (lf 1513262256791060496) (lf 134153572876356) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 208915800162412)) (node (node (lf 96216999387275) (lf 7084333429808762830864) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 91269867372582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 9445705852119044259910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359023)) (node (node (lf 117108257235077) (lf 810734804814512156) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 639585917098639368) (lf 1564861) (lf 1564861)) (lf 827459) (lf 3514795)) (node (node (lf 221195) (lf 864790096044884012) (lf 221195) (lf 221195)) (node (lf 14430036103) (lf 9445705821332718682126) (lf 14430036103) (lf 14430036103)) (lf 1957999) (lf 864774695835664408)))) (node (node (node (node (lf 548875) (lf 1008895937198424092) (lf 548875) (lf 548875)) (node (lf 1288046537603203086) (lf 7822284274044454305838) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15772262603) (lf 135249997512726) (lf 15772262603) (lf 15772262603)) (lf 7986896979)) (node (node (lf 7453250302387237781643) (lf 963882476215304259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 1130504671472320532) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 135255768875116) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 44533509398537) (lf 5829873772398985314328) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 16845176880) (lf 99517816152213) (lf 99517816152213)) (lf 15101272217) (lf 3293509)) (node (node (lf 87421443301523) (lf 963869286773473308) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559221) (lf 7969741112153366380552) (lf 12953559221) (lf 12953559221)) (lf 7047258149) (lf 3309941))) (node (node (node (lf 4630618117) (lf 1008893184392323102) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 963886880570130516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 134151425392676) (lf 114912724033677) (lf 114912724033677)) (lf 16443416757)) (node (node (lf 95118293049483) (lf 7822104113566684741648) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 11141341222) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771141) (lf 1071946878650482724) (lf 134704738771141) (lf 134704738771141)) (lf 3293453)) (node (node (lf 1543675923) (lf 6420241640352802766872) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1107993268392067099) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101305045) (lf 3244369)) (node (node (lf 48929945346069) (lf 8264916051025648255006) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304824) (lf 130851279847436) (lf 106115624304824) (lf 106115624304824)) (lf 7986864231) (lf 3506559))) (node (node (node (lf 4764852231) (lf 864786790262095907) (lf 4764852231) (lf 4764852231)) (node (lf 126455045701766) (lf 16845438984) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449698319) (lf 16375513136) (lf 7449698319) (lf 7449698319)) (lf 17248985273)) (node (node (lf 7527046286980976582794) (lf 7526983229984559317008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328842871013425166) (lf 851995) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104419557713788998) (lf 1153030364848504880) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3408159)) (node (node (lf 10182981044251920580612) (lf 963869286505037848) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 466969) (lf 138004547862632) (lf 466969) (lf 466969)) (lf 123710025179345) (lf 3359067)) (node (node (lf 101715094462601) (lf 7822338308443889827870) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940565910645915652) (lf 114358739402766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742797) (lf 963849490866397200))) (node (node (node (lf 9739988966106397196292) (lf 123158390014048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897701) (lf 137998105378828) (lf 7046897701) (lf 7046897701)) (node (lf 15101206733) (lf 130855172161606) (lf 15101206733) (lf 15101206733)) (lf 8658018415)) (node (node (lf 96217938911371) (lf 8264925050528321617936) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477615) (lf 1130512369261789222) (lf 4362477615) (lf 4362477615)) (lf 48934106603545) (lf 3359031)) (node (node (lf 117110136348821) (lf 7895918118056491204636) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 82472499068936) (lf 2056381) (lf 2056381)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 1269899) (lf 1008905284121002028) (lf 1269899) (lf 1269899)) (node (lf 13356277897) (lf 101165002326036) (lf 13356277897) (lf 13356277897)) (lf 909359) (lf 954846689523949592)))) (node (node (node (node (lf 1204357) (lf 783713199668355102) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 7896125293534955274286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679437) (lf 936831191234248726) (lf 1679437) (lf 1679437)) (lf 16577880243)) (node (node (lf 42333143932939) (lf 963886874261880899) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416811) (lf 137998642249748) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158341) (lf 6789149506826970382372) (lf 64327135158341) (lf 64327135158341)) (lf 3326211)) (node (node (lf 10035389090457605750792) (lf 7084252369413516525592) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103916265447573) (lf 138005219033136) (lf 103916265447573) (lf 103916265447573)) (lf 1810643) (lf 3293511)) (node (node (lf 118207768879239) (lf 7896071240443822080028) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 74773770403848) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 3219847))) (node (node (node (lf 9463472261) (lf 783720897659125804) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 7896125303430559924288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8117504253868195217548) (lf 101166210285606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986896983)) (node (node (lf 95117487743109) (lf 6346382602065745772560) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 16845832248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 1153012772662280230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522833)) (node (node (lf 12013723795) (lf 7822194189957278826520) (lf 12013723795) (lf 12013723795)) (node (lf 7986421799) (lf 138001997692998) (lf 7986421799) (lf 7986421799)) (lf 14832803997) (lf 3375445)) (node (node (lf 31337759285257) (lf 7822203200455068467230) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441906360) (lf 936825693676109836) (lf 140750441906360) (lf 140750441906360)) (lf 16040911047) (lf 878285499884830736))) (node (node (node (lf 10134560903) (lf 963865983540813870) (lf 10134560903) (lf 10134560903)) (node (lf 2617548809) (lf 1130512367248523272) (lf 2617548809) (lf 2617548809)) (node (lf 1504262754050588686) (lf 118759604551736) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 140753999134904)) (node (node (lf 1140973575) (lf 6420241635954756255760) (lf 1140973575) (lf 1140973575)) (node (lf 105015105872015) (lf 16846258284) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 140746079141936) (lf 119311441649815) (lf 119311441649815)) (lf 3522847)) (node (node (lf 117108257235091) (lf 7896071238244798824472) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 138005219033192) (lf 12416622745) (lf 12416622745)) (lf 141302345474265) (lf 3490139)) (node (node (lf 828746454143238280) (lf 8265096195010743402526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369674949) (lf 140747018862606) (lf 15369674949) (lf 15369674949)) (lf 7315497005) (lf 1008913528579162128))) (node (node (node (lf 84122371432581) (lf 954868679756505152) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832137) (lf 10403037198) (lf 7046832137) (lf 7046832137)) (node (lf 1712273) (lf 130855843250256) (lf 1712273) (lf 1712273)) (lf 25636552814)) (node (node (lf 783713206245908618) (lf 963869285968166928) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288702993) (lf 137999850209318) (lf 3288702993) (lf 3288702993)) (lf 123709622509781) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 7084324429206577840156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 101164197019656) (lf 1466539) (lf 1466539)) (lf 1876163) (lf 3178857)) (node (node (lf 1279055281468424212) (lf 8265006130714777223212) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 14027366537) (lf 9932963860) (lf 14027366537) (lf 14027366537)) (lf 17248936173) (lf 1008913529116033048)))) (node (node (node (node (lf 1597575) (lf 864777994370547742) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 8265105211006091182126) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 1153003976569716758) (lf 44535388872717) (lf 44535388872717)) (lf 7852679253)) (node (node (lf 42334217707533) (lf 1008923977362178134) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 1130494776001740822) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 8781397866791225835556) (lf 48933972254741) (lf 48933972254741)) (lf 3482023)) (node (node (lf 114908697059465) (lf 6346391613663047041048) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025301) (lf 1130537659237564472) (lf 134702591025301) (lf 134702591025301)) (lf 1827019) (lf 3440973)) (node (node (lf 7895918115861830975622) (lf 7896161312436369653788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 828737105206640648) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 3473789))) (node (node (node (lf 10000375941) (lf 878307491996762156) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8265105220901695832128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898083468) (lf 135251071254566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880279)) (node (node (lf 112711552868493) (lf 7526974222785304559632) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 13288128539) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 9445624769733565399078) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424537)) (node (node (lf 15944596496403) (lf 7084333434206809341976) (lf 15944596496403) (lf 15944596496403)) (node (lf 7986274327) (lf 114359612014672) (lf 7986274327) (lf 7986274327)) (lf 15101321375) (lf 3359063)) (node (node (lf 10330428896601853558792) (lf 918833290633904158) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 9445705820233207054348) (lf 614467) (lf 614467)) (lf 1108016365720617126) (lf 774698305241579536))) (node (node (node (lf 11208351879) (lf 105565196386339) (lf 11208351879) (lf 11208351879)) (node (lf 7046832167) (lf 1130534357481406472) (lf 7046832167) (lf 7046832167)) (node (lf 6510223437) (lf 108864805060676) (lf 6510223437) (lf 6510223437)) (lf 140753864687800)) (node (node (lf 2080497675) (lf 7822194185559232315408) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664260774) (lf 17180917787) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 972885278631592004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244331)) (node (node (lf 86321931657349) (lf 7896161310237346398232) (lf 86321931657349) (lf 86321931657349)) (node (lf 499739) (lf 76974940848136) (lf 499739) (lf 499739)) (lf 1153045214564942040) (lf 3408225)) (node (node (lf 972878684850667656) (lf 7527055302971760164908) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412670172895966150788) (lf 9445480641351349747726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941) (lf 783709901133471768))) (node (node (node (lf 684626317392527492) (lf 963877535526600768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786848186376) (lf 1130511268139532302) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7718215763) (lf 129756868477016) (lf 7718215763) (lf 7718215763)) (lf 8657838145)) (node (node (lf 9346855575561) (lf 7896071233846752313360) (lf 9346855575561) (lf 9346855575561)) (node (lf 417811) (lf 138001057775664) (lf 417811) (lf 417811)) (lf 1777879) (lf 3408193)) (node (node (lf 47830836387863) (lf 8264916049926136627228) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 9127657480) (lf 2056347) (lf 2056347)) (lf 1892515) (lf 3244397)) (node (node (lf 846763051944411276) (lf 8265096202707324796972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 972891882010476680) (lf 7969930269934786052116) (lf 972891882010476680) (lf 972891882010476680)) (lf 140753462198480) (lf 98966516031516))))) (node (node (node (node (node (lf 286725) (lf 954870333855924252) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 963869287981432878) (lf 1302559) (lf 1302559)) (node (lf 630859) (lf 114359276273686) (lf 630859) (lf 630859)) (lf 17181802704)) (node (node (lf 13624254603) (lf 954875276826345539) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 1130534357884059662) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 16375513192) (lf 16309215443) (lf 16309215443)) (lf 17248821441)) (node (node (lf 26939175837705) (lf 7896161305839299887120) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 138002668585008) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 14564368537) (lf 3547567)) (node (node (lf 2080563207) (lf 8264925057125391384604) (lf 2080563207) (lf 2080563207)) (node (lf 4094009373) (lf 6789140484234552836104) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 3195253))) (node (node (node (lf 2483101701) (lf 954849988058832926) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 954875283268862028) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 114360215797796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 134706483601589)) (node (node (lf 86321394720907) (lf 810731505474273296) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 1130537656955863062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623764) (lf 828752498369429540) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178765)) (node (node (lf 114358941237388) (lf 7822131139562495524888) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 1130533261996294212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3408207)) (node (node (lf 1253401) (lf 7527046288075924013086) (lf 1253401) (lf 1253401)) (node (lf 1441222253865304120) (lf 101164465455116) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 7986815079) (lf 3408255))) (node (node (node (lf 13221798021) (lf 1008900880973979692) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 1130485978969063432) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436399631) (lf 14496235568) (lf 5436399631) (lf 5436399631)) (lf 17249001657)) (node (node (lf 6346382602072256233604) (lf 6420178585559972954128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142049619144025096206) (lf 14496235547) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 65426915254295) (lf 101162049536048) (lf 65426915254295) (lf 65426915254295)) (lf 3490077)) (node (node (lf 46730922074117) (lf 864790094702706712) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 1130533263338471512) (lf 1515577) (lf 1515577)) (lf 193522637217880) (lf 3539287)) (node (node (lf 84122774184073) (lf 7822284265248361283614) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 9529851918) (lf 1728707) (lf 1728707)) (lf 16040943787) (lf 918841536031588368))) (node (node (node (lf 7305658333200028598407) (lf 117659824472131) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288637449) (lf 137998104920076) (lf 3288637449) (lf 3288637449)) (node (lf 15101206733) (lf 135253084520516) (lf 15101206733) (lf 15101206733)) (lf 208915800162364)) (node (node (lf 87420906365063) (lf 7527055287578597376016) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288719405) (lf 137999849750566) (lf 3288719405) (lf 3288719405)) (node (lf 9076798001593970114710) (lf 1153030364848783430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408175)) (node (node (lf 117110136316053) (lf 7084261378811794538524) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 639585920856735752) (lf 1548467) (lf 1548467)) (lf 876647) (lf 3539297)) (node (node (lf 1286299) (lf 918833291573428268) (lf 1286299) (lf 1286299)) (node (lf 1035945575395639430) (lf 82473304375316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 909419) (lf 878307490654584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880957468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 7896071250339426730030) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758980235) (lf 140747555733526) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 1155085) (lf 1008918477656555596) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1130511268542185492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972369477) (lf 135255903092846) (lf 48933972369477) (lf 48933972369477)) (lf 3285391)) (node (node (lf 10035244958226898321416) (lf 6346382606463792283672) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 130852286480432) (lf 134702322573477) (lf 134702322573477)) (lf 1777817) (lf 3162439)) (node (node (lf 118207768879251) (lf 1008905283047260188) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 9445480638052814864392) (lf 12953559213) (lf 12953559213)) (lf 7852630117) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1008895937332641822) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1008922876843917396) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323533) (lf 135250937036836) (lf 130306155323533) (lf 130306155323533)) (lf 134705544077493)) (node (node (lf 112710479093899) (lf 7895891089861657165840) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 16845684774) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 828753594659766310) (lf 119311307415701) (lf 119311307415701)) (lf 3375377)) (node (node (lf 5570207763) (lf 810742501127585816) (lf 5570207763) (lf 5570207763)) (node (lf 3825623079) (lf 1130538759554515012) (lf 3825623079) (lf 3825623079)) (lf 15101305037) (lf 3293521)) (node (node (lf 31337759301641) (lf 810743601041883166) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 135249326424076) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927719) (lf 3539327))) (node (node (node (lf 4764917767) (lf 864786790463569966) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 1130494775062216712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449665551) (lf 16509747248) (lf 7449665551) (lf 7449665551)) (lf 16443449529)) (node (node (lf 7527046286980775231620) (lf 7822131135164449013776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328842320922066958) (lf 1269864) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12617969311018801217558) (lf 1062963868517138480) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3440927)) (node (node (lf 10182981046451145187332) (lf 1008905282778824728) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362543129) (lf 130852286480488) (lf 4362543129) (lf 4362543129)) (lf 141302345490649) (lf 3391835)) (node (node (lf 101715094446217) (lf 7896125284738862252062) (lf 101715094446217) (lf 101715094446217)) (node (lf 14295867589) (lf 118756785979406) (lf 14295867589) (lf 14295867589)) (lf 7315742765) (lf 963877532305375248))) (node (node (node (lf 84122371432583) (lf 918839882200670272) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046733833) (lf 1130533258238197772) (lf 7046733833) (lf 7046733833)) (node (lf 14027432081) (lf 135253218738246) (lf 14027432081) (lf 14027432081)) (lf 210015311806574)) (node (node (lf 96217938911367) (lf 864790094165835792) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719377) (lf 1130517866820010022) (lf 3288719377) (lf 3288719377)) (lf 53332287348761) (lf 3424567)) (node (node (lf 117110136283269) (lf 8264852999531353325596) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 90169080578056) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 3260771)) (node (node (lf 1286173) (lf 7527136367765052981292) (lf 1286173) (lf 1286173)) (node (lf 14027382921) (lf 107762072190996) (lf 14027382921) (lf 14027382921)) (lf 16040943791) (lf 963853888912908312)))) (node (node (node (node (lf 1597573) (lf 783713201077731358) (lf 1597573) (lf 1597573)) (node (lf 999903581552459918) (lf 8265060175009817395246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 42336231399437) (lf 1071939182068629526) (lf 42336231399437) (lf 42336231399437)) (lf 16309182643)) (node (node (lf 42332338626565) (lf 1008922871206674499) (lf 42332338626565) (lf 42332338626565)) (node (lf 59926403964941) (lf 1130537656821645332) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 7305658340891777351716) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 10035389090457605734408) (lf 7822122132363240767512) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702859493557) (lf 1130511270958104632) (lf 134702859493557) (lf 134702859493557)) (lf 1810635) (lf 3342663)) (node (node (lf 118208171532435) (lf 8265006121918684200988) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1062924286098276360) (lf 12684992669) (lf 12684992669)) (lf 16443613413) (lf 3375485))) (node (node (node (lf 10000343173) (lf 98967589773356) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 8265060184905422045248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707800064226900869260) (lf 114360350015526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974963)) (node (node (lf 112709673787525) (lf 6420169578360718196752) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763674252) (lf 13153894427) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 828753597881057318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195157)) (node (node (lf 14161207443) (lf 7895981166252251250712) (lf 14161207443) (lf 14161207443)) (node (lf 7986421783) (lf 1130533262130511942) (lf 7986421783) (lf 7986421783)) (lf 14832738461) (lf 3391829)) (node (node (lf 48929945329673) (lf 7895990176750040891422) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 7674674273965792755724) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 702640711203520528))) (node (node (node (lf 11208302727) (lf 1008901980485435427) (lf 11208302727) (lf 11208302727)) (node (lf 7046750245) (lf 1130517864806744072) (lf 7046750245) (lf 7046750245)) (node (lf 1504262754050555918) (lf 12348883000) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 1153056760913395896)) (node (node (lf 25840603766799) (lf 810742500590714896) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 16375832692) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 1153052355081388080) (lf 135804116164807) (lf 135804116164807)) (lf 3195173)) (node (node (lf 99516339626131) (lf 8265006119719660945432) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 140754333728872) (lf 12953526425) (lf 12953526425)) (lf 141302345474257) (lf 3539291)) (node (node (lf 972861642219094152) (lf 8265105202209998159902) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14295801989) (lf 747675606690611214) (lf 14295801989) (lf 14295801989)) (lf 13429720636300764741676) (lf 702645109250031640))) (node (node (node (lf 9731907717) (lf 954870336271843392) (lf 9731907717) (lf 9731907717)) (node (lf 7046897673) (lf 1130494775464869902) (lf 7046897673) (lf 7046897673)) (node (lf 15101206673) (lf 135253889826896) (lf 15101206673) (lf 15101206673)) (lf 2105473)) (node (node (lf 783713206245908614) (lf 1008905282241953808) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416605713) (lf 1130533259983028262) (lf 35737416605713) (lf 35737416605713)) (lf 14564384981) (lf 3506491)) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 107761266884616) (lf 2056371) (lf 2056371)) (lf 1925351) (lf 3211625)) (node (node (lf 1279055281468424204) (lf 7896125292435443646508) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14564237449) (lf 134150351650836) (lf 14564237449) (lf 14564237449)) (lf 16040960209) (lf 711654505380560924)))) (node (node (node (node (lf 1204363) (lf 878307491057238046) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 918839889180065856) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 91270471270436) (lf 59928820162573) (lf 59928820162573)) (lf 7852564565)) (node (node (lf 42333143932933) (lf 5756068777307456864272) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403915789) (lf 137998776008726) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610133) (lf 828752495148138532) (lf 64327403610133) (lf 64327403610133)) (lf 3514795)) (node (node (lf 114908697043081) (lf 6420178589958019465240) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460773) (lf 1130517868833275972) (lf 134702859460773) (lf 134702859460773)) (lf 2056415) (lf 3457357)) (node (node (lf 963857191877664914) (lf 8265105201110486532124) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105565935485086) (lf 972852293282758664) (lf 105565935485086) (lf 105565935485086)) (lf 15369543845) (lf 3506557))) (node (node (node (lf 11074117765) (lf 954857684640038947) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7896161338824648720460) (lf 1368103) (lf 1368103)) (node (lf 5436432455) (lf 140748629475366) (lf 5436432455) (lf 5436432455)) (lf 16577781975)) (node (node (lf 95118293049477) (lf 7822122127965194256400) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 16845946950) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 9076734924254977064998) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 46730922074131) (lf 7527055291976643887128) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396146674166186006) (lf 138002668781648) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14967038111) (lf 3408215)) (node (node (lf 10330573011789929414664) (lf 954862087652933662) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 680003) (lf 82472901722126) (lf 680003) (lf 680003)) (lf 197919140266084) (lf 98965710725136))) (node (node (node (lf 13355835527) (lf 105565196410944) (lf 13355835527) (lf 13355835527)) (node (lf 3825524745) (lf 1130537656016338952) (lf 3825524745) (lf 3825524745)) (node (lf 5436448785) (lf 114362363281476) (lf 5436448785) (lf 5436448785)) (lf 2056435)) (node (node (lf 2080497671) (lf 7895981161854204739600) (lf 2080497671) (lf 2080497671)) (node (lf 1071952929991475342) (lf 17181139072) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 8781623064364780814404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391789)) (node (node (lf 99516339658901) (lf 8265105198911463276568) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 6789032397843495747592) (lf 417835) (lf 417835)) (lf 1153045214564942032) (lf 3440993)) (node (node (lf 972878684850651272) (lf 7822203208151649861676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630279) (lf 828740400520232974) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 783709902542848024))) (node (node (node (lf 1006739467) (lf 1008911876090232867) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 1130512367651176462) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 130856380121176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8657838145)) (node (node (lf 26939175854093) (lf 8265006115321614434320) (lf 26939175854093) (lf 26939175854093)) (node (lf 942131) (lf 138001863180336) (lf 942131) (lf 942131)) (lf 14564384921) (lf 3440961)) (node (node (lf 1677910023) (lf 810743600907665436) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150015983770) (lf 134149546344456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990891) (lf 3260781)) (node (node (lf 990878240020267148) (lf 8265105209906579554348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114362498449544) (lf 10066722838) (lf 114362498449544) (lf 114362498449544)) (lf 17181819116) (lf 864776894858919964))))) (node (node (node (node (node (lf 548869) (lf 963856087936163868) (lf 548869) (lf 548869)) (node (lf 157232243359766) (lf 1008905284255219758) (lf 157232243359766) (lf 157232243359766)) (node (lf 876619) (lf 118757322850326) (lf 876619) (lf 876619)) (lf 7986913395)) (node (node (lf 11476787339) (lf 954875284275494988) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 1130538755930636302) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 16509747304) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 44531361882121) (lf 8265096187314162008080) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 138003205521456) (lf 101716973740197) (lf 101716973740197)) (lf 14564368537) (lf 3195205)) (node (node (lf 47830836371463) (lf 864790094971142172) (lf 47830836371463) (lf 47830836371463)) (node (lf 499757) (lf 7969732104954111623176) (lf 499757) (lf 499757)) (lf 7852597349) (lf 3228021))) (node (node (node (lf 4630585349) (lf 963857187447529502) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 963882482523619404) (lf 1466531) (lf 1466531)) (node (lf 12249124496039062568972) (lf 118758262374436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16443547861)) (node (node (lf 95117487743115) (lf 7084234350616960499728) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 1130538756467507222) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 891802893152731172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149)) (node (node (lf 114358941237384) (lf 7895918115857467949080) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 1130534361507938372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056395) (lf 3457359)) (node (node (lf 13745439023113) (lf 7822194193255813709854) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865304112) (lf 114358605185036) (lf 1441222253865304112) (lf 1441222253865304112)) (lf 7047274567) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 1008913530458210348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95668720124038) (lf 9127026696) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449747471) (lf 852016) (lf 7449747471) (lf 7449747471)) (lf 16577667257)) (node (node (lf 7526974222789667537028) (lf 810734804009205776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328842871013457958) (lf 14496784472) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 65426781003799) (lf 1071957873766367280) (lf 65426781003799) (lf 65426781003799)) (lf 3522845)) (node (node (lf 46731190509573) (lf 918833290231250968) (lf 46731190509573) (lf 46731190509573)) (node (lf 532537) (lf 1130537661385048152) (lf 532537) (lf 532537)) (lf 193522637217872) (lf 3211609)) (node (node (lf 101715094462613) (lf 7896071241543333707806) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940565911115702338) (lf 101164599672846) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9224444023324234301610) (lf 954842291477438480))) (node (node (node (lf 1122313) (lf 123157382692899) (lf 1122313) (lf 1122313)) (node (lf 7046832165) (lf 972862741059141644) (lf 7046832165) (lf 7046832165)) (node (lf 1712333) (lf 140750642741316) (lf 1712333) (lf 1712333)) (lf 208915800096828)) (node (node (lf 96216999387271) (lf 7822203192758487072784) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 1130504672680280102) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 972891875701358672) (lf 1777753) (lf 1777753)) (lf 3457327)) (node (node (lf 99516339626117) (lf 7526983236581629083676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 8781289765007005958152) (lf 1548459) (lf 1548459)) (lf 942183) (lf 3162467)) (node (node (lf 1302683) (lf 954862088592457772) (lf 1302683) (lf 1302683)) (node (lf 14027382981) (lf 90169885884436) (lf 14027382981) (lf 14027382981)) (lf 7449960495) (lf 918817891968114712)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 8265006131814288850990) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15772246155) (lf 9445480645749396258838) (lf 15772246155) (lf 15772246155)) (lf 16443662547)) (node (node (lf 42332338626571) (lf 1008918473160097859) (lf 42332338626571) (lf 42332338626571)) (node (lf 1417261) (lf 1130517865612050452) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 135256305746036) (lf 64327403610195) (lf 64327403610195)) (lf 3293443)) (node (node (lf 10035389073414974177288) (lf 6420169582758764707864) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 138004682096688) (lf 134702322573461) (lf 134702322573461)) (lf 190221015138330) (lf 3211591)) (node (node (lf 87421443301511) (lf 7527136358968959959068) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559197) (lf 828737101985349640) (lf 12953559197) (lf 12953559197)) (lf 7315693637) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1008893184392585246) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1008923976355545174) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 140748495257636) (lf 130305886822541) (lf 130305886822541)) (lf 1103514964915290292)) (node (node (lf 112711552835723) (lf 8264825971336519286800) (lf 112711552835723) (lf 112711552835723)) (node (lf 846771849111306380) (lf 1269808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206597) (lf 91266444820518) (lf 134705007206597) (lf 134705007206597)) (lf 3408145)) (node (node (lf 10134659219) (lf 7084324427007554584600) (lf 10134659219) (lf 10134659219)) (node (lf 3825623063) (lf 1153059506470518852) (lf 3825623063) (lf 3825623063)) (lf 15101304989) (lf 3293523)) (node (node (lf 48929945346057) (lf 7084333437505344225310) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922748) (lf 140746884644876) (lf 140750441922748) (lf 140750441922748)) (lf 7986798663) (lf 107215269134371))) (node (node (node (lf 4765048839) (lf 878307492130979886) (lf 4765048839) (lf 4765048839)) (node (lf 3288653861) (lf 137997836484616) (lf 3288653861) (lf 3288653861)) (node (lf 1504262754050588742) (lf 17180917808) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 17248755897)) (node (node (lf 7527046286980976582788) (lf 7895918111459421437968) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 96218744414351) (lf 2056296) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 1153035862406725680) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3473695)) (node (node (lf 86321931657363) (lf 7527136356769936703512) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 138004682096744) (lf 106115288703129) (lf 106115288703129)) (lf 141302345490641) (lf 3440987)) (node (node (lf 119309428007061) (lf 8265060166213724373022) (lf 119309428007061) (lf 119309428007061)) (node (lf 15369609413) (lf 130851414065166) (lf 15369609413) (lf 15369609413)) (lf 7315693645) (lf 1008885487810928656))) (node (node (node (lf 9731907719) (lf 918841539252813888) (lf 9731907719) (lf 9731907719)) (node (lf 3825606665) (lf 1130534357749841932) (lf 3825606665) (lf 3825606665)) (node (lf 1843409) (lf 118761215164496) (lf 1843409) (lf 1843409)) (lf 25636634742)) (node (node (lf 711647915559436422) (lf 918833289694380048) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622097) (lf 1130522264866586662) (lf 35737416622097) (lf 35737416622097)) (lf 53332287332377) (lf 3522871)) (node (node (lf 6641530511650192507012) (lf 6420241642551826022428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 91268592222216) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 3309923)) (node (node (lf 10478020865789331144716) (lf 7822284272944942678060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564253833) (lf 114359142055956) (lf 14564253833) (lf 14564253833)) (lf 16040911023) (lf 1008895936929988632)))) (node (node (node (node (lf 1138823) (lf 98966650249246) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 7896161322331974303790) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928551710733) (lf 1153003976569258006) (lf 59928551710733) (lf 59928551710733)) (lf 9224480056519836713138)) (node (node (lf 24740957921293) (lf 1008922877850550356) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 10066550806) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135158293) (lf 7969741127546529169444) (lf 64327135158293) (lf 64327135158293)) (lf 3416479)) (node (node (lf 79724190736521) (lf 7895909108658213191704) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 1130517868027969592) (lf 101716973625493) (lf 101716973625493)) (lf 2056413) (lf 3375437)) (node (node (lf 118208171532423) (lf 7896125283639350624284) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 1152996279987863560) (lf 12953575599) (lf 12953575599)) (lf 15906676933) (lf 3391869))) (node (node (node (lf 11074084997) (lf 864785690750451747) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 7896161332227578953792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 118758396592166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974951)) (node (node (lf 95118293082253) (lf 810733704497561616) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 13154607172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 9445561719338782097446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 8264916047727113371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986372647) (lf 1130534361642156102) (lf 7986372647) (lf 7986372647)) (lf 1008927826794610844) (lf 3424597)) (node (node (lf 48932092846101) (lf 8264925058224903012382) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 7969930265536739541004) (lf 565315) (lf 565315)) (lf 16577781927) (lf 711647910458277904))) (node (node (node (lf 13355786375) (lf 1008901980485607470) (lf 13355786375) (lf 13355786375)) (node (lf 3825606695) (lf 137997836943368) (lf 3825606695) (lf 3825606695)) (node (lf 1504262753647902734) (lf 135252279214136) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 135256306548920)) (node (node (lf 2080514063) (lf 7084324422609508073488) (lf 2080514063) (lf 2080514063)) (node (lf 131404458745999) (lf 16510050422) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653068487) (lf 7969885260326791331908) (lf 135804653068487) (lf 135804653068487)) (lf 3326245)) (node (node (lf 117108525670547) (lf 7896125281440327368728) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532881048) (lf 1130534364192292972) (lf 105565532881048) (lf 105565532881048)) (lf 141302345441489) (lf 3318163)) (node (node (lf 972878684850667668) (lf 810743601981407276) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125908377247941) (lf 6789149494732342476814) (lf 125908377247941) (lf 125908377247941)) (lf 15906726093) (lf 711652308504789016))) (node (node (node (lf 10268778629) (lf 963875879145439267) (lf 10268778629) (lf 10268778629)) (node (lf 10920724719606016802824) (lf 85221681004558) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1728595) (lf 140751448047696) (lf 1728595) (lf 1728595)) (lf 1056865)) (node (node (lf 783713206178758790) (lf 7527136352371890192400) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477585) (lf 1130534359494672422) (lf 4362477585) (lf 4362477585)) (lf 14564384981) (lf 3350935)) (node (node (lf 1677910035) (lf 7822194192156302082076) (lf 1677910035) (lf 1677910035)) (node (lf 1400987) (lf 114358336749576) (lf 1400987) (lf 1400987)) (lf 1990887) (lf 3309929)) (node (node (lf 103914386137229) (lf 8265060173910305767468) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564335753) (lf 140747421515796) (lf 14564335753) (lf 14564335753)) (lf 17248936145) (lf 711654507528044572)))) (node (node (node (node (lf 1597579) (lf 918821190502998046) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 954868686199095360) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 11006246948) (lf 59928551661581) (lf 59928551661581)) (lf 1675403390463279188)) (node (node (lf 42334217805837) (lf 5829855753602429288464) (lf 42334217805837) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 1130511268676403222) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327135043605) (lf 891802890870849572) (lf 64327135043605) (lf 64327135043605)) (lf 3547567)) (node (node (lf 79724123619464) (lf 810734804546076696) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 972885282054144068) (lf 134702322458773) (lf 134702322458773)) (lf 1826971) (lf 3490125)) (node (node (lf 963853893275631750) (lf 6420241643651337650206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581121) (lf 1152996279988322312) (lf 1581121) (lf 1581121)) (lf 1099008066820014244) (lf 3539325))) (node (node (node (lf 13221601413) (lf 963864884029186092) (lf 13221601413) (lf 13221601413)) (node (lf 385063) (lf 8265105227498765598796) (lf 385063) (lf 385063)) (node (lf 7449747531) (lf 12348489776) (lf 7449747531) (lf 7449747531)) (lf 135805928259798)) (node (node (lf 112710479093893) (lf 7895909104260166680592) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060943) (lf 13959299099) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106587207) (lf 972868785957175334) (lf 48934106587207) (lf 48934106587207)) (lf 3391773)) (node (node (lf 46731190509587) (lf 7822203197156533583896) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396180759429398550) (lf 1130537660848177232) (lf 1396180759429398550) (lf 1396180759429398550)) (lf 1843297) (lf 3424599)) (node (node (lf 10330573028832560988180) (lf 963869286907691038) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 675618012652552206) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 864770297789153296))) (node (node (node (lf 11208417415) (lf 107215270084672) (lf 11208417415) (lf 11208417415)) (node (lf 7046897703) (lf 1130481581190922252) (lf 7046897703) (lf 7046897703)) (node (lf 6510223377) (lf 118760409858116) (lf 6510223377) (lf 6510223377)) (lf 2056427)) (node (node (lf 3154370575) (lf 8264916043329066860560) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176664260750) (lf 17181925504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 9445705851019532632132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457325)) (node (node (lf 117108525703317) (lf 6346391615862070296604) (lf 117108525703317) (lf 117108525703317)) (node (lf 417819) (lf 78074452492296) (lf 417819) (lf 417819)) (lf 1153045214564909264) (lf 3473761)) (node (node (lf 237595) (lf 7895990184446622285868) (lf 237595) (lf 237595)) (node (lf 12027736550504384708614) (lf 78072305287182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906480301) (lf 98966247596056))) (node (node (node (lf 2885804043) (lf 1008911880586788928) (lf 2885804043) (lf 2885804043)) (node (lf 3154485291) (lf 85221681463310) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 135254426697816) (lf 14430150867) (lf 14430150867)) (lf 2105569)) (node (node (lf 26939175854089) (lf 7822338300747308433424) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170899) (lf 108862053597232) (lf 12148170899) (lf 12148170899)) (lf 14564384921) (lf 3473729)) (node (node (lf 5838675991) (lf 7084333436405832597532) (lf 5838675991) (lf 5838675991)) (node (lf 4362575917) (lf 135249057988616) (lf 4362575917) (lf 4362575917)) (lf 1925315) (lf 3309933)) (node (node (lf 990895282651873428) (lf 864790096179101742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118760544960648) (lf 101165136543766) (lf 118760544960648) (lf 118760544960648)) (lf 15973843152) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p27031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15aa3a5c76b0ad5143e3aa850e8e631d3c287472f8ea2143a37ac74b0a1d1bce3a9850e8db71d34287447d8e6211f2351c72f08f90d8637a83608d171bcc1b042818db60a02040c6a301010036345800c8d0f1a1c006468f8d1e0032349c693001930860f28dd289e713cc610423b844208ea6cdc65d1b35033e0f380ce9a730e5c69c413783d204da30bc65d0c2d0a36112828c8493088c1244411878610420fdc1e503f507f60f281fc840707941014239844208e211ac221046908de1108236848f088c12343db877e0f6a2e3c65f0b8d0c16113830484670884119421183ce084210bc1e7042d083e0f3820e9be30e243324d6380be358a6a9c0631aa537be111819d01d2091a6f6c18b004536ee306863e857316242718dba85670acc1b382b89bd7015c1f24dbb805e36ea6f4c0550497088c2da824a9bcf1d6c2a1470b80aa358a271c4e30e1537962c385bc9bc701ec6f0c01101e1377e11185b704911d9e29a87669ac7088c6b14ddd8eb61cd63cc87349b770edc2c48dba9bb734ac1d043df87720f7a6ecc0631aa90f2e1db83ca87bf130c1ef44d7810a14a226ac4d709a9375e29884b49bab164424f861e8de30a6c2c7841f1b9d12ee3d186f106c106e611181b8896f12dc28984ba9ba714cc0fe4dd186e60b62189c31306120df26e7c5bf0ba915ee2bc857b0045135626a85288ed31e4c3b4856a9b9b088c12546918d221c2a013c3b7004e0f2a6b4c1c71ad1372e35f86ca9b930ee42d784c107bd371e3bb85bc8e271c4c271c4e30b79371628d84309b8716c431f8dc18afa17c2271c7570eed1386270851909c536fe27c8dbd88fe137a6ddc49b079513262d784c907bd1a863ab86a09a9700cc08b8da68657004c0078198864f0cac1b28326840f07843378d01040d308629585390ab106e60318d4a836b064429e84de83670e0c1c389e2834306845f581b518a506860d981b917e106760d08019033909a66dd8c21185209a462a4c2184da09d46104dbb96f62dcc1358b6c980f088401e823297cb2f945f88c530352301a5f2cdbb17d606c45f24dbb836e06ac5ff4db988de14246d94767803a02b43b34db7813635f42e982a31b6b1e6c36fc7830dbd08ee2ce823a86d3020c062421586d20d8c29d82149b6719fc2af4d179a2e0b226d8c09b133136be09781729b5b1a043024dab8d020ec26d4c56d0ade17c42ff4da7810603226d0c1571b4136961cb8d588ac3165c2ff455f8ac214442af4da3867e1e3e3d386ed8f1e1bb26d0c53319e1367e15882b9050a031a100c1e50401367604180c69b37120430b4d998eea1e163c987849b2f020c0774d95844a0a140114789872e0eaa3c0c7810f11364e11185b50b011cb63ab872c8f2f0a0c16c47378f1e1cda34bc7970d2e36463ad85449b1f0e041d243c9876e0f22386c7910e1936366c68d8f1872093c6144d8f84ce096c60e4d8d983e311c12a8c308c1f19743074d8b876e16241e4460f8c1e14a26c4c12f02e1361e2028422819f064429e82168197032c00880ce9aef35dc2a24d858a620f342194d8383c205e41034d8183c2037c1044d7f88ce18126bec3870ba6199a6bdc3831af3151c6bbc3a71aeb1d843b187008427079c1094d73899e35c634c86cc83e7077c2a2849d03e50ece11080370b360c6411c43b187660d8c1d84d6f8a8e350633886bb8f421d62257c78f0d75000600480011a8112a625484af0a5135b629884369ad718ac32b474987060e9a346c68d0e9213c26b4c12f033d35761df8221008a008a18ec30d063a0df23c5c283055d1ad63c986b48d231a443c546d78eae1c2a36ac7930da91a5634a86d6811707ac0454d4189e235041e546c99aba1b226b3c5e305bd35962288d158d361b3a393cd150e4d358e2db824a849b088c1264d61825e06626afc39503fd1c8e3918d5d8f461d626adc16902ae008a0b1c15302c6008a6acc28305bd07fe29981fe9aaf14c425943e587820f926aac3c10b720f926a3c1e51a8d354e11185b9049935461c783ae9a9f11fc25c46a98e121e343544d4583ca35126a6c7a30e451ade3c086b68ef71e343bd47078f261c1a6a5c5b904951cee3d1873a9a931afc3ad469b8d361c9a36ec7990db91d0e683875a8e7f1d8c3a146998d321cfa6a3c5351a8b0e3c1004d43871a34c26a0c7070f261d1a362c5350d8934fe14182da9a7b1a743ce4d3b811a17246984d39871a0eaa69bc34f19f90b8e1b982e29a6b02fc1004d33844a089c1be4d3185060ad2697cd1d074934b634d86b1022134ae37d86bf8f321afa694c0ed0429349e1e183c50a51349623c84ce9a4704e430c84b49a430a0c1c8837c9a3f077c0f94d1d9a0e1bea68dc3931a3305746784767840207f41c9817281eb05940ee40f381e6005c07a47038f5a0e8c34fc69f0e051a2634487670ad5345e68886709a2b1e0c3d44d13859234463d486e78f061b9a371c7a30dc5343e09780229a1b030415a4d0b83ce0852684c47f0969341e3cc87969a0b1be4681c7a30d9134063d586d18ec61b423d0c7a30f4133fe04682b499fb0e2c1d54cfb8ad61dcc3c8876699f30e9c67bc7a10f461be2362c1e501860e54100469d8d3a1b1267ac1df012e07d40888cf38d7e1e6435741ff83ca057c0ff4cf183ca07fa677c1df070207ca676c1e1040d33ae2e383770a51) (q (ReplayFast.packedGroup 6 0x16c57f8a77089a111458685f51605327e64f8a489e0f00f47834dd58f02187a348c6911ba93c260e2807a9e0f166415682368ab314242ac4c9f8af601547844b0983960cac6fc4af18a061002571cc9f07912b361c48666955734141d24aa98dbe1bfa0a5c14b15c609cc578414b84b20984584400d801a052a2bdcf070af62b345548aae8af72b34557825b0af637345554aa9806e099c5544f09955e2aac12d8acc9e0f3c1c56647cd8f9a13a43e44f07955e09cc524457d8afa1782782c22d055d15ee0f481eb0af51bc62ba85e08d53107c35446d78de21dfc36b83c88d1b13043468dc89e07027c0fa45db8bae176c2c04f018cfa34bc3334eff8cbe170c29440898a660224041852906d60802700c16d1c013bf623383d108053bee0ca819700453be60ef86da9def0a2416f4ef5877e0f0c2184ef385e63bc603481149a2f09fc06c8d169ddf14f40c882108e83114434d87409ddb14f40c882129a2f0ba42f58d169dd73b6c6a485449dd3117c773cedb1dcb35242a34ee38d661d92770c3e107f13b7e05f82029dbb148428d84de86b30824152c6c90a890a86152835905413b6e1c2809703e93b6604680d10249129623c84eb09493b560ae832685c30dfc1738ed485bb0b841b782dc9843057c6104eb387263aca72ace551af93b5e1728ed584fe0a8a769c1e1080a1bd424a84269da311e437a4ecf82be12ca766c19303b53b2e34f850e9d9314bc68d4ec78f4e19ba762c5eb059133de67b866e9d8702e40fe4ec18cfe156a75fc6791d0d344e2f58d130ce53af604681fa8eab09fc17487549d77053c75cc487026d3aae31c8eaa9d6f0e2c1a783ac9d6b016c1234eb382ba07ea758c1391cc53abe1cb8d369d5b1e3c3394eab831219cc754cd010415359e0688d669d4f0d441d64ea580be091a11ac59904693a8e36886e89d4302e46a34e9f8ba619a274ec1390945109620284249d37178c3384e998d1e1d3a74bc5dd0bb2160274ac07302513a4e30c8df09d231a0472144cf8e7e133a747c395016e07ec0a7815b00da365473940a78166029a72ec50b1cb9029e05380229d1b146c21b4e8b88ea04a2744cd1d0cc93a1e1d18e859a3a199a741c4b50a4210da740ce310841397633f8e5c9cff10142104e7d82ca12d2124c5b5049139d61ca8e749cf71e843384e79890604da73bc253195d39d62978e2e9ce702dc0fd82b5055e056c7374e71855e39be2cc82389cdb0e24735c5c90ccd39a60ae83249ccf0e3471e4e6588fe1372731c6190649398605b81fa9cbf1a0472b4e5d88ea157a72dc1650649396602d80229caf0d541d840f780a203da72ac79d0e3e1502729c5df01760ad2728c0df0415345668a84529c9f1b9c1634e39873638e2726c66f1a020822725c4051c8d39262f586709c8f19c439384529c8b05ac6784e4386a20ec2720c6f70f5538fe37987aa9c7b0e5c1d74e3b8c7219ba71ace35084538e6074876e9c6f03a416f4e358e3a1b0a39fc73f0f5538ce318866e9c631bdc3ce4e2f816e0802716c041046538ae11a82330ada003c1264e298a5e0802713c6b10d9d389645180df113d388e01b82369a1f01646874d29893e34a235bc05b0d6d38861c783aa9c3f00f411b4e1d8a7a342a70dc6110609386602f8dcc863f01042cd831f0471385e2ce804507b53856097831702e5384e18b82389c23102c2e347318e6e1cc2707c59b0471383628884de9c1715b411b4e09872234c2703c0bb086938160c681369c07126c1e54e018c5612da6ffc59d047137f61b782b49bf7167411b471187be130c346c68d0e2137e602981cb00f537de01b82329b6f057421dc3930a6a33c221ac4350a2a10ea6aac01d033d34d62ef85fe8d6f0b5435b4bc18b1236da1efc04d07bd1e4e3c98bc099571514651c6db0eb5326e14585808f2734d43c94c238a1a01ea3c9cc230f2601546aa4c9587320eba3c9cbc11a6a1e4a354c58f00fa00ac14d80a30d520f223c9cc250f26325402b8c9a8f2730943c98057088e32ac1f2825b0b66328a6fac5850e2537ce35f8cee9bdf0d9c1004dd38b0a16f26dbc4e30f2136663ba85bc9b170e5c1d64d878b660f9264dc44707ca16cc64d4cab888e0f942d98caa9af7056409b479180561e4269ac445184934a62c883ca994b0e3c6784c9d8732083a649c2ff026d1dae3b58ca51926096c64e4cf58a6233ae2598ca78a4210ca64fc72b0e11326629d82108f471dcc2de4799881a022a3c9cca7192a096c64f47918836362a3c6c65b0c1a19623c1cd990c3d1dc605280228edf14ec685476d8a5e07f23b5c76b1942095c64c476b84be09c464846b78b6a0932006c6b700191d8e02f8dee8ec319f46bd4757870a33d23aac3871b6d1d4e32f8cea89930ee4264475188b6361a104c1e1041108ae29a8d348433086411541f583be07d20f7c1df03dd07c60ef81f0878f0edc1e3420b83c2082a382c39b1a511bbe38286ee8da71c1436946c78e0a1b1a359c7050d651bce3b186f28e3f1d8c3b046f78ec61c7a349c6f70d251a8e3ab86a28d1f1d5c34746ab8eae1aaa38ec7830e391b663c186d88d631e0c35846db8f321b6a345c7990d151c663cc87188deb1e8c37a40818f460202375c7a30dd50a063c682808e571e3439546a78f261a9a343c7910d0d15ae3b8856a8e9f1dbc2b5474d8eda) (ReplayFast.packedGroup 6 0x6ea13cc41d0ccd09de13c82770b161a223d1c6350c6e1a2634487a2a02b39244a1501388fe35ca808cddf1aa6091c02f84e0a01f0364165500d87061724333879f20071a7c800c34907493e2617b8f891fc20a0c1c883830cf2400c62786fb1a0e3f647949001189630fc3278645188e311462685870b4a181c2de87750f0a187c24e866717d2172418b82b09f133e24804500b82fe18e41a050098cf2313a7c4cf891fc2193c322867520061be43d08d0301f2311480480691bd62dc411e8d8d062e08b45f48bfd9bf206ac5fe500992863d947b68e3b1252354c123895d032e1382741c5311d05401e01a8320a00b0bfc0978320a0070ea41d3838120030d2448c4fff870619927fec9ab1eca27827fdc36d1ebd3fe63158165064d3fde2ef82b297b311e40c48bd895533c2c55482e09feb3e945814ff39b963d025d0c0d717413fc61c08b029fc30d4c7f04fef807e12ca7f6c05100b207527a4cf490f593fae0dc84e09fd3064c1f184e0829b1be40a4cd031e81000e0a6800302913f9e11486191da93f8633c8fe09fcb34046764fe38a26148421c40cf8736033a7f0c38305ee0e9c37d8d071e520e0c17b83a70df21e847e5866e9fbf1afc17a86fb074d3f761138f829a330e441cd8eb31a3202ac05e85110a2e1c147de80229acf19c46b382089fb734f474f4fd99a0e1afc74f8667011a17247044e8d8a223a327ebc79d0d3a2c0a7eac65f050e0df27e9c4591fa3178c2ff4fcf8f2a1e7c73e8f489f9b18c432b4fcb8c623e126f6c18f1bd93dfe0618f7e9f933e9468f4bd7847e2f5a7e3c22f0c520c9a696cd2d0d9d3f164d58edb12d93f0e4f08edb130939e60c58e789f8334146764d6d811a35b27dfcdb7146929ce06b8a729f7b07a417f8d209f770e247db8d1e9f7313f40ed4f938c52195a76fc0ed1f2530261168161064d30166018c05088630223abcd7d0bcf38c47a545ad8a6a28d2040c1671dbd009606c827f05d20e1c0ef80970eae3b6c35e86c30dc612ec35886df058a0b2417d82fd021a0a8c14f85ad0482179c21f85d1004a020474c4fb79a7a37c27dac4670bbe17ea7d9cf5f1d653ec62338d349f5f08b46ce4fad8c0e1a427afcd0b01063d7a7d5c3910bba08bc15b4fa99d621b2a7d3c15502ce008a7d2cd2b074d3e8e1e684349f4334141044f4b8ba63d2a7cfcefb04253e763a486f91a0636027cdc08d1d3d3e6611f83471959326e1e78cb086ef0dcc1b3837719353e5e4ae818912513e561b9836706453e4e07580229f2305440114f8f8602185a348c6911a513e3619183251f17010411b4f89868e30fa7c3c349126d3e1628686569f070bfc0114f358722348469983010b011bde281865a8dc314c41e68f3509611096174827f070e174c04d8f270dc21bdc2124f81870e3b6c69e86669eff14d41014f7d8df61afc76d4f7b811a080a7aac1651ea9132629a8393099208ac67887050ece05540114f7985b63dd416f428d881610341464c9b9a66326c1be4f7785de0bd44f04f7580b637327b9c20119e200ec6d34f7185ea3cfa7b7ca0f05da2f145078eb51edb08fc1768c309ed7041c5d14f6986020df27b3c3bf07820fe27b2c0d5041118b61e9862d0b3d3cae79583289ec708bc1594f619556360a7afc2131a1601640784f5d807e0f6a6f5cb711eb630c2658c4031bd60fe25cacb9519623d6e02a82469eb30f342184f57845a0aca7aac3cd0a0a12da7a9c30706f93d460b582029e9f0bbc3a44f138a663c4a7a6c50d0cb13d2e04d842588ba1092793c5d31e4d3cb62818f2c9e931a7c1d24f479be204e430c84b69d9f14147674f45872a030c15a4f4381a2342a7a0c0d704113cfe1c18d7d0f3e1a7c1d34f3d8dbe0b8279dc6d316c13ce61c984c89e6f06246764f358a4210c2799c165096d3cc61a48c3e9e5f0f3c2cf4f2d879a12da795c373056d3ca630c86649e4f026c151463f8ada18fa792c6f70dc13c8e30c86689e430e4c6784f1f88ba045278ec391045e0a0c1584f1b81363bca780c5ed0bde1602747cbdf1d1d02260f280889cd30e0c780476780221d9a6b9c5331ae5380e2d18dd28d53116c21240fd81fa1aa2351c3931cd100be0178e0288fb0ef435141e3877a11f2040c1e301010a0610e82809e070e147814b4d8a0e2d3274fc38903e934a60178d289c8b0e1c74f4e2f872a38ba264c5331c89013602684c884570794115470583ce1c12187c38f03fd04c618781309bf701146fd423b808a08ea78ccd030f423c5278bc3991dd93c563378ced0c6205d426f4f1399e208040418d5a9e2305a41014eb187121afc6838d1f1d6237c2787c1431e1b0e2468f4f0b86fe0bd41d04e7d9a061e846768e59866a19ba70dc67b0a8935ce0b58c9f8c5612d25efc0b71d6529a605c8c2094cf29a4533852897b335cc676400d80fa00a40064bd582f633b25b2c54516c71aec3374b61880a143a5a6c5110a322cee3158e7c96630b6c16f80831cb12c3629a8200960702640fa436185ce09fc1d08361065a0b12397c35b0e5d1d0623c8741099904c60988e1a95ff014c09781c5033d2b465688aff04e609845ea4aff97be09645ec4ad196c22d8c12d8b6494ff13ec32c4a7780a215ea0a5cad1193e052c2bd8063193e15ec0a5805b14ee09cc53f8b31089a11145a685f5167529de64f814b0af6))) (q (q (ReplayFast.packedGroup 6 0xeb40128995130a052c4bd856b8cf2345a1d6c025071626140a5897b0ad60e6473b83ac8ad700944c2814b12f609fc174896d1eca1b3c3738ec4804b00947e1814b1eee0e042b54fc382963ddc1c08fc31d331afc37d82438cf20e9a120c24304823a62684c4f71a113f96028807a9f6f14f410b487d869601a40dd4025829636ac50789f3110221f40124d1d9a3a37c27a8c27f1d8b03647624f4d8732342a793c531086139de33a8d169b6b0e1c7228db51e4d33f61cc8cfc9bd71a743d54d399f6e3b6a657c3991a6d09ae1358cae99e7025c679432f865e12ea650c5230a2e12ca619c25d16e630cc1308c54992307740e984ff0345300617682f313c12ffe69583a497b325544ca814314712e4e50780d91edd2d9e5b38ca11cee2e4a5b3cb6704c209b46484bc387022e6e0a18d1e972f014402a82d8861b0dcc18682b097130bdc1768a0e97070e44183904696cf2e0c12a8b8894e70f6c70b803f055d292e1c8822d202511de1c8822d20450eae00a802102e109de1cc83ac83e302640f8414b82960eac1cb827707362724525895502f211dc1a280691b061b3425781c103761b2c35f80f907222ff453989950d8a3ce48208a3907b6126c6008df916e929ce74f8b31011a28d42ef8d3094970d4c23bc14b07560e5c13b839b13920db407c847712aa01a40bc834b17fe401c5b94477875609dc0a583970736272423b8ff3149511de13b814b07560e5c539839b08ee26544e4836d07220c9430c8f511c12023474f86bd1a0633b40ba818916ce28ea23bc14b07560e5c13b839b0d8a28d41b686a302ba409c53982d3037227240f0887f11060dbc7a084050d961b6c23b862b147211e451d84ff16ce017c6b1818d09b6008c5c2c51b0156022a5b3c4ff037207643858b9e94e709dc0a583ab072e0e6c4e480f914e6034416b82090d961afc5258a4900a23ec451a8b31132a365c7594b3187122c0a539c0d7178a2f0c12b8bc6875709dc74883ab14e62b5650782491d6a3d6c80d806916cd29ce1d582771d2237aa525c13902ba3c344ca4a498a1a07721d5c2771d2240ca16ac4850c76188c7c7414b972e09dc0a5887f11060eac52589c905aa2e5c13b8a7302960eac14180f905be016c1a989551a7201a45244a4b84ee2e5c43f88830756079c80c8b9704ee0eac14182df0296016c539828303ce03e41a989551a7201a45254a73972e09dc56a89c9029621fc44183ab16620b5616a8a7320312cc60a583ab04ee2e5c0dc8ad513920a0c16f8f7900b616dc5c28b310cea196427384ff0a0e28ec51c863917b12cc64e4828305be034410486d10f561b2c683887f11063f6471d8995166228ea5c2c0f912aa34e48184b3185062e7c27f818d0cae186433185c91c1202f45984ad583ce2e5c13b814b10fe220c1d58283203206e47bc82df0b6e09145c28ad50cea3d325c2c87f11060a0c07c89551a7201a41a58a5117362e3c7de8267170a3b7a56ac87f110634644ca90350f4238ec51d8191173d052e13b8b9707563f944e48d3f10fe220c80a8bfd20323c040a586230cc22b5280dc35312a93f9613b8b97110621fc1d58d3f03ce4062690cfe50ce129265248a4b96e2292c5bd8d2104ce0c1c5b64d39872240dc80d4b85845a2e125cfc4ff09c12e5e1a88d38971b2e345cb825b173d3f661c48fd8a0373c1403d4d399a720eae13b83ab06a2412c80d9044a097283c4e480d51edd411613b9045206540a60469028a093340c6c1504785520df2822c3510755410e10980591a1541061c88167017a07ea81fc07b206e00d40fd503d8f2a40ee3d08e3aa07314641095037806601ea528c27514a209c452b4275949e2bec13a8b0aa06b0e241c886bd0f2a347c74f8f290cce04e404683250b920dcc15a43ab84ee40d41c883ab1bd7283c1768c3f047a37ac13a8c46a06b0e441d590339eda283a3c7c78f201540c6034834b16e540be195805300f533ce74f8cf3021940b671d81891fc90976816825f04ba2dea816cc3904ea2dba815c30b06f9378e0288de2a00f0e44029900700f53f5e09c81d89ea30e242e485df0cd23f5c51a4d118bd63d446888672a0531a7474f4b678bd603645b35007845a401a813c391045a059c190502580a6067a1a0c6ed0681408e01982aea02b0a0c16c8d3f01a2178c80a82088d731cd435c502187320eaa80fc2df1bd20b6280ec0551b9940665fe85ed0bde4064780501b848e3ad402f820ea033197479a5017806a0c9a80acd010ce13e2624e86649e3f01a411f8b971eb632ca78ec4e7038539ae1cd8d2097fb177478e427785ee0d1c33c80f91fc23e2413b838305060e441d486f90df61bfc3d08d070d623c7c0348c3f189e2dc473583170c9e08b45f48bfd1889404e05e82ae9e3f0a0c1c88e3b12ba39ac117822d1e3e019c27d90130cce17247048f45011a0f6c20183ff08b206e4088900f81a23a6c16e4f1f87220a0c7358c3f062e3dfc4ac86670b9238240468f1e9cd739ac1584d2589d634927a8c5eb201d1b660ba82128d2b0e0c2b5458b8a663d422b5c679074e0cee37c827b8f42392213bc2f707063e247f0834707421be437d86ff0dfa1e8468386d9095e19e480a8069051e392442a88571c76286c27d90131432199c332858d0c3619bc33886370bca15ac13b87a30d2a0cec13d8219028a) (ReplayFast.packedGroup 6 0x28ea07dc35306d102564fd814b13e63f8449b838303760da41a2901b1fe60e9437c86fb0dfe1bf43d086bf1a0e1ac42579019058a38ec04a822713fa25ec7948b9301f527ee1a88368905b0e6c41645e78bc6409a1b4c36913f6052c80c8f7a894b2f64679899486d327ec7f0802503760e6c0a583691a36144468584a5072608aa252c87f11060bfc2f38edf0c3212921b4cfe10296406401281bb07363bb451d863913e603e44ca82a1012e3b6c3d086c30ce61ac438e82271e96019c51a8ba308ce0da401f887d8a1a100a416d03f01da014c10745ad94fe00dc19042a1870e1af437c8edb04862652115c15d1c3e3aca0ddc2a1068a40c46898e310296406474483871e720e4c0f280250b5a20c441689c9125219e412180691e7e1be437d86ff0dfa273c3d08d070d6212bc11585350ece38ec3338665040233c44ea85c90c32023409c8155062e0b5477981bb0386008c22c817509ce0f8c79784e11e0219142fd45ad868a16b40a68f0a8b5b3ce44aa8bd9147205e46c186cb0d9a341c257887d038204e424e8f211c8a16b2744c14b13e626ac1c1814d074138c61a982a09a2740c4689814b2032052c74483871c62272474c8fc49efb0e1c4aa89191efa090a744ce891355344e7f08d13139140c61a882a09c6338c47a04d139a262652718c6cb1a061afc37c8edb123226541a48f0a885310a47188d7c9a27052c68989f2a04f119c2ff4e8993e63a2449b901b07063d827f3cd051b050a860a589fb20320a847bdcc3f1a6f0d1c1a5895493f70094421c38b0f110a864218d371fc227246db8fe1146a052c4f9815d203227ec0ba8ced0d961b7468382a11fce391269bc84307261e2401249fb8a1a075a421c14b108634dc012814b072e210e7f089f31392344c4ca43378a32085a113c115088e043209ec3e10801034e2238670812b00940a58847108624dc7f985e90bca38ec33789fd0c6a02544fb85350102089c7bd87211df502560a58841108a0e4c22e86670cca0454089858d011a025403e80d30e9e162c3478337027a27ea390c289015a1e62359c09b1e96117439086b31de5408e33c89549ef70e4c0688edf021a05547bd4227873614f410b80ed01d60204113802302aa3ae280dc67913e5406617b82f313e540560bf817913a9389e713820aa00f13d423f8f31879a355a113c2ff06ea089c20980811e623b7a2f3c2ff044e27cc4418edf010228d42f38e449fe727cc7448fc3870619e47c3cf490ce13dbe33c8882844b089411182da9edb0e4c2c5816b1c3d29fe1908a7f046d3da628684009ebf18e43394f1f88fe13d46d8c531079a12c2689cff31db531263d08e9b03c2340c3d082090672034425d827d05bd307e22c85fe98031e1402f82d897270e2468f8f0f027227ec5b6c5311a110ce6337833919d92b5632e8f68955300ec01e83268f0b1e1416f436986d2031400b82891dee1e1612582d8862b2dec5b7825516d9044600780f081f736c44bd809913ed00960a5802518022b541c583150622307c6258111174603ec627864f0c8a31146268c470b4a181c3c2826d16e103ee07d8aa895ab401c56a8fc28f0b311c2c38f5b0b7a1dd43c2861f093a2fa418b8d8c95ab052c6008111200e2e8c5c986751a263c7c04b80fb029600946008aa9062e07ec33c899481f703ec33c8f6e885b01a448c4111811a04442168c49004a3f0c689867915aa3db2624c51101f20e647af442d9f0e401c7e1814b004a30042168f21062e2aa433c8bd980d22552554cb711eb63632216c14b0cea344c78f802501f2300404683450196404c5b88bd9189631242e4842d1552310c0808f6e989319846244bd98c560c6c5f4867917b1404e81b8033002e0312689c679141d0b1603489368223052c6009007172604446898a0f13e6272413f83870589044633c8675141e27cc4e48f6501aa04425c9cfe11725401e1a880249b63025c6d840818a6a0e4c0404fc39f86052c0128d17075a0d144f983831ffb0cec1d04f1f875a27cc49b86791e3d3f0e0a58025075a0d144f08a0f0cf20e1c79f83a9142a1be437d87a11a0e199c2e484671d3617fa7dfc5c91afd3e1e1a980249eef121c2944e899f0e27ca0dec335037939de1bf83a69b6b12bc0df4025804a36d473b8e88911b223444880229e630794693853511213b1631585331f85387e53f8e1f06413a266da814b004a19d434083ad0dca27ca6dac14b004a1a041d68a0f1fc23cc44a1433781a603ec347817703750b160f080d51eca393436586cf0d161b9c19b82c49a273ff41bf83a70df2340c68b89b71b06250a53fc3210b360c922b5c63109c900960128f7702960ec41d686950ad51b9619d87488ad7052c1d883ad13e609fc06c8d130c62194a252c39302ce0c9c01e81fa804b3ddc012814b07620eb474486191f7e186413f8db50ad63ce430c839312aa28d451c853501b233c409c8ec51a261b943188735094a29fc51d4e898c3227cc300c67905930e0c7448748822309fc1d686cb0d9e1b7435886e702220b2422c85e30c0217241c382a29eef052c1d883ad2012283a1d6cf77075a283a7fec9f30706090c6828ffc9f7f00940a58fe1141e27cc1d6827f1b6a3efa7e1c16b1a113e3619185991f190a8604d85d305413ade351836d1d6d0a36146837c875b0bbc17489f2804b)) (q (ReplayFast.packedGroup 6 0x2b8e20c858f15c6118a85ec71307bd42ee33d866e9b171a041a88d8a994f0e3c0fd4c1d8a62329c25c426d862a09b41308c1ca173386c6ba83a49aaf050c6ab8b9aa16f0e3440550b581ae117c82b50b38df61c042c9c6bf1a0e1c7c10cc1f31be100b60168593043142c605c84348daf107c01586d6a15f13a42a250ad8d3a33ba855ccf720e542a629584b0a14f148428a84b0a14b08fc61e50a38a6212c27cfcddd0a853b3e1cc8f9e9d6f05e41524dcb9e1a372c6764e798706151c3ac875b0eca1e84683869f0cde19941d286310c320d1432b4767869e3ada374c5331d9d12260f2876684ef0e3c13b415382a639e2181c30309110d8637483609ce70e5473950a187263e9c7ee8328a1270e048494d419a8215125dcc3c104462ee284fc3870cc942761c281f4a13737ac67750999f9e35f284bcd7d12e53fe61a98ff8a12b005c00780cca1272ffc0fa50919b9633ba702c1511c0934f669e8d7c9d630bac3a44cff9d623a7c1b98cfea11f35f446b508da05a2832845c39d06f942263ad85468d931b242a34d638b721602654c6bd0d7e340c3ad82090206151a5afc42f195104066b184da81ff040407f8b5f02162f2a2cfc629045e167a843c3811af1421629085150969420e5b18546a10305740ee40c9803a004c0644faf87220ac47d782b4a0ff1414200507d96ce0c445858a4f14a30984572427594a209d2554caa91b39162e1c9858a9af7120c6bd507b96e2311c1308c308c4b0c04312507981822e6421a4a5194a209bc1398b18a0ef3e9c6785075872208b4604830d064141561c081f49b37415417b8d9aa0e70e0c1215071914e13bc47c4e05890e38125dcc5b90bb50a6614c8297177141be6be88c29e573cac4a884ed146d3cae27784e912a52e660228f2a96bb2d745c7810917310c361c8830c9ed7227c27788cc96b72d6c7b5457d8ae215f2836c64b06510c8e1c98fdd064a0c8c1108fa6a0d714d4218506987060e92833c8c311623c0c46550658132257a831c5c90bfd0da61b480cca0c3268c78189649f2326a42e989cc816b02d40114d7b85fe35ea7aec5991c45381617f8e048de315b43784f539bf612e207fc10101fe040c5bb4d9b91860bc482a46258c4a366a65fc03b1f2132a62cb8f5c992f0bfc1944b9d83120a92364c6c919d904065e2810118850a961528cec9717026c04b896686230c447a94b87973a2e1c12a826d17152e1e5c38261192d2e766548b9d04a632fa795c391007e010c795505da0b241725adcb5b174e04145bb4b5b8212042c5ad505f86e60d9c1944f6b98863dac5b8505184ce3092826c19109fa13727c1d051209934ce6998f8306f941764d189af05d22322826d04d13b20bcc471505185ee414202cc05900a2076282dd05d05ee416a82ec8c505d6232282dc2ed135d2c3605c8b0ca0b341644cf82ef1185416617382f51189415e2a386c9041141564d182f311911d563aa89a2a0a7144c09b505185d60bc4469504f870e27626aac0171aa9413617682e511ad412e2998e2e885b1884216504785ca411a737c2b5008239ba823c27f058d41166fd8235180e10d278ec3890d7e341c74f8667011a3c7281acc071c5a07ea80ac53304013e5e80a8f96a06702f40ad81fa8223004408850318022003c0775027894a4092811c03700f5184e30983049e5f0364797501b848e3d6c02f81d2a033077c0f0896c9feb16543174fa38a6a056c7d147038e0638ea72dc62b1cb53fce0c9805103b53e7e29e8f9e9eff0e547bf4b93871a0e5c5c94cb384c232ca788c533072a02f47884fe18a7a36f2161c2c319653f1602082ae9f4702fc0fe4eff86fe27aa3a9ceff0ea53df61c186669ef718c43284f518c7618f474b4c95871e32527a2c5df1e893cbe2f58e889b8315dc6e04f29803a00640784f1d8b920aca756c80b0df5185630a848706091226244861686873ab41a14ba5974a31440848c3e9b7719646dd865a9acf340c3d08d669e1717247914e9987023fd26dacd1f1be204e46da4e89880a11742294e318732383e1c683ae9b6b18646844da38b9217f26abcdb50d811b8e35e86e31ea1344e31c8da31c7533ce0338f1c97b30abc2cc803704712e4e141880b0f4a1b2c6b349fb88ce3e8a43fcf310a423612405c3890d7e341c74f8d3b0ccd1fbe0228dfe8d67014407844c9868e288a252c013003201ea216c6270b010f4615a82b1007a383a1b4c03d00760c82162c51b1a1504060808b708543362453f4227864a010419141bb85be0b6c02d8d968297005c00780c881f739f435e409587b205b46ab4025812a089c07d80690376009407c8393105a052c4fd901916e102561508227029627ec1b4901901f602541c383450376079c01287f30fde408c79f83a512b21be426487a10a7a38ec4ae42a181f200940dd8227072603ec1b4882d1e7202544fd81e7110621fc4aa8bd914721acc51a84c90a7a28ec31c84eb16fe191c5bc4227829627ec80c80fb012a00940dd839b1efa0b140a589fb06d2406407d8095070e0d1401281bb073619e412182a11e7e1bec37f86fd0f421afc35884af1db638ec405880f085a26644ce853d05aa19c46858213044e034407581751df6023408981c108b2139c1e884351dc2176a162cbd9132a129415080971db603443d086c31a161ac429e82271ebe) (ReplayFast.packedGroup 6 0x2ccc580825b15d50dd62b280011bf617241bc836b056a0dd486185b5088a160a2b2c0011bf617241bc836b056a16142b2837580021fbc02283bf06ea148c11085668b0b16242c28b368b130fac00045858b9200046fd837906d60ad400083eb0fde01141df83750a4608842238a7d0acf014408b80831b2e01ec6ae8ded197e04da2b2c44515090f962218a5a87bf35ac3f743c78b920f1c22c80012186009c033845908010f2670984b486f7019c1bc837b06e209d4139907c878f000486182db0b6216d42e485031c2e35fc3278ab2863f2bc470b42db88b2418a0e7c443169d009e2d985fe8003000422c802700ce0f1c0e785b900c60f9427d8402839f009c1ef8dd4804f0f1c1108565004e073c52c85991ac6193212bc25b1499073e0e78ad30782197c32e82210b32358c2c085b3161e096c57b41cf8442095c59285991ac6073a12bc5a3000216242de87750e0e1e4402b803707821164869822104ae3c1c2cc8d630791095e1b5851714da0c7c2238a82804f15941e0800108b2434c32f83790cba0dc428b852304422d2c5918a571e0e16645358d630b022c2c20d8af30b6604245a782db057a23941f783e100f2095c5a18a13127a2c642758027096228422b2c567159e2ae40dc8001083216142e483c108b2434c32f865d0a2e148c11085ff0b6616042cd866b15ca2be41f78aef0962430424c81cd0e1215943bd86050d0217541788a308cd716a412d8b11039a0fbc58341cd839a43022b3c56714ad1936526825b149d0c7e08b80831b3a01ec011814f19e1073638387751ba500060008ac3063e19340e68b328c9b0c7c0008b33063e2c2c12c81b915e516460298f088acf293c0dc811a87bf09cc528431f87be2ac2013c65d0b360c7c01343df95860f1c1f683c704e6096c0dc8a4c878f000455e41d184e62c020e6c3ed14ad046e12d8aac804f193401340058b1234a434887070ace3662000c001078e001459e811b167e07342cc8b0504e609c412d8a55162e2bb43858e1316823eb454741cd800217fc0028001078e2cf42c485a7160a09cc12d8a5515da1c2c2da8b411c321c4c550411b960a09cc1388a5507662c5a002c3c70236106420d8005039a2d2a002c3df078e046c20d859103a23c1c00241d187be0f1c08d841b0cd5046e1ef811b03a23c1c53584450b22297a0e8c11b07be00041ee868d161629ac2228a810d6e2bcc12c825714ae074458c468d87be046c335c591088a169c541858314f216d41398a410e1638645438a711bea01322c8c00107ba1adc1e4859115ca09cc1388a4d03a22b9a2c8c00107ba098412d825f149e2bec0e8c051022e074481143c994ca096c531411b878e046c2718b0a8237046c1e383df0002181422283dd09c62a0435b8af307f2095c3278b1882370f1c222802b07be17cc2718b0b16aa042408d8a810d6e2bca08dc3c704b2095c52b8b190766046c1e487090e5619dc2314583950229e412d8a7487bf0f1c22183df16ae3c1c5378b4f09c7169c5e043df8b9200042ff43c7878e2c8a0e8c1d107f10f1e0008b1d088611145938a7b0d6e073a0e6cf0714d5046e2c4859116a100be2e58cfa800b111452f4001800a139c1ee800107fd009e18c8ca10c5d0006000831f07662b3c0178027151609c4544402f80020ecc8634027800a2b3c2d382b880032b3c00284e70a46145c258803706f20dc42d390bf00022ca401383df154a00bc08d8af904b62c42017c0010399009e3878707005e2a5401381cd839a2c6a013ce13062e009c2cc90d11c59000685f85a7000a42f400083c707970f2c573827115c90f2e12f825b15f50f1e1e38a9b04b62a721e3c03708e637e20e7cae904b62bf2000c0050b4e01543858001039e126424e8b2d151a0cd480e8b150ada384a0e7c037078e1c42000c005217e1c2c02a803706f20dc40e7811b154e2a7c24c8001078f0694239807a80031304000868c823701546fc811b0f0a3d6a0e7c00509ce1c2c32b400595920fdc0028274839b09c45884005800a2b6432383dd1686169c5908b430b12145c291847307fe0ecc2588b47004e0f1c5484027806e0c5c0e684a502e500161ee90d5000a2d0c55183fe800b43542d783b90c9a0fdc1e5802714ae29742c485bd0eea1dcc383870d1a5201345218a451c26073c70a848b0009009e86a83cb0b5e138c70981cf0b062b3c2de87750ee61c1c3868027009a122c70a8a9889c743541e5864d09c62d447d68a928cc3004c007819e89c719342d785890b7a1dd4383827309c634a458844e384e62a221e5c64d1652193c5978661164a17d43358b26878f138c69440058ada166470c800514ba098457c40058b12181c2de87750e0e432c1e583c7000a2962389c7130099435656483f704e9431e5918b1504e22bf2551c037164216242d785170a460ecc2588b470b7a1dd43b987070e1a34a40268a9115460c5c8634e138082384a868c37906d64342869c5270a2e10cc7838430a1a3047415a4a8588862a12867c2210b3a358c6eacaf304b22c2a3bec77d0c0e37526b1c65f0cba0f046b150cd8bd62832002c5cb000a1da270ac0411c29432e2c48026a15719e485550c98c7a136a559caad15660ccc56c50c7838a36ba862c5b10be1430e32f865d04420efc2ce8580a183163424c8419078d42fe2c485871651)))) (q (q (q (ReplayFast.packedGroup 6 0xefc202802f091a07e400f854317e2317c56284950eb1007e3e0854f11060f0400d83bf078a007c27784e9009e1f9443d904d09b62074077864101ae19dc5e9402f8a9e220c1ef87ff0a6621d428883c1078a00bc27784e90fca21ec82684dd09b620740ba86310cee081a017c3df0ffe14cc29a886f0a9e220c20288750f5e150c3ad87190e6a341c01783b5083e19dc33143b587820ed41df8cdb0842128466b85a70b9e172c23d8688805f153c44183df0ffe150c3ad87190eb214d443784050a6621d43d783c1076a0efc30e861b0aa6336c2108cd70b4e00bc2de455389262b1437a448d877e29841e0848d00ce0ffa246c3df0ffe14d443784050a9e220c230853310ea154c08786ad0d5e1ac437a87190ebe108c24685428aa7144406880d901ae213c1f8881c87bf153c441867707bd153e33f846f0abd1536317865a8a570e6470e4501872e1e5a24dc39b1dd911c62888cf088cb0f041df850d00f20ffa1f8c39b1a150f962218c8c878f34f478143ab843a087c345437b8716362a018c03106f60f7c1f883e5112e0f1c2a883ab08ca225c0f683c1004200541df83fb00f21fcc0b8814317f50eae1f883df07ca00c40f6846508e22fbc28683aa88e3225c0a1850d0fe511961ef852b07cb00c423283e515822b0c2a68c7688cb11941e083bf08e20fe2232c46507e20dec01881ed002a007c063849b0a020f1c2a7450198de1554640449b802a07b400f8465018e0dec018855309360f1c36585010aae1f145648ac71a4e14ec7a088208aaf0dec0ef841f082a2b343ca879d0d3a3c3424ac4950de9154e00a81ed003e119406383f10062153e44387c9013211bc5d3450187860f145338bb70a9e2eea1f8c5530a020fc22a9c3df0aa2140c260c3c1077e11cc1fc43df8062151c26083df077e1d6c35f8d071d3e2b3404685c908ce10d2260c37b09821d6c35f8d071d3e107c56644c18062151a1efc0310a8e0dec1df875b09361304443437b8aa600c41bd83890042006c00a83bf003e155c1ef84c10eb6151c239888d0fa6101458180991c690f7e2ab83df0aa600c41bd8389112e221c2a3875b08e61afc58187c88aaf119c2a943df8aa6119c245855b00620dec0f681df077e14dc2ab85470eb21d6c35f8d071e1a3a7c6f88acd092e127437a841707be2c8458f8d268ab7154c01881df07860efc28885570a8e1d643ad86bf1a0e3c3474f8df1159a02342e484390ab6125c24e86f5082e0f7c1e083bf19be335c22485f719b9156e1e183bf006214442ab85470eb6341c56685c90d7e3a7c04684390982154c443809908e61f222abc55300620dec295c4730aa11306281852a86f713041bd83bf0a9e155455c8ab71a4d154e01884c1877e3172232c4650aad00c61c484c10062156c27384fb0a121434281889b0fe6225c23c85648a9b154c2a68d268acb2e6c0a186c10e6e128a2adc4c109ce156c2a58d908ab713042738d9108b20efc35f8e9f011a341c56685c9086a13041ef856688330e2c1d743df9e1e14343f440318982106422c80310ab60f7c2b2875b1a0e2b341df86bf1d3e02342e484350acf140c443456589ce15122adc4c108b214042ab888687bf225c448853107bd00c620c84c109ce11641c481ed0ae6008400a83bf0916126c3ad855b0a1a15140b888910aa21fcc07c8b9b02861b1c3cf8acd0b92381c5718031046e2f9a2adc5090981155e29683de8aa31f4c012886a8a970e2435f8d0704f23a7a295c6bf1a0e3d1c78644c188b23d9a20dc7b908c2208220cc41b08320f2224dc6bf1a0e3c3424f8df087e30efc1e2852b07e212cc1fac61902723eea1f8c3bf078a42a21f2c55715ba155c2a5855115be349a1efc3c3077e3bd421985c9079702341e4cfdb15990f1e24c849b1f750dee1df8c6686eb148479342b98b4a0ae2199c11d206d0c7e0e5902484cb309c622826516f109d61c78e3c83a314ec2ad41cf839e300c2628c6c839f130c2608c0a809f013c5f6849917e9013e24e849b18c5009e63c8c4504e2314a000c02700021fbc027862b03a1013e000804f039e167470985170a4612d40e8c4671c2d073e00083f304e9013e0278027804e2b0a027c3f10001009e00081d107ea073c00090c3009e009c2db83ca804f013c01383df0001095e1c48d2f1599013e01381d10002167428b852307660f22013c0011bf616741df865f0cba385c0138d931f61009e0008e171bf63ec40008e1703a20fd40138dfb009e177c5a2404f800207441f590c30b62385c0e780270b4237ec02783b304ae2bec57283331625095e12d827115cd013e02785df16b1013e2c385bd0bbe1dcc59a8af519161c340278dc8839f074401380010b3a37ec28b852307ea2d2c0e783b31c2612d42ef8e16839f074400085891666430c2ce83bf0cbe197458c825715e6364c0e742578666110c5a985b1169d0746000831f04ae0dd412b831f03a200043f78257044216746b1837a84af000418f859d0442294c6b18a4f04ae295a1bad0cf16650c7e1ee8459080209d422c865f00020efc32e859d063e364c3278602863f00041ba83dd004e11646fd8b4b0bbe0c7a1bac0010fde0dec326402788b2000486185c9078e0dd40138a53078e0dd452b8a4f04ae0f1c1ba80010b3a0efc32f865d1b260f921bac001218616242b285b506ea) (ReplayFast.packedGroup 6 0xaa615482ab06f9294603b8071004500ee041803b0029293e6858a4d86c60802307c5c10b661602254c60f095218ba522c43504763092521c7a50f561afc3688209001b3c340068e9e948311e42664015802a343a509c0151d9d226e00a9076864700541914897802a4282448c0151fb9223600a8d32910f005465f4883802a3e9a216c015085921ee00a8dec90eb00547a8486f802a3b7a42fc0151e690dde00a837690b3005468c484f802a3c4a423c0151d2d20ee00a8f009063005477d4163802a058a2edc0150bb5207600a8d5a814f00540534805802a3a3a3ffc0151b29160600a85808047005401147e584f61e523e9c3491ec113ce01a8053025e067c2798172849f099c1278af28f83234c06b899e8f67117c2a347919e9e34147b2477186e60d9c1904045808a37ec7048dfe816b005405480b48e1f005405887708e1b3cac51c8a3b09d6255212cd07b0e1a2dec12c8c388e1b09cc12d8b6e8af739246808d808af30bdc1d44465889632aa1e1c7650d3e0efe1c18e7d07490ed617a8e76809f1cdc38d4015809e0052061c4e90fd100c681d8758803f2d8c2a0401b8a8e05243ac4015802a36e423240158fa6006c00a84e7076a1e4200ac01b006200543f287ff09da13bc43d88751d8a217a00dc0150f6615143ac87a10036007c27d80150185006e00a87b30a8a1d643d0801b018738ec43d401b802a15143ad8d070e321d6468180310ffe006c3e083c3077e2014061883b0e1e15fc2e4886f08ce41aa061c1e51a4e00541ca80c310de15ec386808d0af1201600a853d1e8220723d9c01b100a00843d9480985ea1aba402c2f70d5d1f2670d8d751b1d1e5e6f9875a8ed703a41cd8d588d07111c6a044e38bd635021e0c39b1c6d066e29e83f080431a4470d401b8fa600541e083bf0ed6006c23983fd004217ac341884e80431e5c1e083bf18d631846398c83108e138c5d5401b88e61f2400a881d0fca1e5c1e080210036066c43d817b18091a0e07486828fd318e45b2476b8cee1dac3ad8d070f2e0e0c33385c908e617fa3b5c6770a8e151422c87908d0720c43cb88088af3172435442c397c20b0c66a40159cbe005434184658cee11922b9c0b7055d00563408797002a098e2398602802b1a0400a83b0849b05e436440158036005403d85790d02098c126857306a208e413542639cce098a2bfc6771af90f7e1c28b9a84c715fc13185730bc21e5c402426b87be30ba131c46710b109463b5825104c6099c1278cb484a31fa4128826a90d71a0432c42778d0209da42cc7970d02180a423c117106120264048c73089a2f2a418c7971012110c2228bce8daf1a5c333429d853a0a5c666458f8b1e1b5a410c6811929203e2f580d91c8d201634085fc8d071a0c402470d86f21c32402c46f100920263cb83c118d22f242238c6a900b1e5c301457b803615ec693836b06f21fce00082ae8fd332b412a8cc48a9f142c2a747978f2e1f4e6dc84648f9b1a0413a47af8cf635ba3cbc6770f5e1e5a3e4c4fb1ecd1f160b982028f7319d430247af8cee11642f18d6e8f2f178c3c88d4087e303a41f8479189ce3d9a3b9c6751afd1cae3338e7b0f291c3e38786668e271e8474d470f87060e1c41d470d80020ac2384c385053607d2383c00106f20dac15846c19a5a082235dc36d0f091abe1c18d768aa30e542a846ad9946150a348c7650d3e1552346c67d1ffd124e24986f48d13116c2a3466b88e601e4093464d8a2212e22dacd031e6d169e0bf8d568b4b360420280df08b634522cec19909c1162631585071e65160e05b81248aa302dc69844658aa2160c44183830b12013c3f98465095e1bf47b783a488cb11941e083bf08e60ff467983f88b13160c1a3888281870f0c1df85df0185160e748886a8acf19d472145538716159a232c55308c9159e1a890208aa7159c299855107820efc239855307f9159e09c856688cb203c02784650a06160a2a9c139112e21ac1c985851122019c2bf8573002a3c840fd8511011a02dc08b8847046e17842a983870b12186472287950f361b7c38e8ed71da621641f888308b13006c193832906a20db41b988830f0a0bc442c823f1729161629a80b90405160e0278139077e119425b862b10d5159e790886a8acb14d4761404f8a1a013a2adc07903b9155e6958d1e8aab0e0c80045538ba6211a260c45b1ca9127e1cc8ea6891b35242a44465912e050c3f943df9702094c61e43c59d12353435e404f878a00c40278e5f003e217c68d87fe878b153c33b83de809f153c1e2804f0cfa0f7e2328550818714d40618438878b153c435867d07820efc1fc83b588b239e2027c3b50062153c1df804f101e20241e286fb0e02341c38f8fff0a8a18642748f3310090f161c1841a809f0ed41a983c51ae60f7c2468619002a3b542b9823717be05747bf804f083f0e0c20f8764809f0efc2a28547009e1f34230888687bf153c1ef8550891b0e0c7ff879f083f1a7c20dc34707490ed61da80310a9e203c435855106a60f7e03c9080876b0d1c1c183c107860efc1e283a51cd21be438085c91a061e8438f90bb0a8e18c422c84db036a13842888175086233b4232841a834f11842a3410f82ea069c10b80d1021d07be20f849f03dd00be35d8540803f13042a7888307be1ffc29a886f0f82118429988750a22)) (q (ReplayFast.packedGroup 6 0xeec5e0c1e119552c960bf8b2497770ef41dc84cb0d323b1a5dbc38321712eb62d18824975719d464a4b25876e0ee45ab8b24974f174c2134b958a360a7259bc0e5166d299e1c7839914cd2e0e5b787d096ff0e4c4344b6f9b7200944344b5996b20ef41dd867719552d661db83b916af2b1455d83e91569168e1cc85a319492d5633d83a496a70edc1de8ca7027219dc2518ddd0a811c8e1dc83bb08be03642a1872308a1013e1db83bd0776013a3a0c17501a21d025a8c3bd07761bd20e8c67f03a12d3e36d86cb1e6d2d2e0bc8b1c809f108c02784a2968f19c45a2c44704112d0e1db83bb1d0235f25a0c52f1d812cfe0468422967b207c78b87e6964b0ef41dc8b24967736dc79c87ea966f038440e8564966b058c01183d909652cce0c48f371ae21332597cb1d098b13143374b27877a0eec5934b1f81ae2c7a2aec67f0ab91cc639884a2965b3b2c8344b29877a0eec71f8e3a960f1afc7cd43cb879a2c1c30c86e1214e17241e58d84964f38fc7244b2596161cf42664b239afa174c590c79b0e3a109a296c6190cce172437043f78a5a0fda2aec53b0a5e157258fc3b9077635941044b1d83c20ef41dd850f0da633b258dc2ef1d3120064008db110052c6603c81d8962f14f47324b158e861a32589c86f042d162e57b893a854f162c0b583931eda0a9c1904b119a061e8415f4b0f8cee069a585c3bb077a1b6a374c3cd0a0a14c40af86e919d6120c0568a5108052c1e2988fbb1be204e43ce902919d52c162338402853b1c3c6f7808a85330a6414e4b01829e1c3a57ec67d1f752bee14a829315f33e940fa4af788be295a246cf0f09de123257ac5df1a852bce1bf8aaa95df0a24045416f804605bc0b980ab20292bb61ca820085c70db41714aeb81d20b721d9c63914b9074628581d0822f045c81b422184420eca01dc221007529b61108a6c94a30884528460f8442183a3b7c2210edd299e1108a668e1f088438740b5844202d200ac2210029284e1108a129137088444d48978442225a443c221110d220e1108882885b0884216487b844221ea43ac22110e921be110886e90b3088442c484f8442213a423c221108d20ee110883a9063088441841638442058a2edc2210bb52076110881c814f0884053458184421602011c22100450aa6154823695d317247e84ad782ca1414541ca830a423cc2388c1fb03fa0d8c2d1c511042511d67f383a0844711d40934221844608822c7cf1d0eb509566728255197515661c98b0c88e31184555446b812e2eba1fbc53b08d615621f7c67d14c106b60d881ad16f10f961c187d2876714cc40e8d08820306e408043338c06170430242d3845a2242138c12b00921a1a0e6c471042503f60e680fd16fd07365748c8681fb321c57580fd19160ccc61d8055039a32346438ad70b3200dc7ae8c4d0472373413885b918ae31b4560844d1eb60b4c5e8433395da321a0e6cc4d190e09cc12d8b7f1bd230ea07ecc8707ca3194626827304b6099c1388b7f187630b462b81cd175a03f42c78bd10d6e32320e6c3b3191e015464383e518ca37a464685a3066631b41f683ef039a31d2199cc870b460f94632844318ea0fdc1998c7f034a072c24c871118152bae5758c2c95db096c62641cd839a31fa575c26718992ba61398c4c87cb31346438aeb17a22ba45768c6d07e631d412d8c3b0d6e0f92576c3eb15d32ba45bf4aeb95d22dfc1f58c6d088a0fcc63a4ae984e6321a3c3c77b0f0d10a62e9842895cf11ac6d94a4d8422083c2888a4c895b12b45af4ae5869a3e1a571c2b315c31fbc21a4adf827242b43ce4add870235da56cce1717f106ae1c081ab074a06c40db909119d906ae1c086f90df6340c35f8ced0356347a14ec29d17652b4e23690b0959f2f7c7394a838a622a0a540c67f150129062748a4085530004154449f8716127a564c1e71cd5164601a859094cb14f4532437786de0dda563c00115c109061c48db48437086c12043618e020d82561c16120e9226e1c9889a958300045c14abd8a0e2cea188c00106210de61a98e5a86ef0de41bb4ab982be3dfa55bc2831e8916267fc8dfb0b111a163428c94956702ec7fb4573872a15ca54eca9d07490afe10482bf0ce12ac635f875b0f652ab61c08fc8955719ec6bc4aa787122a9633e841a95471bec2aa4aa188de181254fc3490aaa39a437c85c90f4219c42398fd0953b1be468187a115212a6e54483a6844308846c64a99870634bc3324a959a3a0e92549c38117fe2f0a548d00f04112a3e22c8122951b17247344a8b89de1512544c7010e3e1eca543c677213d2a162f580df1d550b0e0bc8c0c857b178c16182bf057a2f6a541c4671eb109b6236812884a709b418a8c3904a630a2540c46f0c05169e27585a694fb3e841d44a7b88b6232a112c2df044a21ba53cc017001e031a53acaab19d929b600b800f14d90f161e28b0282f705ec27682a494e30e6c074820e94df19f479f4a6d8a7621ec072821094d73b8c0894a679a16410c4274a65890e065426f4a6389da151221ec43d08861b6c3d2866c94c30e0c74283a694bf0e0404b8fdf2139297633d8b6494b70d4c0eb45578702155c6c74a598d7e341c6da4a578bd635ba34ac2ef0d291e4633c879094ab340c676476f8a761dbc00a821294a71afc6838f0d1a461992155c1b907f1) (ReplayFast.packedGroup 6 0xe5482580b703f61fac09c87110e2e1ccc21184a701421a9c3ba84731bca04a466c83eb19c11c461de83bb0f421bd40f087d7033639243ee46fd8dd2116c3f346e989421ec458683930fbd12862738677077a0eec22f85470eb21bd456d86811cf21f8a027cb59009d0fa61ca8e6084ef06447768eef0e220db41b180e519e2414c387415f88be1ef2027c3e9009e057a0dfcdb9011a02dc37484a082bf36e444c815f037e09dc4178e5f16961fc235cc6811aa109de1a28276837f36e444c815f110206fc41788690692194c3f841bf9b7222640af81bf0f2a0e0c33c81e11b720ef42bd88570d72223c5b08d7d0cce1b4c42285c91e8215443e846b99b722d241a487f0837f19e473e415f9b7206fc440815f105e134e0f083bd077619e459641bf9b72057c41781e1076e0ef41dd81bf10d200943e88ea1194e223c04680b70dea211438b8ba6837f36e40af882f027206fc44a84a382d621a20dfc1e10e61057e6dc853d09a604e40af88811e2e0e6453387f1042622540ba84a30d7206fa0afc4d3027214f46dc867907060e9437c86fb0dfa1e8439a84af094622540af87f1037e05d427b8e331b79128e1db83bd0945134e6dc84d3110219e41c183a510d21bec1c980251e42341c0fd87d10a6a199c05b888f0dd3174c42244d38a7a0edc1dc852b0732329c0418213142600fc62f84d318b51ab601d821288af2c2c39284568ca7064427f815d14b5168e243819502aa324a2a1c67d0ff90fa66dc880d0cee36e4406804f100e0ef41dd83e90a86168c5e087f68b471ed43fe83b9077614f41cc8d0b0336034417087f88a870fa43fe8db9101a013c1de83bb195615141ad87590eb635045b28d4d0dd6341c2f186310cca18642a187230ff1150e40381e10fee0d7c1cc853d1b72203422f815301a2085c16e8175047a0cf41a286810ca50fa66dc880d0dd21fdc0278807077a0eec52e8cab176e0fa41a487d487d3064419a8a9685c317ac724872708ad054e1dc83bb08a1013e5dd804f1b7219dc406404f87d2150c0a9804f05c2133435687bf0f8619f422d83b70776150472a875b0b461eea356c3b707762f4443684610cee150472a875b1072168e38c83951d7a108a266cdb9170512861db83bb16423df2170c04f1b720edc1dd8ca7011a0b843e8888f0942117421144a19b720c3c44a83b7077a1c5c38d87a10e6e128430c88690ece19d471d42e1809e329c046830f076e0eec17084cd0f86116c21187191bcd1336266845f077a0eec2d186ad103d168e652851107720eec2d183990e82342a266cca7011a0edc1de83b90776118421187170e361c6439d86f50e6e1d6c52081e1094215040ba86190cea168c3b3881685c302341db83bd07720eec3e3888508c2108c38b873b0dea13340f081751759013e1db83bd077604e40af815d10661ce4170808d03f2013c41a888508c2108c38b87190dea1d6c0f085411756209241ac04f073e2f6a027cdb9112a223c22e804e906705746dc886902be05744308139076e0ef41dc83bb106621cc33e8b57195520ce1db83bd09461cd43ad86770a8211843de42e182ba1ce417088608e7305743de42e182ba36e44348d450a22057c1de83bb08c20b8439c86ad83c21ab239ccb5310490b861cc8213038e38820a9c54307d20b841878d5f03fe30841b28363016202940a9808d1b720edc1de83bb0e72223c417884503c2174c37a8717084d1ce604683bd077620cc0f086e90dea1c5c55c415382a62ce443d820e85c30fa42a18b33106a053c0ad8139076e0ef41dd8bc909461ccc39c873b0e3a2f8404680b705c2207c5d3881085c302dc052808d1b722ce443d8c9d10662ae4170888e97c305746dc886902ba053c0ad83b9148205d440b8a4d967229325e4cdb9112a19dc5dd48359b7220d4447882f17c202c405282e1179222025f0cdb91d6621a2170cdb9076e0eec04680b1014a02dc43d884514e2174c42b84271e4a0b8241acbe1077a0ee44198eb303f60e5441a873d099a05d43888816906b341c430885d106a19f46be4833811a02c405280b7164621ec538883310da2f4633e8bbb8c722eea419c3b717a220e4419867d0ea239047244bd1876e0eec5e84b23876e0eec40d8811103e19f45914be1876e0eec653808d0162029405b8bc91022207c5e8c5d3084e1c743cd857e979321ec2d14ab9876e0eec41c8ba710d9150e1f48db90a6a150c75080b91a3615947d1814f172a21a455c8816972b08041b18b39041e293c0c78b9510f52ce607280e100452ae6374885c8a870fa45a48bd10a862ae2374c67d1791150e0f083bb077a1b6c3ad854308b21ba255ccbd115720c3c5a48bed1672206c408838317c12ce60af8b3897db057c3db8b3983fe3e8c59c4bd197a236dc3de4bd197a236dc4314be18cfa0bd46bb4bd1969214d43628db717a22f6e1db83bd10ba329409c84a308be3e7a5e8c67d1c361d9441a869f07692cce1de83b916652f3e17a814d1ced2d266dc8db710d12ce66108365015a054c43d802306c6141c7f6820e96570e6c437820e964b346c4344731876e0ef41dd873087d32c943ea8db90fe20ef41dc83bb07d218c4265873d0db607843eb8b2b0cea19f464a87e296571a643ae8db90a8a1fc21f4c3b9077a18e4265873d076e0eec36d8b3916560fa45a44bc9877a))) (q (q (ReplayFast.packedGroup 6 0x11b409241bf9b72013c440812f000e077c1dd83bd0de61eac337850f0da61bd437c8d8f066a33b2067c12f1b72001c02788810702077c1de83bb0dea1af43ca86671afa172442281bf105e033c0fa8857011a382443441bf9b72013c440800707760ef40ef86f50d7a3fc43e88795025e35f442286f30f5619c42f18b270ed6215a097cdb9009e12a2067c0071b72013c440838103be0ef41dd86f50de6143c37c87ab0da60afc1d3404f9b72033c6dc812f113236e400381df077a0eec28786d317aa20bc1cc8db910d2001c0ef838b009e0eba097cdb9099a001c0ef83bd0776143c09786d31b0620ba097cdb9000e077c1dc83bb0a56066c06888570bd6115a067ce5f0fe1013e33a8b28800f0eec1de8db9000e033c41781e1009e2d3c44c404f800e36e402782e10fe204bc067882f037e1a0444042e19b72001c4348db9000e203402784e7094200943e8412f9b72001c17087f11b72001c067882f03c2013c27383bd077604bc36d87950f4a395c44083830cf2199433788690c3218c41a9865485c3001c6dc80cf105e013c43481bf1c8622020dfc3bb077a078436d86cb19da06c4269412f83c22d42067cdb9000e20340df80cf16fe07ea067cdb9000e04bc440880d037e033c44a804f05c20d8c1b782010a22145433c886902ba05540b387f1084e13ac1068899011620c2170cdb9000e20340df8869072605540b382010a22342c2118b390fa104be0038db9101a06fc1cc8ca71a8a14446858213025e2eac6dc8007101a21a40b382e0837f36e400380cf112a203402783b703f206fc440849f113213ac59287f0893f0e6429e86ad0a5506fe0038db9101a108c33c87d1017206fc447442785c208421dbcdb9000e20341db888f0a6a128a1dbc0071b72203404683b7108a02dc21187d0876f36e41db83bb0ba6109c38e879b1afa19d4434849f095319e444044a39e4221a2067cdb9000e203429980cf194a220421187d103fa15944478679037d10a6234887e8847001c5b742e19b720ee41dd80d110de0b8442b41f783ee05a41b8803b109e017458b40cf9b72001c251880c801314f44188216800f001c0678543019e19d472b800882bf18ac7aa40cf800e033c004845f0f6a01e402784e708b210040dc8c3306a61fea0a9c3cd1609033e00380bf100e151c3ac8d4d02a603443d08009000e0ef41dd8e490dea1fe40f080cf0fed02fe01885468013001c3ea804f09da201c27780bf0f6a057c22d8677000e00242e484730c0a17fc34085e30f5e1ff20afc80308fe013c27388010c561fea05fc007009e1f542768807017e1fdc29e86770776117c40787f90736057c3ac8d4d1e86054a0afc6770f6502fe22f8b1e811321cc27787e2801702b405f8022800f013c005800709d202240af88851e7221820afc677000e02240af84e909ce116c72f8e7910e621b46af84231071057e27687e709da19dc273815f0fc609de22d8e7882bf1a0456d8b288113001c27684e9011210a459d83b702be2ad41e6886282bf057c3de40898cee001c25484ed076e022413b80b9079a1edc55a815e89530ef41dd81e11c7e2cba214cb0d06c602e403587eb166e11a41628d8480d7159405c853500d5022613b8c210fad01ae7d1814f172900261db83bd0776108438e879b0e5e199a003c677077a0eec003887900121f2c03580891a8e0edc55a842b085101ae003887900121f2c1db83bd07720eec4458461161e1d6437a8abb156a0f9c55f40098cee0ee41dd8ea11116116c34487590eb61e846a68d071c921144227857f10a603442f18da5107d001e254800709de224c79c8864800f1fb43e5867700f2001c1c183bd07761bd436d87950f4a199c338847315d1001e00480070ad2158c523806b15961a846e344a9876e0ee40af8abb156a0f9c214c45f157d0dae2308e7884ef20a4274882482bf19dc1de83bb01131bd43ac87b28017002c33b804f09ce09dc0c88eed1dde02241b1839b0ca60dac02e80f10106080428981b50c6219bc3d5871f02bd0dae33b83bd07720eec27086310cde1e9455d86da869f020c0ea8fed0066008a13bc1a50cee139c254827702ba38146db8eb3011a0dac1a781d703ba05d40c98033004602ac58e83b70f6e2cf4408846108510dae68d85110a2638141b58677077a0eec0f086db0f4a1b2c78a436b9d6602346db815d16460d4c0558a5103b909de13b838f0cee0dac3ac815f82be151a254c4e70942397c13b436b877a0eec3d086f503c20daa13bc2770cee0ef41dd86f50db61e543d2885d102e3ffc85d84d30c32129e31883451f0912860ae8e051d661c3c0c9806d03a909de0f08816811309dc777815b029e2ce2005c04f09ce002c277808909422d2c41244a189de12844108872894319dc1db83bd07720eec1a485550df21bac37a835f15762ad41f58acb148e09840d7833c811319dc1de83bb0112078437a86db0eb21e943658b470a8d0dae72488150d0238f2044cf39102e021629e8f3908fe14cc0f280891a1233c425981fd0c4e0d8c1b583d50952084c0428830811314f423f815702d20dc4044883100460f8c58b43718a7a11fc29981e50422342c527883106e2135a005c677009e1ba43f386fd00161f64211c5d31685002e02786fd0dd21f9c25087b10cee0edc0058007077a15a41dc83bb051e) (ReplayFast.packedGroup 6 0x19f416d819e8bcf1d9c3da82c3033e1efc2f389f10efa28822d7c5e90cda16bc227477d85060e541cd81e717fa2b54525883b05be089407680eb0efa3ef23e5c08d13f51f1e43787208bcf19dc1c387b30eb6341c33385c90eae28cc22f85e71add1efe3e3819e8f7b0bd4579477d8a2e226a3b3c7b5033e1d9c4a989170cfa297c49a877d12821ecc3ad880b0722252a3bec67d07060bbc58d8f4f0d5e2aac4ab86fb2166139c22c8d070a5a256a3b3c7b5033e1ef433b87bf0efa0b6c33b87b30ece1d6a3bec677051e1f1c17b83890c021abc8398fc907de3a6427786f9036e16343d08f871b9e1df485d47c78cee2bdc50647c388b214b23dfc67705b6264a3dec6770f7a3ba433b82db13e11ef633b899312f20e0c17a8f7115e60b246bb8a61132e116430c84e709de1724370899a8f6b1ed43de47279e5e1c9c72447bd8952067a3dac7b5058620840cf845f0cee0dec2a3875b0f7a3b9c85b89e88f7b0dec4c547bb8cce1ede2e486811afd1ed6161819f0aa628143d8c67715ed0b0e0cf82c309511e1e33c87d28ecf3f645104741a0921d6239dc6910a8d1cde6e787870c3d0b0e0cf82c30e6e1ce633b90b48a5b14b433247378cee271c49382db87060bdc5728a611556178c16d47338d222c3a38dc2f508be2bca38bc67d15123d3a161c19f058612a60128a2e85871c6c0cf8717058612a43e68916895319dc5c989351db632a425447318d02399a38dc19f0e361c5a397c80b0eb51c6e3408e6704ea1c6a38bc717033d1c6e493896b135219dc7758ee71a723e0427384ef08b218642e48f910dc2274238bc7170e362504391c6770af51c6e38b82c38cee1a040ce82c28e2f26d433b868105da313a388ceb5048e017c64e46fd8f4238ca369c5eb08b6392a32ac23f068e0bac656419f9b72067a31dc45b080a360406f85eb1a29067e4848677033d134e1a98fc6884714bc0e843bd90162a8a148c5eb15c9067e1488db9121104ce099819e86730dfc72482e719f10a46148833911ba0ef447d8383084623a455b89010d121d9434f8aa488471bac31d43bd8672237414886c512021a243ac87a11c92134c47443398c4e2404148842311d20e1c26988fb0672172432a84590d4e139c2ff85ef19620f341de433985223df419c879e8d4f1b5c5748d408cab0a442a3876506731a7c2aa833889a71f341484423870e39242f587a51ade3504683845908b6139c5438667120218642e486e1077b2414277833991e636dc456419f80be067a148c29111ba22fc19c89010d121d643d08e490e2d0ce614888dd117e0e2419c88cf03ce177c1de88e907361c1c211854708b234d42f785ed11e62ff442f44238e221d6a148c8bf078e24041c4865503be108c22c868111f61a9c26b87a10cde19c42f185ff0b920f2412b8291066212ea211c655117e134c21146a18bbe181232ac8bf0caa1a8447d86d30a8e1bf438bc75b11d21c46405839111e51b4e35088fb117e1b4c480854b0f4a1bec3ad866f1b1e1514318834509ce196237ec8bf07120bac55546eb88b61ba62f587ae8da71954356c5df1afd1a8632a83391c62233a32ac8dd117e0f1c4808385077a23a432a88fb09a6116435086a7917e180455683ef0d5e127409c85c909ce2a0c48246a189ae1c4c30144d3870a2aac2a3875b0d7e341c269465586f623ca1dec8bf1c9217ac3d287ab1ade350435f8d070e3e11642738df103e60ef231dc6c51201189e6be87430d1115a66d1866689d70b9c7ce4339867215ec474442783c2109a1ddc68110d618143c686030b62211a19cc3bb0672237427588f28ac718c42a1c6190cad13ae1bd82f111f50ce61dd88f306f623ec1c1833905060e5410287d31f9e22b4764835312121a341a386670c323e1c2e486a31a62178c1b681ba867322fc27588fb0672237420d88f2867322fc27588fb0702078426b8d030f423f3c19c8acd15f612ea20dc3810722202c37d841a89d722fc1cb83891726237462484d78d7a1e54269c709159913360ab8f3087770eec47944a98d02313a1ddc3bb0952242476488ad06f60f9447d44a986f623ec3b0907309471be422bcd030f422d1a1ddc8bf0776237422b837b11f5115e1c281e11cee298437c8afb084f340c3d083390975108e34088fa877b0f2c48243bb87220dec47d83811d5a0e9a07dd09301f641521dcc7590d110ede35e87590f2a3a7c13c854685c31a04718412f8a0a2c62027c62b1e3d001e1de83bb000e3be43d2812f0cde18c40ef86f30f3a3a4c02740898eb61a22027c04f000e0ef41dd812f03be32ac04484e7037f1a043284089809e04bc00383bd07763be43ad854703be32ac0df83b70fc60224531887910ba18ac78f845b10d906fe0df82e1076f0ef41dd80071df204bc15fc6fb057d0b86027812f000e0ef41dd8ef90eb6151c36587a5168e206a0dfc04f025e001c1de83bb1df21d6c37d81bf0f661efc15fc381083506fe097800703be2c9c59481bf109a066c43c41bf800e013c09781df077a0eec65584e7037e1b1c77c86fb07020e9467783450272156a0dfc00703be0ef41dd850e825f19dc02740cf8c7a18ec2c0404f9b7204bc00381df077a0eec37987ab0ce2013c2f58856809f36e40df882f07760ef400381df0dea1af4067888f009e22041c081f5011a21a401287d101d2)) (q (ReplayFast.packedGroup 6 0x1e94683868d118e078472684410de6123c47841b580ba13ec0fb86c5036a0b2c7f4847b10b205d415bc2b704ee232a165c15d09a60d4c27d8631019e42ec14387a51a0e38140ae83950d1a3df430c85c918120ad405584a914a207620dac05d09f607dc36285430c623fa423d885902ea20ca0b7c05d0d8a07dc3fc8eef069e020c0688631036a200c165405d80ba3b14788853309f607dc3628395100e3684678816f07c61a9c270817510660adc44f88cb10a715546ba86889067232447b881988b61b22353c6310d4d201e02e84fb01091f1647b88e30ed3116c52b46a78a8642ec3d587ad0e3e1a7c2a385550615150e47b8b630d11017627d81f70d8a01748388e79061613bc26fc45b11fd0c2e22d88a885df111c2a342b7870633b453a86cb02e70d1468385430d1904c63d6869f0f4a341c1c1868d074a18641a2865a80bb07dc02e85450eb21d94681869f09f604c415b88ec826313ec5b28631026205d4676889f0aaa2322098c4e110b20f8c4038aec80bb017427d81f7072a2d942a286310eb61d94683869f026205cc40c88ed20e63df42e48d3110050ade1c18e7908b21a9a0b9ca650a7a0e5410b84e110b2137c1b783e308e21f147e28202826313ec0b9813106de20348208830826313ec0b9881914ca14f41ca81310406144c28a84db061608b442282b682e7299429e8395042e138476e885906de0f8c23882030116220a02ec83309f60e545b2863114ca017440c81fb02e60bbc3b44833906618c45b248338b4614f427d8395208220cc02e8819041a214c0fd405d89c2216402e847115d911ee1ca815d1c0a11ea42cc5131c19215e1178f951f55209641280228fdf103440e46498fde0ffa190c3290c860c822a4ca6b0a910c96324864f0649214e1ca81e5109f0abc000902a909b2d8c3d942b7845a0e5416a83e10ca218a42c082870bb20ada422c2af06e641b43b8430b832e20c43ff808a8263168c0cb8819072a07940b388830ffe022c293831306fa0c2c09882b710ea195a40cc0ab10311f1628984870f8920d61cd8b12860b0c147ea47698f7e3ca43b443d788fe10b406783d7214520963ff8798903302f4418478b8a2a022a3b4cde102e51cce05584a98326209223dc20308e302ac25441f7a16a07da1e1c54706d70f0c3ac41f788f611c40fb86c50e663ce427b836a8e671b143b48733109a272a3bac4ef0f151cce36287330ed32114491447b88e207dc23d8f39137111ee36289c3034e1d6c23088191242271427784fb190231bc5628c790bee17e463e8c7b0bca17a42e78e03080a1dd436d847b0ed11ff62778c808f170d2485c42ef80821e2a0fbc7fd03ee1b141ca8835017a41040fd80410f160bba41ac8350ff90bbe427884d14060bbc512484f928e0bbc49c483583ee15ac41a8a890aaa2bdc49f48358d8a15ac4228835109b1a445454845834e1d9434f82f720e520d657b893c8ffb1b141ca8835017a41040fd80410f161ff241fc051042120d62b581f70b1620d441ccaf7141520d6277880090670dbc82187fe900313ec63c8c452022096c61b456b8a7a0e6c6858213032a21ba27ec4fd1fd10d3e77781910a7a1fb42d18d1b02ba3acc28980ab069e008c273805d0ad62d92238c801102213fc36289b906d70dac4dd42ef87060bbc23848018ff220041c182f715350cf611f833c905f11fc2988abc9053008c27f8fe90c8a2052412c18d00450fce1f984b087f70f8c1fd481f81be1b4a40dc18d029e075a408d0411021205627e8814902f1ffc1be481580462944766481182ba381475980ab0046064c407c4ff14b507de1ca853309ee2bb40fb8cf0901b02ac045851515d9201e055889a90070bac47042cb8cde1ea437388e1047e17ac16541b591c61b4c47b408389fe1fb47778191173e29940da805d0a26008c0418aec9003194c36287fd943a1c9c4ff47bf8032003c0b9413382660b62266c38115f112a605e8022894f120c26641499b721efc0cf84a9033e05241c184a70ecd09c62c682708ff72cc46a48b0e894f19dc3d987590eb61d943d08d070d3e1a3430c90bb094e2d523fcc39b05060e543f681cd165621bc43d8b851a1507360c5814f03990d061a087a68fef17247f147f1847e34423f6c395206509c61388dce8fd719f41c18a9a8e970e3c3a54781871a1d2e1aa87888d1f1a3c3a7414994761e043b3819f029219dc3a590b5138d1d2e33b845f0fd627c4773874a8fd71f5451041498f0205243b347438a8e1d0c6be41499476067c51987eb138e118433b85470eb205240cf47eb8cee069c3ad86bf1a0e2cc46be899313e2216451047e78a0a0f2a3f1c6bf19fd1efe72f87668e97264c6db8a2085030a043a547818ece397c3df8a3a8e9b163430fc61f0f021d323bdc5d504e31dec3a54007800e09c23efc00714850036003800c8437001c10d47a3800e1e8a349c0070d251a1e00386868e97001c3a5474f800e1d3a3b4c0070ed11d36003874c8d1f001c34747dd8cf21c9a3ecce4913bd1f5e284865a8fab0e6c0f385df07220a0c5fe8e0915aa1c1c060883b1f7a08923e8c1790286372a3dac17917791d9e6dc82c28e2f341c30c86628587067c16184a88bcf0f342818b0485b7140c37042c38f6a0b0c0cf876705b6254c38b894108be179c3de89348bcf1df44a542db8bce) (ReplayFast.packedGroup 6 0x2bc27d81f30082000c41c80c701e2098430e40c78ffa162a057c0f3015e2f4a060c63d0ca1010602081f317fa030423f82d50c5613dc41d842b03e6030402080030722017406381f1117223dc044c80b011107c622f8240818f13dc24a40c1808207cc5fe80030182017445c839105aa20ec405875b0a8e1a2422c8d3511ed03060f9804101822ff416a883b1f610306020828303e62ff41c88a7300ba000c16a883b08be13ec0608e091f5e29e416f82dd073637340dc863d09c2151c0ba87590eb61afc38c86c912ca27140f889c2818317e477088468083000c0f980c70082030441787c48183031c0f980410c560d4c22f8f850c62420a020c0c7000607cc27f80f10182238c2bd8041119103060f980c701e2030412f82618c62213212fc4ff1c0a18747f480f3069d08be3d285930f5503c600187c500ba000c22f85470eb21d6c35f871915ee03c2063c22f03e6031c001804f0f8908be00181f3018e017422f824109ee200c8088258818f000c06388e320e2138a0f5c27b0eb103c6505897f03e22822063c00303e603c427d846708be031a098ca8b1a923c3a063cc71018e200c8088b7704c230d2078c05d0006200423d84ef0b15031e0798bcb015f035c06c89ae80ff0fe401c8400802f116482b4003802e000c0f982d517fa20ec62784fb191217f443a82670cb2194418c8c2e802f000c0f98bfd00ba1bcc16a883b002e177c3ea8e09011a34d422c85470eb61afc82a88b1004f0e0c0fb401789f607cc16a800317fa0a0c1c8801706a6009c43a85f9108e35ac03f402783e60d4c0018bfd05aa20ec141805d1c123ebc53c82dd1b9a18f42ff865708b2186458a8546802f005c00181f317fa0b54141805d004e21d42fc8847015e35ac1f084e116121002057c39100ff29cc770402797fa0b5441d8283072238241588faf14f208b416e80c71b9a06e400e863d0b39005e02e81f300062ff416a883b05060e4429e839b0ad6342c69f822d08ee3ebc15785f9108e00fc2dc83fc800713ec00185df1afe07cc00180270082381406080f3069e005c41440418bbe0d4c702839103223bbc4078ff302c2008c0578040804f000c0f9804f01e21bcc02e807f004e04c4277849d113a228c1758aac81e307cc00185df1afe177c16a839108ce200c5828401079e0f8c1f08581050e0ad407886a682630a047b540279ed63ffc3ca879f1a061a7c676820920d206c47124003826207cc1a9800318b23224808825f1879000e0f9813106a638140d2805d097a404411786310c8221d46048815050a0fac0f5848b02ca203c842819101e6022c013808d09e21d1c35a834717d6424c00141eb986614fc29b81eb06190fae22c9082861b0fe470b825083d707ac1f5859f019e197c20784d4845f04c40f9901106a60b54702805d1f0a3fa47c98d6b186601dc52883db0ffe08bc1f08ee10bee16ea117c1eb0722211c2c0865f1f5e0c34777908a82e308bc316413182e204c432886590c320d1454c41318c6204c20b8c40900ba07cc1c888070c8219141ce81711bbe30cc3558a7907c6014c42b8e65019e144428f8287109e34220b8c8070c8a10240f986f3072201743bf83ff0d561294007805302e22f94451857b113d201e0f9901104b21aac1f1805309c110262048631100e04c609890ba900f10240f98645202230cc401c53d0d56065c41f440980ba1bcc0f988030ca219643158408900714f40f9880308fe018426d8d530d560962401c1f3072201743bf84e1032e1aac1ffc40107fe17e470b82b3007e367a3bfc1f300ba1bcc1f18d530d5630cc204c34508111aae1c8807b206e408c01a8844881310241c18e7904ae424c6c7841d216623fa30ec3530cb2064476e88590bbe381406084671fd210dc078834e81830e4411680c102c22112078c0af01e1018623f84db00c236f2215c5df2146382421585fe892b15ac1eac3d51c0111461f090c8883f2ac482a41f3883e07cc4764277880a116c22841f3883e017445b81f309ea0fd413b88ee881322d437588ba83e7107c02e88b703be23c414781f30eb61afc683905519de3ffc7be81470c3a125c36d8405080e102405186ab0efe17520f9c3810d12151c47784591a6a178c33887a50d7e341c0f98ffe883f1bcc22f805d130e151c3ad86bf083e0fd45988a1c883f1bcc22f85470eb2340c50f841f1e8226e220fc6f300ba261c22f85470eb21d6c35f871903e228746838af713fe14f47878acd1e1a3a7c4a285c9027202340c884671a62107c1b28eb9106907c60ef8099080a07c424a87508de7117c37943f59e3e0fd480346f389f639e2120c5470eb642d468386bf12ca1fec120853113850f5e27b8fe109ee18f41eb46a78a7a08446858195032e0d8c1b78d0d069d150e2bb856d0c7a18bc328447b94621fec4c8441f81822b8a0f4c1e91eed0d3e41280af00450c261ca84710ffe056c101430589f61942020c2b5056601043ff42cb8612195a160cdc1060a17c215bc7ff05690a062bd88e683ef1d643b28e7d0d3e2d520b7ce1b02de42e20dac471056905be73e875880ff107c70d405d872a01740ff81f70d8a0a3c0b781b511da0d3c27d82cb118e0e0c15b8fcf066a18d431b868d1efa2d547c3858d0df216fc681842704120874160807f05010d3e31882cb96ca42ec3d5871f0a8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0427d826308e60ffc18d85e30b9218f433886510e2e1e920d3c45b0006150c00e8a570b36069c3ad8d070eb2340c2c981110afe1492088c38f073214f47a68a670222369c2c5459b8e86234a2c9c7570ff625ba2c5c553042636bc0fd456f813641922a6cd490d11150e00184730d0231da29bc5dd1ec514a61c489628a4b1f04104899e835306a43cb43bb88be0eea117c7ff045d148e33d90828a3f19f416442a98b320aa2279c6810d5913c633f87d6854f0dcc15344d5803a052208bc051022d12561c48a58882319f473c436186fe0d821e8c3811529007e274801e85230714279424d871242ca112c39b0449027633b86d6810b19f43574003813a19f404e800307ca02120abc01d11b10216001824d0109000e04e8003049a248c4d88383052102162bd893c8007027433e824d010a0274001801d07a10216126809d000619f427d84d502ae059c042849482af0e0c0ab82911301055e22c84bd03be04c41488851140228440ab89db0692155454c90931cd23e1c2ab86f90df6163414a85cd087e17a409d84bb0db60bf420844d5927a12ce1c18e490f5a1a7c17583a687a3117c1e888e48963117c4544495944a2804246c4ef09c512162a586fa88fb0d246c7409d8006027422d8a0908f71c8c4e1409d8006117c1dd809d02ce0f0e22d8a1c813b000c04e845f0776116422d8a090cee263c0ef83890bd639243d287a9018e1afc68386e71462347c74f8df10cce28740a0813b0b1a055c4f6827f01220a6c0b8c5cd0d160b1c17e821a82af13ec16a839102ae0f8442381710bfe16042f185c50ce20ad458387a482af11fc29e8e6509b606540cb8875014e055a126c45b0005027622d894e800719dc0018a57013a1cec1e1891c813b295c001893b049a26ba049cdf10c0e3a7c566809d0126172c2e7868e88ef151c3ac8d031b06103a228cd83129d028635280a0881f253c3a1892e84f7151c3ad86bf04f625cc3a1898e84f712342078a30800709ec33e827b00061ba439d893c800709ec00186eb10a61d0c495442b85ce29ba001c27b0856000c0b386eb0e7624e21f5c47d07d510ae25e86eb10a6243c3ed81df080a1ebc84186890bca17a43ac875b0dea1afc683860b19de3df47ff812d0b9e125c208442187220b02204c34505810f4619c8af711b10ebe1738e7684f70ebc13d8a08875f10841d7867707a21d0c46b43af8cee0ebc20444218812000c0b38a1d0cee0eba204c40904f612f4504884b12fe10140ef86770d1212343ac875b0f42353437a86bf1a0e16bc7868df1159a04ec304858d0b96104623e874e881f0e247818b9b13dd102649d827b8bd609ea1ffc4730c090fce418821286e314cc29e83710162293a1d7c16713fe14f436980d1042206540cb870f08e604920b3c53d0b46059c05880a5167220c410841678a7a168c0b38a4d10622ce41d743eb8b9e1d3a1f3c02f1c91059e1c9816703f50f4657b89d90e8628221ddc45b11ed0ebe685836f0f16293a1a7c2d50c52160215ccbe91882311c15c8c44807b191432784e0803b000c00e834f1ccd00760018e5f00063a441dd834f003a000c1c684f7075e00f21ddc34f1c62000a160cd070581007600e834f1cae000a00ec0031d22000c1a78e0f073219dc1a7801d11c20eec2a28759118e2c4427d8cd0877700742bd8f6a876300dc01a877108ed0ebe27b901086fb00e41ed42c19cda1f8a11cc3e104710af63098816847318f42dd41f18a2237120f4c373026e1ffa0abc2b50bfe0a1c862406587c6019200ec003069e399c27d8003069e0ec41a78003071a0d441aa901102ae007401ec3af06de00f431e83e10ca213842dd83d1205e17d41f5403d877617f415a82b10be200f42b78238803b11fc1c681e70a7a0e6400e845107760b0200ec01d00263ca40044157869e000c356835506a20e340ab853f0a860af429b81e70a7a0e640f887070bfa0b042f885c303d107c62ec85dd10ea211c0f886510cba1844294837d050a1042160c2c10bf90eee2ec8875085a1942140c6590502196a1a7c68100050c56141838d1ce2350a0d0c1a116d22dcc0db8b7884831494120430d8326076210cc6cb1a061afc68387590431055e00186811cce000c34084fb02ae0d441dd886b08b221d42fe85e304f719dc6b7415780061a041d88003104203cc34084fb1cae404415e85331e220d3c1f581570c920c34034831482af3c44299847f09f60f8c1f083e7096212cc216815704f50fae57883e106350d3e23f84fb1bf201ec02b84e110ea190c1f98604857b13ec80880f30a860c6c22c834f0cee0af412689ac869f19dc15e89388637180c19985f0861b2b4406c8677216a247215ec2bd1add0b7e3c6854c8503166c067427b850e008c207822e84bf0ad42cc82ae8483148c30a837c845f008c238808a83e70a1440641f1890a18547ea8580815f177c3b9405d87c61002001c6770005010620287511a761082001c05d000602bc02088b907ea010400188f703e6017445c838907221a243ac875b0f421afc6838e491d3e199c69d88e2808301040f980af0c5613dc1308650815f01040f982d5015e2ff441d8fb505aa2ff441d8283072229cc2fe84fb18ce21d46408c890ca203f432c82b906362fda057c00300ba02bc45c88e311f203c672480c7871208ba057c0410006) (ReplayFast.packedGroup 6 0x116c34487a11a9a16bc22784530eb619b402586bf1a0e024c09d8f0c821f043c0bb8a630eb21d6c68186bf17aa41820bbc3c713e1043e087817714c502261cb868101120efe0748a711c7a0ef61b38c0086d72b5441d422194e203a41cd85011ab2017c2f78dcc8057000c015822106d6264c4bf83b989da138a1b5c6811c62044413dc62712f108c64c9817b12c90886088896b0c76260a015c111000600ac11086811c621a243ac875b0f421afc78187d884431da4506402b805604460188a62805700ac087c9c720920eda015c681076e1c4c131400380560104087894f0cf600ac020810f129e0444087802b0082253c1c180030336248c0fb8fcf0a8e3df422c85c90bfe06a62f183471f0d05a60a283831f9e109c57d8acc828b1be426b8e7682230074454893105ea12c43b0410f8cee08c40208145077601040158003028a06a400e89ed11ee04442a38d6f21061d6c3ae85e30c62341c257909f0c3205a451884ef021e03440d5c06905e61522087c39b1f6e05d408741698a7a0e6c29984f71a1229940308169044221bc77b41a9805601040d489c2828b01040158003028a00ac02081a9822211446818759151628c47628a1c828b066c4e14111835219ec0d48145005606ac45d801d12ea0bd40888a9a835706a433d8145000600ac0d4817d035615ac0e08e1b0a8e2a2c273827b14be23bc1ea84de84f71ecc0ab41ab803a232c77489a4835301040a2801d005623dc4f686771dd2263a0a2c677028905f61c081ab0a8a42e40d482a4828b000c0158041028a05f4118c3830aaa0d243808f871cd21c7c2f185c9183e151a0e0c7650d3e11f20bec39b01d23edc0cb898f026228c427b817d0a8e116450e82d5038218f426c83f907a60ddc3c241c185aa18ac27b847f073603a47db81970a7a136c32881010f0a0f84575828906ee17cc00482310c5905f627b847f01d20e6c7db853d0eb21e8433885e302022baa0a2ca9f028a00ac020898f1386114423b86cb02f211646838d2115d22b320a2c003008205dc020802b000605141c18e1b02fa1f4c4b3417d835626ec1c883bc82ef1d042d24145931e270c22886cb10160e4450e411186fe0e044ba410f80d20d2c0e040418056000c020837b128d010602087cd00050106001810f03360dec020802b08be23ba087c68100060dec020802b021e00740658677175e313c08488ee821f19dc001868106f600ac2c589ba811f1a0c1ac40418cee000c1bd802b128e0dec3408041033600742a3875b1a0e27946b785e3070e15a2020c5470eb2340c6c189ba805719dc020827b022200ac27d8410805700ac020827b003a1d0c49788210d121d6c35f88a116622432020c853008101361bf88d48083116c13d802b000601043a1801d1042235c2a387590ebe1d746a686b1095e420c1b589ef069620dc03484ef0a7a0e6c0e081c302ea05dc0be810f028a085c047869301a21c54026827686d7208423f84f71ae6278a020c27b003a01043a1800304f60dec00e85470eb61afc46a8b3112e109ee015853d07e2000a096d0030ec9010625e827b0916101434487430eb21d6c41b89730f42353435f8d071df235bc1c4866f0b5e3c34333860b0bca04b41f5402b808200ac1b589210cf60104015836b12420ee400e889f1ee2246a1dcc04100560dac00183b90c4e246a1dcc92108b60e0c2a3875b0eca341c34f86670b921544553890a86d719dc001804100561cc448d85d31afa1e6c38e868104ea242c04f86a8805719dc02083b900560074088854706d6103a015c3b90082116c00185470eb21d9434f802b077e103a015c5471ade420c82b87591a0633b402485c503da1d9434f875b0e320a3c2a885c9077e012407c87e1030200aa2e2c7591a0633b43ad8d070d7e16ac1b589130fc20604049459d88c21d0a1dcc04100060e5c3408d510772189c1cb890d071231241db43b9872e0a0c1dc40418cee010429285c50b3a151a2e2c52500820074001875b0ebe341c35885c50b9635f434889a28b970dec2308f1b134117163ad85c39a0e41ba2dcc7a11a0633b454881751fd516762308a7a8ae711cc249c5ef0c05010633b80410d11091612282dc86b70e5414180b704bd0286141857280831a44344859d0a4a16e4001875b1a0e35f44d18395016e34c42e486670cc60d6c4dc8ec5138a116c3ad87190eb2101424980408057036c3548e7f00561a1c05045bb88b610422dcc6770b3a16e429285bb0d121d6c3b28d070d3e11f46be895e8b77268c1e389648b73000c2ce85250d1216963ad869112ca3f644dc459d80060e5c35c859c8b3f17dc16e43b99ace0ee21dbc389076d167633b800301121cc4292862712bd02261bd83c701122684292c7410d1102261c6808888d70494093803301990bf611f904685f70344369402f805e19b2163cd5106de3a440d3421b8cea150c2d241a7871e02dc2b98e6f194d0446230830a800719dc0d3821b0a4a0b1c472801d0006044485a89b0858f000c34081a70a4a007410d89db11ca032c23589808437069c292859d0af6166c00e800302222bdc1c3827f117639242f581df0f4a1ea43d0868b0d7e341c37384d705fa0bec84e8d1f150e199c1638029012216342e6821a8b3b2bdc0ab459b95ee232a2c9d0351b19162e0bc8d210a87178c13145258006)) (q (ReplayFast.packedGroup 6 0xe443478e5301760acc83c837306de3a344a9823f0c7216c43598019064a370c1248d8712a232f465c8479087905c6293828c8123077c29f812d0aa617ac7248d411ade1e943d487a109ce13bc22c86bf1a0e1b9c1e5870d07123a7c78686670cca050409d85c90b1a0acc4f7827f09ae02440b846f39a0e14b2374c6910cee1ba40968af70de51ba657b8e490f561c7c37486f38aa6229a374c53f14c62a2c1618553009e23e2138c5450eb6341c6a081df0712027433283ab04e1143e2c6877a887f0bc41a38749155a2b748438f870d3e124421f850e8b9f04c41fa8a028a2b0fa471787ed029e14542e746d79c9217ac3d486e705f91b4e22c83ca8d5b1afc68386ac8d731e9471d46b5849a2a9a2d9c5b309da13bc50b45b3927e13a44a044e5887e19c2266c4690795107605d83910bbe07a2159c2d501760e447298537050e0a1406785810d6616cc15942b587021334530841d1af10ace29e8391056a0acc1b784e48b632ce40919025042d0c96315848302b20c946eb44e5801220c42728487167105ce1c183911ca60a1c35985e30be219c46a08f870b621e94273817288130e041c886b30bc6102433846b388da34d2357c3910bbe394c159836f050a0fca296c5030a59184627f86108c13346c75980b1014a1822308c61102c218440c8807303a906de6a08f870ce206dc84d46ad8e123df2353c2eb0d4d19ee33d8a5e8a47031c71d41099c7618e43d285230d7e042482a41d38cfa074a355c2f70fd51aa627f845f0821074e1c187611aee118427481d28c6738ec3d083b683a70e0c1d382c907de1be43d08632817b05747598f21017a02ac288887b04221acc0e946338b1a42ac33886330e6d1a9e1d3903b0df11a863158b6c8d230d1c1c1867d1cd20e942e486f90e021e8438f86711fa6151a24ac53109291a3e23686a08d0f11b405d85df15c22aca066c127023e11b4066468388da02e4092466d88e621f232fc4731ed119762988b34877f0e6434083be8c8711b4822463b83c219c439587a505261a2a316cdf71c56334c6598b8c8c3b17246b646158a6a38ba1b8cb3706e10d967918650826f0d9409b40138026003c0d1461380ea01bc01141219d6a3d6c09042cd899e1cfc7af42b381663d5a12dcc0f1836096c60b422d8b62160206fc0df059907a615982b5045a0dbc142887b0426083c28c80e50b8a07a2308ceef1c0a2ce2304c87b0a261444109821106da039459c8887026d058e84a80cd02c63fba2feccf71b1d17d672787a8846b08ec11a84388be701e47dc45e985062b3a2ecc2830111173e05b8b39149a063c11741fd82b607f22dcc6fd0b7102261cd80888ab7141c2ad45cb80f2143484040f58a0e0d4c03c80f48b8b05440b08022897705d47eb421f93e6027c4ca421d843a087c25d45a587120e1c48645938ba6164c6be459fa07a35f22c9cf3d0f3507e628a81f91106038c57743f38a7a0fca166c35d059914ce756906888ef11dc79b438b8bba1812121c2eb04850c561c48a5282ab0e4c79081550e1e080207dcdb901f506ee6d281bb20620c5207dc0fb1d22253207dc9550a660e2c14180fb1252079c1cd894d17fa0e440128ad5115e20ec3b540fb8cf20e0c7e78f7d0b9225340128e09115e023405b80fb12310e2e29982bb12aa256449b8593129a009445786791afa0e2c3ca4593926e25544ac89290a930dfc33c90988a6725544ac89430706164c29989370cf225341c88025115e069c2a48918834f059c0d345338cf214ca2c9c955070624a44a18d811a061be44aa8d3705d60e821b0c0df0da20d822c5c6790af50e2e3d0838a8ad33d2433745498bd63924204cf8708121e92095c0d71a290036095800c8a670b9c79f438b833638ec4ae8e39128108c671d817f046104b633b838b025a00ac001853307a60e0c79c8775147914ce1e980030056289a1c5c38b0056000c0888e9114650e2e01580030222289a096c38b0cfa0e2c0158003025a0f4c4cb412d870604b444481310692155454c8f8704ae1be42c685bf0f4242ec292c6350c6e187a280ce1b013a1d6c35f8708871719dc088838a89b70a24011438b871600ac0018a33000600ac2a98a26871719dc08880030056265c5198677000600ac4e68681144e0e2c1a8841906da3ea46c144b18a2212c479044cf82fe18e469244b195fe11f62398126834f0e5405b81a688ef1b443d58f5e805719dc01544538c561bda228c42b1351069e8208e2f03f614440aa8b39034d04b60968a62881f0e4414187f315910fae230814907ab18e4291402b90a600aa1e9c4ed07650cf646b8f03117109ee1a5833c846318e4267402b8056000c0d7c1110291069e1088aff023d012e1c787891c7a03a41f88a710a22329457f804b1ad102260748c0114e100ae001802b011204443e68525138e0fc4288845b1c5e1d0c4f840898056000c0448111034e189c4f841a7a0963cac8668d4082ef01bc091408980061a0464a819d181a1a0404486811d2235441b781a7071e06bc5c08f5b0b2502262a18d408097017c2cf81268057000c015804b0112264c11884ed0a8a1d643ad8d07212e1e84074839b1d363562044c0030111043e6aa847308d50226088873104f5012e044804b022227c42a68f028097043c074839b1ab2178c02584ed1a81012e43b83b7080a) (ReplayFast.packedGroup 6 0x29f422086da835f007c0af90b5135905ee03c826c82bf010c72f80430cee05ec0af828d035d08466768e5920d106be81684d482bf007c021867702f6057c1c18391102606bc4d981650a0e18ac1bc908509a60dcc18083471cd22a645aa8f870b9216fc2c686f90bc6171c3d085812176168431a861e835f0e0c33b81af17be25841268aa4835f231482d87ea82bf19dc4d7815f14162d34283908d1d8a20bc23f897f14123c641db415f835e2f7c4bf80c70ce20e441a982c10d961d6c0af41af803a42320bdc0430b12010c1468043035e08440f082ef05960524274817a85df277438d88e68597084416586a911a50b2e27f871b08220b2c45a80c7028a19c46818b4485970b0c1c1835303ee3f3c2a3868d1efa116430c848f0b921a8c17c82cb1fa218ea165c1e120e61be468187a10dea0824225867085870e0c0b742b388961bd2108c211051b0d4c03c865f1aa630ca135c09d0a8a1d643ad84270d7e0a5474f4211a16a238a0d7c01f008626bc4cf81af042216244d94211803e010c10889b509d20eca108c38309fe12844b081ef83be10fa0d7c9af118a41743f5417b88f20d642328d4082e313fc250404984120036024800d1a3d010e33b80431272007c4d6817102f628120b8c04302e224e409681af1d42173c4be41af8086007c0b9c9ad216a23820b8c04313fe19f400f8043135a27fc1f2893880873a44021415f85de0822021c677003e010c49d891d02be243c0d78171000624f44a083b71a061e842628cec82e3247485a88a3081205a4495415f803e010c48e815f127606bc79c85b3123a42d445181730726161405c84670a6a139c1c181e5073a3f3c7be868d0b9218645698437079e102c0b880cf059506be1c1816f1239057e001902d1281010e00f815f07ca010c096415f82be04b44d78961035e13b427789b507ea26ca0d7c3490f91057e096815f07ca010e75b817b09de010a0afc9af07a615544da87010e3e3b1454589b2808728340278a0a805f0f344fd8f0b1839007e348802f0086057c0d58e5f0cee1844506860912fe18e41a98e3b0f4e1a6400f8a0b02ca156a0afc691005e010c0af81ab9cbe27fa0afc55302be238c5048353035602f40d741ab91c6057c50489d9035606be3fd897e8357238c0af8a0908c20e4c0ff86531416052433b84e91ca9057e2a98db711c625fc1c486771dd2276426a86391c76420c3d280c708b2341c2968a0a808700bc021815f0aa624e409686811c62190c0f7415f808600bc34889ff0cee24ec096815f022228320afc6770ab225fc09883f51415010e01780430aa624e433b815f12fa06ac0888a04835700bc470801d1dd2275a0afc02f0cee24e41c78041035d010e017869113fe24ec096893b0a7e19dc02181110585010e471893b003a2764827853d0cee3ba43d9897f0eb6341c33385c902be0344021821082bf3ba44bf8ec5141613bc22f81aa8087168c29a8081032e20c4005840d08ce10da017c67702be010c0178691051a1a1c28a8e5f143a09ac4c3428d8086397c01786910dae278a135c26b144239242f5840508b61e943d48ef907ce1a6c159426b85f63bba021c677008507be3888d8c8087010c34087112149010e0178691128a04b402186770bd635042768a210d8a261c72481310f4a125450f40438cee057c0178691128a04b44a28e4900861eac510871f14c5010e72485eb0f4a1afc68389e308da25140d98a870cce18642e48043130e2e6c84e8d411e1a287c04684e702723a0a021cb0d0aca2b4c1b8848906c6010c1f9415f805e057c3d881e98d22397c476415f8d2200bc0af82e10d2200bc0af81ef0e220a3433b868103d218b4135428d9bc6129464e852b063d07be01786911b56057a0f4c2e505da23520afc7b111d903d64488a7e81233a7c566808d0fed00be348809102be32bc33b81e9051a07bc20e80f5005d07be2c48e490f521b9c3d386990bd607ba017c5eb1c921e943d387a90d321a6c31c801f1462116c2028325005d07be31c801f05fa27ba00fc1df08f213a41a1801e83d319dc2f58611051a39243d287a90d7e1c6468386e707122b346f885c9087a0e4420e80f5146607a451b845b080a07bc59f443d8c220bf44f8428d8cee182430889930bd63d7c3d486e70c720a3420e898f01ea116c00f8990851b18241464343887a132a0afc55301221a440af8677089e052424f839115ee17ac72486390f561c7c85788f9047e2d341bc82f906da1b641a1449f95ee39243d287ab1a0e1c7c8478acd11ee17248578ad711f1113e00e8af70dae235a0afc5530cee057a115c0310a81057e11588b9089e00744c98e3b0f521a6c0af8f2f131d057e31c845f003e057c4c8444f9a2e25ca115c15d1e4214441c98353017a3ecc1b6822a81231a4404886e90aa619dc22789131e7215644a7853f02ce1c340d384c1125d113e33b812d0ab211b4227849f132218ac2988e490f4a341c1e6852d0a06429c2198387017625ca24fc559132613b4118444f825a15642f58e490f521b9c357828d85fa25ca118c479046101060208535194a127c10040918cee1ba434880910aa617ac72487a50f521eac34d871f051a000c4a7895308b610142a083259df20ace25f844e851b1a4437480910aa60e2472487a51a0e199430c86670b92077c23686d7125e))) (q (q (ReplayFast.packedGroup 6 0x22044c19710de120c0ac82ca800b0a140028089039d00e63c2901f017e42545474005850a073c074839b000a083c1f8851102aa014c23e4005800a04b41428003039e0dac1bd812f044e0d143f4853f0e1a00e427482f11265096e3228604844f00140e7828505160dac097825b06ce0dcc11382a114e1096e142836b0c52188c05f85e11076307a097c12d000604bc48b4219a03a048a0f8c283032d0656096830b0329073e002812d061600140cac00301e302fc0a44075873619841074005839e00142ac846d050a03a43ea839b00ea01bc00480f103e2407c1d7819504320b742ff8dd907f20956217812484330a140f8819506ce0dcc1a2837b0a7e17bc6c382d119360ddc11b83030f260ca432281391b12096c1a1870d04aa130c1dc41958c9e191c18183b681e30a1400281cf0ab211b407487d5073606541428005039e01d4004855908da1f541bd853f0c3218a4311823710760f042ff87710b9204e410c80f10e1a13a42768afd1229086629f80f10e1a2bf410c4195832a407a0f8c6290c46192c41d8602839f0a1400280e908da049a0cac37306ce3e541e98f8d1bf607c2078c6970cc5001600282850faa073c1db82d5032a03c20e7c0051702313c1398c88807314fc38683830e0500161428005064a0524040837b0a7e00e4327864b0c8a073c23382650e1a13a4276841108be22aa132c2850faa100420181b91bf62e1a0e7c39b204e01ec7f28467042e091402a82dd0a32326c7c7883a80730a1400287d5032a30cc0dc8467007106561c9882c807309a46fd83fc800b0a143ea803901e205241428005032a191431c80fc832b09640ca82691c163dd2002c25903720e6c0f3800f0cc2373410782130ada16dc167851d01fa073c002864f06220992078c39b094a404c813846704262cac288851b067500161348dfb1f160c741f380f1000a2da2078c26f04e6315201cc285073614f4685856b05aa0dc43278339022e00e42338ee101e10dc6142853d0e0a0e6c109856b05aa0dc41ef8591006e00e423384fb0c521dc4770883b1ef10dc6142856b067313ec77e41978736300410741958736342c107853d18020d9c1b8400981d20e6c7db8197032a002405a833881eb0e4c07580ed110603d2113c37306ce089a002cb7b16fa00145ba43e7989631047d68be884730b5411c858087bf408c80b43d3844e0a821dcc557043107c60f8821686d70e6c0f3828317fa0e441b5876a876f119c24985db1afd0ebe26d8784848b17bc122430b88be0c2a1bcc05500f50dc633082a102670dcc099434397c6338c2228ce8867700e4219433985121e6204ac47f01290c961cd85a3010221bc39080088603220c0fd42fd9e76394217dc5710c7d0bbe816892485973d4c19342b58a3205b41ec84b8850b3a44165867d002e15ec00b82cb050a00ac00f82fb124a0bbc273841108b23ce448583cb12460bac15a42fb89d20bbe1758084859719dc142801f12420b06816802a851b37ac006428580560a1400b428782723cb2142c677077109b679b89208437268c4e283df12c904be0b2812d078e24d2036c127024a01b405a40f18bb610d2015ce910055012609c86a08057005c00f80f1025e052410d8049005619f440f402b80560d4c136896b0cfa10ac14289a884db2f7c228402b8056249a024c01f002e03c4097821b029227344448165034a0d4c13689970cfa01244fa828587220b0437d8eb0809319f41c083af028a1bec1268d030d7e0124676426d82ca2f7c4fa867d09d5086e4e38a330292086c40f426b86a6172c0a44165825a255a097c0f1002e007c09786eb02c904be33b8165103e000c1358171025e25944e281df08b6101472483e70f4a341c36d848f1be1059623d867d0af609b2097c3530c56059403c8473025e3e1426c907e84db000c23d835304da259c19c8e49134a10843d2426d800605c42cd426b803a1d544644219933613bc48b41af871209aa0d5c389043103c633b80f0830f3a8c17e40f1802e15ec07841838af6005a078c677002e007c07884b3138d03de05d817a81e3013c00f801701e2060c0d584e301ee38141a9833b035e0ebc724895f018e269a07bc46d003e03dc00b801f0672061a0d7c3910bbe394c05d853715861ffc14380cf09f903de1c88e53017603da0d5c01d20b21b920c3c91b09de269a0c1c559010214d41c980f1003a41643a487010e3e060c702835309fe057410180ad001612a403881d8830715143d98f6a81e327140c1818701e225920c3c171091a24820c1caf7119103de142812501ee04a20b9c12d124d010e3ca879d1a061a7467684bb1e19005e021815f035619f4021815f0356007c0af89ad04da05cc00b897d030628042da83b68307057c0b981af002e25f4136801f135a212402181a508da34d42f18d210ce2061c0c180c70fbd05ce00f815f02e509b600f815f135a06bc4248043034a135400b897d07021a1c50083b71a0633b4104826d0a9a0032136c15f035e135400b897d0916057c02181af0d0e280403c866d1c2e163c3444017835e007c0af89ad008602dc402811f0252034400b41af82be06bc4ff8e5f008506be00f815f135a275c0d7816912f906be0af81af0c4e28020d7c15f003e26b41bf81e1008606bc4708a6914060bc473b87610a3e35dc1a386fb091e) (ReplayFast.packedGroup 6 0x1e420083871bb20d1c54e409588e601e4201840106a638141f180a91c2e06e4128406389ce13a4031838700020d4c0f084111f9e427c30c848f1f0a18c4726866f088238fa031c37b000222e44c98e0500f2197c1f180a90c4e263a00ac08906f60054031816906f600041a9838509ce0694438808b0c62010e03c8f8500863a4a045c2071c9a0a34337406382d223e200ac3c700020d4c1c281e109ce13a406381ab049a025400a814519da39dc1d2808b00f2010a00ac37b06a601e432f8015146633b4548803f02ea018c2e281d8802b01e432f83e319da2a440ba8014815300fc77e8022812b09340d580c7078e0dec0008353070a078404a814519da39dc1d2817501162b7c0eb409591ee119c337867119da082419a844718a1022e1c28acd05260cba044d0b501f2022c1bd808881170dec0138ee90e362592044c027134e257c4d18389049a366c1d340779be2427c4af40598ade2e2c4d24015837200546e64013802629fc1b682ff0026068c53f805900be374203aceb31b6e03240a581a280e729c40c7818b01d20e6c03983ae804f000403a808b01120e6c776835300ee009a045c15102c2025203bc00100ea01dc0458151012b0714595408b80020d4c03a80890c52388c03b86231076075c3b8818b04490226286800080eb00041cd83530a1a07740ed815102c2063c43783ae804f0c9c01b823705f6195a002c33d11ed000633b805d00aa009c1c88285050600040028e53000601d479c85510b92022404a8e690706199c73e87948113000c0b9892101ea0eca03ac05d004e0a1400082830722394c001800500aa01d404a8391205a245c1a3853280eb000c49181730c66242a02ec67700020a14013837b09aa015402e8f3905de13a485787591a060ecc136405d80aa009c1428001051e13541c8837b00ba40b444f890b0212074a02ec26d1226202c3654055825a009c0578027050a0a0c09683911ca6013e08884d4804f19dc142837b009e04b40018001004e139c02a805d015216ec04a405da07a022202ac00302e6255c4a985491269009e142837b009e000c000812d0a8a1d6c68380270111013e33b805d011601540008f39009e139c23383cb122e40b4485404f809e0156142812f00ea022c02a800100ba05640a4412f850a0dec045853f00aa1c34000805d01ea04bc0acc4e905dd04be48b8169126903d649284e9124d015604584e7050a03d4040853507260b54233820100120f8c1fc8401079e2d7c02980551076138411b82390bf619043228f951c2103d607a828500ba0dec04582d5025e16942738467050a06a42ff85c91efa16e43ca412f89ce25444898467018e06ac337867119da082431885e302ea034427082dd177217fa07ac08b09ce0a141bd805d0002246c4928921070e104422f889f00ea07bc48540c585e20e9a045c6770115009e013809481170174142837b0002022c06285450eb6341c1ac87591a82009c4978387084e42d4223866705260a54453846d01722eca062c91b12420e1c042809d05ea17246a0889f0bc611b42ff408b81160b0c49781af1225022e2d2891b1242242c280808480eb00fc21d80b91106039c03a405d8cee017404580c51e720f94277800110460e0c07a40c5811601741c187d3000213b427780c501eb0d242aa8a991cd23e1c37c858d0b7e1e84292866e818b209c41183f50fe9022e02e84ef09da0014000808b018a3ce44f7846702f2360c69086cb070e178c68390630ccd0316002805d09da13bc000808b09ce05e46c186c91a421b2c22c85e31a0e03141e5804f132503164c890631599022e4e2804f138d017675b800501ea15143b2869f0aaa000421d81390a8a1d74257808b16ca03140338f390012119c27d805c81eb00142a2875b0d7e0004010821b12ca18ac1438f0c818b06f40e140a9800640b40b24095a05a254a045c111138d02264918d7d123501d62348176807f0a24071840d0152022a01cc4691b0900562db84e0801314d4244889a800b0dec14240018cee0a140028009002a0dac00181e707220a0c315839b03e203ac076800106220abc01c8f11112d00e66ce816d0cc200fc10985190c99000607680eb00023c44191400187220a0c5548f050001005614287d5001100061c882830736079c0f880eb01da21bc4468d7b00024012004c00500120a141cd819501d23ce40978039017e11641448f3901d211aa004c285000a18ac1cd801500ea03a4004846d039e02546bd83af048a03141e68088818b193c32386050c4a176a04ac1e7073618ac0748009039e11b41138f391802355482f8aff0199022629890a3214e02242184075800a0a14315839b00ea02547f285e6812b14c41ec816d1a9e12e4330903880eb0a141cd820f050a0014315801500ea37e42f340758a620f640b68d4f00e9005614280050c560e6c00a80e9012a085c28c8db10a06001204ac285000a00541cd862b01d20024236813318020d9c7c682da811312042ed40158a6218ac1cd801502d6020415380f5064e30046fd8158802b14c4315839b012a00546bd8213056a2caa00ac531073619846aa8089018a0dcc1b38f9514fe3e346fd8015058a10e204ac4f7012a15aa132c3cd08d20fe2113c531060e0c5c1548dfb06ea12e20e7c53107b205b43308159866e12e2004c4f7012a)) (q (ReplayFast.packedGroup 6 0x2d400980f500fa279a05ac38101a2082468186f9074e1ab43654059802a016401880c680b30054018801300b22682056c031008501661c080c50df61c0435f871f19de41542a28139011a03d40564015800a0054068801312e2082468186f91cee0dfc1d286cb1a0e078472683310d160a4c7be40158062004c4b14005806219ac00a8059077602d42a3875b0d7e022400240b5819622e44b98965131e026c5d04059802a19ac097803100b242d405a405980b229ec7729066825f04bc85a88b30c4e22ea097c0311162257c1bf812e816b004c46a88ef08b602d202cc059083d02260098088826f00c40a3412f88be257c17a8d78802b00c43358015026e04bc85a801311d9054635e86bf08ae422209bc8b9216a259200ac0310cd6004c00a8043010342d446a40438026268200ac13702a219ac02181a50a0e122c1c086d30a8e352400a4043802642d41c088f10102010a0a8c1371dd200c433581478026231a09bc0310cd604dc45990b512bd04de3358137179e19ac00988b6826f00c438d88b0825f268c77488c8821311b43f340f58a0a10a2078c031002626e2063c01313420f1c4dd40ad8062004c4de89a112c60dfc040c2f101022aaa031c9e31e062872018c031015a018c0a4853d032236fc13080c700c6004c078845b11dd03c60638031015a018c0a4853d032236fc31884f908fe13741ee8eef01a2126c33787a90d3611542f5827711c9031e01880ad00c605240c881e70a6211fc29e83d70bae102c3a940ad812a02fc056845b00c6004c47740b59dce23bc476809f1dca4152056ce5f002600c40d980bf08b202b2031c01f016a00c41cd83f114e203a403180730a3214440c7818b0a0e047c0b18011075d02d601880af8a0e01e40a940ad9c761bcc3d240778f2a14b2023c53107e229c4039803f00ee146c0c7818b10f6072405a83d9046a011a03bc3f114e200fc28c818f03161972018c01f0062117c03b849b01e100c603b80ad006202a424d814911b623fc81e857e815b007c05680770936052427480af0936052422f822a815f13a400988d5098223ba056c031003e02a67d180a903161f1c43d40a987362cac109814f039a146409b40778062007c031c3f114e203a4288851b031e062c387829d03fa008a018c0311e2e02a40318077015e004c05640318152018c03b8ee90f6600c44fc40af9dd227ba056c67b13cd01de0318077002623c2054c06300ee25dc45e80a91e2e26441da87010e3e1ecc45e40a980c6266c03b88bd012b00c43d9408b91da022677489e281030e040ef8aad074e124437c86f50f421392031c01f00ee126c0a4849b00ee018c3f44077803e03a4039847c80db117c45b406389d20522015c3411c75009e01f806d01ce02d474a80228027009c03b806300020d4c009802b003e057c3f4858909d2271417384e7138a42ac2b182c880ef018c009802b003e057c00080770b12269a03bc1eb215d018e00982c0804f397c000400d8d7e003200ac14514aa003668181e1041208740064013800216240138001002a0e4c0ae806306a601dc2b28171010202242a284e70026075a044c7590eb61e846838d7d1c762732040c9a7018626a203bc02700c601dc0a48031215e151c22f88cc80ef0204044837f073e009c0318001002a022c6cd8077074e1ecc37d85c31195022e1cf87650d3e366c73b40898102009c03186ab1185020601380630002005472f89a3119216746db89c280c7000400a806302e240b4135800080c70224000801500c601de27f83531c0a05741c9808080c70254031808b0002005427f815d00ee0d4c1bf8fcf03ee151c26f8fff0c32127424c834715b23b5204ac01500c6022c000815d076a1be46818ced02ea203a03bc0770a89022e0008e0500c600540ae839306a6397c85a84ff0c4e23dc29a8203001602b4528830c80c7018c044d02d0291018e000801502ba38141a98e5f00c613fc1c980890103020429a8a7f04060db41b980ad001612a45cb81d8811301dc34486ab02ad01de2dc875880c742d446b4043870a05ba00ac0270112005402189a712be230c06386710cde16ac03184e709d201f43ad86890129018e4af80c70ce20e242a2809d0eb616fc35f8d071a3e07d403b84970c363be420b8270808700540448001008622cc4bb8eaf12e60e0c0fb8e1b0a8e42bc273845912f2381403c8f6907c602a434489748087005400081a50712018c2738109015e20f4045863106a6010a057c089002a03d405741098112005405788db01eb031c0d5824d042102be00080af1d5e27bc06381ab0cde18c41a98f3713e213fc02140af86f6235a03ec3890d7e341c7c48d1e80c70e240f0854506b20a943ad86bf1a0e0eac68f81f5001a1994333814700fa163424b80070db61de420384050ba9005600a80010a8a1d6c683909f0c320d4c7e58b64802b0224013800109ce00540318969116213a44b58e0500f2197c1f180a90c4e259a031c0150112009c00083c700c623344e58eaf138a05143d086710cde178c318835308da01e47c28f690bfe188c2ed83e10c722742031c3c709ce13a4031809580023abc04a86b5138d0256000807908e63da47578e0507c602a435a89c280c70dec35a88c8802b022400a8063117a0dec04a899080c700540448062812b0004273809508e6) (ReplayFast.packedGroup 6 0x135405c805709aa015433b8111128902e626a809580aa19dc088805c811319dc044408f928a19ec496406380aa000c45b8911130e010c027897105ea1ef4300808507de116430c84e709de17243708988809f000c02a89110cee013a02cc1c10f65015602a81e880af117c1ea40558cee0254084404d89aa13b400240418d020ffa018c5310cee0f3401883ca8073341c3dd4021879a179c23380711a6a361c1fc401b8f42340c1048ced0ce219bc10e80bc800b005c33b838d0e5e1512001c003025e0084002800300aa005c33b801b09da13bc515819b07ca26f200dc01b004300140a9800300aa010c01c8021000a054c00180550086005c33b85450eb2340c0788059137100e600281530006015402180b9002e19dc50f84ef0072278c0d9809d0b9211b407889b9011e03d201cc61500850086276803914410016001804300ae00140018043002e2adc02a802109de23c438d89e68043001400dc0030cee0082002c0030086015c00d800300aa00142778821143d0016026801b0006010c00b8ab700aa19dc03181490082216c4f181b308be02742e885cd0009018e33b81110005013600d800300aa2084476401b8036013400b800300862adc02a8677021e018c4de89a109de2022087c0170006010c55b805500c626e44de89a109de0e1c3db809c80c71ce4026c0170006010c55b80550cee231c03188ed009a1f4a031c00300aa005c0218ab711aa19dc1cb838700c623c462487590f2a151c0b0854480c7000c33b84ef1d6d00160028b6480b3360c001401b825e000a002c7a308ce13ec6734003802e01640028001003625140018ab70e3624b2001c0050002006c4a2805901f2000c1f589468037016422f80050002016433b801b1042247a002c059021e001433b810900c60bdc0e940058cee001436280170cee00143fc81090f0219dc0ac89c2821f1ce402cc01702be19dc056805900960004078891e80b3043c33b815f009602b40008017156e0164496410f82be054c056810e82bf017400b8677000a04243fc816b0d8a18e40af908282d719dc00fd02d0211005e00f801682c3139c3e141098cee001405684d480833c5c02040c387ea1d9a00bc01702c219dc06180ad050a0424294816b02da012a084c16b0cee0424061416d8cee17ac7248d6f0f4a1164379416b82d6058406180ad050a19dc24689bc82d7030c0568161050a02b448f41098212012a01cc0b908d200e2061c01702c219dc061828515ee231a061c67715ee030a0b2c67712ce056623080be81870584061815902ca19dc00285df15ae231a0b2c161018619dc00284d5116218cc46541598cee00143d88158802b19dc00a87e882b3135433b88b10a462332061c67715ee05840618285118d030e0b080c3119a19dc0ac40c38cee001406184d482c70fd40a441618e46005a0afc45f14f505666af8004807300e42068158800719dc001801d0009056680384f5079a129c30983fb1039055e14181ba82a719dc750804a828f078417e405d80ba229209bc3b70c423c7a097c04300af119c2f383cd0a06129c1fc8057001636143f7887e804712a475d8022825b0ccc140410f80022512084c46d0172179c1e685031b0a099402b87ef19e903d614c8a44818f044402580ad01ea3a840008911018e0efc48f8b9d09ce13a42668948818f02b481680c681eb02b4000804b01ea0424078810e81eb02b400080f5021f40b448f40f5815a000402589451222042407a892d20760512084c0ad0306031a07ac0e9073611b43b58283017617bc10c82d881e303a4341404b815a000402580030086251c4a581891031012e05680010086247c07a804b01e103d608480f5015a000402180f107e2144471789470c4e24b207ac0f5021302b40218001123d03d60568001008603c44a28911128e03d41e3892c81eb1dac2f1845b0f5d03c60568043018d012e05682210006012c53880e9021d03960728c9d00a6049a063c285003e247a05ac079016a197a062c0d10cd5003600686fa817b112c06e80db0dea1a4c263860b03c502d60dc8c32815b01e432f81b904b1022e2ef8ab3011602ec704402b8c7200aa048cbdf0179002679c800880830e3c020408b8d0e190a040c681058d01f600b8a0680c70a3c0024055834a0152021c1a5025900c622c85470eb61afc68380910629001672f8004802b25ac2748968800b005400989e30c4e004c00a80051439005600a80310086004c0404043802601e42398f6910fa08ec0dc8252806302b400ac627000a004c01880591375001602187b30026005400288ec80870054002803100261d6468189b91e8223b200ac0630f66018c00a80310eb2340c7a0804280c7005400280b4802b005402cc2f106fe39dc2518d78802b001409b82f506fe2a6a002c005017205ea002c005002a016400980630d7e1d6c1e18546800b001400a807d00b1001602c8109018a005402c800501a2004c04540c5802a03c2045ca1f0356082203ec0130115016600a8013130d005600280d1002a01f41048d03028a01f485a8059016b004c46a407d815a016400a8031002601f437d86bf1db6231a03ec03100b2004c1da88c680b3005400280d10026016482b82090d96340c37c807d016a116c4f240b587021ab41d3407d81a2082436586bf19de04e41ac9055011a)))) (q (q (q (ReplayFast.packedGroup 6 0x433c90190706219c4c68a2f138228b420284791da21b6c35e87950f4a1b2c3928f0d1d3e09e433782090b5e04fc06e8092801b003472e8055070619e40008a2f145203dc02386a700f9015672e800d00b200045178a29138203dc02a89ea80b300040578998801b397402c800d0702016a02eccad0372330202dc001145e19e42cf86a713d6176403e400d80022704000848b034a132433c800c80b3000472e898c80ab077c33c81451a061e8467682090cde19c426382b2801b0e046c78a75001a1be2012c0a70251006600088f50017004c0a484ff003200040058a228037004c0a48eef00363bb2005c013029213fc00c80130292005c02a8eef1dda126c79483630046009429a82010016014402d8c0716cd009600b80130292015424d80231dda0d8c777819109fe3dcc42c8631004a015e00084c880ab005c00089c10cf200047a08d030df20ed44f5404f800227aa026cb8f1986041c5d8404b8002288a011c02300020eb2021c001138100ce0008efe806300044f982f311f9008e00088fd11be0b9c47540179cbe0056009814909fe00640098149002a1fe414187ed072a13fc00b88751a620ac40558031004603bc35d403187c601c43244017802605241ca84ff002e00c40a781c710b2080427e847080631fb41ca8cf103f61ccc42c40178026052400a87ed05060e540ff84ff103620540558aed03f621640e280391a62097c5ad85f905bd005600080170c6200542118031068a00e45c48033004b19e4012403380022e243f88a0e8063004c0a48017002a21d4776836f1dde3ca41ca84ff1fe606d2012c38319ee0e8a00ac013029213fc00a80198a722d0200ac0130292005c1ce88750fda1b141ca84ff01e607cc25480151bbe0064018802519e2075428884dd07da096a00cc013029200645288064802b00040098149095203cc0ed8f5b099200e45c480150065005e0098149010603cc00981490fda07cc25484ff10b23b741ca8cf109fa005a01cc00111e900ce0008a0f139203545eb40158cf20052018c39503ca056c0a780170a4e0af2012c3950a26121c1848240802b0ea40a68014802f056c0a7822e802b00044db8727139d004e00980151d5e00540ae801306a6005c7598db71a361444012839b1a16352c5244025802e00547598db70192052c1a9815d097a01d464881d70066308a00bc001002a3b240128016803f19e438140178002005400987f906a63b2447e88d10706062433c802f0c321a8c17c83471a2500562a7800100261d2c51186790002004c00a902d1381005600088f50ff202a44f587571451004e00b8ec9003e238400a8685061e26b450181e108f2062431c80d70416004c7554015802e3b2400f852f13fe00540e889ac803f397c00b852f03a2005c764801f00621b1454289b90fba26ea018c01f002e3b2401886790f22345c4d040319d92142c4f1842515ce287200fc0171d922a1446340178002005c03e88eb003b000401240179cbe007400f83531b6e3acc0488d1b011a14440108017006218647fd86a280630e0c33c802fa07a199200bc0011b6e005a010c00111fa240c46f86790b25007e00088f5144619e400f8d1713d5007e00086c50e4e28a200ec001003a0094000801d11a2007c46f800103c223f41b08f36803f0004468818907261b1448181ff120e11e40a3401d800223d44e08a23031203541058d030df20e0c121401b86c63dca00bca35084a27ca00ac6792059004e36586cd0db61a6422484d0800b0d8c109400385060e4420782d3055d000634880050006005c33b80130faa000405681091d5e0eec05f4003800a000408486770026005c1c8800310161ae2001c01b0cee00140098001000602b400e81091162059400a85070041006e33b8005003e0002002c017000a00e41df80050cee012c018804307ea19dc002804b006200bc09883890072077c4de81511a3e050409d868100361e547df8acc808719dc018802f02620e24002804b08da031c0ef89bf1456054468f81410276006c03b4039800a005c021819b0cee00c401c8389000a012c23680c7144206dc2f185ff069a2a3201cc005002e010c33b80c7015a00e2021c677000a031c018804b015a010c0178131009a05f41fa89bc809b19dc0188005015a00bc098804b018e010c1fa8a1e805f00c41c48677000a012c056846d123e054468f8e9f0272023409280d120ae082422b81ab0f2a00bc4a440438cee26fc4a5817d144100e60cd894a806319dc00280170006031c4c580310336258a018c003002e19dc002804b018e262c05689110062261c340803909de04dc4c44039800619dc00280ad1d6e2442018c0030cee001405683e51221001633b8057006201340278043000a1edc7c0400580aa00e43b386770062013c0988043000a0fd44f340398cee00c40278131008601341c4800509da298c775809d0eb600e44f3404f8062013400280550cee3ba4496404d8062015433b805d008604c44788095018500e62e486bf0f963a7a018c00500ae01540018677122225c402183870062151c01c875a8063000c036400580ae015426a804f000a013427384e900ba25243fd8031128d015e02a867700c6015c042808f00b20222042c05700c6015433b805d11da2354021813111e2058c33b84ed14c60214356875a80af) (ReplayFast.packedGroup 6 0xe6c0748a71033600ac2588d0a8043033457f8020805700e471c802b017d00e60cd8a711c7203a4039818b031e06ec023402b9c72012c33c8e39034a00ac0748e39033605f402786830172167c061402b810a02fc011c04b018e016a010ca71033638e4239839b01d2008409983bd06d603a41cd8d0b024e14442d6805302aa03a41cd8c0106ce008433081331aaa0dac68580cd0a322bfc239812508d600ac33a802302c60254048805b02c100ae1ff83b71e0e188c1908616804703a401086611aaa0dac0668473024a02342358aff073630041b3827d026605d402c816d00460354083802b1c7608f43d28aeb1a0e178c296819480470bc41d186fb0dba0a8c14f85c9045241b41ff402181d20e6c776807314e2047c0c5818f0e1e011c1a9809880270074004c0090cf2051c2b380388013002401c835100260aec011882101ba1a0472f807702f20d2c11f8c191d4a32da009c12f0071002605e80ab028e0e0c011803907260024009815d06a613fc6db8eb31a36203c0ee8145011a144c2888d4b0ba6008439581590bc606da004c0390156051c1788008817b00e401180bd1022004a05ec147070600e4011807700121f4c06e877d02d5004e0118013033d022e29883890d7e341c18a81f5159a148430e407f86ae2dca02dc3490cf20e0c02d4063869a012a01fc0bf017a021200ace751d920052016c05f1b9a00b409e80ea805b03ac02f81cb0e163d6c1258e190b4215b401f81010a2214f4584832b1ac20aac03f8c9f07b600b43258572805b104c07c85ff01162d7c7118063005a05046389051188500b6394872d0daa1ddc076810918522ea46428297005904262de82670b0e30aa076cc4b1bca311a03fc56d06ae01fc1be84b50c96124a03fc56d0aee3cc431781be807f072c02f8135033203ac23f8e190ada3d6c0dc807f055620c41bc803f07b503ae6ec840100be072c18f901d1eb60674252824b0ec61dac1fc85ff04aa1bc2041ce7100a9008e084802305c2051c1a3803901060424011813f028e19e41c081e707220d4c0a4839b05062ff43ea849b15aa20ec0cf8d59005e03b407586191552000a0a4c1470cf20e040ac8e490f5a1a7c0b583a2827f008c08482e1010601dc1c4815f028e0d2433c805b87a22a4c7c3856904ae181c2df86370e99008e0558083004601dc09f8147069219e402d825700720a6c004413f827e0422011ce5f028e0d1c08480231cbe051c04180ab070a19e424d819f05e21c0a011c08301560e1408481df004604fe2a9803880470564055827f028e008c33c8e490f4a1eb4345869f07460cc419685eb0bea19ca084c1090106037409f81591cbe051c33c8039029205a40554149828e19e420d413f9cbe03742c58146825f210c0ac4109810601dc06e81091d2200e2084c14707121e1a06bc0d7008501260b980c8803f00240d3805903da060c79c855902ce012400f8349026e1c340ca82310bc619d4131405987060e1c04a401f8012059c2ac81a703da060c0248059003e032202cc00902ce15640d38f3903da060c024839300b219e40bf8137012a1c3423c85d3099e18e439e87450dba1cd4377833f06ba0d7c15186db011a105474e81fa80b31c0c2cf80948093041c084812f07060d242e98ebe801300740a3807706920e0c004847501b9002600e814700ee0d241c186790e060e8c0a486f90df614f43d086bf1a0e39240ac839b0ad61c146858009028a35f474380ab0b9241041418fae801301dc0a38009010601647868049027d032e02583810109027606b80d902a1026630485d900e603a40cb8127023e0dcc1b3828908da0da2018c2f7006102260658ba30132022404e41c185760bac1238f98837b010c410808481bf037c13d41bb8e1e047a0dbce1f02020b8a0dac1470367007402541af8466301c01b8128813f004c3298148811302240a2809f0105022604d8097011106ae2e086f10be102f60a180bc8133026404d809082d705ac0a382eb02b1060e0c180ac835301941f2815083470d1c4a24195859a04da0c8c6751c9106263ca879d1a061a741048ed920a9060e2ac800082fb0fc42888e2e82b729b429d852f1602056c59c8a4e812336e4048408783ca220c043831282f7165c3024177847e019207dc679011d000600080fa82e7000410f417180023e5a0b7c001203105b60008d3682d700045c44165800224a20b1c00110810586000893682bf00043e74159800223aa0a9c00113c1054600089b6829b00044a1414b800221520a3c00111f90516000890282830004231413f8002241a09dc00113a504de0008a388263000450c412f800227f2088c00113a9043e000899c8213000451f4107800228ea07bc001105503d6000896c81e300044e740ef8002272206ec00111a1035600089548193000451a40c78002219a061c001145102fe000894c817b000451640b9800228ba057c00112b902b600089188157000446f40a9800226aa04ec00113ed025600089f2812300044bd408f80022652044c00113310216000898c810700044604077800222ba03ac001142901c6000898480db000450d40658002283a031cbe917ce099c5f9405b8cf2424a02cc3811bb62f0a02ac3631bf9011e025800d801a00041c18e5d145e28a433c868713d60bc42648702801b0e0c72e800d00b6)) (q (ReplayFast.packedGroup 6 0xc402880b7004200d403fc099012100d6410852f014e00d2028c8210012014401ac14100fd00c66dc8821006a0024001800f0062310a01ac0011042008401a808f00c6024404c8032806b14ec2978e290eda293c1b180e10ede00d474540a7822e047410a8c99052233c2029c1190ab9014602880530b2240dc3b640518a763264109805106c640fa00fc821003d027e0108099004201f402b80848123208404a802100ca0b940258609003d005e047809f002d023e0d380210a2a0fa482588210f7e0d5c02581c100f902261fe84ad080102161c186791ff9020e7e083a680f737dc0158e2280e31c3c0664059813201941728094809b016407a807b011e03741c180890122020c3e980ad00e2043c03c808503260634053804d0251021603d808f01ba0e0c02c80f501061f4c0568071021e17cc1a9808480e301ec04780dd0706016407a80830189016603d80fb01ba00840388e490f5a1a7c03d808f07060d1c02c83a2811301ec04780cb01f6022407a837f0fa602b4042835309fe3f3c3328619068e3f342b440cb811203d408780d9001201ec047837f01f603163e98e3b015a1eac368809b818a0822044c07b011e0d1c03d808f01b20024010807105ce0dfc7fe808381f601ee748808480d31a04057806900f60532034ca8502ca0e64034407b872e01a203bc6f90df61e8435f8d070cde19c431a85ab0bca37c45668edb0a1d01a620c80be806f004c05f403386ae30fa018c45d0185003e2338077000211bc2398013001200cc00784590062208403480d70086044c0bc8e26806300cc2338077000211bc239800f001200c403d808d00d20e3434080131c1e0dbc0418b71006e0aba03dc03308e611bc233800f00ee00c4340800908b201ec1028e0f072e0274360407b8002004c086800880ef397c019c47308de119c007804d036a0024009800b0002018c03b8033072a402422c86750bf20ea469886ff011a1ac4778403388de119c2398009001e01340da80130016000403180330dfe116403d403380660e8203dc013000200243588069022a013c04d80c280ef11bc239801308ce0134004800b000201a423784730026119c026800900160004031800f00ee0d5c5c7407788de11cc0098467009a0024005800100c6003c0da83ed1bc601dc0a28cc1089a331c2fb8679199101de009806306ae2f72026c47308de119c026801301850136239846f001e01340da8013010a004c00483450196376c581404d88de11cc009800f00ae30fa018c0890011007600e800a804719e4025400f801e11cc2378009073e04ba007c0230062208423784730026003c00484670186010c7a086cb0e323d2c027804d05da01f2026c821072e055a018c46f08e606d2011c47308de119c00481310012004c000801180460212007c45908de119c23980090bc60044007803100770bb40a8403185da00c403a400f801e17dc239846f08ce09d400481310002399c01181328023119c239846f001204c4000800f040a17dc1cc84190219003e239846f08ce002409880010022003a018c40502563d02008c46f08e6004a007c5e300960d247e14003800611bc0974003826a36e40b6800300ee2f1c0818c50800736e403b81350006045c6dc816d0075000e09a8db902da00c407c816b00063f9403b804c800705b407c8011001e40c40018357174900ee01d8c5080ef03e40988144807700ec22c8b5a8077042c01d813102da2dca01dc077027600ea03bc10b16e6142409e403b80760004098850d08b201dc540867f09e219641c5833301d100ee081845901f206940a3813d0282142401d8077076201ec7f28053177a06c45e6407781f204fc7c1403b828e04f4284810b08b203fc5ad803b00ed051e0a381a508b22e940818117178d051e0858b72828b004c1ab41418696068a09fc67f0a122a042788493154217b46dd878d069e10b47fa413d826205b209dc67f160a10bc55041359b7204c2099c2f3012104c672f812f81f2004c17b804a823f008403a410d804606f2084c65b0cb203a43014105871219a43ca879d1a061a747878d831b7204ea080c40109560ff2076ce49026103ae33c813681d31834116405586de2f6402a40d39b7202aa041c36f06c6020a055c0ab00f20022055c35501f206cc0698009003a02aa069c0d30cf2002417b839f068a007406587030172126c34a807c81bb002406cc01d0109034e1a280090cf215e437c8d03003a3d04021409f8c12027a018c0f9006103361c98300817b053c0ad400d873e0032055c39f0031002e07c800a81330bc41758152812f06a40a6405980e20bac047404d809a01645ae403b835a00ec5b5407783ba0684000407382e2304a011c01d00ee013c039807d0712008c06c85eb078a13cc0614077803a01cc03e8edb05d21b8a039c0770046007403982e1008501de00e804f1db61b0c35886bd0f42025c17980691de60434069801d05e63b6c36186b1012e01a408680d11de6116436f8023071201cc02183990cea124c30285c9088a0a8c13e82d9037240745c8407380463d0436586d10d7e1eac00e80731db6013a039c01d00e62cc406140738bbe3a7c0468af500aa01f40c88e0e804700740114059821604145da403980c602fa015c2fb1f2500861df80e90cd600ac1b5819b01d229c46aa86610042) (ReplayFast.packedGroup 6 0x240008015001e178c00980d50032000c077800501a2082c36586d11a0e1eac337863109f617fc2e48acd009a005c06485590095005e0098acd009a003c0008d7d0cc6025430c801d0cad0016005800900020054007801b0bc6004c16e8127024a40740dc808d0ada15d42ff84fb0b920fe41e4842f000a013482585e0802b004c00080d50032000c69080ee802700540058009001e19d400080230c0a180c00b856d0b32165418d80210d6e038c07382d7002609441ab80870726325c0384021824a049c05880a5203a01bc128889706ad005e0058009001e180c30280d50032000c07780171ca2082c03280d110761a0c2c1857c802f1b443d586cd0dda1b3c373800f01aa006400180ef0c06178c7af810700960b5441d806502ee037a00ac00b0012003c33a800101aa000c077804d00961f446c180eb0d961afc74f808d024a04a453b801508a600c40154001801e005c3dc80170706008c01080010006002c00482f105d600b42a880968003000400580090042156405f4021802e002c004800f000601340198165000200842bd8ab31c0e02ec0228096806701341c187d3000603dc02d40178016002400783830006172400b804d02de19e456687950312087402d8164806300c46c640178cf2005c011900d05e20582016c0030fa602a200bc5c90006177c00080170cf23df43f281a8802f000400786790706002c00480b7072a1f4c00b8e2f024a07ec07381f88047003c011401980060062011c00302da008c0dc803501aa05941c1867900661c0c1d180af0df200b401c87a102ea19c401e8443199d00d601181b902da000c01a80ef006605e40168675007630446098443088a305435b8bbe8077017c1258602805b00e40168443088a3aa4338402d999e304c327802c806b008c0dc816d00060e0c019867907461be43d08039006a333c3278645005a138403940398006332c3278645005a13840b88c10806b110c3384033847a330c02e8443088a331c35b8bdc803b0d5c1c98003001600242c180b7003a38bc09481fb073a145c0378086804705b461f8357155e30c46c68c4706320c5c2d48c4b17d2161c01180310c9e191462280fd093a181c3c185bc8063000c00580090c06181456082ad073a0b5c0924023804600ae30282591eba3632011c64f0c8a363407e8dfb062e0ae2010c00301aa05940b48160802f000c02140159eb6124c80e40138236093c563401185d60212001c0030a06004a001c0111d22004c286816d000601341c480130a1a13ec0088e91002e005406a4017801600241c480210cf2005a009c0110026154c011401380260d4c008402380260d14008800b0012003c010802b0cea008c01880d5006a18ac01987a70dda402c08380c1063500d601880d50016004c01586750012000c0268389068a003c01080eb002a3c3c36383ff0f3e0c6c2e4863d06c900ce018802b0cea0044315800b0012008400d8f7b0ce500c633c802b805600c4005800900060134009834507120e9437d800f03be1be410e8021002e022c02d80008063002c00480211c920192015c00b0012004c001804d071200841a28011001e1e943d387ad0d7e341c376869f1e1a3a7c6f88acd074a04e404686190b9205dc06a825b2016050c08381370a7a2994030808b096e01241c88b99056d004e00580090042004467e800f0006013401b8251186600cc009802b00f600c433a84210d7100ce00580090042003c01b803504a200cc33a812c8067002c00480110c22000c0268cfd004200e403281771c9232b401987a48073002c00480210caa052c02d814c806f354c7ad8400806b002c004801119fa003c010816d006a0484124901b1aa63d6c04485fe806b002c004801119fa05b403c825c8067108402c402380160024010867902ed004e00580090042041c32a806c80230044170800b00120084009804b05d601f2009c0030016002401080131cbe011c7778057187e3ad406982588027002c00480110d0e000c026800f05c2015c1ab8cc30712012c01180c3090a0e9a008c00b0012004404f804a8023002c004800f035e008407282471b19002e0058e5f0022002c4108013013a03e40798e5f006600d400780ff205e1ed201ac00b1042004c04e80f901e600ec5e240138f9a002a008c0f900260044019400b81f2002a019c0f9006d00c61998108803f0bc41d186fb1a0e35f40788085023d007605b839501420d6c70981fa803717ac032401982f203ba00bc3a50df21e840768a931c920532005c0130016012c01c83830cf20e9437d8d071efa3e1c2e485e3001e17fa005c0130012002c098804d018e012c33c90731d3201da00ac1370b4e041a002c56106f9000e0028015000615640094003802a001441080170072000c36280510065000e0028015002e000c41083568007001441080150012000c00b8039187d005e410806b003100561fb80059042007c00b80150a7614bc00d80bd0eda33c405880a510f6001200bc01f002e007c410801d00120244304809e803f36e40188013011e014400f40319b722084018800300a60002018c0310069014e0318032806b20841ab8141187d00c60188db9001100c601880b700a200d40298214806b00c405b803500ce02c402880a500fe014c64c407f8a5e33c43b7820d04450146010807e806b))) (q (q (ReplayFast.packedGroup 4 0x9d4026837b1cbe17240068603066617bc003400d801e00043408603001a13dc00780010d0209d402685e30b82194431880cf02f612dc09c8f0d0d7a1e84339400d80020dec72f868104ea00fc0268f0d0d7a340c00280be800f000c30c842d020a02fa002c0031b06010a000c0050cf200041a380048003001c0058009000a0e0c00083a50df2340c04d40078016004c0018005068e002c33c80070012003c1c18001002a17a4093812901ce038c05980250022003408883911122171401783531cc500460018010802b000c005867900120e0c05482f1003e1c0c088800b0012003c0018027002338140214007800a001c0018151068e0042003c0050cf207840058009001e00141c18001002a005c1478019009a2ab404183a70df21bec681821d0d7e082482a80d101b60234014800702461a9405580a3068e152c6614017801e000400b80ab1eb609447118f5d1b51005e00a800f002e00dc2018dfb16cd005e2868000802b016400580090002005400780190d0e013402b8016803302dc4028128802f00140f083830bfa363c7e78a750c6e1be437d82eb030a060410e86bf012601d200ac0050002002c0048bdf06a6013421082be8027002403c8000800b002c004800100960d4c05a4001800600040778013000a40b408340058016) (ReplayFast.packedGroup 2 0x24040804d0712001c1c685dd0b921a0400786190cd21e7434e81f5011a00347fa860f02020154707400d80063702002ce91001600243408e5f0d1e02fc001804f00fa061c0024007801e36b2001c00b0012000c0208000800700041bd80070002002c00480030d02010c05c854308ed001e00780010d02)) (q (ReplayFast.packedGroup 1 0x19fc000c0010d02002c00482631cbe000c2f1800500d236ac1a2835100fa02e411f878f1ebd00162f180051d22001c00181ab000e21d434083050016) (ReplayFast.packedGroup 0 0x6003c002855f0001001628480008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27031 : (runProg 6 (evenMask 217) (s27031,get4 s27031 0) p27031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h26 h27 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s27031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4155,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),(R Z5512 u26 26),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z7297 u16 16) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z218,Z4535,Z218,Z218⟩,⟨Z1065,(R Z6148 u116 116),Z1065,Z1065⟩,⟨(R u109 Z2115 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z360,Z4870,Z360,Z360⟩,⟨(R u93 Z1287 93),(R Z6460 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u100 Z2279 100),Z3618⟩,⟨⟨(R u27 Z524 27),Z5106,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1503 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5602 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1945 u46 46),(R (R Z7400 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u124 Z2975 124)⟩,⟨⟨Z268,Z4736,Z268,Z268⟩,⟨Z1118,Z6264,Z1118,Z1118⟩,⟨(R Z2157 u46 46),(R (R Z7506 u88 88) u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3357⟩,⟨⟨(R Z401 u80 80),Z4926,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1354,Z6544,Z1354,Z1354⟩,(R u109 Z2322 109),Z3679⟩,⟨⟨(R Z563 u91 91),(R Z5209 u26 26),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1627 u16 16) u31 31),(R (R Z6886 u16 16) u80 80),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,Z2575,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4349,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z953 27),Z5960,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u39 Z1981 39),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z3079 124)⟩,⟨⟨Z292,Z4763,Z292,Z292⟩,⟨Z1164,(R (R Z6318 u16 16) u80 80),Z1164,Z1164⟩,⟨Z2197,(R Z7634 u88 88),Z2197,Z2197⟩,Z3454⟩,⟨⟨Z470,Z4973,Z470,Z470⟩,⟨(R (R u27 Z1385 27) u31 31),Z6624,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,(R (R Z2456 u46 46) u47 47),Z3721⟩,⟨⟨(R Z590 u16 16),(R Z5242 u26 26),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2708 113),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4435 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z999 20),(R (R Z6041 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2045,(R (R Z7449 u16 16) u80 80),Z2045,Z2045⟩,(R u62 Z3169 62)⟩,⟨⟨Z328,(R Z4813 u26 26),Z328,Z328⟩,⟨(R Z1199 u88 88),(R Z6380 u116 116),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,(R Z7770 u116 116),Z2239,Z2239⟩,Z3533⟩,⟨⟨Z499,Z5059,Z499,Z499⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6735,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R Z2487 u80 80),Z3762⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u100 Z1799 100),(R Z7117 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2785 u126 126),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4168,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5533,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7303 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u65 Z233 65),Z4597,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R Z6188 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3318⟩,⟨⟨Z369,Z4889,Z369,Z369⟩,⟨Z1336,(R (R Z6470 u88 88) u116 116),Z1336,Z1336⟩,(R u124 (R u100 Z2285 100) 124),Z3635⟩,⟨⟨(R u27 Z531 27),(R Z5120 u26 26),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6806 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2525 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z5620 u26 26),Z883,Z883⟩,⟨(R Z1950 u46 46),(R (R (R Z7405 u16 16) u80 80) u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 Z2987 124)⟩,⟨⟨Z277,Z4742,Z277,Z277⟩,⟨Z1128,(R (R Z6294 u16 16) u80 80),Z1128,Z1128⟩,⟨Z2170,(R Z7546 u116 116),Z2170,Z2170⟩,Z3375⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4932,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,Z6560,Z1358,Z1358⟩,(R u109 Z2328 109),Z3690⟩,⟨⟨Z568,Z5216,Z568,Z568⟩,⟨(R (R Z1631 u16 16) u31 31),(R (R (R Z6940 u16 16) u80 80) u116 116),(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,(R u49 Z2579 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4369 u26 26),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z5970 u16 16) u80 80),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u39 Z1989 39),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z3090 124)⟩,⟨⟨Z296,Z4773,Z296,Z296⟩,⟨(R Z1172 u31 31),(R (R Z6324 u16 16) u80 80),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2209,(R Z7642 u88 88),Z2209,Z2209⟩,Z3460⟩,⟨⟨(R Z482 u26 26),(R Z4984 u26 26),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u27 Z1419 27),Z6645,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R (R Z2461 u16 16) u46 46),Z3729⟩,⟨⟨Z595,Z5263,Z595,Z595⟩,⟨(R Z1735 u36 36),(R (R Z7073 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2734,Z4024⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4451 u26 26),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1003 20),Z6076,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z2069 100),(R (R Z7453 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z334,Z4820,Z334,Z334⟩,⟨Z1204,Z6412,Z1204,Z1204⟩,⟨Z2243,Z7802,Z2243,Z2243⟩,Z3542⟩,⟨⟨Z503,Z5066,Z503,Z503⟩,⟨(R u93 Z1487 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2497 49),Z3767⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5437 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1846 100),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u63 (R u39 Z2804 39) 63),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z5552,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1920 u103 103),(R Z7334 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z255,Z4604,Z255,Z255⟩,⟨Z1098,Z6208,Z1098,Z1098⟩,⟨Z2140,(R Z7489 u88 88),Z2140,Z2140⟩,Z3326⟩,⟨⟨(R Z377 u16 16),(R Z4908 u26 26),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1344,(R Z6484 u88 88),Z1344,Z1344⟩,(R u109 Z2313 109),Z3647⟩,⟨⟨Z545,Z5141,Z545,Z545⟩,⟨(R u93 Z1531 93),(R Z6820 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z5718,Z929,Z929⟩,⟨Z1971,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1971,Z1971⟩,Z2999⟩,⟨⟨Z284,Z4751,Z284,Z284⟩,⟨(R Z1143 u88 88),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,(R Z7573 u88 88),Z2183,Z2183⟩,Z3395⟩,⟨⟨(R u65 Z440 65),Z4957,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1364 27),(R Z6578 u116 116),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u109 Z2360 109),Z3706⟩,⟨⟨Z575,Z5226,Z575,Z575⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6971 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2612 113),Z3975⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4385,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z991 20),Z5988,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7436 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z300,Z4779,Z300,Z300⟩,⟨Z1187,(R (R Z6330 u16 16) u80 80),Z1187,Z1187⟩,⟨(R Z2215 u47 47),(R Z7672 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3465⟩,⟨⟨Z488,Z5005,Z488,Z488⟩,⟨(R u124 Z1452 124),(R Z6664 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2472,Z3738⟩,⟨⟨Z611,Z5292,Z611,Z611⟩,⟨(R u100 Z1751 100),(R (R Z7080 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u62 Z2752 62),Z4031⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4525,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z1007 20),Z6108,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z2074 100),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩,⟨⟨(R Z349 u103 103),(R Z4831 u26 26),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1212 20),(R Z6426 u116 116),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R Z2266 u36 36) u60 60),Z3589⟩,⟨⟨Z507,(R Z5089 u26 26),Z507,Z507⟩,⟨(R u93 Z1492 93),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2508 113),Z3774⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5458,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u100 Z1855 100),(R (R Z7195 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z2839 u103 103) u127 127),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4209,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1936,Z7352,Z1936,Z1936⟩,Z2946⟩,⟨⟨Z262,Z4675,Z262,Z262⟩,⟨Z1108,(R (R Z6236 u16 16) u80 80),Z1108,Z1108⟩,⟨Z2150,(R Z7495 u116 116),Z2150,Z2150⟩,Z3333⟩,⟨⟨Z383,Z4916,Z383,Z383⟩,⟨Z1348,(R Z6512 u116 116),Z1348,Z1348⟩,(R u109 Z2318 109),Z3672⟩,⟨⟨(R Z559 u91 91),Z5160,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1582 93),Z6831,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2555 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),Z5733,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1975,(R (R (R Z7417 u16 16) u80 80) u116 116),Z1975,Z1975⟩,(R u63 (R u27 Z3018 27) 63)⟩,⟨⟨Z288,Z4757,Z288,Z288⟩,⟨(R Z1147 u88 88),(R (R Z6312 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,Z7603,Z2187,Z2187⟩,Z3433⟩,⟨⟨Z459,(R Z4966 u26 26),Z459,Z459⟩,⟨(R u27 Z1376 27),Z6593,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u109 Z2409 109),Z3712⟩,⟨⟨Z585,(R Z5236 u26 26),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7011,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2617 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4404,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z995 20),Z6012,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2030,(R (R Z7443 u16 16) u80 80),Z2030,Z2030⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R u39 Z310 39),Z4804,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1195 u88 88),(R (R Z6344 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2235,(R Z7742 u116 116),Z2235,Z2235⟩,Z3512⟩,⟨⟨Z495,Z5024,Z495,Z495⟩,⟨(R u29 Z1470 29),Z6680,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2483 u80 80),Z3758⟩,⟨⟨Z615,Z5420,Z615,Z615⟩,⟨Z1756,(R Z7101 u116 116),Z1756,Z1756⟩,(R u120 Z2764 120),Z4063⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4531,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1014 20),(R Z6124 u88 88),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u45 Z2084 45),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨Z353,Z4852,Z353,Z353⟩,⟨Z1254,Z6440,Z1254,Z1254⟩,Z2272,Z3614⟩,⟨⟨(R u27 Z518 27),Z5096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1497 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2513 113),Z3810⟩,⟨⟨Z715,Z5488,Z715,Z715⟩,⟨(R (R u100 Z1865 100) u116 116),Z7238,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u120 Z2880 120),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4163,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z722,(R Z5514 u26 26),Z722,Z722⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z7298 u16 16) u80 80),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z6152,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z363,Z4871,Z363,Z363⟩,⟨(R u93 Z1299 93),(R Z6462 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u124 (R u100 Z2282 100) 124),Z3619⟩,⟨⟨Z525,Z5109,Z525,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6794 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2522,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4225,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5603 u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1946 u46 46),(R (R Z7402 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u124 Z2976 124)⟩,⟨⟨Z270,Z4737,Z270,Z270⟩,⟨Z1119,Z6268,Z1119,Z1119⟩,⟨(R Z2158 u46 46),(R Z7508 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3361⟩,⟨⟨(R Z402 u88 88),Z4928,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,(R Z6548 u116 116),Z1355,Z1355⟩,(R u109 Z2323 109),Z3680⟩,⟨⟨(R Z564 u91 91),Z5211,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R Z1628 u31 31),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R u49 Z2576 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z954 27),Z5964,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u39 Z1983 39),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3082 124)⟩,⟨⟨Z293,Z4769,Z293,Z293⟩,⟨Z1167,(R (R Z6320 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2198,(R Z7635 u88 88),Z2198,Z2198⟩,Z3455⟩,⟨⟨Z472,Z4974,Z472,Z472⟩,⟨(R (R u27 Z1386 27) u31 31),(R Z6632 u116 116),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3722⟩,⟨⟨(R Z591 u16 16),Z5259,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7069 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2719 113),Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4443 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1000 20),Z6052,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z7450 u16 16) u80 80),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩,⟨⟨Z329,Z4815,Z329,Z329⟩,⟨Z1200,(R Z6402 u88 88),Z1200,Z1200⟩,⟨Z2240,Z7781,Z2240,Z2240⟩,Z3536⟩,⟨⟨Z500,(R Z5060 u26 26),Z500,Z500⟩,⟨(R u93 Z1484 93),(R Z6736 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2493 49),Z3763⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5432 u26 26),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u100 Z1800 100),Z7157,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2787,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4170,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z750 u31 31) u47 47),Z5535,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u109 Z1905 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2907 49)⟩,⟨⟨Z244,Z4599,Z244,Z244⟩,⟨(R u93 Z1083 93),Z6192,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,(R (R Z7481 u16 16) u80 80),Z2136,Z2136⟩,Z3323⟩,⟨⟨Z372,Z4904,Z372,Z372⟩,⟨Z1341,(R (R Z6472 u88 88) u116 116),Z1341,Z1341⟩,(R u124 Z2287 124),Z3639⟩,⟨⟨Z539,(R Z5121 u26 26),Z539,Z539⟩,⟨(R u93 Z1527 93),Z6811,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2526 49),Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4233,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u26 26),(R Z5632 u26 26),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1963,(R (R Z7408 u16 16) u80 80),Z1963,Z1963⟩,(R u124 Z2988 124)⟩,⟨⟨Z281,Z4744,Z281,Z281⟩,⟨Z1139,(R (R Z6298 u16 16) u80 80),Z1139,Z1139⟩,⟨Z2176,(R Z7553 u116 116),Z2176,Z2176⟩,Z3378⟩,⟨⟨(R u1 Z408 1),Z4952,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6561,Z1359,Z1359⟩,(R u109 Z2356 109),Z3691⟩,⟨⟨Z569,Z5217,Z569,Z569⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6942 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2586 49),Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4377,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5972 u16 16) u80 80),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u39 Z1993 39),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3091 124)⟩,⟨⟨Z297,Z4775,Z297,Z297⟩,⟨(R Z1173 u31 31),(R (R (R Z6325 u16 16) u80 80) u116 116),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R Z2210 u47 47),(R Z7659 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3462⟩,⟨⟨(R Z483 u26 26),(R Z4985 u26 26),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R Z6656 u116 116),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,Z2466,Z3733⟩,⟨⟨Z599,Z5278,Z599,Z599⟩,⟨(R Z1736 u36 36),(R (R Z7074 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u62 Z2742 62),Z4027⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4452 u26 26),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z1004 20),(R Z6080 u116 116),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u120 Z2070 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u63 Z3216 63)⟩,⟨⟨Z340,Z4821,Z340,Z340⟩,⟨(R u20 Z1206 20),Z6416,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2246,Z3572⟩,⟨⟨Z504,Z5067,Z504,Z504⟩,⟨(R u93 Z1488 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2505 49),Z3769⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5438 u26 26),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1848 100),(R (R Z7191 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 (R u39 Z2807 39) 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4197,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z5553,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1924,(R Z7335 u88 88),Z1924,Z1924⟩,(R u113 Z2934 113)⟩,⟨⟨Z256,Z4651,Z256,Z256⟩,⟨Z1099,(R Z6212 u116 116),Z1099,Z1099⟩,⟨Z2144,Z7490,Z2144,Z2144⟩,Z3327⟩,⟨⟨(R Z378 u16 16),Z4910,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1345,(R Z6488 u88 88),Z1345,Z1345⟩,(R u109 Z2314 109),Z3649⟩,⟨⟨Z547,Z5142,Z547,Z547⟩,⟨(R u93 Z1532 93),(R (R Z6823 u88 88) u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4315,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),Z5719,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1972,(R (R Z7412 u16 16) u80 80),Z1972,Z1972⟩,(R u63 Z3011 63)⟩,⟨⟨Z285,Z4753,Z285,Z285⟩,⟨(R Z1144 u88 88),(R (R Z6308 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,(R Z7577 u88 88),Z2184,Z2184⟩,Z3399⟩,⟨⟨(R u65 Z446 65),Z4959,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1369 27),(R Z6580 u116 116),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u109 Z2362 109),Z3707⟩,⟨⟨Z579,Z5228,Z579,Z579⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6974 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2613 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4399,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z992 20),Z5996,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7437 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u39 Z307 39),Z4799,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1191,(R (R Z6332 u16 16) u80 80),Z1191,Z1191⟩,⟨Z2224,(R (R Z7677 u88 88) u116 116),Z2224,Z2224⟩,Z3467⟩,⟨⟨Z489,Z5006,Z489,Z489⟩,⟨(R u124 Z1455 124),(R Z6668 u116 116),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2473,Z3739⟩,⟨⟨(R Z612 u80 80),Z5293,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u100 Z1752 100),(R (R Z7081 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 Z2754 62),Z4032⟩⟩,⟨⟨⟨Z178,Z4527,Z178,Z178⟩,⟨(R u20 Z1008 20),(R (R Z6110 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z7464 u16 16) u80 80),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩,⟨⟨(R Z350 u103 103),(R Z4832 u26 26),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1213 20),(R Z6428 u116 116),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2269,Z3591⟩,⟨⟨Z509,Z5091,Z509,Z509⟩,⟨(R u93 Z1493 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2509 113),Z3793⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5459,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u100 Z1857 100),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u120 Z2868 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1937,(R Z7387 u116 116),Z1937,Z1937⟩,(R u62 Z2952 62)⟩,⟨⟨Z263,Z4676,Z263,Z263⟩,⟨Z1111,Z6244,Z1111,Z1111⟩,⟨Z2151,Z7497,Z2151,Z2151⟩,Z3335⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨Z1349,Z6524,Z1349,Z1349⟩,(R u109 Z2319 109),Z3674⟩,⟨⟨Z560,Z5172,Z560,Z560⟩,⟨(R u93 Z1593 93),(R Z6833 u116 116),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z5738,Z934,Z934⟩,⟨Z1976,(R (R Z7421 u16 16) u80 80),Z1976,Z1976⟩,(R u124 Z3028 124)⟩,⟨⟨Z289,Z4759,Z289,Z289⟩,⟨Z1148,(R (R Z6313 u16 16) u80 80),Z1148,Z1148⟩,⟨Z2188,Z7604,Z2188,Z2188⟩,Z3434⟩,⟨⟨Z460,Z4968,Z460,Z460⟩,⟨(R u27 Z1380 27),(R Z6606 u116 116),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u109 Z2412 109),Z3716⟩,⟨⟨(R Z586 u16 16),(R Z5238 u26 26),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7021,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2626 u116 116),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4425 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z996 20),Z6016,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u39 Z2032 39),(R (R Z7444 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R u39 Z315 39),Z4806,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1196 u88 88),(R (R Z6345 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2236,(R Z7748 u116 116),Z2236,Z2236⟩,Z3521⟩,⟨⟨Z496,Z5036,Z496,Z496⟩,⟨(R u29 Z1471 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R Z2484 u80 80),Z3759⟩,⟨⟨(R Z616 u80 80),Z5422,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1763,Z7106,Z1763,Z1763⟩,(R u120 Z2772 120),Z4065⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4532,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1015 20),Z6132,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u45 Z2089 45),(R (R Z7469 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u63 Z3274 63)⟩,⟨⟨Z354,Z4853,Z354,Z354⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z6452 u88 88),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,(R u124 (R u100 Z2276 100) 124),Z3615⟩,⟨⟨Z519,Z5097,Z519,Z519⟩,⟨(R u93 Z1498 93),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2514 113),Z3813⟩,⟨⟨(R Z718 u80 80),Z5489,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u100 Z1866 100),Z7265,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u120 (R Z2887 u116 116) 120),(R Z4139 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4164,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z724,(R Z5515 u26 26),Z724,Z724⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,⟨⟨(R u65 Z227 65),Z4595,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z6156,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u120 Z3310 120)⟩,⟨⟨Z365,Z4883,Z365,Z365⟩,⟨(R Z1304 u91 91),(R Z6464 u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u100 Z2283 100),Z3620⟩,⟨⟨(R u27 Z529 27),Z5110,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u29 Z1508 29),Z6795,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2523 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4227,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5618 u26 26),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1948 u46 46),(R (R Z7403 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2982⟩,⟨⟨Z275,(R Z4738 u26 26),Z275,Z275⟩,⟨Z1121,Z6284,Z1121,Z1121⟩,⟨(R Z2159 u46 46),(R Z7516 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3372⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4930,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,Z6552,Z1356,Z1356⟩,(R u109 Z2324 109),Z3682⟩,⟨⟨Z565,Z5213,Z565,Z565⟩,⟨(R (R Z1629 u16 16) u31 31),(R (R Z6935 u16 16) u80 80),(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,(R u49 Z2577 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4351,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,Z5968,Z981,Z981⟩,⟨(R u39 Z1984 39),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3085 124)⟩,⟨⟨Z294,Z4770,Z294,Z294⟩,⟨(R Z1169 u31 31),(R (R Z6321 u16 16) u80 80),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2199,(R (R Z7637 u88 88) u116 116),Z2199,Z2199⟩,Z3456⟩,⟨⟨Z474,(R Z4980 u26 26),Z474,Z474⟩,⟨Z1413,Z6636,Z1413,Z1413⟩,(R (R (R Z2458 u16 16) u46 46) u47 47),Z3724⟩,⟨⟨Z593,Z5261,Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2720 113),Z4016⟩⟩,⟨⟨⟨Z139,(R Z4447 u26 26),Z139,Z139⟩,⟨(R u20 Z1001 20),(R Z6056 u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z2067 100),(R (R Z7451 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z331,Z4817,Z331,Z331⟩,⟨(R u20 Z1202 20),(R Z6404 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2241,(R Z7786 u116 116),Z2241,Z2241⟩,Z3538⟩,⟨⟨Z501,Z5062,Z501,Z501⟩,⟨(R u93 Z1485 93),(R Z6742 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2495 49),Z3764⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5434 u26 26),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1817 u103 103),(R (R Z7173 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u63 (R u39 Z2801 39) 63),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4171,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z767,Z5536,Z767,Z767⟩,⟨(R u109 Z1906 109),(R (R Z7306 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4602,Z247,Z247⟩,⟨Z1091,Z6196,Z1091,Z1091⟩,⟨Z2138,(R (R Z7484 u16 16) u80 80),Z2138,Z2138⟩,Z3324⟩,⟨⟨(R Z374 u16 16),Z4906,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1342,(R Z6478 u88 88),Z1342,Z1342⟩,(R u124 (R u100 Z2288 100) 124),Z3642⟩,⟨⟨Z542,(R Z5122 u26 26),Z542,Z542⟩,⟨(R u93 Z1528 93),Z6817,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2527 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4234,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5633 u26 26),Z926,Z926⟩,⟨Z1966,(R (R Z7409 u16 16) u80 80),Z1966,Z1966⟩,Z2992⟩,⟨⟨Z282,Z4745,Z282,Z282⟩,⟨Z1140,(R (R Z6300 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2177,(R Z7567 u88 88),Z2177,Z2177⟩,Z3392⟩,⟨⟨(R u1 Z415 1),(R Z4953 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1362 27),Z6564,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2357 109),Z3694⟩,⟨⟨Z573,(R Z5222 u26 26),Z573,Z573⟩,⟨(R Z1655 u80 80),(R (R Z6944 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2588 49),Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4379,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z988 u91 91),Z5980,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u39 Z1996 39),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3094 124)⟩,⟨⟨Z298,Z4777,Z298,Z298⟩,⟨(R Z1174 u31 31),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R Z2211 u47 47),(R Z7662 u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3463⟩,⟨⟨(R Z485 u26 26),(R Z4986 u26 26),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u20 Z1430 20),(R Z6658 u116 116),(R u20 Z1430 20),(R u20 Z1430 20)⟩,Z2467,Z3735⟩,⟨⟨Z605,Z5279,Z605,Z605⟩,⟨(R u100 Z1749 100),(R (R Z7075 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u62 Z2743 62),Z4028⟩⟩,⟨⟨⟨Z172,Z4519,Z172,Z172⟩,⟨(R u20 Z1005 20),Z6084,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u120 Z2072 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩,⟨⟨Z343,(R Z4827 u26 26),Z343,Z343⟩,⟨(R u20 Z1207 20),Z6420,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2249,Z3575⟩,⟨⟨Z505,Z5068,Z505,Z505⟩,⟨(R u93 Z1489 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z3771⟩,⟨⟨Z671,Z5455,Z671,Z671⟩,⟨(R u100 Z1851 100),(R (R Z7192 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u120 Z2817 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z5554,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1931,(R Z7339 u88 88),Z1931,Z1931⟩,(R u113 Z2939 113)⟩,⟨⟨Z260,Z4655,Z260,Z260⟩,⟨Z1105,Z6224,Z1105,Z1105⟩,⟨Z2145,Z7492,Z2145,Z2145⟩,Z3328⟩,⟨⟨(R Z379 u16 16),Z4914,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1346,Z6496,Z1346,Z1346⟩,(R u109 Z2315 109),Z3651⟩,⟨⟨Z551,Z5143,Z551,Z551⟩,⟨(R u93 Z1534 93),(R Z6824 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2553 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4319 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),Z5720,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1973,(R (R Z7415 u16 16) u80 80),Z1973,Z1973⟩,(R u63 (R u27 Z3012 27) 63)⟩,⟨⟨Z286,Z4754,Z286,Z286⟩,⟨(R Z1145 u88 88),(R (R Z6309 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,(R Z7582 u116 116),Z2185,Z2185⟩,Z3413⟩,⟨⟨(R u65 Z447 65),Z4960,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1370 27),Z6584,(R u27 Z1370 27),(R u27 Z1370 27)⟩,(R u109 Z2364 109),Z3708⟩,⟨⟨Z580,Z5229,Z580,Z580⟩,⟨Z1659,Z6984,Z1659,Z1659⟩,(R u113 Z2614 113),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4401,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z993 20),Z6000,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R (R Z7438 u16 16) u80 80) u116 116),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u124 Z3101 124)⟩,⟨⟨Z308,(R Z4800 u26 26),Z308,Z308⟩,⟨Z1193,(R (R Z6338 u16 16) u80 80),Z1193,Z1193⟩,⟨Z2229,(R Z7684 u88 88),Z2229,Z2229⟩,Z3489⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨(R u124 Z1458 124),(R Z6672 u116 116),(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2475,Z3741⟩,⟨⟨(R Z613 u80 80),Z5298,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u100 Z1753 100),(R Z7095 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2757 u56 56),Z4051⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4528,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1009 20),Z6120,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u120 Z2076 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3264⟩,⟨⟨(R Z351 u103 103),(R Z4833 u26 26),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1215,Z6432,Z1215,Z1215⟩,(R u100 Z2270 100),Z3595⟩,⟨⟨Z512,Z5093,Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2511 113),Z3794⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5475,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u100 Z1859 100),(R (R Z7199 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u120 Z2869 120),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5599 u26 26),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1940,(R (R Z7398 u16 16) u80 80),Z1940,Z1940⟩,(R u62 Z2963 62)⟩,⟨⟨Z265,Z4733,Z265,Z265⟩,⟨Z1114,(R Z6248 u88 88),Z1114,Z1114⟩,⟨Z2152,(R Z7501 u88 88),Z2152,Z2152⟩,Z3337⟩,⟨⟨Z392,Z4923,Z392,Z392⟩,⟨Z1351,Z6540,Z1351,Z1351⟩,(R u109 Z2320 109),Z3675⟩,⟨⟨(R Z561 u91 91),Z5178,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6863 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u113 Z2558 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z5796,Z936,Z936⟩,⟨(R u39 Z1978 39),(R (R Z7422 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z290,Z4761,Z290,Z290⟩,⟨Z1155,(R (R Z6316 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2189,Z7610,Z2189,Z2189⟩,Z3451⟩,⟨⟨Z463,Z4970,Z463,Z463⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z6608 u116 116),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,(R u109 Z2421 109),Z3718⟩,⟨⟨(R Z587 u16 16),(R Z5240 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7053 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4427 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z997 20),Z6020,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u39 Z2034 39),(R (R Z7445 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u39 Z318 39),Z4807,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1197 u88 88),(R (R Z6346 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2237,Z7750,Z2237,Z2237⟩,Z3528⟩,⟨⟨Z497,Z5042,Z497,Z497⟩,⟨(R u29 Z1477 29),Z6720,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2485 u80 80),Z3760⟩,⟨⟨(R Z617 u80 80),Z5424,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1765,(R Z7107 u88 88),Z1765,Z1765⟩,(R u120 Z2773 120),Z4067⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4533,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z6136,Z1042,Z1042⟩,⟨Z2107,(R (R Z7470 u16 16) u80 80),Z2107,Z2107⟩,(R u62 Z3280 62)⟩,⟨⟨Z356,Z4854,Z356,Z356⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z6456 u88 88),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R u100 Z2277 100),Z3616⟩,⟨⟨(R u27 Z520 27),(R Z5102 u26 26),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u93 Z1499 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2515 113),Z3814⟩,⟨⟨(R Z719 u80 80),Z5494,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4167,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z5516 u26 26),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7300 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z232 65),Z4596,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z6164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨Z366,Z4884,Z366,Z366⟩,⟨Z1335,(R Z6468 u88 88),Z1335,Z1335⟩,(R u124 Z2284 124),Z3633⟩,⟨⟨Z530,(R Z5116 u26 26),Z530,Z530⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6799,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2524 49),Z3845⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4229,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5619 u26 26),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1949 u46 46),(R (R Z7404 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 Z2986 124)⟩,⟨⟨Z276,Z4740,Z276,Z276⟩,⟨Z1127,Z6288,Z1127,Z1127⟩,⟨(R Z2161 u46 46),(R Z7533 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3373⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4931,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,Z6556,Z1357,Z1357⟩,(R u109 Z2325 109),Z3684⟩,⟨⟨Z567,Z5215,Z567,Z567⟩,⟨(R (R Z1630 u16 16) u31 31),(R (R Z6938 u16 16) u80 80),(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,(R u49 Z2578 49),Z3883⟩⟩,⟨⟨⟨Z87,Z4352,Z87,Z87⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5969 u16 16) u80 80),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u39 Z1987 39),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3088 124)⟩,⟨⟨Z295,(R Z4771 u26 26),Z295,Z295⟩,⟨(R Z1170 u31 31),(R (R Z6322 u16 16) u80 80),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2205,(R Z7639 u88 88),Z2205,Z2205⟩,Z3458⟩,⟨⟨Z477,(R Z4982 u26 26),Z477,Z477⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6644,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,(R (R (R Z2459 u16 16) u46 46) u47 47),Z3726⟩,⟨⟨Z594,Z5262,Z594,Z594⟩,⟨(R Z1733 u36 36),(R (R Z7071 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2731,Z4023⟩⟩,⟨⟨⟨Z141,(R Z4449 u26 26),Z141,Z141⟩,⟨(R u20 Z1002 20),Z6074,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z7452 u16 16) u80 80),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z332,Z4819,Z332,Z332⟩,⟨Z1203,Z6408,Z1203,Z1203⟩,⟨Z2242,(R Z7797 u116 116),Z2242,Z2242⟩,Z3540⟩,⟨⟨Z502,Z5064,Z502,Z502⟩,⟨(R u93 Z1486 93),Z6744,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2496 49),Z3765⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5436 u26 26),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1845 100),(R (R Z7188 u16 16) u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u39 Z2803 39),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4172,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z5537,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u109 Z1917 109),Z7331,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z251,Z4603,Z251,Z251⟩,⟨Z1095,Z6204,Z1095,Z1095⟩,⟨Z2139,(R (R Z7486 u16 16) u80 80),Z2139,Z2139⟩,Z3325⟩,⟨⟨(R Z375 u16 16),Z4907,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,(R Z6480 u88 88),Z1343,Z1343⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3644⟩,⟨⟨Z543,Z5139,Z543,Z543⟩,⟨(R u93 Z1529 93),(R Z6818 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2528 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R Z5638 u26 26),Z927,Z927⟩,⟨Z1969,(R (R Z7410 u16 16) u80 80),Z1969,Z1969⟩,(R Z2997 u126 126)⟩,⟨⟨Z283,Z4746,Z283,Z283⟩,⟨(R Z1142 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2179,(R (R Z7572 u88 88) u116 116),Z2179,Z2179⟩,Z3393⟩,⟨⟨(R u65 Z434 65),Z4955,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z6568,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u109 Z2359 109),Z3704⟩,⟨⟨Z574,Z5224,Z574,Z574⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6945 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2589 49),Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4380,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z990 20),(R Z5984 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3097 124)⟩,⟨⟨Z299,Z4778,Z299,Z299⟩,⟨Z1186,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1186,Z1186⟩,⟨(R Z2212 u47 47),(R Z7666 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3464⟩,⟨⟨Z486,Z5003,Z486,Z486⟩,⟨Z1451,(R Z6660 u116 116),Z1451,Z1451⟩,Z2469,Z3737⟩,⟨⟨Z607,Z5280,Z607,Z607⟩,⟨(R u100 Z1750 100),(R (R Z7078 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u62 Z2751 62),Z4029⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4520,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1006 20),Z6088,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R Z7461 u16 16) u80 80),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩,⟨⟨(R Z348 u103 103),(R Z4829 u26 26),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1209,Z6424,Z1209,Z1209⟩,Z2255,Z3579⟩,⟨⟨Z506,Z5088,Z506,Z506⟩,⟨(R u93 Z1490 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),Z3773⟩,⟨⟨(R Z692 u16 16),Z5457,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u100 Z1853 100),(R (R Z7194 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u120 Z2820 120),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4203 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z5566,Z776,Z776⟩,⟨Z1934,(R Z7342 u88 88),Z1934,Z1934⟩,Z2942⟩,⟨⟨Z261,Z4656,Z261,Z261⟩,⟨Z1107,(R (R Z6233 u16 16) u80 80),Z1107,Z1107⟩,⟨Z2146,Z7494,Z2146,Z2146⟩,Z3331⟩,⟨⟨Z380,Z4915,Z380,Z380⟩,⟨Z1347,Z6504,Z1347,Z1347⟩,(R u109 Z2316 109),Z3671⟩,⟨⟨Z556,Z5159,Z556,Z556⟩,⟨(R u93 Z1581 93),(R Z6828 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),Z5732,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1974,(R (R Z7416 u16 16) u80 80),Z1974,Z1974⟩,(R u63 (R u27 Z3017 27) 63)⟩,⟨⟨Z287,(R Z4755 u26 26),Z287,Z287⟩,⟨Z1146,(R (R Z6310 u16 16) u80 80),Z1146,Z1146⟩,⟨Z2186,Z7587,Z2186,Z2186⟩,Z3417⟩,⟨⟨Z455,Z4961,Z455,Z455⟩,⟨(R u27 Z1375 27),Z6588,(R u27 Z1375 27),(R u27 Z1375 27)⟩,(R Z2381 u126 126),Z3710⟩,⟨⟨Z581,Z5230,Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7009,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2616 113),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4403,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z994 20),(R Z6008 u116 116),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z7442 u16 16) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨(R u39 Z309 39),Z4802,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1194,(R (R Z6342 u16 16) u80 80),Z1194,Z1194⟩,⟨Z2232,Z7734,Z2232,Z2232⟩,Z3496⟩,⟨⟨Z492,Z5023,Z492,Z492⟩,⟨(R (R Z1460 u84 84) u91 91),Z6676,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,Z2478,Z3756⟩,⟨⟨(R Z614 u80 80),(R Z5418 u26 26),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1755,Z7096,Z1755,Z1755⟩,(R u120 Z2763 120),Z4055⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4529,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1010 20),(R Z6122 u88 88),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z2083,(R (R Z7467 u16 16) u80 80),Z2083,Z2083⟩,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R Z352 u103 103),Z4850,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1218 20),Z6436,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u124 Z2271 124),Z3613⟩,⟨⟨(R u27 Z515 27),Z5095,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u93 Z1496 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2512 113),Z3799⟩,⟨⟨Z714,Z5476,Z714,Z714⟩,⟨(R u100 Z1862 100),(R (R Z7201 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u120 Z2874 120),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4219,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5601 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1943,Z1943⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z267,Z4734,Z267,Z267⟩,⟨Z1116,Z6256,Z1116,Z1116⟩,⟨Z2156,(R Z7503 u88 88),Z2156,Z2156⟩,Z3339⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4924 u26 26),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,Z6542,Z1353,Z1353⟩,(R u109 Z2321 109),Z3677⟩,⟨⟨(R Z562 u91 91),Z5208,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1606,(R Z6873 u116 116),Z1606,Z1606⟩,(R Z2574 u116 116),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4347,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z5802,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R u39 Z1980 39),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R (R Z3051 u91 91) u127 127)⟩,⟨⟨Z291,Z4762,Z291,Z291⟩,⟨Z1158,(R (R Z6317 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2191,(R Z7612 u116 116),Z2191,Z2191⟩,Z3452⟩,⟨⟨Z466,Z4972,Z466,Z466⟩,⟨(R (R u27 Z1383 27) u31 31),Z6620,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,Z2435,Z3719⟩,⟨⟨(R Z588 u16 16),(R Z5241 u26 26),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7056 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2682 49),Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4428 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z998 20),Z6032,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u39 Z2039 39),(R (R Z7446 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u39 Z320 39),Z4808,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1198 u88 88),(R (R Z6348 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,Z7753,Z2238,Z2238⟩,Z3531⟩,⟨⟨Z498,Z5058,Z498,Z498⟩,⟨(R u29 Z1478 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R Z2486 u80 80),Z3761⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5425,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1789 u36 36),(R (R Z7112 u88 88) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u120 Z2776 120),(R Z4071 u26 26)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4534,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R Z6146 u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2110 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z359,Z4869,Z359,Z359⟩,⟨(R u93 Z1286 93),(R Z6458 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u124 Z2278 124),Z3617⟩,⟨⟨(R u27 Z522 27),Z5104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1502 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2516 113),Z3816⟩,⟨⟨(R Z720 u80 80),(R Z5510 u26 26),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7296 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27031 ok27031)
