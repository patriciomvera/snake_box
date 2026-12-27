import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 1269907) (lf 123154966773838) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 10403020812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 129757942218856) (lf 7315693605) (lf 7315693605))) (node (node (lf 13356032135) (lf 1008889885857701912) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 810742501396086812) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898083468) (lf 16375832692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 909417)) (node (node (lf 87420906365067) (lf 117659287601187) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 900806792127774750) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1099005862830047336) (lf 135804250415315) (lf 135804250415315)) (lf 3162371)) (node (node (lf 7822230220957885309060) (lf 94568201715736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564827) (lf 116559910174798) (lf 1564827) (lf 1564827)) (node (lf 1810645) (lf 17181081620) (lf 1810645) (lf 1810645)) (lf 3506487))) (node (node (node (lf 1597575) (lf 123158389325859) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 6715326495137909162008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906183) (lf 738675560569667598) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1153052357631524902) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 918820090991370268) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 6715425576528734748700) (lf 11611234443) (lf 11611234443)) (node (lf 123159329734800) (lf 140748495478820) (lf 123159329734800) (lf 123159329734800)) (lf 134706483601589)) (node (node (lf 79724123619464) (lf 117659421818947) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508503) (lf 117659422523478) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 118207768879251) (lf 85771571281948) (lf 118207768879251) (lf 118207768879251)) (node (lf 516151) (lf 1008905279020580916) (lf 516151) (lf 516151)) (node (lf 1826975) (lf 127554355527716) (lf 1826975) (lf 1826975)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 109964250185800) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 918829991696367640) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 882790749048438804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 140751985475652) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 819741998096760862) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 963856087936253980) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 1107986673805738040) (lf 64327135043605) (lf 64327135043605)) (lf 7986913337)) (node (node (lf 46730922074131) (lf 100060793167926) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 109962706141256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627771322520) (lf 936857583271591944) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408153)) (node (node (lf 7896026205551489900690) (lf 109962706681928) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 130854232637496) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 107214061895704) (lf 4764803079) (lf 4764803079)) (node (lf 1324087979878400006) (lf 7896125281440327368728) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 130305886871749) (lf 11141341222) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 1153051260267364422) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552868493) (lf 98967589773364) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308953267) (lf 918829992099020830) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 1044943975603830854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753864851644)) (node (node (lf 117108525670547) (lf 954875284275494988) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 98967724081204) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 936838891842076684) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 119307280507017) (lf 98965710815284) (lf 119307280507017) (lf 119307280507017)) (node (lf 7822338331541218279556) (lf 882780302010253320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 130855172161606) (lf 1925351) (lf 1925351)) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3342711) (lf 548871) (lf 548871)) (node (lf 10478164980977407000588) (lf 5829873772398985314328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 135255768875116) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143286557491204) (lf 94568940011548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 94568469610524) (lf 12416491657) (lf 12416491657)) (node (lf 61028197523471) (lf 16509788278) (lf 61028197523471) (lf 61028197523471)) (lf 16577896691)) (node (node (lf 96217938927759) (lf 123158389948512) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 8265060166213724373022) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1108015261108060268) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 30238650343447) (lf 918817896531591192) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295240175770) (lf 1008922876441264212) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810589) (lf 14496743446) (lf 1810589) (lf 1810589)) (lf 3375425))) (node (node (node (lf 1597587) (lf 107212853870620) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 8264852997332330070040) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107132035269) (lf 891797947900542990) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 140751448506424) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 954870333855924252) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 118758397141030) (lf 5839167571) (lf 5839167571)) (lf 134705544077493)) (node (node (lf 114358941237384) (lf 819754091852234787) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 918833291573428276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 14496628744) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 100615582834823) (lf 94568604368926) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 13960003622) (lf 193520556818524) (lf 193520556818524)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 117657408553027) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 1008901984243941400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772262603) (lf 1044920335634071572) (lf 15772262603) (lf 15772262603)) (node (lf 860261) (lf 1153052359644790852) (lf 860261) (lf 860261))) (node (node (lf 1207006482449645572) (lf 918821190502998046) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 855780147877691534) (lf 95669055635486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308434414017740820) (lf 118760409694235) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1693418338862825528)) (node (node (lf 29139004497941) (lf 1008906378532118582) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 954875282731991116) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1062968268442927112) (lf 778315) (lf 778315)) (lf 3391773)) (node (node (lf 1253401) (lf 117659288076374) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 13959913595) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 13960249412) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473749))) (node (node (node (lf 2617434119) (lf 878301993096364056) (lf 2617434119) (lf 2617434119)) (node (lf 12282355879) (lf 8265105198911463276568) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323589) (lf 12349038648) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 130856380924014) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 100067101401142) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 1008901984646594590) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1107994370387132486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001711)) (node (node (lf 117108525703317) (lf 1008918479804039244) (lf 117108525703317) (lf 117108525703317)) (node (lf 499739) (lf 900819992709759030) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 119309428007049) (lf 918834389206007862) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630279) (lf 118757658787848) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1769680) (lf 1990891) (lf 1990891)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 6715317487938654404632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1477220814650114056) (lf 1044920335097200652) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16443613413) (lf 135256305746036) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989885655097348) (lf 95667981148188) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 101166211170440) (lf 810743600907714588) (lf 101166211170440) (lf 101166211170440)) (node (lf 12322920488879339945998) (lf 747687708499165220) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880243)) (node (node (lf 711647915559436422) (lf 100067235618870) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759972) (lf 8265096195010743402526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 140753461534830) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 47830836371475) (lf 1008889889079164952) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 819754093462863924) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 134150485868566) (lf 6376054863) (lf 6376054863)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 11544060048) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 900814493675225112) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595131529) (lf 1071941932995690510) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1153030369411907652) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 94568603475998) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1098969578946330662) (lf 14295916691) (lf 14295916691)) (lf 13798700558169410289718)) (node (node (lf 12013707411) (lf 98961281540148) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1008905284121002036) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 135249057988616) (lf 123709622493385) (lf 123709622493385)) (lf 3178773)) (node (node (lf 118208171532435) (lf 918821195066474526) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 8265105215404137693238) (lf 1564831) (lf 1564831)) (node (lf 123710025179345) (lf 135251071254566) (lf 123710025179345) (lf 123710025179345)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 702645109250031640) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8264952076524132401176) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 747682760361295894) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1062968272603676742) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 963877533244899358) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 918828892587393054) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 1062957274601717828) (lf 134704738771155) (lf 134704738771155)) (lf 1007731)) (node (node (lf 29139004465157) (lf 109964249645128) (lf 29139004465157) (lf 29139004465157)) (node (lf 466999) (lf 117659287601230) (lf 466999) (lf 466999)) (node (lf 104576584825608356753915930) (lf 1153049057083326472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408159)) (node (node (lf 31337759285257) (lf 109962840899656) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 698136016694919176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 130855037943876) (lf 843843) (lf 843843)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 918841536568459288) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 6715326497336932417564) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323533) (lf 13288562758) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 140753059381352) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 109964250415176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93089501971846011145191444) (lf 7896017198347805163550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 129756331991148) (lf 47834326425623) (lf 47834326425623)) (lf 17248936127)) (node (node (lf 99516339626117) (lf 123151745400899) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 963870387493060662) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 1153049057485979662) (lf 6241820749) (lf 6241820749)) (lf 3391797)) (node (node (lf 7969822186296669536392) (lf 1008906381753581622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 98531217785703672605851654) (lf 1071941932593037320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 16510484598) (lf 1990819) (lf 1990819)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514274869385) (lf 1107970729880502284) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 972886382169604132) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 819740898585133084) (lf 110511187370119) (lf 110511187370119)) (node (lf 127555698213000) (lf 95667981238300) (lf 127555698213000) (lf 127555698213000)) (node (lf 123709085556881) (lf 118758262923300) (lf 123709085556881) (lf 123709085556881)) (lf 7852433461)) (node (node (lf 783713206178758790) (lf 112161864310860) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 109962841129032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 81372987424776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 810733704497758236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 918833285265195060) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 936849887629606934) (lf 1843423) (lf 1843423)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 13087654032) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 963864888458526744) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 10403086356) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 140751448604740) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 95668115365918) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 918820091125661724) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 891813891691561016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943)) (node (node (lf 14161436819) (lf 1008905279020490804) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 954863188104085558) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905638600) (lf 7305658325498614562824) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162391)) (node (node (lf 118209782210711) (lf 1008893187614048286) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 7896161338824648720460) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 13960151096) (lf 141302345474265) (lf 141302345474265)) (lf 3457357))) (node (node (node (lf 1105927) (lf 94568200822808) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 8264961083723387158552) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285601153036) (lf 118757658902550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 8707908146763358076998) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 11678351523) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 1008900885134966814) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 140750642962500) (lf 134704738771141) (lf 134704738771141)) (lf 17248985277)) (node (node (lf 86321931657363) (lf 1008916274136809539) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 1008923975818674262) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 14496661516) (lf 1810587) (lf 1810587)) (lf 3522847)) (node (node (lf 1261038683667202056) (lf 117659422294102) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 117111478853765) (lf 738675560167014408) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 13960265798) (lf 1925349) (lf 1925349)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 7822131141761518780444) (lf 127005875298439) (lf 127005875298439)) (node (lf 8117504253868195217548) (lf 15570526312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 1153051262549065832) (lf 16040943791) (lf 16040943791))) (node (node (lf 43432789794827) (lf 11544059982) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 819741998834958366) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 135254427000950) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140753998954686)) (node (node (lf 6641530511650192507012) (lf 1008923970718318659) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 1008916279371497544) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 101165002326036) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 237595) (lf 963882480107700300) (lf 237595) (lf 237595)) (node (lf 127008023044231) (lf 140747891343368) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 15973679214) (lf 7852597349) (lf 7852597349)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3162487) (lf 90117) (lf 90117)) (node (lf 1269899) (lf 963886878154211412) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 738675560435449868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 130857453863016) (lf 7852564549) (lf 7852564549))) (node (node (lf 7305658333200028598407) (lf 1008913529116033048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 819749700650844188) (lf 12416508041) (lf 12416508041)) (node (lf 43435743043599) (lf 16375570548) (lf 43435743043599) (lf 43435743043599)) (lf 893033)) (node (node (lf 96216999387275) (lf 117659287601219) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573461) (lf 918821190637289502) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1108013062084804712) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 1237015) (lf 95667713343512) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 117659421818958) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 972886381095862292) (lf 14832803997) (lf 14832803997)) (lf 3522871))) (node (node (node (lf 1204363) (lf 83572547936280) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 7526983234382605828120) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119310502125705) (lf 747682759824424974) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 936857586492817464) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370117) (lf 918841536836894748) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 123159329702032) (lf 882796796832153638) (lf 123159329702032) (lf 123159329702032)) (lf 16443547861)) (node (node (lf 936828446616682632) (lf 123156980039715) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 123156980662368) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 87421443301511) (lf 954848892573876252) (lf 87421443301511) (lf 87421443301511)) (node (lf 516127) (lf 8265096207105371308084) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 130852890460196) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 112159850332227) (lf 9463472261) (lf 9463472261)) (node (lf 1315079680977813508) (lf 95667712802840) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1663051) (lf 891797948303196180) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 8707908145663846449220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 878301993499017246) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 1008892084881047580) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879364) (lf 140749837656120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986815033)) (node (node (lf 29139004465171) (lf 954863182198366262) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 954873083708735560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 972886380290555912) (lf 778333) (lf 778333)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 112161729937484) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 85221547401228) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 135252279214136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375445))) (node (node (node (lf 1543626759) (lf 810731500307120152) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164140578) (lf 8265060162915189489688) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 112713566560397) (lf 11141079078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1153052359779008582) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 107214464712756) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 95668115456030) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 1062958374113345606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753864720572)) (node (node (lf 117110136283283) (lf 963882476215304259) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 954862088726675508) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 1153022669072302092) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 119309428007063) (lf 954862086713409588) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412634141899923931268) (lf 891797947497889800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 134153707094086) (lf 1990887) (lf 1990887)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 10478164998020038606868) (lf 774704908015468568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259986953) (lf 891797947766325260) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 17181802604) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989884648439812) (lf 94568469520412) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637880997) (lf 954857689472204828) (lf 15637880997) (lf 15637880997)) (node (lf 12322920488879339946054) (lf 2097179) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16443662547)) (node (node (lf 96217938911371) (lf 98967723868195) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 954849988058923038) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 140753327317100) (lf 119311441649815) (lf 119311441649815)) (lf 3260675)) (node (node (lf 47830836387863) (lf 83572548026392) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 1008923975952891990) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 127553416003606) (lf 6510338135) (lf 6510338135)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 86871082819614) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 95669055586328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912455598217) (lf 114359612325902) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 140751985377336) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 963856087936163868) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 7718232147) (lf 1044926383417786406) (lf 7718232147) (lf 7718232147)) (lf 1103514964915290292)) (node (node (lf 114358941221000) (lf 819754092724666420) (lf 114358941221000) (lf 114358941221000)) (node (lf 101717107957911) (lf 98967589863476) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 127552476479496) (lf 123709622509769) (lf 123709622509769)) (lf 3293453)) (node (node (lf 118207768879239) (lf 95668115996702) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564855) (lf 8265060179407863906358) (lf 1564855) (lf 1564855)) (node (lf 193520556818524) (lf 14496874534) (lf 193520556818524) (lf 193520556818524)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 117660831580246) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 6715425574329711493144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 1071941933398343700) (lf 13758980235) (lf 13758980235)) (node (lf 860233) (lf 1153055658179723332) (lf 860233) (lf 860233))) (node (node (lf 86321394720907) (lf 86866653634590) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 810742501530304542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 118760410406980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 206716105818168)) (node (node (lf 46731190542357) (lf 1008913531129298998) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 963882481986748492) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007711) (lf 1071975467697684488) (lf 1007711) (lf 1007711)) (lf 3440925)) (node (node (lf 13745439023113) (lf 123156846215264) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 129752774959212) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 14497120324) (lf 843877) (lf 843877)) (lf 3490133))) (node (node (node (lf 4764917767) (lf 900803493190197272) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 774706007795548188) (lf 11745419399) (lf 11745419399)) (node (lf 114912724033677) (lf 13154607172) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1071984268622545000) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 107214598930486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 6715425577628246376478) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 140750777180230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249001695)) (node (node (lf 99516071190661) (lf 116553870327875) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007677) (lf 918834391219273782) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 828746454143238280) (lf 100065222443062) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 47834058006599) (lf 1044920334828765192) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 15570960488) (lf 1925315) (lf 1925315)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 7379400274593406222360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912455614661) (lf 1062934733606715404) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 17181868148) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432583) (lf 107214061928476) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555698213028) (lf 819750800162471964) (lf 127555698213028) (lf 127555698213028)) (node (lf 12322920488879339913230) (lf 828752501791981604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16309182643)) (node (node (lf 783705509597364358) (lf 107214598946870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 8265105202209998159902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1108019659154571380) (lf 135804116164759) (lf 135804116164759)) (lf 3449251)) (node (node (lf 30238650327047) (lf 711654512695427100) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 135249997512726) (lf 6376054815) (lf 6376054815)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 11543904323) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 918828892184739864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668971721) (lf 1098963530759962638) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 118761216049220) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 94568940027934) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 7822320292945868685340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 1107976778201088038) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 14161191059) (lf 954862082686738484) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 900819992575541302) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 17180983304) (lf 123709622493337) (lf 123709622493337)) (lf 3195157)) (node (node (lf 118209782145171) (lf 86871082909726) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021685304) (lf 1008916274136858696) (lf 175926021685304) (lf 175926021685304)) (node (lf 141302345490649) (lf 17181229094) (lf 141302345490649) (lf 141302345490649)) (lf 3539273))) (node (node (node (lf 13221666949) (lf 878287699444989976) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 7379517368183718068248) (lf 12148056197) (lf 12148056197)) (node (lf 59928551661581) (lf 882790749182656534) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1071975471858434118) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 1008893184392585246) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 94568603828254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 1071964473856475204) (lf 119311307530389) (lf 119311307530389)) (lf 1007723)) (node (node (lf 46731190509573) (lf 954873077803057219) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655833) (lf 123156845822030) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1153051256106614792) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 1261021641035644936) (lf 112161864155212) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115943859833552900) (lf 698139315229851656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 134153572876356) (lf 942147) (lf 942147)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 83568118751256) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 7379409283991684235292) (lf 15503515783) (lf 15503515783)) (node (lf 130306960629957) (lf 1704091) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 1071986468182671468) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 112161730093132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 8264952079822667284510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 130855843618926) (lf 65426781003799) (lf 65426781003799)) (lf 17248805055)) (node (node (lf 117108525670533) (lf 963886874261880899) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 1008906383766847542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 1153051256509267982) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 972878684850667656) (lf 1008916277358231624) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 98531217821732469624815622) (lf 1098963530357309448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 2097360) (lf 1597603) (lf 1597603)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 107212584542232) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 774706007527112728) (lf 1302559) (lf 1302559)) (node (lf 119311039013063) (lf 140747891376140) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 1153030367264423972) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 878301993364799516) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 954858788983832604) (lf 127555698196616) (lf 127555698196616)) (node (lf 123709085524113) (lf 1044925283906158628) (lf 123709085524113) (lf 123709085524113)) (lf 13724904574675183108148)) (node (node (lf 114908697059469) (lf 112161863598147) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 112161864384588) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 82472499068936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 819740903752515612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548461) (lf 7896125296833490157620) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 1153051257046138902) (lf 15101321375) (lf 15101321375)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 98965710725172) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 1008900884732313624) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 738675560972320788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1044953873959944260) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 107214061944862) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7822338307344378200092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 114361558589496) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 963870387358842934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638552) (lf 936856483759947784) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277079)) (node (node (lf 118209782145159) (lf 11678351504) (lf 118209782145159) (lf 118209782145159)) (node (lf 614467) (lf 8265096220299510841420) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 14497022008) (lf 141302345474257) (lf 141302345474257)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 94568939978776) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565637) (lf 8265042148516679974936) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 1044920335768289302) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8781695123058330501190) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 13087654060) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 810743601041932318) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 140750642700356) (lf 119311307415701) (lf 119311307415701)) (lf 17248919773)) (node (node (lf 99516071190675) (lf 1008916280780783688) (lf 99516071190675) (lf 99516071190675)) (node (lf 466969) (lf 819754099905314868) (lf 466969) (lf 466969)) (node (lf 1827027) (lf 127552744914956) (lf 1827027) (lf 1827027)) (lf 3178789)) (node (node (lf 84122774184073) (lf 123156980432992) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 747682759421771784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 14497136710) (lf 1990885) (lf 1990885)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 963853888912908312) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7895918118056491204636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 15570264168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1153052362060709992) (lf 16040911023) (lf 16040911023))) (node (node (lf 43432789794823) (lf 13087637582) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740181) (lf 7822239229252087496734) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 17181638779) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140753462083774)) (node (node (lf 7822122132367603810436) (lf 1008923977362178134) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548443) (lf 954875282866208844) (lf 1548443) (lf 1548443)) (node (lf 1843421) (lf 14496727060) (lf 1843421) (lf 1843421)) (lf 3408183)) (node (node (lf 253979) (lf 1008918476381487180) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 698136016963354636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 16376332404) (lf 7047258181) (lf 7047258181)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1286173) (lf 1008922874427998292) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 747682759690207244) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 135255500439656) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122313) (lf 711654507528044572) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 900814493943660572) (lf 15637880999) (lf 15637880999)) (node (lf 61029271330887) (lf 16509747227) (lf 61029271330887) (lf 61029271330887)) (lf 202317522370664)) (node (node (lf 87420906365063) (lf 123156846370912) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 7822338308443889827870) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 140753058881640) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 17044108140563) (lf 810731505474502680) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 123156980039758) (lf 1466523) (lf 1466523)) (node (lf 1810637) (lf 101165136543766) (lf 1810637) (lf 1810637)) (lf 3359035))) (node (node (node (lf 1335435) (lf 107212585435160) (lf 1335435) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 711652309242986520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 828747553117241358) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 972886383511781432) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 85767142006812) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 7527082315773431414812) (lf 11745452171) (lf 11745452171)) (node (lf 1008921229187940496) (lf 891803996086911014) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443547829)) (node (node (lf 936828446616682632) (lf 123156980039747) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 819754099771097140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 108860778528776) (lf 123709622509781) (lf 123709622509781)) (lf 3178765)) (node (node (lf 100615985504407) (lf 963856091828633628) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 135250937036836) (lf 193520556818524) (lf 193520556818524)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 116557896908867) (lf 10000343173) (lf 10000343173)) (node (lf 1315106070263537698) (lf 954858788715397144) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5302231115) (lf 114359612375060) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1153049061109858372) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932933) (lf 900806791725080606) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458746023) (lf 8265096193911231774748) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544200348022960848916) (lf 891820488761327684) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7852597305)) (node (node (lf 46731190509587) (lf 963870381587324982) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 963880282963492936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1044949471886901256) (lf 761939) (lf 761939)) (lf 3473689)) (node (node (lf 7896026205551489900678) (lf 11543904334) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1728707) (lf 90170356359204) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 17181376568) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 878300893584719896) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368157466630) (lf 963853888912998424) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 12348489755) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 127557846040680) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 100067101294627) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 954858789118050334) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 1071965573368102982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753327849660)) (node (node (lf 86321931657349) (lf 1008918477656555596) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717040857240) (lf 963869287981432884) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 1153049057351761932) (lf 1663131) (lf 1663131)) (lf 3162407)) (node (node (lf 119307280490633) (lf 963869285968166964) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670170696942895236) (lf 891787501265010696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 135253218738246) (lf 1892547) (lf 1892547)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 10478164998020038606860) (lf 783712107270209560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259970569) (lf 114359612309516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 135255903092846) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143286557491204) (lf 107213927710748) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 963864888726962204) (lf 15637717129) (lf 15637717129)) (node (lf 12322848423038629232654) (lf 2097307) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16443662515)) (node (node (lf 96217938911367) (lf 98967723991092) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 963857187447881758) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1099009161364930670) (lf 135804250415255) (lf 135804250415255)) (lf 3293443)) (node (node (lf 47832447000599) (lf 954846693550620696) (lf 47832447000599) (lf 47832447000599)) (node (lf 499765) (lf 7379517383576880857140) (lf 499765) (lf 499765)) (node (lf 6510338127) (lf 129752439291926) (lf 6510338127) (lf 6510338127)) (lf 3440961))) (node (node (node (lf 1089541) (lf 107212988088350) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 810742501127651352) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668906181) (lf 118757658837006) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 936857587298123844) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490135177) (lf 1008892084880957468) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 7527091322972686172188) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 1062940781927301158) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 1543675923) (lf 900818886352986164) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 954862088592457780) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 130851011411976) (lf 123709622509721) (lf 123709622509721)) (lf 3162383)) (node (node (lf 118209782161559) (lf 810734804009386014) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 1008906378532208694) (lf 12819226783) (lf 12819226783)) (node (lf 23623114846) (lf 127554489745446) (lf 23623114846) (lf 23623114846)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 123154966773827) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 7527082313574408159256) (lf 12148121765) (lf 12148121765)) (node (lf 1053954476615417994) (lf 10403102742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 1044949476047650886) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 819749700785061918) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509764628) (lf 118760410144836) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 206716105719864)) (node (node (lf 46730922074117) (lf 918844280247222339) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655861) (lf 1008918478260535372) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 140751984984072) (lf 778267) (lf 778267)) (lf 3522845)) (node (node (lf 31337759301653) (lf 98967724621876) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 130852286586990) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 127556503011396) (lf 942181) (lf 942181)) (lf 3539285))) (node (node (node (lf 4765048839) (lf 900827138058944536) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 783713207050289180) (lf 15503581351) (lf 15503581351)) (node (lf 130306960662733) (lf 13154345028) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1062977069904658536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7526974222789667537028) (lf 109962706837576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 7527082316872943042590) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 14497218715) (lf 1761367) (lf 1761367)) (lf 17249001663)) (node (node (lf 117108257235077) (lf 117653516173379) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 100067235708982) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 135249460641806) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 954863186225037366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 56630687948871) (lf 1044909888595886088) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 15839395948) (lf 1925283) (lf 1925283)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 7526974227183351070744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119310502125765) (lf 1071941932861472780) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 17181884534) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907719) (lf 810733699330375708) (lf 9731907719) (lf 9731907719)) (node (lf 127554490237064) (lf 900815593455288348) (lf 127554490237064) (lf 127554490237064)) (node (lf 123709085556937) (lf 882795697320525860) (lf 123709085556937) (lf 123709085556937)) (lf 1108019665060905138)) (node (node (lf 783713206245908618) (lf 109962840309795) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002839869819446395028) (lf 98967724851252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 140753864188020) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 47830836371463) (lf 94568470151196) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058205) (lf 7896026217641687826484) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 17181098006) (lf 6375989279) (lf 6375989279)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 13087637648) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 94568201175064) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 1107970730014720014) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 1044949475913433156) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 94568603738142) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 7896107269240841109532) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 140748629696550) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 12013723795) (lf 954870335466537012) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 918834391085056054) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307448473) (lf 1153011673687425032) (lf 119311307448473) (lf 119311307448473)) (lf 3227925)) (node (node (lf 100615985488007) (lf 954849992085504030) (lf 100615985488007) (lf 100615985488007)) (node (lf 1597507) (lf 963882476215320652) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 107764488110136) (lf 141302345490641) (lf 141302345490641)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 711652308504789016) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 7527091320773662916632) (lf 15369412773) (lf 15369412773)) (node (lf 12249124504285601153092) (lf 891797948437413910) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 1108004268877463622) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 954857689606422558) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 1098986071620747332) (lf 134705007239381) (lf 134705007239381)) (lf 17248985325)) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 963886880033259604) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 1153052355618258952) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 1261038683667218452) (lf 11678122062) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 117111747322053) (lf 10402988040) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 135253084520516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473751))) (node (node (node (lf 13355786375) (lf 107212584894488) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 7526983236581629083676) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886822541) (lf 1769627) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 140753327816812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980976582788) (lf 112161729380419) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 7379517371482252951582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 127557845606504) (lf 65426780905495) (lf 65426780905495)) (lf 140753999085790)) (node (node (lf 117110136348821) (lf 1008922871206674499) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 918844286823923784) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1153052356020912142) (lf 6241755165) (lf 6241755165)) (lf 3473717)) (node (node (lf 972878684850651272) (lf 112159850348620) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 127008023060679) (lf 1098953084124430344) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 15571026024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 107212852977692) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 783713206781853720) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128107132035271) (lf 698140415144149006) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1153052357497307172) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 900805692213452828) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 963865988238589980) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 1062939682415673380) (lf 123159329734856) (lf 123159329734856)) (lf 16443662549)) (node (node (lf 114908697059465) (lf 112163273687116) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 11678351438) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 6124994647185017716744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 87421443301523) (lf 900805697045331996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548445) (lf 8265060178308352278580) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 13959987236) (lf 1827031) (lf 1827031)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 100065222352950) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 810743600639279128) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 747682760227078164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 1062968272469459012) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 810734798842003486) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763625100) (lf 7896125283639350624284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 1062950677531951160) (lf 64327135158341) (lf 64327135158341)) (lf 1112522164304265398)) (node (node (lf 1220629) (lf 900819985864613942) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1008906383632629814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 977398781112287384) (lf 972885280778911752) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326231)) (node (node (lf 6715326495144419672198) (lf 98967590404148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 127555697705016) (lf 141302345441489) (lf 141302345441489)) (lf 3408207))) (node (node (node (lf 1543577607) (lf 94568201084952) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 918817892102406168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323595) (lf 1071941933532561430) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 1153049061244076102) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 98967589650467) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308936883) (lf 819750800296689694) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 114362498113606) (lf 134704738771093) (lf 134704738771093)) (lf 17248919741)) (node (node (lf 117108257235091) (lf 112155421147203) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 900818893198131252) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 130851279847436) (lf 1827019) (lf 1827019)) (lf 3195173)) (node (node (lf 101715094462613) (lf 819754097892048948) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289221) (lf 828747552714588168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 127556637229126) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 963877532842246168) (lf 11208417415) (lf 11208417415)) (node (lf 12416508069) (lf 8264852999531353325596) (lf 12416508069) (lf 12416508069)) (node (lf 8707854109071898132620) (lf 15838961772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1153052362329145452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1215988393071165446) (lf 116559775957059) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025331) (lf 7896026205547059920926) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248573974) (lf 1062977065811017832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 135255903944894)) (node (node (lf 7822230220957885309074) (lf 702645114417414168) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 963882482120966220) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 127553281785876) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 1286299) (lf 116557896908878) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 698139315498287116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 16510550134) (lf 7047258149) (lf 7047258149)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3309943) (lf 90119) (lf 90119)) (node (lf 10478020865789331144716) (lf 1008923973939626070) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259987013) (lf 828747552983023628) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 17181769832) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188963496369373188) (lf 878288799225069596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637733513) (lf 918828892453175324) (lf 15637733513) (lf 15637733513)) (node (lf 52232104501263) (lf 16510050422) (lf 52232104501263) (lf 52232104501263)) (lf 1990771)) (node (node (lf 96216999387271) (lf 123156845822019) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 140753058619496) (lf 122610110881943) (lf 122610110881943)) (lf 3219847)) (node (node (lf 17044108140551) (lf 819738704729260056) (lf 17044108140551) (lf 17044108140551)) (node (lf 1400987) (lf 963886880167477332) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 13959872534) (lf 14832738461) (lf 14832738461)) (lf 3350935))) (node (node (node (lf 1597579) (lf 89620667826204) (lf 1597579) (lf 1597579)) (node (lf 105014031999119) (lf 7895918115857467949080) (lf 105014031999119) (lf 105014031999119)) (node (lf 119311039013061) (lf 882790748645785614) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 118761215950904) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 954848888547205148) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 810733700068573212) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 114360350629926) (lf 1728595) (lf 1728595)) (lf 16443416757)) (node (node (lf 114358941237388) (lf 123158389964896) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 900818893063913524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 13959757832) (lf 119311441764553) (lf 119311441764553)) (lf 3195149)) (node (node (lf 118208171548823) (lf 1008892088102420508) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 8265042165009354391606) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 17181212708) (lf 193520556818524) (lf 193520556818524)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 116561319952468) (lf 11074084997) (lf 11074084997)) (node (lf 1315106069256880132) (lf 963865987970154520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996939) (lf 118757658886164) (lf 5167996939) (lf 5167996939)) (node (lf 860263) (lf 1153051260133146692) (lf 860263) (lf 860263))) (node (node (lf 1206980094170578948) (lf 900827138461597726) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 114362363895876) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206716105818216)) (node (node (lf 15944596496389) (lf 963877534855512118) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 1008916279237279816) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1044953869933412360) (lf 778323) (lf 778323)) (lf 3375389)) (node (node (lf 7896026205551422750854) (lf 116559776448596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 91269867986982) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 108864805060676) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424597))) (node (node (node (lf 4764852231) (lf 819738699561877528) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 1008889885857792024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 12349300792) (lf 121510062301381) (lf 121510062301381)) (node (lf 1639370194860933196) (lf 129756869296236) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 112711552835717) (lf 100067102187574) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 963865988372807710) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1098987171132375110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134156258083004)) (node (node (lf 99516339658901) (lf 1008918473160097859) (lf 99516339658901) (lf 99516339658901)) (node (lf 499763) (lf 1008905284255219764) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 14496677902) (lf 999920077649821850) (lf 999920077649821850)) (lf 3211559)) (node (node (lf 119309428007061) (lf 1008905282241953844) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670172895966150788) (lf 114359612276744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 17181491270) (lf 1892515) (lf 1892515)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 6641530511643681980440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477237857281687620) (lf 118757658820620) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638241445) (lf 17181818990) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188989885655097350) (lf 95668451639324) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15637880969) (lf 1008900885000749084) (lf 15637880969) (lf 15637880969)) (node (lf 12322920480632667160590) (lf 2097275) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577880275)) (node (node (lf 6420178585566483398790) (lf 107214464729140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 1008893184392675358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1108016360619688046) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 30238650327059) (lf 963853892805378072) (lf 30238650327059) (lf 30238650327059)) (node (lf 499741) (lf 7527091336166825705524) (lf 499741) (lf 499741)) (node (lf 6510338079) (lf 130851950936086) (lf 6510338079) (lf 6510338079)) (lf 3473729))) (node (node (node (lf 872488965) (lf 11543904291) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 819749700382408728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502109321) (lf 1044920335231418382) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 972886384317087812) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 1008913529384468508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 7896026204447548293148) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (lf 7986667575)) (node (node (lf 10134659219) (lf 900827139937992756) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 963869287847215156) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 134149546344456) (lf 119311441666201) (lf 119311441666201)) (lf 3244303)) (node (node (lf 100615985488019) (lf 819742003264143390) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564847) (lf 8265096208204882935862) (lf 1564847) (lf 1564847)) (node (lf 23623114844) (lf 130853024677926) (lf 23623114844) (lf 23623114844)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 123158389719136) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 7896017195049270280216) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 738675561106538518) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1044953874094161990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112709673787531) (lf 963857187447791646) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 900814494077878302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (lf 206715971502136)) (node (node (lf 46732801155093) (lf 109956397858883) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 116559775957070) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 8707908112678497615880) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 31337759301641) (lf 100067236249654) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 129755526299716) (lf 942183) (lf 942183)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 918817891968114712) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 6641539521041959993372) (lf 12282290311) (lf 12282290311)) (node (lf 121510062301325) (lf 13288824902) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1071984269159415912) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 109962706092099) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 810734799580200990) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 127557308735592) (lf 65426781003847) (lf 65426781003847)) (lf 17248936159)) (node (node (lf 117110136316053) (lf 117660831105102) (lf 117110136316053) (lf 117110136316053)) (node (lf 516123) (lf 954863188238303286) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1153022669206519822) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 972878684850667668) (lf 963870385479794742) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 47834057990151) (lf 1062934733338279944) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 15973613678) (lf 1990851) (lf 1990851)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 7895909108658213191704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595147973) (lf 1098963530625744908) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1153022670682914852) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778631) (lf 878300893853155356) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279761125512) (lf 918829991964803100) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724066449) (lf 891802896575283236) (lf 114912724066449) (lf 114912724066449)) (lf 2007157)) (node (node (lf 783713206245908614) (lf 109964250431560) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857884217955877012) (lf 100067236479030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 140753998405750) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 47832447049751) (lf 95667981778972) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548469) (lf 8264961099116549947444) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 7305658333195195957270) (lf 15101321431) (lf 15101321431)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 11678277776) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 954857689203769368) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 140747891392526) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1098992671441977412) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 107213927727134) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 8265042150715703230492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 882806692436803640) (lf 16309182611) (lf 16309182611)) (lf 16577781975)) (node (node (lf 14161207443) (lf 963869282075697204) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 100067101491254) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622395033) (lf 6789149491433807593480) (lf 123709622395033) (lf 123709622395033)) (lf 3277077)) (node (node (lf 118208171532423) (lf 963857191340261406) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 1008918473160114252) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 108863999754296) (lf 123709890961617) (lf 123709890961617)) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 878288798956634136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 7896026202248525037592) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249052438445024641036) (lf 114359612391446) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 140751985492038) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 11678351395) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 963864888861179934) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 1107993270875504708) (lf 121510599237781) (lf 121510599237781)) (lf 17248985309)) (node (node (lf 83418980840614172431630340) (lf 963880277192015939) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466997) (lf 1008922876307046484) (lf 466997) (lf 466997)) (node (lf 1810635) (lf 9076897037348888281096) (lf 1810635) (lf 1810635)) (lf 3490079)) (node (node (lf 1261038683667218440) (lf 116559910666324) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 112713432342661) (lf 9127813128) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 17181474884) (lf 1892581) (lf 1892581)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 954846689523949592) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 711654508266242076) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 1769595) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 140753462034542) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 112163273670732) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 7527091324072197799966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672326) (lf 130856380489838) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140753999085758)) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 963880283097710664) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 82473304375316) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 1269787) (lf 954875280852942924) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 1107970729612066824) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 15839461484) (lf 1876069) (lf 1876069)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 116561319460899) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 6641539518842936737816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614601) (lf 10403037198) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 972886382303821862) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 900827138327379996) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 1008901984512376860) (lf 11745468587) (lf 11745468587)) (node (lf 114912656949392) (lf 1071946881670430756) (lf 114912656949392) (lf 114912656949392)) (lf 16443662517)) (node (node (lf 114908697043081) (lf 13087653966) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 116559910895700) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 7305586267904576503816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 100615582834835) (lf 918820095554846748) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 963869282075787316) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 14496858148) (lf 14967038111) (lf 14967038111)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 109962102702152) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 819750799894036504) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 828747553519894548) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1071975471724216388) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 878300893987373086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 8265060165114212745244) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1071957876786708536) (lf 51132995510293) (lf 51132995510293)) (lf 7986913385)) (node (node (lf 15944596496403) (lf 918834384642531382) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 918844286689706056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 1153029265873731592) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375385)) (node (node (lf 7895918115861830975622) (lf 100067102031926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1614019) (lf 1008923970718318670) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 129754720993336) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 107213927677976) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 7822338305145354944536) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 11007123492) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 8781713137456840015942) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479126669) (lf 98967590559796) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 900815593589506078) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 118760544624710) (lf 134704470204565) (lf 134704470204565)) (lf 140753864851676)) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 918833291707646004) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 135249326424076) (lf 1826971) (lf 1826971)) (lf 3227941)) (node (node (lf 101715094462601) (lf 918833289694380084) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172896167502018) (lf 882790748243132424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 129755660517446) (lf 1876131) (lf 1876131)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 1008889885857439768) (lf 13355901063) (lf 13355901063)) (node (lf 11208532105) (lf 95669055619100) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 15973179502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909421)) (node (node (lf 1216014781350232070) (lf 116561320181844) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1071984265065775208) (lf 119311441748167) (lf 119311441748167)) (lf 2105569)) (node (node (lf 7822230218758660702340) (lf 711652313672171544) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 1008918478394753100) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 135249863294996) (lf 14832804045) (lf 14832804045)) (lf 3473719)) (node (node (lf 1302683) (lf 117657408553038) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 698140415009931276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 2097368) (lf 7315693637) (lf 7315693637)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189424483f09fc717a433e44eb863a3f22212c3c10c6610941ff44e789ce155427543e5877e0f923d3c0ff0e5e1e9a7f0c58304253f7e2ec867c8e73204c39c4fd5877e013c7ea4fdd8a1a0cc40e04305860a0bec1c4462b846e18aa7edc12d03353eb631983c108423eb27ecc5e50bce00aa7dfc3b906463ebc7e48fbf0f513f5e1e08609009e105c7eac47507c53f4e3068fd28a1f143c2b34f858a1a070a19cc68d07110cd619a8339071120263c38808900f18a41dc8faf09ea1ea435887e5100d200e40988028c5718ac7c240918caa19d2047c3af07110006047800101213f4e20b864e9fa30edc01a83d09f9f195433e4f2383ba3c8a216c3bf08593db615383888f333db43cc4fcd846e18ac19182669f9718cc1e0842107fd10b6029842c9f9308dc31682669f8f0ec42d086f8885b10b41f24fc5877208dc316826707e60c6c27686bc9f871ea47df82649f830ec42d0822e9f7f1f943b54fbd8a0e140c2b34fbb8dba0e22290c6790be9147e28f855b0a413ee60408efc9f6f14a47dac4ad0a393ece34486170be93ec630b84d91ec13a5e1df8e969ac300cc0178d609f5f18a427a83f28e431f9439043438c7a01d4200434186820df41a14805846e099407e87690e5f20143974fad8a1610023fdc015002206f21fdc3c107f51cee3fd873a9f5701ec1ff431984a605dc18ac31906ee0c527d4c5770b2e17027d3c1a70b3e14727d2c1690b0613927d1c50907f53e86214860d0c9d07161d586f88383071400e81c09f3f04bc0bc4f9d835e04d418b836484f70ea41d6827a9f370e9c19d4f998be200aa123c2350072091a7cbc12f02fd3e560ba83129f2702cc0774f918d121aaa759c1ff1d66159a2e4c113054202cc15d45c78b92154c2e3477d901e1df210bc1fd042d3e3e2cd85c09f1b080c0fe80ec9f1712bc34a4f89816604427c3c23d054200aa7b4c0611ed13e1618f82669f0718b41f84f818c7619f21f8c3b907e13dfe1dc806d07e520063fd88009efb0b641c44f7b83c606fa7bcc37b070e0aca7bbc23b0c7617d27bac7650e353dce09b850309713dc614482b29edf022c3aec75d1edb205438e4f6b899e159a7b4c3b907e23d9e04587a38f46204c38d4f65803a008c0884f63853e0b223e3c80f0f8d3d861df842f00920f927afc5f50d1e159a406c42d0c9d092e11a8edb04951c4e389880c879f0edc1e74f5d90261e8a7adc5590aca11e27acc235048d3d5e164867c9eab263c4c3819712fd3d4e135867c9ea318bc3274f4f8e521d7a7a6c68b0acd3d2e35386e29e9304bc0bd4f47888a15b422b40f58b420ec437d40f181e2004c07a4e9d87523a727a2c57f07aa11e27a1c59d0d761be27a0c1fb074a06241104f3f8d461a742fa4f3d8fde1fc43c8422f83fe08ba79dc4fb1e733b7c3a94f378b0a1b920c0c6e30dca1a2430885f482fb05f400a81809e6b014c1f047078e3a1c1600787070e093cce32d844c880701fc2014743901e1d0a201c3c10a2e18f42014f31875e1bf2797c60d07bd3cb62fe82469e1b0f0478646f787561bda795c2e107113ca61e0841d0c661002793c2d906793c96029817e9e4704bc0e143fd87820ff2790c3bf047201540154f1f895a159a78ec4171e1d3c6e14f82b28e6720543994f199862159a78bc61b00aa0f8a3cfc7e50f3d3c5640a875c9e271a2435e43fd8a16106c1fe4f11883a3c3e3198f089e1b142c20d84008ec70144186817e8e231c443b140bf840602fa785c3c107f93c261e083fe9e0f19041654efd87823bf238bc7590b561c5c3f94ef78b1e16545a9474f9dee1d3a782c48d1e071c543aa4f018c2a19d277fc27b0c7618fc37e4efd8c820ffa77dc23b04f53be609a81bc9d1315f474447bb8b1a15bc24685ab0f763bde40c87e69deb05cc0b0802a9de705740b6802a9de30a7c16742158b060852777c57f09c53bb61e084029dd708ec320827a9dd312b42744ee78f361ca640287289dcb20643dd47378ff61cda3fcc8050ff11dde38b87769dc720543cc4ee18fce1f3e40c87ce8f7f1d243f447158e2a1efa3ebc7f10fad3b7e38987d29dbb1f5c3f887809da307f47684edb8f3e1f943b04ed98b0a11fa745c5871d153b5e3b9880f0e953b462c48ed09dab0a7c75a4ed383fe080c0884ed1873a085a767c29f05953b36318864e9d9737d43628dba8ffb1c543fe4ec9868a0e0c1694ec7847a08fc1c44ec5853e0ae2761c44b0acd3b061cd86730dcd3afe35f8df49d7b01dc0884ebb87423a7a75cc78b0e93205c3a44eb787260a7c1268eb508e20ad275ac24d07260aca759c137045d1dc640b877090830f0c1e28566907f210441f802a9d6312a42634eaf895213ea756c0e704ae0aea755c2d91d530a7c1c983889d4f04f40ea4ea5894e159a751c39502ce3a0a38cc7190f9e13ea750c3a116d13a7e16b83289d3b07fc0d2822e9d3718bc74cc60b0c9d3a5e30b83e48feb1d6c3b2c8130ec9045e6fc86e91bf9045608a801b022d1e4e38b87928e071c0c3fa85d49d2b04bc015423183fe08c2749c4ad09c93a463c48e8f90321d3a3abc7f10ead3a361c982b49d1707f40748e898732085a743c58d0b5508560fe816904293a162f485e103fe08bc0d381a50d793a0e0fe82149d0307e42b7838f041539fe0fd858f074608822d7c0ad03e916b62d785430b59) (q (ReplayFast.packedGroup 6 0x15f487350eb8b3243a637f85c2a1cf3a24741804b01a2056401550e584be0c9a871c3a50b26065c3578225065243863be8752a1bf185c1f150dd8dfe1b92869c39921a5436e31b8180a1b312c409d50d78e9a1f3286ac7931021434e2be909aa1a3093486690cf8daa0ad2866c24d0621432e256851aa193037476850c78d321b2a862c0dd0421430e2cb852d0b8543062228490a17f05bc18950bd80f200aa2e3c49f0b8d42ee3e585a4a173038415c50b78b363a72852c3ad214942d60a4820aa167178432750b1862e0e0c15a50af82ea3a0a856c4a70e1542ae2688566a153063419450a18b2e4282853c155041d429608487aaa14714cc2bb85c2a14314942e1509f8c7a0ffa84ec44d0acd426e06e8216a133014c796509783061ab419f4d9784d20b2269cc57d042d347e03f8f0a9a3b365c68f806d00d6347268fcd971a7201a468f4d9780ba017c0308d96a12b181c123509380b6021a848c1d120861d74000508f8c1e3d4274ac0771d2942367b78246a11704c4172508980f2135a3b1c4dd0ec5421e0198f6f20e9409e813871ca10b166437c508380f63fda384c4c10e1142062b884910e2a1f727f1c5e31fc50ba603f851c84870ba412150698c3641a276ec3291dba13ea83fc60505de021c3ae82488903181c240507d8d1a0b9283dc5bd094141e602783e0a0ef16f409084a0a0eb17f41235073816e3cca838c035011941be2f485d90d5541b6017906b80b6022a834c05507c9419e28284ff0acd419620987fea0c717ec82f50618c1a10a43ff500b80a6402a3ffc04f0ffd417e1e883cf0ae212a482ec4590f721f7282dc605048d189e3138264a0b3020478e50578c4e1fc2175c2eb20a5415630383cea09718cc82550538c0a0922828c4490cc1413e16c833ea09b022c7ba8264a09710747d5504980b63f94823c7a30111411639280c8a08700fc1748248a08301a418e82668fbf1f1c3ef503f8aa6147281ec3931d893a4e0b78e92a077068409d503980da40de3168264a06b181c7ac8edb07a120260c28700884b01d4212448180820f4412484bb101111ee23d8557090140ce316806d20631d9413244d7858e18ec77d44d389ae134a817c74d041940b62d4870b0fd11e9e03387a71fc940ae16c830ea0530b847c550279dc60f3a812c2a70be9137e26f83e6a04718bc7e74ee78bfe02c401d80c91dce0f3a810c3ab0711407e2bd86dea03b1d24740432b8656070a80dc6391dd940661d890178b4208c280ac6550fdd404e0b1813a8e13180c1e840ff8e1203fa808c0490c1a0f8a807cb83032e2db2397c35713c11c26397870888f3138c2b08478a01b16841164ff39fe60fc2805c4df1d2d402603a8f0aa00f0ea41155001889602fa7e2cc970acd3b261d38ec89f870e0c1a24fbf8e1a1daa231c0b708c63cca7d9c61f07e13ebe0328fec880318e42004f9d8c12193a3b6c0670c5a1db47c14f2d8c260f8a77fc0cb00553b2e1d487ab8b3608c23b6c7ab0eda099275dc641080120660368fc4902f04bc7ce45218c6e1482402c065100920563128fc2900f01ac403481384763bfa407cecb1bf51ffe1df90008fef016c7f647f180be09923f7c3bf1f651f960368fbe8fc70ee47d744eb80da13aa3f0c2351e59082e0fc820a843b07ec10e422383f6088a122c2350489090e11a8242849308d4124420d83f20832107c1f9041d081e0fc8206841307e410443d3876e0f4a3cac3491d7508960fd8224844307ec110421f83f6087a130c23704c10fce1dc83f284c708dc13147838f2a1e0a3acc7950eb11d363ca874c8f971fc43f747878fe21f2a387c7870e1d1c8e3c387228e1b1f9438647a98fca1ea2395c7e50e551ee63ff87b88f631ffc3d84773901e1dca385c8170e151ed640b87b48fb720643ed477990321de2393c8150e4d1c0640987008bab1fdc2ea45518fc615423efc7df0aa11f763f085508fb71f6c2a8470b8fba1542007c70b001d1c26384800e8e031c04007470d8e1a003a387c70f001d3f860fe8fe0a00b18e41fd4fe580ce3f927d4c5251f513f260368fc886870f041a14fab87823eaa13dc23b04f5400e30082469ee70f147b94f8380da3e0a799c3c31e653cd61df8f3487fb01fc1fe4f2f877e3cba786c07f1e193a260fe8e888277080409d42a9847a0aa2226c3c3089908460fe8210842707f4109421983fa086212ec23904b90f861df83e087cf0efc1f3440187821002172c23f05c912e61e284b8845b07fc116423383fe08ca115c1ff04550f8e1df83e287bf0efc1ef45178c7a145a7a1c3ab1e853bae0408eea9e2f0efc78b4ec18b0a3b02800c46b07c53ffe1c1837f06793ff62568518857b067401542b7856e0de415e4ffb88323c227fcc0751fef18e47844fd58c263f52755c3a71d553fd609a81c290130b9c0bf476d8f0e1db239ec8090e791f4e2a887d309f53fce38287a49f4718f47d14ff18fd21f1640b87c487a30edc1e84267846e099a7e1c2371f863f927f7c5510fa71f4c40787de9fdb188413245159eea021a287c5150a1d3eb603f8fac89a7134c2b34517878201fc28b84009fd718cc1ffc3c100ea0ffa396c8130e593f760f18fdc885b18342164fe9880a193a216c4db08591e1631a864e86e720643c28372901b18344064fd38c663f4a132c23704c93f9e30480909fcb) (ReplayFast.packedGroup 6 0x313e5fe8c0318120dec2ac83850ac6305c18b84e9189d001e0038c00987b018410181ff02320b1c6028bcb8c5a4132003c007082f1a0c63c4007979623cc20c800719f9091e2de849c800f1804123875f0e5200b420b80c9000e42342028e9a882f18040168c3d192210142148417211a018466e4c91889e3cbc26c8ced187f18bc7d04c3d88a6182c300862f195a193c202841d211a01846624bcb91e618bc20c802d06f60e1c15c8565040215642b182031796324479080510c1e094c145847f19fa30f42298cad196e328c62081d100be021c38d87650c56335c34486ab0c9e10cc2714c3d8c5e2ca474c84051a1230f46208c3f00be17fc1ac9027010d34260fe8a870ab2158c0aa8149169228cc29a84e299fb15641bd86e6992300b41bd85591922017c373860b19fa36743178fa10c9e325420285ff079e1e640454cfd8c5e114c64a8fa11b392f2e4798281179632f610181ff058e04625e5ccbd083200b46108d9d01622f2c38e87270192114c64a842919f92f2e02d802d01162f2c8494cfd810a113c090849e997b0a041428c92993b114c7734c4f89820bbc5964c3b865e1fea609c58f22552f2e0e881cf1876326462780531f5a32542048c9691f7080c0ff8d0891e719fc63f441998fa0dec1c382b90ab21594101820111e63c8423f82390056090420c838122e623ea479c41906f60e1c15c82010702080c5e588f322de0b2c11d802b1826327433f8c14993b114c65e4c1383fa22346098c9d018a45da65ec3bf0cfe334a5e5c41906f60e1c15c856504020e042ac820308fe0efc015823b11f70b2c8b747c1840607fc08c46659eea022a20cc37b070e0ae465e84190ab2159423f866511e603dc33b8201040607fc5e58cfd047200ac47d88b70b2a111424887c107461d641114cfd8cee08040fe820303fe342c01588fb116e33f44464d0b8cee07f40ff88f91166222467ec595088a0a4424883470f821e4c678c38f11ef0e8c1d948f38402080c47988f7005532b66068453198d2f2e6688c728ccb0e1c1c082c922dd10665e5837b070e0ae465e85650402156410183bf1e4200ac2f38cad206211f447984190cca338e05588308ccb10140fe88890cca30345f38d9d19ba03148ba4cad86f60e1c15c820304020efc01585df197a15942ac83e308fa080c10083bf005617b42f38f21070232b414a8cd122be19f2668c11d1da532b62f385df0c9d2f2e1bd8387057232f41008203182632b45e5802b0472177c2f38c9d1a16334420c8ce319e240e43b38f1520ea193c67e4cf186f60e1c15c8cf0a06310a4215829499e308e441880ab052a10a467844199e12106420b82949a170dec1c382b9195a08e464e8c130bce42543ad876519e220c481c8ce31e123c44055829497970dec1c382b9197a32b46098677077e0f046688ce3007618b40368bcb193a181c7ac8befa0621d6a5e5ccad0782338c036862d077e334401d8bcb19fa0a345f7840920992f2e65683c119c601b431683bf19a200ec5e5838703ee0e0420385fb1a161e7c3d483d1079e0fc41f9857108a212a42c8870b0f7a124407b82c911b5342e036862d0ed60992684c11d021d32f61008203047600ac8b88c1322f2327413e8281197a33f43618d0b0dd234228bcc3bf19a200ec8bbd17719fa0efc668860700760f04671828717de10248ba5177906a0f0467183bf19a2101c3f088f10ec202ac3908bef00c2022a8b8c5590aca0efc23f917311ee45dc8b885590aca0efc23f88f722ee303431d837b0dce3a642198c0ea2ef18041e083bf0c760dec2ac803908a633143418ccf0dce3a64143840517be45d6030908ca2e70efc8b988f708a632541408683199d45ce601828122e31a0c608516f8402080c46d88d9005545b60c5821e9e9716041cb8f4aa2d709ac1368eeca2d305bc1b181f0a2cf184c30884e0a2cb0e8419283b322c71df43c651618cb6159a8afc23d04760b228aec56f2169456e768804b223945660d881b70055455e1388294a2ab0a94167510b8ada442a8a9c69f0d4a17d28a8c3a90b3e06e4117514f8bc6175c355514d888210ec3198eeca2970ea40d2822aa293167c0d3822c8fab123438a87d4a28f167c0d3822ea28b0ea40da822aa2871d3c2d651418c2e402c1f2913f81ca0862895c71704453936294912a9c6b128c23d4d459c6a35142048e4ca27b09bc1a0513b8cae113289cc39d0dc5444e2c49112a23b162488e51378c32097289ac5891d4544ce1358290a2630d84137829085a3167437c42cd85a20dfc1664fe182d23f8288bc395222d44be25487daa25b09a41a051198d7644625c6c35706a22e32895c16909c544a61348fff0595449e0d581f2a18f0d5c8635125875e1bea891c57d1d45448606f8ed0a23f15ec2cc86ff0b8944761ce8e828b83165c29685c0a23712d409d5119835a0cfa88bc16704211a3e34784b8a14315dc85051158ad61692889c39d0dc944461ce8214a21f0db417a510d827a1312885c44508b144262f48674a20f09d47cd50db8af60e6c2cc86ff07561b9437c86fb0cd6436a880c0d92201441614f83af059d440e16c824d061d4406066802aa1ff093414850fd85b20c4a87dc55d08f943e630983e4a1ef1abc3ca50f585ea43ce3bb87cca1d715ec87550f18af61b8a877c44508a943b637f86e2a1cf))) (q (q (ReplayFast.packedGroup 6 0x1014219841d0f822f7c38e871b1dc63d745ee8bdb19952f766738d0d1fca30ca5edc709188d2f460038bd30406080430486750bd617b4015802d179e0bb45e8840508663264219841d17b62f7c38e8f1505d6335484a8c1697a7080c10080070c1219d42f585ed005600b45e782ed02220e1c1c086d517a210cc20e8bd30f820b2c140840517be2f746504bdf8116018466f4bdd98361c7478a909519b12f6e6038cb9196e324c0308bd98c0e42325e9c12117a210cc2af80070daa15642e184a097a3001c30490b30ce92f3e30484690cea17847d042ed8222001c1768bce90333d3c06444d7892e3b4a176cbdf070e0e0426b828105960a2c5fc86d517ba2f7c2ac856317e645bc028825317a613a426082ed16c5135e26b8cfd17d1135e5ec861d0c6a18cc5ed8be300da2fbc84a4111800e195426b8d0f10321824048844f17d60a040888bcf17b22f7c84a80390ebe1ca420c8cbd17a1044600386550c1202445f582810c5e1c8c7f481109807337c2048cca8e4700cc0178c028223080c0ff80070c12024467584970222113c687872300c233e4604808b184e1c74393841899f31c8c03080070caa18240488beb0502113c675843301161c7477183cf0c0e3262675c00719af18247a84beb8c5e2fac3274723800e1824048844f0caa3c443178d0f198a302c39187a1079e180c3038ce7192e0a045f58e988e471c8c83b906d0f8230a240cc40118f1202620284091fee338226bc40109ae31e2314c6e91a09135e4048401000e0dec1c382b30c2a135c317862919fa2062314cf110c5e001c67e8c0f19be33e401780610c52022c38d876504ca0a04654481990121004003837b070e0acc30a84d7040608047908281049e09343178f991e2208041bd81fd0ab2158c37486e30d56138c0bc81c900021c6c3b28f5d19d6206465a4beb870e0e0410181ff092e19f408882c8901310040038beb17d218bc67e44d78406080479084051fee135c7a88bea89af101426b84091ea2338226bc4051ea2333a200c007070e08041bd820309ae45cc20088091e420acc6874809880a3fdc404840d0816335a404cbe3080e2f7a200cbe706f60e1c101820109ae30f479082b322e610140ff840b19da30346b08d9d19ba08d483a908308021d6c3b081251856142c3908833135202c402d8c571012424a61ecbe7081a331a5fbc8f318892fc61c38381040607fc08c8f071f552f1e38e808689af08041018bf118e6135c7908c3d005e2f1c5fb8ce90c3e01847b4808b0e3a1c6c7718f5d1a2a3e7c84086810242334c2fd83cf089e41ec68850818b2207dc07b8681179a334c2fd83d1079e12a42289080a2e71a0463f4bf7978e31cc7cf83870702080c0ff841b17ee3c2432082cb02320482625cc31189631743fb812d039632bc0cd831b1df53e7e3408cf69ef7016c02e8c2d1e1a3072674c68119c92f1e63984d7178e001c7bd8f9f189e1ba467486bf22e541de017906d011630a402f82c719493e7e0038c7309ae2f1c7bd820304023c843228cdf1f3e3fda7bdc6550c2a08e42af83811ef6337c1e086390bea3bb435986f89ef7313c6754cd79996313c6624bc797e231cc26b8c3d005e080c1008f210c3e0184045871b1eba34542768bc7199608040ff8cd90dd2335c36187e3196e3dec6294bc797e231cc26b8c3d005e187c7b4806101161c6c7ae8d150b221c7477185fb07a20f3c2b884a9089e11445e38c7520ee32325e3c67703ee080c0ff80f70232413424882c70f7a2f1c3854c3d8406080479080070cc6303c60480350d0230546278c3d1816187c0308f679ece345261ec035189e30f460544d798e62fc40038663070e0dec159868109ae303c6018c150066313c605861f00c2022c38d8f5d1a2a30f46048d0f8c26343a61ec0610c3e2f0c0fb8f690116164438e8c3d1dc62fec241906289af1a046398bf122f2135c030908718bd45e68bc8c4f18fd45e68bc8c989dfb3bf414a517b884e11a47e2c4d907bd135e32285650abe15642b18fc5210e1a0402f805b00ba33946528c2918aa135c197829aa2f3421c340805f00b633dc6548cbd18592fde769841b070e0e0416789d097e32fdc3408bf0a2ef02c43d3c4890f4d2fde0038bf90dd22fdc35f86d517e53e7e0038615047219541c2856322e210fc31c85f50dd21b5434a4d1780a63e7a687c469012130de61b863b0c6e32ca61bcd0f0c7e32ba61acc370dd230d268ac06107e5330e3748cc29a27345c6868d130dd2345268bd1770daa345a8bbc6110d121b546888cb522eb19547bb51738daa339a8b8c3bf078210fa8afc6131d35411e82387e2a063178433a5027840207fc28581be9fb3095c1594f998402080c2f78f989dcf184c2138e9b88d20f8a685c20104063f62684c24f00ad33f630484330c9d32463ae8086800f001c63e4c4f88363fda479c05d0396021a003c00718e9106605880c8800f0dec1c382b9083223cc0038bd5189e012463585590aca012423f804508a6324462284530ab2159423f84351fee2cfc6218407189218bc74c8cfc992331cc21a8ff7167e3244656cc6f080e31e2648c1fd150e0114023837b070a02841478a33061e05245944c4f8aca0dec2ac8385179e0124023804508fe1a0c6088c4f192232b4050828f1466301c18783591651324631784371d31) (ReplayFast.packedGroup 6 0x102c66e462b98222ffc6028c1908161f921f8c7f70e460fc43158ce088a311442af8381070a158c34a86d50df118ae6148c0b18fa18a4836871b0eca3ebc652804717f633a2314ccdd080a10346868cc487e31c8c3fb804700b20044314840b0c3e18ac1f8802f01163da438d8f5d18122f0c3408c30978701f460e867717853026023807d18fa12245e18c5d17f7195431d8f52978701643f1825f00422fec13e8bc297f731f43628d12978732fc6618cc087e3187c2058c7d03ee2f0c5fd8d110e3a1c6c7718f5d07e20fcc2418487181e30347738bcf20c63022315c047002231f43158bcf005e30347738c0e8c57021402380830c3e102c02c85650abe15642b181ff01161c6c3b28f5d07e613b461b8c230c4e3f2478c831b038230d4045871b0eca18ac61681e3184930de205804700b2022c38d8f5d0eca0e041c382c91fca102c63e855f07023ebc26b86550cfa337c61b86f90d7e1b546584c9b8bf60f3a314c04700b2004463e8c11005e3584045871b0eca18a462d807d195618b43f8462998fa30bc6088047002235848bb8cff00b200bc045871b1eba1f8c3148d028e471fdc023805918fa0e1c1c0872318a6022c38e8f151a02326c13582c89a0333843f08c969937011c042829504e601643918c7d0fee314c045871b1eba326c6808c21210e2f8a680cfcf18f9326e0238085052a09cc03e80590e4631f43fb8c5301161c6c7ae871d1e2a007c64d8c11185e316c84a908d22ee1f8c667860519fe340c80a8d0098a73de4023801118a6102c6b0cc4519dd314e670840d19ba33146878ce8988b102c2048cf51dce333a610cc211fca327a61ec4891ed12f7635d85228fef011c0428081052a0e04023807b070e0204164807f00b2021463e8299187a10045ee87f718621a0461747f79a221c6c3b28c170fee415c67f4c1799561a046574bdd98fa10146868bcf188a35842068c171946314c5ee87f718821dac39088f29ac331145e78c1118b632ac0588e9a988b30bc2068c26987b011c040807b00fe01640088d61185610140428c7d19de30f462b8c0d194e43e4676802f0162136c6498c450e3623ca74dcc9319ea1c6c5ee88f31891358602c808119a301fc03d8c2b18ae30346538d11005e02c46684d11a0da3002686c4691e2d341631c867c99f311c47c64ceb8912403c57148fb8402080c47d45ed8402080c2f585ed0055337e31b867c99b310140454cd199261c6a130c1cf063a424c7ba826097b7185c5ed4cbb88120fc265bc201040608ec040802a995b181c0208f6f1eb1328602f808a992708dc396876504ca098407e85d1031e1c02648c5370a5a0fea62ccd0b1e11311e0088118986733cc3138ca6983f3a441d94c17881a332a603c3810abe1bea5c0c18b18b120fe0a58b8088a31ba40c044018c723f3a088c4510fb5011e6398111008e10d463a4047800e04446398bf3070e0dec200804705660944127824d0cda08e414682891a163e642fa83c117de0804101883f125e319c053835510d9011e003811118e608041018c070472011c13f828d00560f045f982010406305c5f7883e982f0e1c1c0811d05922fbc58c4c07800e04446398bf318d6044463984011802113c01d8c5f212a1d7c394841919a2307a200c111080231cc04f849e922f332c67a840719bd10061008203080223ee2ee85df005510060038111070e08041bd8203180e00ac2f588fb051a100247dc2030402301c01585eb000e19d41018201180e00ac1e08d0b000e04446398bf3070e0dec1c082b304fe305c48b8cc518660b2c66988fb188e309a60bc3870702305c1e08ce1070e0e041658cff11f630bc623c489123d245e1e083870702311c1658917080e33a2623cd0b18670e1c1c08c1799a20b247e74c07800e0e1c1bd82390bda10025f9c613009210ac74d4bef995a31aa5f4c5eb0bba125c33a4be38d0230525ecc20104060efc024802a8f830e1c1c087c088030acc33a4111870e0e0410181ff02222fbc66e8bf319e610041658119024a30ac24489d4880304445f38bef19ba01846038c0d080233bc10082030476305c6ce828519762f8c5f4802b077e331c2048bd897d301845f480530812331a5f1ccbb188a2f8c121cc9104852fa6045908d0e3a181c78a8cc704862fa260bc11108020a046774bf3982e04445f78be719ba01846038bf31796329a5f9c00708020444677838706f62fcc14082b297e718247f38bf31eb5305e088840119de001c2028cd6980f080410187231e422f3a5fcc36305212fce1df862f0402080c11d802b07ae193a5f7c111080233bc7878421022233b25f5c08b1eea189a5f4c05318892f8e62281d11975145602f85150c4d2f7e0179034822310040888c7897bb08040fe8051060e079c0bc4bdb884e3f125e9c6310df9135e6028caf194a45dc61142ed9e7a3a1a088c37b070e0bb4159811109ae0e0416782390402080c127802b024220e23e0c2cb0f812f3e01780351811135e1bd838705da0acc0888203070e0e040ff811905020b2a176c111000e0bb426b8609070e0e045e7878505952f46635840918dd135e1c38381092e135c16789ba85db04441c3838105da0a141658bcf8f8204844dd42ed800e2f4c10182010c1219d42f585ed005600b42f08bcf05da04441c3838117a20a0402882cb0c9e)) (q (ReplayFast.packedGroup 6 0x33420fbc00103ee00bc0188451179e2ff42168c0e88a307dc0198c5f18fa00b40fb803503fa080c15887f701e507de030802d000231f40fe820309ae11440fb875d08e233e408d80f30562022c38d8f5d184232b46138fe519a507de22884d700c200b400087f103ee022c38d8f5d18563f9467941f7850208ec0608201040601e401583bf00c2022c38d8f5d0e3a3b8c0fb8cf31792331c6ce862520aa181c7b483f3088a121482f41c784d2071a3f8c7f1194d1146000862f18fa195426b8061005a18241c381fd0702080c228808b0e3a1c6c77187650cfa40dc5e182c91eee2f2c0798281089e11c45e690551b392f361df8cc697970efc0308c7d09ae0ac46358bc5995a317a5e1c2c718c120260fe820301da19cc07544518c5e19542f785f108a1172e32a845089af011c63e800109ae172c03b807900c2022c38d8f5d0eca40dc62887e31795172e3178655070e0e047ab862f0caa3d4c02344d790120184045871b1eba1d940008bc309ae2f142e58625182a42341408c20978b3da45e28cf3086633da5e2c489185610cc6164bc380c2022c38d8765008e01e45e18627194e10cc6544bc3808e01e40ff838707020b2c08a808519ee10cc095480998fa000466b806101161c6c3b2860910121e1426bc3e9206e135a404c06101161c6c3b2804700f231fc3138c608f830f3c76d8f588ebb10a48af45658c123fa2016c0010aca1d743e08011008e0134025802d050a31f460386d518de30e46338c5f190201840e8907e8f8300043ae8635003231f4304865517863dda3aec75d0aca005c00c8c7d000218245e28011008e013c6518ca5081200b465787c10c4a30f4611475d8aca0044023804f000231f402f875d180620245e6871b0eca189c132862d19c92f36016808a9013005c00c860917891d762b28017003231f400086090eba1c0c4048bc58caa18bc2fa8bc38caa005c00c845186f615642284809805a1fc602f825f01161c6c3f2c76518651c0e00880470c1211c421987028ebb0044023804f0c12101439184710e0733f42f0867501b21c0a391ccc708123372381c471093d159600080111e2200042b28cec8c57181c82146298c5226140a589988c5305540a7897c8acb00447e5441d8c6618241f8c41d0c9d00060428c7d07e200042028fd50aca102c20687f7198a18a4008804d1df918a61e08c7d03fa080c65b80f319460ac43108c950fe200cc3fa87e08acb00041f88c7d080a3f5404281fd0406333c2048ce119de0f042388565196e18a22b2ccf519de10246708035080a0e1c1c08011009620246248cff17e230bc167805b0aca021c28a871b19561ce43208ebb1dd63c34276831b1fb6316a2b2c1c90396409c62d423584720134015400198f20fc40428c7d03fa080c00083c10aca00b401a8033006232dc3fb823501e62f0c30990648acb000463e838707021c0c2b2805900f60b2420087228acb1c0c00083f118fa15943158ca700be1f92315c3870702100431582c88acb1c0c1f8856500b61c8e045871b0eca3fb460b470380020f0465b83f1009a0204391871d0e363c543b287390e061d743f08d9c8ebb313c3f08c988e0702041e08cb7009a012c042838707021d741678eeb05360cbc320870301021a047cf8cf31896106c2768eba8ebb03dc2b247238c820204045805b0e0632f42b2c6810ac91c0e02d8f7b185515962b2855f0ab2158c78c862b19e518a607982b1052908d664a8c410c2a0ac412e8307053100061f88629000200b401a803318fa07f410187f701e60ac43914001800231f4381806101161c747718235089e2f1211ac06101161c7478a8ee318fa03040fe820301e60ac43f082350e47367464a8ee719311c0e63e81fd040633742388cf9023603cc61482b100b6325c045875d0fc1000663e865500221c8c000844f01b61c0c7718bc599361fda391c04d002203643818f150fc2317a381c7030e3a022a381c20303fe018402f805b194a30a4163810e80030134025804f018207fc381871d01160004030805f00ba07246628c43192e329462a85fb212230ec65c470398fa3c543818c41192a17f4124867505de184466a47039dc631f411a8c430e12339c3088674846b17ec1db81f700c2187c0458f690e363d741f98be30da21b4c5e282350e0518a61f8872319d2030463e81f700c2187c7b4808b0e3a1c6c7718f151eba0fcc3408bcd17d62f8c3f0862897c716442fd8be3079d2fae5e68591018207dc027804d19a6327c2fd905517c7111482f4bc3856236723fbc47108ea331a391cc7d005a00d401986810c5307f41018cd30c52327a315c11b1da518a623a82b101e50fc602383f100f218ac60b804707e201e43158c7d0fee18a43918bc3005e2f8a5e1c04700b21f92391c04700b230446558cff005e2faa314c0470022314c3148d6119c118a620586288c571fdc023801118fa1c8c3158c53188a18a4670462b87e2011c03c87f700b22f0c5fd804700b21fdc1f8807900ee2f0c5ff862b0dd2306a5ffc02f01161c6c3b28f5d189a1f8c7f68bcb99661ba465a4bc397963382391c7f707e21c8c023807900b22f0c6708bfb994a2fec7f64bc3808e01645e18bcb982232ac0178bca9787011c02c8bc297f7011c02c876b0e42022c0178c0097873034653802f0fcb19947f6472399de) (ReplayFast.packedGroup 6 0x3e9635784a9032e13ea7d1c2d918291c1e383808c9f43060c0ea4f9f86b6220a7cec5a110812f4e3178bd29f373ae41d94f99894a37ca7cac6af1f1b12a440ac59310293dee14f82b49eb715cc7ad4f798ae60e3c7adc14b041501ce037807305913d5e0d491069ea70e0c18082b49e9f3f1c07a85a10c6e33e279bc39305f20ad42ac83090dcd3a6e1c982571d353c861c986a50ce21b826a0c4071a813c6616c833a989701c46254f0f845e01dc1184f0780e206f277ec4b90acd3b6e03881c29da704f418b4d0b875e342a75dc3ad1d513a6e07182b29c9b06e419f4c3b8b0630ea6cbc3a1069e0eca65bc5a1076232da6b0c6bb0df9344e1c78a8e9a2305bc18a4d0d8cf63cc2685c67b0cf2325a681c64b0d9d34061d381ff034a1f041c482bf201933fe1cb90d099fb1b5c420915299f321040c04cf784a60c5267ac3af0cf60b2c31f8c3c99e712846dc4cef8d5a30f20f1c1e3045d33b60d583f70a3d33a62aa856108fd339e11f8c9899cb154c87d4ce185460e2215ec1a3057932560748c9499bb067486c4cd783063eda66ac529095a3e92669c20105b63aa2654c10d1951334611880b318a9333e2d08e9c998f057c0b8802a998b0d6c1a88a5899870e0c1654cc187460d6c60f87f6997f0e547ca4cbd9d22088a65dc655056932e61c9838305fe0aca65bc81300f2405a65ac5d71fbd32ce0c681d499630e24151867c995f29a40cb8a2899570e0c1bc83109953042c0154ca782b600aa652c22f1d66070a5d8ca591762062c57f4ca385ba1a52482c905121217d264fc47f084e11f264cc2db0055325e1c98ea91d8e0b742fa4c958b0e086261bc6b9186d3206135810d05990aa6224844b055131fe1d786b90d6a31e67639025071131be1d183a115fd0a7614e82ba98d7093414a4c6187422dca62fc2dd071131762ed85d70d79308e611831698b70e2476382a30be90be61c982f898b3165462bcc1f1e813156117823100ee044a629c04f07cd314601181c2989f1fd41244c4b80de4032624c595044531167e38cdf01e9310e1ea853509cd31062508df285f30ad417c8388987b16841d886fc987705d410c4c398cf617d261bc6b50be92f462c18bd0986b0a8c8284c338b26088a618c39901d20ae2617c67920a130b61d4838898571d643f24c03872a300a614c197184f164c1104c2584aa0a6a611c383057530861ca8e82983b093414d426180be098260dc56b098d2f2630b8bc89833162c75742ef8c0a0bba60bc061197530561d591189823025c8984c0f895a3932606c59322d923ce01888f298170e4485a4c0987264332195c1350655019603282648e1300fc3844c058732426a601c583215d30061e08fa28fc701ac3f1425d8c2a097226bc30309ad114630b845097ff0f0465b4bfd8b1244e25fdc431202102060408eba97ef07f41ce86e70cde19a42b384b30be92fae1d7867b04da3b3a5f3c56f072216a43df915c97c73c5c7ea82b297ab085c8ad80ee97a33a0c10b80b31de92f3e0b98218979b0e5c0b786a706252f2e1348f9a838b16640e24bc987be161c8a04bc58732439a5e1c1891cfd2e062c58702902b3cec110480986fe0dd415a47f78b26062c11047f1874e365a3f2c4450ae215423eacf3d0b551f060d283a906751e161c18377049a0ad23aec2cb059e02cc85e47238b0e085a381c56f0b5519963398f3688e715b42d5425d809a0ac412e446188c211cc2b345658c2245d213dc27b045d137e3ea84f889af04c483e448580be3fb2240cee31e2a1202228c05309bd10be2188fea8847010430383d087e301c409781db038508d6100820304690bbe177824883ef184c8bd402d80ee0462000c00117aa00b42428c7d012a011c1f88c72805b00b40fb8047070201cc1c3806f059201d42af856300e2146c0ff89d91356025c5c0898283ef31f42428808805b07dc01680750846121462c40af815e07a4149402d80022f546398485085e00b463e838707022fcc1f8804700e601bc1648bef012a2742217c02d03ee10bc21a848508a233ba242c0110086011a228c451015631f40fe8203090a0ac4075445188a2121604d804688a3101405581fd040603b42278cc70bf6367402087c080b301b440a402d805a000421c8bd4805b31f4304878518fa18247a8838707020b2c01681f700b202541c3837b13760a34159405998fa00b4008805903ee0fc47ea809518fa07f410180eb05623674663802f0fca1d6a1f8c11f19f107de0008bd4805f01043038f58805b000463e8047005a010c3818be6805b31f43048d0b0c9d000663e81f7000200b431a8564805b31f400081f7080a335c63e802d03ee0fc4000802f18061d74676402f98fa00b40fb83f108a20e1c1c082cb080a000404284850e463f54216804700b2135c092807718661dac3908665005e00c45fe466597ee315a26bc1ff022a2754615848919b9121663e802d03ee0fc4000875d17a11146672840919a633cc7738cf687e307dc2028c7d000218cc7ce41f798fa0004304845103ee18cc1f8445188a207de0fb8c6e88a31144016800118fa0f0465b8fd7090a135c63583c10406080401582391789135e02f8c60890b11440008c7d1fae0f040168cb7070e0e0402c807b059212143198fce890b331c61980350cc911460fb802d008e01640108cdd196e)))) (q (q (q (ReplayFast.packedGroup 6 0x479e2bf84e0a15f00748574ff18ad6162c75885a79fe2169a85fc189074a1c5a63fc393049a308a413c2d906be42fa36cc3ad0b424064117819d195108962b791e7241615bc2b589a30d4e26641ab838d0d461a7490483b10b4207fc41388290ad2480c866899b132e30e407a86fd044a1b6463f52098ade479c904920b9d822652904c56f13260e8c2b589a30d4e2664903c38d06ae48161d992038f221f2c2d651ff8c660fea828c6810d993cee8a8899a844b0e0c8f38edd06ee15a42b589a324020df4413882923fe1a442fa863f05a603dc1124edd8cd24142112c6ad0a8a150c1be82d50d6e1ae44d2899b044a264c2d08351074208bc0c18edc844b15142a181971e7608928ffcf31187a16744c989a523fe16b2900c66f0d461b9a8ffc3a30fce3a3c614899b05b226648fec7f30f2647ee1c69138a3f3162c2d4515d8722082a7d2c5931f492fc68418bf0844b0e94112513186c244c267bc36319ed33760ae8cdc985f0a9c61742ef807a0bba25bc39122b90b8e17184b6a0cb0e1c000866306f60ae25fbc58917ed1d76832875c9927018c6494817833a205a2e5c5e30b9547d61c791f4a2f708048bd51f78036004407951f59f36083281dc15b207547ce1d187f6a38b105429f4c5389ca138c354804f07c50c362c4911d061a47ba23ac47518a5350e8e283e09a7b38ec69e8d431a8d47c62b0855709c947be1cb86e6a3db0b747c551eb826605ea8f1c23923c547a62c486e6a02702e41c44c3b872a30ea258c4b12025479e2b7856d133d1a8616e86a0985b07fc61651e5998e3a0a8efc38f041938ee8ef8e3b0812393a8f1c23d056947868ef8d3d1a87101c6a151df881610347174b7b8ada15ac5bd503b896a40ea8eec56d0ad627da79acf1707be3cd430b83148f0f1e1c3c84abb8ade15b42b58abaa38b01548e24f5387263d4a8edc56d0ad625828ecc39722a61b9a8ebc58508ed47560c18716a3270d8c0b79192a39b08e48e651d384a6015a06dc0db0055404e16d9012a0770b6c81d50ab838204ea350c6a11f15135626a90aa8a2f30f41d88517045d316e1c98c5aa3a31f1426151cf815604a2653c04b194d473611d8290a1630e4c85851cb8c260f7a629c61318a5460e1d586b5230547260b580568e2f163c38b8220a38f30dc37e502185b240828e2c393009e014c61151c3834e14bc28d51c19dc63f42763c39503fa32667638c99071146fe03a812897f309345fc472381be1c8a8dec3a1064d46ee60f8222a3730d44566512b8b1e0e8c89551b78b1613da628c01b18a108962c98197044946d62f785dd0d5546ce2c08f3f0dc542ce34c90b2a363062c80787f6a0ff06a413a83409faf07f47eb4caf82d208625d8ccaf17613f5e2c48cf8981f160c607410f821e3f5a657d07f195d46ae071821182ca084219bc3372355409e0099026a35f077c117410f804600740874f5f90823d7a8d6c59d224946ae09a91a98d220b9285ac3a52169429e1c890a6a34344740ac91a12295429e2b990a681cb161c0b280e4a263067c8984c958732325210ec18904392f3e2c1839901c62f3a77cc07d1df1469e2cf8fb4a34b09dc1a042f5871a0bd28d1c1830f2903960728212a343456c654519f8d5a1b2a8cec7cf09f1466e0a78eb0a33344748ad817ea32f0e241568ed08ccb0e6c332519586ae0d6c528516385ae0e848669163064d464e29a85aea3230e6c1c447c184d20d843e051898afe11fc8c4847ca1670e44859429d84820a72859d0b321a1463e76086730dd21adc61a8f3ea31b1abc3654f4f876207fc7638f4f0dc9462e011801d022546261ea84a29e9f19ac7a750bd8722052485e8c0aa30f1aec7db51858d2612d4172515f86ae457a8c1c2e10679460616b82f2a2ff09a41d38ece896f12dc34a516585ae0d248b2517d87d6388a8bdc2e3071145e61aa8f9b181545de11c823b052542ce0aa90b2a2e7093c07382b6867f0b7c19f4fbf87723efa6b0c3ab1ac145be0aa869905e945b68688b56a1cf1a5c873515f86a22e5a7e2c3a91f89417e13487f1059a0e0c82f4fbf80da3efc81c5141a2821fc210fc21f030644b45e586e9198508761d287791d1e0c9410e825f01ee0b228a0c38317953fb67f6874aa2730d5c1d9513185be2f2a88cc4b1095e0b92872c6ad21c91c3e0a181510e1d441e19982c8a1f70b7c1c450e784820bca408c8110ac23d12870c241056d43461c8857302aa082a866c3a1076530a61d28c28a17b1d2c3b982f0a16b065c2c9832921c20882859ced705e931fe375884118fd30e633c8c38a15f00440bd50a986260144188509b808a0a42848c2cf059601e47c440ef803600440775081872e1a9c2c086e6a0ff06340c48b12a0f717a42f086bca0ef149c256881187aa3bba3c1c783102141b631f86bca0bf1ba482f5065847a08ec165506384da0b3282fc2c10679415625685270afe0f5427050438c962ada81bc1b5035e00aa81ac07d05913c7e2bf8f1ea04f004408950258cc61b8280bc6af2151405625684e909ca149c7ea5011896a159a65fc6a7197d403e3a98fed8e8607527f5d1510a7525964b2896900553f96187861906253f7e3568522985b0b646164fdb827a447267bc16b19ed3f5e03b81bc9f97167c1194fc98b223b943e784910a9e13ea726c2d91c993f162cf81b90465) (ReplayFast.packedGroup 6 0x2104219841718f9374e09e80c104110ed61e183bf078a134c26a83b49b0317942ee83c1077e193c5f74d678dde05026acc6830d9d071e0e38d590b0a31d44204d598dde37fa64ec6ef1081071e6f483bf1b960f0463a85eb0bca19f487584a11a7611b41e28dff0dd21bbc6fe85191082071c08e811f1ace356464e86db1bed071e1df8dcb0782376c2368029004234a4030803501161c6c7ae90330fc636ac0e38d889a7f19f469dc109203134d68f98e9111ed251e6e48dd9080e37aa468c8d1128e062c4614c65a256215a5eec19710d11c461df87111bad22a62b7856b115125ee2058d3a92d31ee43f64961880a25824b2c35b071a053c34c910f076525862a0846c92970e8c79e83b2927716741e083c5035a2f7240ece9d1039249e0ff8f9c921319dc248490583fa161c42048d582920752451c56f0ada228a457c57311071a64758484fa1a2435c263403f909e00fc45785eb0bca17742f790c9120900fe46a884f071e00fc2f585e50bba00a401080190bde009c4938905014e217c4b2857504161d243c5920f1106252c1ab826917f224ea46ac38f007e0f0c1df8f9f11061e2c3a4820b040e15a42ba80c112d211fc3398908910717ac2f285dd0bde483c1d988f7124e252c1cf88d5109e241408482691ec500fe09e803f1fb622bc4b0897b110530ae2ca81fb095230ac8f9497b829212fc49d49778b0e037c10c495b81ba3ad249ac59d0a452086014802106623e1240ec5e50bde1af43f2c3b1228d16be1cb8312897f0efc1e286a7076b160427440898d2e467a01fc84f0b5e04f440e80a703d6060c49a895b0a5e14d44bd8977095200fc1ab83511276252c0d288d50746205435683ab1e4e09a4493403f8b5e213c40e813d014e07ac49a895b0a5e25ec29a89770952072441083c1076a0efc6328db518d236dc690803f097e0184044871d0e363b8c7ae911d115e0e3c0a287051a6a36f47d98c9b0b221f94061902e9a6b256c2198db8926b029c1e083bf080a24d41ab83511276252c16c81ad179a14e2697cdb71a42102c6de481d903a16bc69783611a7d34be0f4895b1a5e14a41b08d349a5f0b9c2ee85ef12ee1aac34c8d2e9a6b252c2f283c10bde0efc4bd86bd0d5e34c46ea84091bc934be1e083bf1a5e34d46f14d3f92960b9c2f285dd0bde14bc29a897b0d7a25dc35586af0d32384269ac4091ba524d66908db5081236da43cc2d7069a1abc85a485f87860efc33980e11db116be09e881b12ee16bc49d8155223a22ba2d7c3630b5d207e2cf91c28b5f11b44ad813d0b5d20761b1893a90370efc1e2879d8b02138a0a0c1fd0b12210209fce650b0204fc0a0922509822554388c3c11bce489c2038e068b9f052c42f44478f7e16b20a0c029003205ec6c0413f805200640bd81411b0239942c2857b0ad220744b08d3f027e05140a9814b0982206c42f84470736409209fc961086a10141e0881f10f223fc0a3813f02920e6c49a86e10cc6111c30187090f2e1e743d08f5d10021c4434d90530b9e14ec276824d1c36345469a4d3f9cca15ec4b08405077e16b471c87e909821c243a488790f4212dc388893511fe414c1268d9c92c325dc0a58882903b25840a58870828339942c2857b005200640bd8569077e20744548853115e228c82f86e10cc63604260814d028238e4223c3bf078238c420283b5086610d42d68e451a7e1fa430f80610f6a115422284471fe5417e1cd888c9ccb323442045c78af60f0c1e285c69c9f15ec9144e3383fa48c22e3c1ff0b8d351e2a986f888e311c433a446d877e393c23692271c6511b691383bf08da393c6fa84070d0638f2665c2c70225171e2cd856688db351c2028663000211b408f84710b8d11b623692271be911b6732846d1c9e101c66583bf0d0238fc3778e409ccb39943318001080a171a732ce4f1a8e0efc7328dcb1b3e101c1468df49ccb17ac2ee867507360904159829f1cca351c08e8e4f077e37d46e58d67050e485c6d54e659c9e17ac2f283bf080e1a0433e8e3e8b8f129491785c69c9f0f0432592271c9d38ee1d5905e9c6738cc2038e6491a306240c688d09a8f0efc1e08d47244e38ea8f0c59d0acd351e1df83c1080a17942ee91e10c9e351a91acdcb1bb610246945233875a08c2918c57d245148be1e183c50b6a48b62dd856699970efc6655227880a17942ee864e9a8310346a045b3a44e31cc2d98df29c97093415b4ccb9996210271bce370b7a392a2d9c5b90b662102915c74b0f8e13124b7c5a90b1a162c4b752298b322102913c5bd191a489a4a8c58d12a1489e2d885b7108148961df8dd68f3317ec20687991fa140c632a8659059d0c7e2eb903084c70c7c131504780ba00cc0e7808c904f0174823479b8d4e209a1e9c7290f360f4a911c6011eb11e663cc8ca0a09b017c82643f1863613b41f84fbf80c200c40e8808c846f08dc7df5221880e1c2290fc5fb081a3f42529c35b06a2294a90ec07f0a1610547855071881a41c290dc52d201148662858d1ea42f18b403292158fea00ba197c5b720cd09ee197827aa42718bc31d829485ff0bfc84551078706441a908c14b1fda3d6a8e3c3a7238d483e1a890cc869706247a0834b201d414e01e905299630e4c7548cb08ed3019420c87290ed1483606f847aa41700cc0454f7f8c5a3dfa904d0a50cf9)) (q (ReplayFast.packedGroup 6 0xcb43568021007e163c2d487f30f261f9c3bc83a312760ecc1b3838f071a0f14193814111350f16010803f0b3a000c0ee85290be60f04003912b01ee17942ee852f0c9e097c166890f1072029c1b182988783000c0ee852f0b3a24ec010803f0a0e001c46388c30c960d442d687eb0e261b343568f31117507762ce80031276008401f850707820f1428c851b0d5a060c0ee85f30c4a230c1d083510b5a1f9c3f987790f260ca41b383b28c4b00842e6803e8be7008401f91db120a22a20eec1dd103517361d1871683bb0f141e0859d0a36000c283816f03ba17346dd8357117d1736010803f078a0f042ce851b030639fc3a9877d0a321ab4001893b0be605042e645f3804200fc1e283c10b3a146c0c18e7f1d1e1f9c2c787028b9b225c3ca889a8b8f04f474045b98f2616ce1c7920e8a0f171c00144bf980a3a8c1ce86750b711226084914a86631f1c3db4027a222000e01383310006209441481fd0b12249c420882d0b3a16b40de884a877f1ab460c4331877e000c412838f06b60cc4416846d929616b21dfc003104a0e3c0018847088e3d6a1dad01d0fd10cc62c08926837b1d3c8f9413f871a0d541d941198b3e03aa014c5990de9000e0018027807e00862d990ea8007179400185dd0c9e168c010846d12c214fc23683c1077e2fbc2ce83b48043000c4a8886d0042227c2b7838f17ce16a449787e90e923a047ad813d097e2552010d0c911e1000e05580590006008401480271bfd00a600386eb0052319c6e088410db619fc6df4029807e04fc1cb86eb028217cc2f585e506b6214c1a8856f10d21aec16c896f0fd21d24740813d097e0c4c29d8c7519f9008602c8003080a046418d8007078200a401083bf187a0eac37e859d037e413c0de813f1b6a36dc6908d851b761f8c403853b0f4a173425d91c0827f0d6c09f41bd805200840df8d311b86364c0e7813f86ae219208cc003000e00a401081191a62370c61e81bd1b260cb40e7887d17ba215a08cc0070052008408c8c3d0379046602c803f0006046424b8007187a04fc19688d11b12361421986c31b150cb61e083c5126904fe00383c110e221d4434856d06a231946db84891b810466001840507820efc6ec8dc91a4e361c6dc8035039e209a02cc49b223d00661d586fa800700640018007076230f42d0813e804f001c7078df308661a0470340038032001c014802100063f740de81bf065a141c37e400380320f041df8003007e126c21e82851a3a0cc2001c019000e0f041df8027050a09f421e811900b210140308711103a18942448f6900061e9a40ec061080a001c1df8dd1195a368a388c007077e1c446b58da31c06046c8438d5c8e231a046b48dcd1b42046c01a8607211a356a08cc0071a5a1a046954027880a0f041df8d1d066210f424b85ad0fd21ed41e08007004e01666f086811bb9009e3888007004e0b3409080c102320164701891f123a1a0c8854119800e35ac3408d68804f001c010802701ee046c08c8ed1075e228c767912b116d1c460038daf0d0236b2198c40508660a2c6d48d9d1a4e001c1e0920b0e361d9481c86271bc10066202800707820efc8b8843b050a0a2c00c83311a3a37e46948dab1b3e189c7ba920a86630f040148021078a06f40df83310b3a146200cc0190b42050200cc711003234ec44947119a76218200cc02900321c4480c89270236160436d817b056e23fc0a58d7a8e230f041df8dd71bce36cc6998da700da32b22f7c0dd0565173e2d6803e8b8f001c61e85a1103916e68da86e688ef07a40ef851e882f399c33f8e688787018465641c79fde3aba09fc821045d04a60848fc481e7111c25b40eb821248ca003c007027e03ac2bd8e4f06f61b92075c0eb025200fc2d687e70fe63a3c3c980f3111a22dc2b7838f241e39fc47b912b11d6060c1a380f72282236a079c007027e444a075c1290b42171c01f8141124e16842c080f2800f04fc09481c70de21ba437780070b7200fc6b3858101d603ce2d687e90fe61d243c9888d11fe0e3c740920f0b9e3a7447540eb807e16b43f387e90fe63a3c3a48793111a23fc45b838f1d02483c0aa8e7f11ee23ac4718183068e413a003c0210032009c42081fd01d603cc00340eb83fa03ac6c088f0827f04a4331813f07861bbc0008840878704a41e18df317d21c4447843c3825220d209fc5eb0bba161433a40eb80320f0c1df802708ee11fc24b80ea825304a409f8e330b12301417ece8b094104fe0948d671be504a609f8c7d038e17942ee83c1077e105c17e864f087210146e48dd91a4e04a401a806101160b1c38d90331b510bf66398df31bd61bbc34182fd1081105e2f585e50cf90bf636d8dec827f31f42f585e51a7e31f464e84170bd6179470d867d075e00fc24b88a3038e0e6c14f838905aa10cc21a80290bde04fc07b82c702360acc1208c6b05320b941a3836118ca44ac44390bd117d04fe2f585e50cfa0ebc1cd829f07120a7c0e383c1005200842f783c50fe20b9460e82fb06c60bf425f81bd0a76167429186e9027e384a70dcc9d18fa217c24e44178042011c07081c7093a10cc20b8000993b16cc0e34c7d838e16cc1cd85eb0bca19f463e8027003203b401f84a1193a3b1436d8df2993b168c2508c73193a37ca63ec1c707860efc2c286730cca475c37f86ef0946) (ReplayFast.packedGroup 6 0x92434c83f18daa38421e2ce991c2100e6316811f023a357c6b6803900ca1da490b8767089e375478a8bfb0fc23812133c2671afe18ac3ad87611bfa3d743cf8f7f084613b425d81e10a79099e316806d078a1d9c3d2826707e23dfa275cde5051e364c6e1921509d532ce0088f0a995302dc22f8f32994b447464c84dd21d5242607b890898fb160c0fe84ad0ace447476885f508ca31e426e85cf07f2146263cc39d23d131ae1f183e508cf119c22d8f6a98b3005400881c2986b04b419081cd03352fde2de84330a7d2fc610085f320c91efe25b87bf1701247614f87f092330e9c14f82c904ea0e6c48c85f3040243ea48cc39b074e0a7c83280279e56009a47cc357193922ee2ce88ba90db0e3443646238b42188a476c52917ed228e2c088a291cf0e946544327871a0c9a104c573041122be0aa88ae91bf07fc75d48d986fa441a45dc1ad230d08fe11f88ba9187167c48e479b872e1e6a459c585240121d603d8bf088cb119443a466d8cda30d220fc41f1ff1223e7878ca490832104332486d8692458a42dd1cb1a85215e1ca886c906f0e348b2483186a6405a2f8c353196517be01c908c8a2f168428b45e787363d3a2e5c5f10b95177e2ce8f311296244a18dc59d12261be211ec169192903b637f88c2804b0e6c33990b8802f005c11e823f0736478c331800101da0e2200fc3990bdd005e2f385df002e45dc7f488ec802f223c11e801711ce0d7446f883111b21fc463e80f7116623e41d188f70b2a32f200bc91906360d9446c885b111e0e8400b823d003e00941d7883110ae31f441b88b318b223e2624c5951789246611d823d06c20d8c47388df0742483c3c48e8f1062236463e88b3075e0b2407b8c4911f1223e1a3835b10b631ac4184889880a102c7fb8de6903300e440c8f58906f0e3c4444239893614dc7c740ed875e0e7c1ba80ed047a08e446c8c7921920acc4478347106d223e4478919018230de2ba91f4906f179c2ef9177198e4732076c0ed186e0ebc41b4cfd86920b5c17a4ce78b321bea076c017004a339c4188c7901d9325e3258c9699cf08f411c883107360aca0efc1df03d21472671c38f0aea082a5f7c35d17dd332e2cd822e998f02ac3274ca9832e3e52427c38f109d329e2c7856f193b1f541d94c7d847608f41d68c7c91bf0e3446f4c998dfe2ff2476d1cd19c623b2109c5890425325e1d990d50d9931f608482c898f319cc1cd91e298d7029c8e64c658b26062c46d4c5b9bfa13d46c44c39872245e261bc1fd047a08fc1ce83888def207437b4c318d6e238a60fc0a1049e0a42602c82920312fde3538e9297df09a47934be9859e1f8c1644bdd803600440764bd1832e0d3435783a51d3d2f1660f822092df0b641af831292c319cc618454f88ae153c26249558b3617124a8c3eb0925252e1538edc9277062c38b4935875a0424115492f8792375a493c2311e1e206a48fc58b2229131e34c84c6923b12d40d8851c92271adc3598086921f030475a4905873a16240b9913e804f0a7c77882c91d8a009c15948ff86b64842478c663210123ae2728d1709c1238e2ce86f491b70e8c468d00f0441231e37f83970dc5230e2cc857b0df2227c37d48bf871e0d6c427cf9b1eb50abe2b98155109d0aae15582af071122ee3188691010d1e8e3168d150f46328245bc0a3013200aa1e8c03b07a101e603c8cca915302cc025800291471a9c80a9080913f18dc37286550301226e29990ea912f1a742b2462387623aca2e2c57909321712131c62304c5224e08d8f92911b408435e4887809e11d41f3887d8c2e1b9a43ac657016e1132001c0031d2921c600191c68db3000c36c486d80064792434c00318b5219600191d890c3000c673485f8006326242bc0031d8d214e00191b29097000c65348478006331a420c003231d20e60019036857b000c15e483580064682416c003187120a60018ca8904f000c68548258006325a410c00318f120760018c369037000c5e8475d80061d723f1c00322e9159600185648f4f000c5e2474f80062fda2e5c0030b951c4600191588e07000c77946258006454a2fac0031de917ce00191008bd7000c86d4521800614822f2c0031f0d17760018f768b9f000c79f418180060602043c0030be900ae001802a80bb01740e780868a0f37746f186c51b6d12fe03a8ffa890301241f043c5825e076c022848087831e4c196c34921990c9e1aa8d348413052c1044235853e1fc41d383891796000403b866300420ad20eec38306f20c3a06dc003019e036a0a0c00301ae3bfa01fcd851a42072c6bc4027800618548ba4021800608d402340078006460c61c4003800e1fcc3c98002800f00842e740038a0e009c0038887000620b2003c0270a0e22dc003838f241e22ec8bf88c2804f008401f80070746163c01385ad0fce3a3c11180f7106a441441c4027804200fc1d181dd064e009c2b7838f12de44ac312920f07661fa407b8183068e0d5c3a48e81027a050446d914111d5050600391050736244c881890e804f000c010803f111a009c895885f1145009e001800701ee44144494003800617ac2ee8027224205042a984be864f0084901803e83bb07741a8832683bb008401f859d0006077429485f30782001c89580f71276244c88288ea864f167400181dd0a5217cc1e086250306))) (q (q (ReplayFast.packedGroup 6 0x2bc6f240398c3e305a01ac06d1b62015470286811c1a18ec02f8e090caa00d4163867c806b01547028dfd007237c420d8de50c3e38542de805f00ca375402d8d31006a32146448d6d20d61c7438d8f691dc63d742438483243e326c68a844f0ae212a4250905d01820482036c0391be201b46f2841b1bf901b602a8e0500b634c40328dd5006a37c401c83e9087e1a0c7048e150daa38443628dc30b7a1e643d184bb098213b46bf81e70a75016e01c8df1086a37f201ccdf11bfa00e4698805b00aa38140328dd5006a3b8c64d844f048e385202dc7a50e3a01946ea80391a6200d402a8e050d0241ac7068d6d21063794030861f1bfa0fcc8388df109da072429f85bd1c2900e601c8db100aa38143418e090506370c362805a807300e46d280651baa01547028c851912017c704861500de37943408e0d0caa37c403c8d6d00da357c158847080db17ec7d7806d0c421dac3d483f30ece3b8c3b68483090e00ec05883d1193608dc4028571095206443e940799be204742518e150b7a37f202fc41d00ab01546988079023636c202ac0791b62044c07780791b62017c0328dd5006a321464480551b4a07dc08787670ed63b8c39087a9011a37f40e481d1039e35fc6c9812f1f5a1d8c6f28e111efe3e0c3018591079e3f442228571097a071a0fbc0651baa00d403c8db1081237946fe8df11f5a412c0fb8d92821f043c6f2823b1b2601fc7888df08477043c6f280791b6201946ea80351be2412c0fbc2611ad9043e03c90391b61010e03b8043021d015602a807980ca375431a828705020a146988da51b8600d403c8405081237946fe8df11f5a412c6c98d6d039e424c38e8f1505d60f1203cc1f71afe01946ea82811b4a181c1438d31050a370c11d82431bca01842f78d5f00f21c7478a826480f301946ea803520d6411c03c426580ca3754140802f1b49090e0328dd5050e34c401a82851b860a046d282430e3a3c5491182eb00b63822121c0651baa0a1c698803520d6099a0fbc0651baa0a1c6988035050a370c1408da503a218ac3b08721212635b40fb84091f7d046e146811380723692032c03d00ca38142168dfc80cb37c403284271bf901e66c988a91ad9019601e80531bfa136c87c826480ab00e46d840438226089c809403d9be2010c702803d1b4a099402a8ee71bf9016e1f88e14807b00f46b6804300b610747048d31007236c470280651bca102c0308df1210e1a046af8e0d0166046c03c4065807236c470280650c820b1c7e7405b9c0a09945f98df0807b09fc01e8d31085637c201ec27f080a090c6d280391b62010c7028d7f007a016c835908708521c746af8e091e2a11d41778e11112e0192214c043083b1a0c702427f848636940218e0504fe34c402d86831c123f546af9087083a1a0420580111c1a3fdc6f2427f8092107413f8d5e883b17f405888190d06113c7968e0884ff3f5413242439afe186c12180370062357c6988df108561ffa132c6831c11090e1218d3104fe090c698861b008638146d88faf0ece1c9c6f8842b1e2e1ffc22784191abd090e30d8055008638146bf8c87048607440e58dc31b2637f413e8db11f5e1dac3908ca11be210142058c6b1bca141468f4243848610741328de4883b090c202808500aa03dc34190491c1238346f88d0f1dce11a4158812121d61282121cf170d0638242348df0808735fc0218d6d048637942178d31006241646d880391b4a3c7403f8d9304c203ba121c0431ada35fc6f890610852357c01b841d1b6211bc78b82431b4911be20e8db120c2357c058844f08d23824064872b0ec20a048018da4883b41846af84290c5a00e46d28f17089e1da2077c28b1b85010e6bf841d1b4a0a046d8828d051634c46e180311be203bc28a8042883b35fc01c8db11be2412c6f28243807a0a1c6988061050a370c077824283ef07dc6f240ef83a237f42168d7e815f107c032c6811c1900e601c8de500ca34c4037c0751be2107c7068f110d023812032c0391bca00cc0578dd501de38143198dfd1be23c348258d931ada01bc0328d5e84cf35b40fbd04b1be103be05780ef1ba902be02f80391bca02bc70281f70c4e3ebc7068d6d210609962098df083ef00cc3b387651e2a32f483a9223080a357c7ea8e08815f00e47e98de480df00e46f2806f244638240778e05015e37c2077c05f081a1212057c039083a3792037c05f190e1d6c3b087650e42189c132906b1c1a18742028dfd1be232a41fd9067065e11bc24e4065808242540588c930eb5010e61f8e0c807301b4021803900ca34c42048df11baa37f48308d5f187e3834313867f0ece382478a81f720b63842032c62d00da01946ea921504c901966f880430c1a00e4202806d17e641847048d5f20061d6c3b286271ea2383201cc043048201946988df1007210dc0378dd517e6418415b89c080df010c0328d311be210dc1f484eb04ce0a3c6e140658c5a00cc82640439c0a010c3cf8df080873814316824104be101420584071a6237c46ea8dfd0072010c02480af20ea01bc3ad8d6d0eca0192021ce050482097c6af879f080a102c2038d311baa37f401c804308d602bc5ee80ef20f2160c1cc84db1d051e7e036879f1a62121665e8765090932f6019871b01151e7e2fe90330eb61e5c3418e091c2a2fcc6ea80410846) (ReplayFast.packedGroup 6 0x121a2d3c39d0b12221c109805308a20f9c3098c7889bf1c4402c83bd0772137c45685a711091e9e1de83b9236e3b8448f45a78b1644543f387cf09f2145e0c18fc089bf0edc1de8589073a11a42c5856b0b4e1ea2264c56b073a162425d8059076e0ef41dd91150a761f9c3f487c5098a130c09e8697043231e423a8ccd19921f6a234c05911a6103e7e08ed1223a17ac80c4401830603dc26f433188ae0cc426243fd88d22f6c36f43e1876e0ee43f7432d8f0e132202cc40107fa0cb442183fd065a016446490a5123501661fe805921d61bfc3ee840f09760f82207c32d0a5a14943ef43fda1d6103c1fe864b0b3201641d885170f4d20365e9864e8a2f406484185168f4f0edc1dc8ddb1b8e37745e9880c881f103c29985250dfe19943d3440f80b20edc88f86ff0c36375a1fec059065a25341fe889d1d1623ba1fec05907fa1e2c2d9893d048623ba1fec059065a253420788c50b3620e41dc8fc1223e1bfc1fe8de6881f1f1402c8841081e21ac296853312ae254c47388af127a24b4423c3970e55210602c832d129a166441cc57921d11f7e3ef886e8bd30edc1dc85e8906b099401583dd09c520ce26a86de905b0384414c6731c9520760068009000a055c3998bc68fbb0cb44af85330a4a1f74437481b922224847d1890c900b1a9c76047df92be1e7c45047dd8e22258a3e3c7471ef11ef60cb8c291e7213e23dbc3fb1e16175c00883e28f67146c31e8faa8f5f0e8c45c47a79206217438888b489a722143d38854842f07f4741821720e6134a3d6c7df09890f861db83b91bce0f846eb432d865a100665284008beb1a5c63c4401873a15f40fe8059076e0ee464c86ff0e561c0c5e491131c621004014863d0d121af42fa850e8ea3115419884c2881f01643cf871112a614944ab432d865a43ac3d687510f3e1c4437f8575074630e420785950f5e24dc7a589728f5f14944b54751865a43ac3a885950b2621cc296896c8ea31bfc207c7ad065a15d40fd8059076e0ef41dc83bb191e1c2c3ee87af0f7a1ee422a87510d06122c207894e8f5b0cb422790eb03f601641db83bd07720eec44e87b310a214cc29688a7115615c42c9864b081e1bfc3d687db1a0e3cbc66d47b3865a0e8c1dc83bb1122222c1d7829f114a16543b080f71de21fc433b889909163c0c7a045e98c96103a196c32d089e0164208c6ff223e03d47e38637093e482432a8410865b0cb444285e9194a23322f4c32d110a0e742be8e83027a085c06083b7077a0eec2b884570f6e1f1c26586971931104607a865b0bd20ec47e08fc70b3607fc2bd90eb22c21b7c759850d09a212e21f0ccb307c10cb619683b1075e22e2196c59900b20edc1dc86ff01da201437d839b072e0cb43d988b511de10442078f0f11110cb61c7879311d20cb44704805a1d6090c45a859907561bfc37d86f90c6e0ee488f822f1e1a379a3f7cc6d18e23f4c63d47d387020dec07647d187361c0e1d780ec80b3016438147a9a21a3a0a3d3c79f11991c0e381857b0dfe179c41947038e0620aa3d2c1b90d76469a157c699055d1e7e1db83bd0ae6052c9158f788f330d9c418476d85b20d7c60a4769873a03b23b0c3b90776165478282228e071c0c8754751876e0eec33f84548e9f02a40f64727815207c2381c52b0a6214dc393887b10ee239c4338593077a0ee43a884f70fa21c0c2b9874f10a11d4635686ff03891c9e298852b0ea21f1439387118b261c443ec875923e51c9e4b987270ae215cc4b188ab073a1c8c42447518a6214ac3a887d10ed2150c38889730ae61d823b4c5310a561da42ca859312d91da63e887510e2225cc39387cd0e9a3de43b0cf41115625143a7c39d0e570eac0764727876e0ef4262813d029644744554711877a0ee40c584f88e070ef42bd87c5076e130c34b8699118e218a266c59f219513262648545099912fe31e84be8def0ebc1bb8379068a0b4e37482d28db30f4424246c5879e08ca320c6970d9d16be16c85ae8c5b0e9c8944207871a05247cd82068c4f36d46de84071b6d18962bd86e68c4305640a0461f8b360fcc117461b8af611a437286df06ea0e5c30b8f91210911a623491ca8227010408946078732085a301c3af1d9d17ee08482cc8beb184432b8086802f005c63e45f3802e24622f7c01717e10c6e00b831a8bbf005c2ef45eb802e22a22e7c0170ded148600b88b68a2b005c48944eb802e227a076c01701d9130600b8c04890f005c4934141802e050206dc01701b5001e00b80068007005c0014485802e21c2241c0170db111c600b885688df005c432442f802e3d7a216c01710a510ae00b884a8853005c4234423802e3f5a20ec01710810fce00b8838857b005c15e43f1802e20d21e8c01710590f3e00b8828878b005c40e4339802e33e2177c01710350bae00b874e84ff005c5ec4267802e1c42132c0170e05098600b86248497005c2fa4247802e17ca121c0170bd508ee00b87a683ef005c29041c7802e1fba0c0c0170b9d046e00b8180810f005c043402b802e00aa089c4230c0e092a034c0691f99043e19c86e281ff126488f40ef872a1c8a057c393204102361d78ce680f30eb48c8406f84a23dea036c1cf1a5101962c286e680bf1b44358405b825a018c380405580c602c407f403580aa38140328dd5006a10346988df1080e)) (q (ReplayFast.packedGroup 6 0x160484084df22ce1f2428a88d30cae07fc2b34811871e005a3ecc6610306016435d8949002e1d841d087d911a6069c42788808fb30e8402c87d88fdf16cc00b466180b21aec4a4881112ea198437487ef0a2a20e449c8f21120d20e600b857307220b5c34c834d02aa43d4265482b85ae0d3485947ef80b219e44924661802e016440889750ae61aec4a4838f0ec20e843f785570b6647d43c580c1120e1d24868820b127204f441582a30cd61982415c39b0d6e1454130867104b2308a3f7c0590fdd206e3388906902301642c087ef9f82234c3e484df0fbf0e6c48347c980b21aec4a48761002e0e3c47b87891d1e0e844b885950446249407b9105120d1ec661e84ad0b42403440d851c8997005c1db83bd02aa132a3d6c0a12262025c01545e9892e2042119c59f04ce08ca2b4c38d241d0d2e28a831b11c60ebc68242ef873a0d2c5e482ef0425137e37484ea89b7182c3048c7888eb163446544698b16136a115c2151fc20ddc1ba80d7019608aa200c39921890d2e029900b21f231e20bac4ad0b061fbc353908102ea30ec7ea84e8865b119463c42ef88ea31e200bc40105de016400b897908d201641d18761076e137c2a18569027a0d2c4ba882b065a24e40b3888111b606240c182eb12910cb61c68699065a0eca1a5c13d07461d842ce805902ea05a449c8881027e0d2c46d878f1292060c3d885e88ad301643b0859d042615a441588a30f920e3449c456980b2037c42644df80b20e8c3b0859d076e0ef426f856912720e341d9878f0f1a1ec43a187ad0f9225d434c84c28f930e8c1d9878d0e26016425687c90d2e1b2c36786ad0c962564293851d03061f6662489708f93084c2c4901518f11eb62ce8059076e0ef409e87c9098a22044ba81d5030606244a485e98d763ed429385e912b115a602c83b7077a15a409e81750f5915a602c8213114615a44ba476180b20d1c1a8835706b6252449c8fa3110115a602c83b7077a131409e8213109a037448344df83f601641de83bb0f861f343c988f706d6137a00bc4010fbe15ac00b856910710bae2ce8d6107561aec1ce81fd20420b648278345061618ec1608ec105520baa2b4d1211089005e20087df0ada150c00b8569222221ba2b4c843081e23244ae83a30b5a1d843f3891b01ee3a3c47a85f31e8224fa00bc7d9095a10043ef8569073a07f4459859d0ace112c2248515002d21261ab835b10c521062ce84ad0762099c61e8233234e206e291852721051fbe2c484ad0d4e05d429384e48fbf1f6420087df0fde121c2c6858f081e232a3f7c34706a20d6c3f788670d760eac3d38bef209e21543d791d48fdf44d420047df8fb20bbc3ef84870b1a163c465840f08011f7e1a3835106ae0d6c49588630d7606b4896881a8fb30bbc20088490b12103c467858f07461f64243856d0ad6258c4b980df1876481c49b47d986ae0d6c49b8ea310f51ea61a983a119391e9e1d886bb1c99137e26f87da8eb30ef41dd81fb0b1e40b226fc59512e1136e2c6896c88db04f44bb4401880222141d18059115a163c1dc83bb114a16b43b088910fce03dc1d78ee5091619dc778888a8803016445685ad0fce3b9480c80f7114a0ee41dd858d09190bbe3d38059115a162c20087bd11320bbc1d583a3077a0ee438b85a9090e060c3f383470f9e46dc356846c88031e9c44280590f4e22b42c583bd07720eec7e0901908022292236d04f0fbd0bbe02c87a7115a162c17783bd077211b40c184f90fb21d643c98e7f110a069444c8059115a15ac453856d1142136c907446d8f4e016445683bd077211b48db87d90f261ea426f446d8f4e0164456856b114e0bbc35788990f3622541ab846d199e2212236c0590f4e22b42b6856b114e228426d846c8fbf0d5c44a47a98f4e0164456856b114e15b445084db0b160bbc3de83a311321e6c89c88948f4f01643d487a710991f2602c83b7077a04f40b487ad898a25d23d3c2ef0f4e1eb488e858b076e0ef409e816910561fbc4af47ad8b160edc1dd856d0fbe3b423d4c2ef22221ea2115ccdd10460af411547a98f4e1eb441584690f524474768813d01820edc1de84c50f921ee420788c91e8e232a415c059107225d42b889668f5b1e9c4158593219207ec1db88fd223a169c09e8c6d0f5920e62b5856d12bd20ae2c981fb00b20edc1de83bb12ea259c88e85a70ae204f426287c318da1f6a3d3d1210f4d208e082810100551ef61de83b90f791eb61db83bd077615ac3d647ef898a1f143f491148f4f1e9c02c884c8f4f0bbc88888450993162c1db83bd0ad644543d384870fd21b048e842ef85de214402c8881099215b443791211045132602c888107720ef426491b71dbe1fac8fc44c980b222042c584ed0d5e219c02c8881090e13241a3835710ee218c16c8cbe8fbb04148a244df9f822212177c7dd03160bbc28b888489b70e3444a88051115121e1de83bb0b521fbc3f3836b06d21f6a177c7dd031a062c0c184870b16137c26d82ef0a2e20e42b688c9224220aa26dcfc111990bbe6018183117a24ac803839d223a0bbc03d84da90730e341aa87ef877a0eec64e836f06e240b23efc0c10b5225a422b44db876e0ee46e384db1bb51f7624383b9077a162c27c8edf0fd616b23d4c40f1199121e26f8059115a25d4243871111a5121e2d083b1073a) (ReplayFast.packedGroup 6 0xd6c64e422780ee26dc0ff89a5044a27fc74387f30f2616cc4f789c913b23aac4f28be7002f005c4c7421180fa070a094c63719be32c416c907a80ef04a4503858f0252281c4e4807713b206644fc856d225603dc23987f30f261f9c747829f075e1624164826913de2f0c907898f071a3a8c4f2412980ee04a44e44077934a01dc37f8a07044a27fc4e489d9053e0ebc743912b0fe603dc3c982c90b66084203bc9c9073601dc4e486651881084613489ee83330a7c4b04129873201de38189d8802f120c03b85a11d3a27bc80c80171f8101de8ad89a5044a15cc503889b1405005e1a88229033a089c00b89ff13b2130409487910f963a1c03b8a06825316cc8ad89a4802f04245c183510452089c00b8077a1d61bfc0f18dc4802f01dc0ce88230212005c7438b8a807b15ec88f82390932104200bc7f30f2616cc907838b153a0504108400d87ae4532005c57f01b60f7423c40098c7a100a002c129002e0e3c002858d07c211d420a8940800b00240028017025215bc2d484870fd20d1c1ad835110921d2443385c70b5d002619083b1002e04a42b781f9076e0ef41dc83bb228e3f041f0902d18ee31b490e8c70800b1a5c00b81290ade0ef41db83230b521fa43e284c3077607e4816836b0e92082c10687f30f261fac38987b50fce1f3c1b8803d0ba6003400480050ba20ee424385b322720d6c0ab87310e6a1ce44018729033213e435886c7002e04a42b783b7001600141dd868308aa0322191c1290b1a162c19083b1064611a4094858d09a613241f044d3802e04a42b783a112d621cc3538c39126113264a08475a2a20c82234c1290b1a198443983e10fca0c8220ac5ad1e7a483a1f0c46902510c8e8a3896c864300f41908323119d0c8600b803d071e04a42b781f9077a0ee41dd858b170240b424387e70fe60dc41a387cf0f2613e48db81830d5a0c8446083ab209e44e445e4323807a005c094856f06460f8423a85a887c3005c01e838f025215bc3f487f30e921e4c2d988c1075622ec35d885506b6302c1d988bd17de1eba191c03d002e04a42b78205076e0ef446684d30fb222f41cb85ad0fd21fcc3a487c50f263a0426185b3027a1a5c4b788c080b316e43f9403d802e04a42b7875918ee132402c8017025215bc3ac836b0b1e16a43f48749041604f41db83b907c231b463884d90a12320c35f803c80bf167402f41df8b3a12b42c086df0dca1a8c02fc37506f60c6c8b086fa80b3005c094856f00be01641b5875880bf005c094856f06e21d6202cc4c90252163c00b856f00b20edc1dc87590b521c5c3f48749041631dc6368c710a0a142420a84ff0a8213b4644805f18d20ee4638800d001207240ef8bd70d2a066c1918fb918c51a5639d871f11e5017e00485d1064230d439e805e899304a42c780170ade0edc1de86c10eb216a41b587e90fe61d243e28793041604f4264869512e6121c90784c3068e251434b85ae8993005c094856f0eb20dac2c785a906e21c5c0c187f30f261f9c3e783bd07721ef48db86ad0992250c243913907560d1c82789328993132409446c1802e04a42b786c10eb201641db83b918ee31b48e28c708d8304a42c780170ade1b041c783a3193a0d441ab89450f3624da360c1c9097604a42c780170ade0ef41dc87bd23f21d643f387e90fe60dc41b587cf0e921e4c8db820b0e660ecc89c86c112562074353883d014e2fd2399c129002e15bc3ac837106d647e43f987930fd21d2410583b9077a1f9c3e791b70e2e083460984bb0f3644e439947278a6a1c9a399c0c10d5a060c07b836b06e2072400680050772055c1d98733068e1b0c38e834100ba20ec053826f17da2f9479481248e2316040c086de88073bb4201807b20191a564b987d9126d19863cf80168253005c02c866112ea15cc0948979076e0ef41c7869511a60e8c38888e7110225241d587d912720e5c16c835f0fbe1d1c3e1820b098604f434b896e8fbf164c1de83b91d1e1f3c110909709ed1f6600b83bd055d198602c866111a61a562d083b10462016449281091099198602c8661025225e400b83a30d2a144c4a4469580b204a44bc871111021a543cd89388d2b0164330801707220e8c09489790b260ecc3c48e8f0d291f261a2876185c20f423a6c5810dc61b7c1bb866f0cd20f142e78f8b07a11ad61c790cc8d2b088c49280f7109a17cc483466180b20d5c1a8835b127225243cd88808a270e3c0cb85931789132e1d586b50df904a602c859d0a2604a479889248253016400b81290d2e198435186a50995198609488430d2e016400b869d0d3e132e4ba89390ae6132c3e6874d21a104a600b8059071e1d8428987d90252210c25988110d2a24e41708949107225d43ef90cc825301643f788d30fb219843788761124a206c3e483a1129204a4426481b80b2206a421c05907a224923f7c7d9002e01641c78761074623dc3c587490fbe25d42b990d123ea24e406087ee902312cc65147ef80b2241c76a89248fbf1e2c3da8059002e0edc1dd85810dce198c4838ec112ce15d422a47d980b21f7a3e4c01700b21b9c2c08975109e451c440466180b2144c2ce86f9075e249219cc6fb180e0dd419c85670cae1b92289c0590d76252435686610306144c49c87950efa1e343f745138cc21434289859d00b20e5c40887d912ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124e33b83e9092518a6264872487f304bc11283f90b1e0e8c2d587f30f2647ec112858f0b561fcc3c9912b01ee0e8c10d8339061a24744e6450983de26121fcc12f044a18a41c7864307f20bf42d5835701e61fa43f98c9d12fe1d243c983a121a20c3445d89b487f3190c097862907f21b1c25685088d8f04bc2d687e90fe61d243c990d122a206821fcc5a309460fe2321c12f0c5226b42d687f30f2616cc8a889dc8c5308944cc899313420e341ab858d193a0e8479d4557880e379a284c52909ff118c80c44d78ac2475a25fc4a31bd111c68a78e9888c7069c2cf87b31f4d115e307864e8883142442943f9a2a2213203cc29f00f10ce68fd85b313310bbe0be816522a20d9441d8d78847b0f6421f41e78b463e620e3c699133106b64f18303136906864d185b313d905a6100901082cf34bc024862681ab190c06a802a82cb18a44d1898d0292278a097c1fd0732167409787e5034212b42c18bcf047a14a460781690ace1f0c1e382190886030406887591f6e146c25f83f708c607c40b381651f120d1c88d837d1de206b42b689d2835b0bf44d585ab0fd21fcc3da879308ae23dc1c689de834304bc0e3876d035a0eac35d859d1ac20e640fe85a30b12212c0d084a305de0ce43ef81e70cfa0a7c79580870baa31e430c82b720e613fc35841e7835a18e431d851f0682079c74142fd8b1e16344d941c7825e44d40e341e585460ae20e3c12f0b46079442581a10d661adc28a85d509b631e40e382fd0a5e02b422041a1834214bc2ce8ced0a3a12d440e41e58b5a1fac38981e50d5a1acc35b85d518f21a5c36386cb0c962e320f2c1fd025e1f94425859d0b12168c25182ef06721f7c0d0839907f2159c25982e5011e045423886fd06fe155c0f28164811f0a7c047447190960e640fe867d229e31e45fe86f1232d0fe622682a10176155a19cc0e90ce611ea186c9dd135e0c0e1d191fa82cb0e6401586b102ca0862097c5a3025e07f42ce84ad0b06159c7458c0310a2181a097c12f0b3a0e640fe85a31d16128439d85410f56162488e85a70606137c35d86b30d6e140419c85d508de1bb426b8c78860737cc2ce85891da2034423883f70a4612cc181830d0baa19341fc430d8b3a1bf41bf839906190c0e2c48ed101a211c4424911d03fa1bc442a8fcf19620c0c63c485597a6026c21e47ab9d1616740fe91990b12217239dc12f0b3a0e640fe873b1bfe1aec35986b70dda21542ea8589223a31e423784d789ae338239dc73b0f55218e670851490bb212c3ef48578b1a430242ac365107636ea097c39903fa168c74584a10b123b44443911d01a204bc8cc86b100e201fc42a8fbd089a1194151830d861a0ad242ac43b0f57168c74584a51bd11cee28e873b0f55214e61e9083201906860d581a1103913fe2b381e5a23a16746f48dc90a5e079c28084ff03ca36e46ec8d2708122e346b0907f1f020d02428c4a120e63584426c83b06ca36e2425c66b20de31e2424d11d02be456c76881fd053e0ebc754830318f219c4422c8270eb9196e32d88438176113241dc351107506ce0dd81b3005520f62c78b0290770d6c1ab8a4a903b1ac4768473b8a3e20ec1fb873b0c0d1f0e40e8c0e82cf0e640b3903b0f8520ee2aa903e907315046ff482186ba413a40ed0df19a90f9e2eb863107ce10fa40dc2d90689190e321802a900735146a0897b1c591b161d686c48fdf0f6c8f346438bca40021fac3f5010d0fe61fc82730c851f7e01184b52139038e071824f056d1f661b1824d012e44ca3acc1ab0eb11f0e10c86b181a21ac23dec38d11f11ebe16f91908f570e642aa84b50c0e3a0c071817e8f530dfc78785e48f3f14bc6764759834200aa3a3c52f00561484893473d8b1a44522abc0d1017e155c303473b81a211c239cd09f1f691cd60ee90cf06291cce1268eb5056e1b54655472989ae422c63c85db22111c3e00e801102fd1c360fe842919720a848c8425da26e097463c47078dfe1992382c36d21651c0613b8820826b04d416446c18ad615b45dc46b181c600aa34ac38f071a2aa2330c6190575066e0cd873b001d18b634c814f18350bde87082f68c3f2fac2eac6710cd6021a2e9ccef0d9517465d88d848b8f1a640a782f487831fcc1c683c0866b0cd4348906c8b730e44106454d898e120a2a5c5790b6a159a282c3c908ad131e1cc91aa81cb039424143a98b1e0ea2260c4c1098d016e2ca83b6800b001402d4055800a015227cc0050e0d134e002870e801f001400744c9800a1c02263c0050ba91306002870c890f0014382447987462b9a23ac64b0d9911a61e484159bae16f46e5441199a63aac0e144038b1a2b021f0c58d0f510ef62c68a6487770f5429f91f08773317c44643b7869e315a1d4c58d16190dce5578c0b1729087e1348e3b01ee087a059c57d1a723a0c02583a90c3e02cc3d542278d5a19dc1b0862c80ef0e6c076401780ee26dc113801686470f1c273429d8a9a152c1b9829d05e50c860a784c6847314ec6ff4017802e281c2c689fe802f01dc4db8017140e089e2bd86ff0bce272200bc077136e276400b8227139201dc4db83b113b206644fc84730fe61e4c3f38ee503fe0a7c8c889ff073a08444f783a1027e27946698eb518be1e1474d875d0ce20f42108c29f22fe1fc433b80f7218104d609a82108453) (ReplayFast.packedGroup 6 0x16b45b087f303721e4c25b83b283a7074c2c6840f1636290454b835b0ade0e3c0798c9d16be0e840dc8b6a85773f1c35986b701ea0ec40ff839b0926179c2ea86e105a2160432e906f19c20c0415d41d390ba15b42c685ab0fce3b9443187f30f26103c0e983f594fe0f0e2d98b1683a715b42c685ab0fce3b9443187f30f261fa43a4840f10de074c41d83c3071e302c8668b5a87872a4c2b48a9083a715b42c685ab0fce3b9443187f30f261fac3a187e90f6a1d2422285a303a6124c1d8859f03fe0bfc549920f06d60da443887da85ff16cc7bc8b6e83a712b40ff858123c2179c22283b10b3e420435383f50cc6195c33887c30a4e43bc28a82a1093a0f1c61e87b110224644274867703060bfc09e848b03a6367420483c290e3129c7258eb50cb219c415087c3063521be50685b3147d124e06c80cd0925218e2cf8d611f8a19dc43141b98762167c0ff81b91ac21aec16c8cb10c76206a435c255062d219e133822e90cb091c75a486381ee215a42ec0a31375216e214821290ab149c7da485383721aec3d8481d903a19f22f6cf1717c60ad219bc59d0a32146c28a81ab0bda0cdc43148518c6a17521edc57f07b6138a40fc5810acd20761518cba85a3337c16847fb8b3a1ba429147c38db619ac84e47358aaa154c28d41e59f9e0792397c59d1ac11c161ed8e348d8f077475a41e583ca19f2332c24d0e69115e7dc845681070fdc041445788ae18cc14c44578532115c14845dd8532423c1484557839e3462186c5630619140e33f86831cd512961268cab1d690f5e15c861505650c368c2838885fb12cc8c28ce1010d0bbe3a18fa084af155c70341e78b3e069c36241c78b0223b20d6c3931d5904be18990a91e91028e05181ad05de168c0d680a3094231cc09781a18b3a19ac33888270a2a3cc2097c1ad0146168c2508ded025e19fc6f7412f87260ebc14f8c7318be0f4412c829f1d19028e0d086650342028c0978225035a19cc76090810d2e079c17e85a90fd61c4c0e3852f0eda273c1a88d0313a1071e051812f0b4606b40d086732102079c08a8ec10d4a071c34f859d0b0a0e4c2a0825705b235841d5830d0bba11246708169193e158c07380d517fe01f4291430d85b20d7419e4257844a0bf42d487f30f261f9c74789cf04ae16cc4be41e783fe1f9418641a1814604bc11281ad0b460f5c294852f03ce129436385ad1b921db43f487f30f761d243c981a10a060e3c8ef83b301820d1c3994503933e0f244ce43d78e0a168c09781ad01460e4c2ce83d7095a42042c085270cd6129463985ad0ace1f9c3f98e8f0f26113415080bb204240644e782fd13063d042d9899287af04bc0d680a30b46128463985ad0fce3a3c186898306b636e41ae825785fa1eec4e78f4104ad0c362ce83b120323f046688c552316409c28180bb02f6159c36d86d718fd095e4da897f117e264a051c30d0e5e06b433287e520763b0435281c7022a12fc67680d504ae039c1eb80a3239112fe2d184be861b1cbc0978225035a19cc76086971bee0c3417e85a90fd6260c389835b1ab10c362ce9151061a40623ddc3a1139d1e963fd8f4887eb12b435390810b021674335867109c2139428a90990a3220441fa472f8b4612846f447058b463102363c3df0c2e216a354c51511c5071e37481c68cdb1aa43f745c9895a146403f8fb48a3f45a4056909e8a133adc6f944b787422db2186c3b103fe0e4c7e08f0f061a010a249c2671f810ce6319851e861b0c042e442ef9d821a9434f873a853b161423741c78cda14520d6c1ad05de0e3414e8339038e1fa43f987490f2612dc2b4830d06ae23dc45d897e838f04bc1128e87038d0ce614e82ef038e04bc4c983a323f61e443e5881c853b0a7419c43f98b1a1114246433985de071c1fc81ad0a4e04bc40e87f30f2615a43d2899a85df071c1fc81ad0a4e04bc1128999071e0bbc4d68e870fce1fa43f98e8f0e921e4c73f8e8111ee060c09e834706b61422177c12f13320a760d684ad03fe167c2c0856708860e6c0e383f90a4e04bc80c86c701ee207c1f487ba838f04bc11289e1071a1cbc0e382fd13661f5447b41c7825e0fe40d68527038e12b44f089a117ce262c7d387a5083a27ac4fa83a106723cf423941c7825e08940d684ad07f2149c4f089a10e5e07fc2cf85810ace0e6c1c690190f4a1b1c05d89eb103e3e9c1d0833905ae18f41fb86b323ea1e243c582650baa03043b8829d09c906b61fc812f0e0a16343e181c705de124c3f487f30e921e4c86881ac892704bc40e870485df04bc1fc87050b1a1f0c0e3859f05de14bc0d3881d0fce1fa43f98ee50e921e4c86881a1203203dc249481d844a3a1a0e3c38d044a268c0e38357222a32743f487eb06da0e8c1d087710e26171c4c9899b132e0bcc367897d0b4240646b086bb02160b1c12086450a5e230c29082948f8704bc382858d044a26641c787c3135a0e8c8958c9d0e2e03dc1a38351030627348a089dc8f8704bc4cc89e307f21c142c6859f05de14bc0d391150fce1fcc77287930b66277480c80f70b1a124a382c9a113fa278486887490f161cbc38291fa8f67111c58547ab8d3a1cee1e885de89271aec6b084930a3d111e22390d0853b1a5c14e46c7a032167c25681ff0ace02ec3d283b11f8231540d888eb20fa023a321c3a11871)) (q (ReplayFast.packedGroup 6 0x2a242d98b3690b3075c0ea80850062049424e84051ecd03ae0c3859f01d6007a321cb391ef22a0a0ddc3a105a1061e0c381bb12fe061c0dd801f143606844538a25143e28841e0c58d078211ca0ddc1870376028c4c041bb830e007c32188b7117a050445b8589040a15b42c785ab0fd21ed43f38e8f225639fc07b8063037619e433d846f0cc6216451a80c7031e28ba0ddc39d075e167479882cf059a455435986b707060a9c135886b010d05062c4839d03fa0ebc2ce86bb0e5e408433c82a505821f7c40d81bb0282216a45ec56d0b1e16ac3f98793117922fe79890e5059922f61d191fb145922de2b6858f0b561fcc3c987e71d1e282c73f8cf10b6644ac0c18347145e03dc8a046438ada061c2c785ab0fe61e4c00f81a1114e43243218a110ad2283a321c83b19e112f60a8814300a9061e25e8187014626a225ec58f0ada16ac3f38e8f1e821fcc3c981870146007c4df86bb074604fc43989bc86d3442c4d94305874e3df20c3c5ad0fe61e4c3f587130fda1ff43f487b50fce22dc0c3864303fa15b400f859d0b12432456688bd069e43340ba836b06d22b5456986410b1a111488590ef0fb603041e484bd04262b3c36580ab0d5a0c1479848bd8ad22b2a45cc399053e03741eb48b78b5a1fcc3c987e90fd61c4c3a187b50ee21f9c77281870c86007c864856d15a60d6c2c684450c82116422a80c10d761cbc10988730cee04f45658857091607641c6813f00ce1024656836d05e105ce0b981611143040c446c1070055061e2b6858f0b52190c450858f0fce3a3c7a087eb0e261fa43da82050ada39fc8958187030a22dc472835b0c822234063c56d01f2442c877803b0992031a320c6630d06190463c48b78fd21f9c3f987930fd61d0c3da801f073203747628213027a068433183a3027e15b4895858f1d1e3d04494856d0b462e4488590ef01f200ec45b486b885209844354645820e09ac1664305875e19dc33c867b0d0a11bc322867504aa309414a82c1060922de1b2883b03aa07640c38185010a132438d808b080a102424e84571c452286450801f0fce163c1d18e8f044603dc73f81830d7622d61d3826911533f0c3f84027874e07f41cc829f01ba009a444c38d076d049e093812101561272422c3af0b3a449433c831b0df21acc33d839b0baa01ba321c643108a22242d687f30f2629ac2d98acc9113163c239858f0ada1f9c3f487f31d1e1d243c98f410b9a086454148458c86007c42286bb10e62222422c01f0c86163c35d847310e61fcc3c98845074604fc54048458fe61e4c3f487490fce3a3c10c8e7e8c8715b400f88a9108a068441d88ad08e616345778af90c8629da456c7e90fe61d243c988ad14de15a453848ad871e302c8668aea908b15b42c781a1115a16a20d0c39b075e0a7c66981a10ab20004832866301b23a34373875d04b21a7c1e841a1875e0a7c0d0903d1d1a036412c8844915b163c3f38e8f1e821fcc3c9883b074623dc09f838f154122ae1d7829f06ca3cdc3318001034122a600f88a7874e0a7c397867b073617cc08385ef011e3cac16f825a914b19dc42b48a18b1e11ca44fcc0b1595227635686cc913306241a988d0912f102c6fa489598162ca2448c99501e626f2446cb37217e28d2445caef14ee03cc512488994d62b2c0798a1a910b1a046fa465f8cbe1132440ca6d01e62b6a12dc2470baa0ae415b82a30bca096c043487b84c2328a32fc65f0711171e2c68472876b07341da451386b6171a285c3a50a25081e1aa82068883142c220425d809a0972199c3331df121de051801690e70e9c5f7487187462f12437c3532319108e1ce842290c70e845b5482187462b823d8c5b314111c3605189c28d6b15bc1c78c9c8beb0d3c35a44b78ade15b454b4219871e3a040e688f683730f341e584c0803f007c52081b907460b442d6838b071a0e3c3f38b1b16be2a5c74780a301ba2f0c10987b116d5007e0dc858f0ada16ac3f38e8f04322f0c1d1822103061fcc3c9801f162e1aec1d583a3027e208458a401f83720e8c2c7856d0b561fcc3c98219027e1f9c7478bc30fd61c4c2ce80a3003e358435d83ab07360e8c2c7856d0b561fcc3c9813f0bea12dc5b045f58cee0e8c2c7856d0b561f9c747822103063b940fd844509160fa429184a70fb60dac168401f8b3a2d6c1ad82d1071e2a4c12681fd01ba17d400f821307060dfc37e870d19620254909421983720e8c2c781fb1456028c2b685ab0fe61e4c8fd8a3d073615b42ce8a43088a08646b086bb075612da10cc5ab0fe61e4c3f38a3f10de483c0fe858901ba0dac3ed8eb5094e1cdc8f041b983722b840dc8218903b16345714219943a16741ad85ad0fce1fac4d58ac90e8620741cf836f06e20e8456e8d610d7619dc1cd8ee50ada2b8c25b858d088a2b6c24587db01e60fa42538a6d0a46162406e81831d4e086240ecac9073616b43f987930fd61c4c4d5835b0b3a0b4409f838f15b629b4126858901ba17d400f821906fe0a8c38686fd012a484c33e473785420a8c22640c78e4a031a007c737001d17d635686b70d661b2c2ea85f48f6307f41d586bb0b3a358416c902102e2057c65885e50c7606ec40d44b786ba0934793827110390c0624e8e2885a30d6c90241d39ef2302c5b141b983a62c740e9840f14862a641c780f306b6) (ReplayFast.packedGroup 6 0x44400f8a8d0ada162c2d487e71d1e47cc3f587130e861fa43da8ee514d62a241ad8a7f132a0424806818303aa075c01886770d02227461e4031806211142c588570916019c1f5808b0e3a1c6c771872d01fa02c48858f470d06229208cc111003e04642c58b810fd21d243f9879319c604f41c78d971ef215b460587b503f20dcc2d7835b04520dc42fd885b0c862c942228f4b05fe42022fdc5a1076207fc088856d003e168c2fd839705b230b47b682a5089a191c222870b094e159c2c089c70a7604241ae8e3b1c55191e4e28b4f021222f47a545fb83fe15b44488b2b165a0424222858104d21fc438585fb0cba0a94253909c8b5f2c5c58a85af163d13161ae90fc86e71d24671813d1ef21ed40fb838f03f215b42d18ad3113e2b5422285f7045242041b882ffa15a18ea08cc1f715ae0ec40ff8017071e15b45a88b210b1a11cc084822917ce1fa480683a1165e1d2459d839711b2338c7b6835d10e604f47f283c4822315b400f81190b1616a43f987930fce1de41b981ff0762168408882ff098a3f047878410898b21343cc8a9285ff15b42c585a90fd21d241cd91df0182191c2b685a90fd21d24671813d0fe61e4c1c78d9703f21ed444482ff16da0b447a59081088a0dc4262863a91130ec40ff884d87360822088c37303fe007c08c839b0b460444444829f011e013409a81090942213209ac3b1026a4032026c1ff0736023c14f85a107623cac16f8cf50baa3b1415a804d0d8a0f3c46c48898b4207fc2b6858b0b521fcc3c987eb0e861fa43e287b50ee21f9c772839b15322a442228355071a04fc453836d06de0dc454d902d0b02129c46285e70ace075439b813d0c760ad487386e68c77160431d411186e616840ff856d003e04642c585a90fe61e4c3f487c50e921f9c1cd838f0222302c8ef8d9701822224047888b172627742c091190212179c762900d18a21f0a445c29f076207fc1cd8f2b1d8a33d42ea48898ada16a43f4874923be0304671813d18160e3c0fc85a103fe1ed41cd8b6103a60b44222858106e2179c8168881894e159c39b82b90c77198c36a88c721dd0dce2b6801f0232162c2d487f30f261f9c74791f30fd21d243bc85a306e617dc31d8a6d110229c43ccc3a10f32483a31dc39b071e338c8ef8d97027a0304323863a91033aac45b8695894231ca31dc39b15ba0d7433243738ada16a43f38ee5111622041ad82111159046600b856d02320dcc0ff83b1028216b43f987930c7505061d881ff028118ee1cd863b04130b6410443738752232c23987e70fe63a3c772879306e629ec5608bc304222aba1b9c3a9071e07dc6cb8b0d04222bf208cc0170d2a0e841d188cf0b5a1fa43a4888906e616344668118919f0ea45788be714f51a5634a82d0919b042448e48cb95ce07dc54e48c998aa0a840578c50842f42442c186ef042d231e1e384e8918b060c278900d01ee0fe2460c2d906ba32fa45ec35d1c7516be353835d0b5d08e62d1823882830a7c0848141201922e6164807d1fea464245bceab0bde041c2f9414b85b20eac0a548ab85b21a9c18b817702c60fcc411900c841333840a5c35d1812098435c82711e4d04460fc84a91eb608240a58110914f1a648cd48a58e121b3a444cac118162e7a42ccc03107b14ec6c4481984e20d12214c779106109be06e835d049a3ad40ee82a10852025413790fe8e1b0e0c1bc83128c8f093478d463b96e217d454e45f79e9608e2262c4a7205902160429156822313141b58110894b09342528dd30629050681a841082332d945f38a9c81d7456c7cb911c803f03ac0a0898901d6050400f856f0ad6285452f840f02ea288c52680278746481a00fc14101d6007c2fb8a1503fa0464511858f225616ac07b87f30f2628cc45c8027220a29544138569149917de0a080eb14660504075801f114e297452a80591d0d14362c6883c828303ac0a0870c888712b48f041bb871a2ca20a0c01f023206ec07581412192110c1c68b3515a22ca485f8175092315ac5a4444385a20f861d083a315ed05060dd80eb003e432456883a302822ca41dac38d05a106ee0dd80eb133e03ac0dd80a3088607dc4d891510ade27a41f089f483ef0e3c2b7858f074616a464e83b50e2d06ee00f80eb037604247e281f706b6110c90182fc88870e3c54342fda19a2cd20fbc01f01d606ec1d681091f9606dc0d881831f8a167c0ff85a309da0a7c1cd8ef1048e07dc1648ec507ae19dc31d8eb50cc61b6c17e883b0ace110c2d687e70fda1fac77287fd0e8622dc342858d09161244323806710b107de1d681091f9606dc0d88fc5053e3bc41238eb506ca20ec6b18d6f01623f1c35981f70bee094440c8e168377007c07588c10a1a222453a8af7071e06ea444c0eb0b1e222446288bc91131f9c74788a48a1b007c07583af11820a7c1cd81a1115620ec633838905aa14342c788c70ade2ab455283a31111231e45e87e70fd208743a48aad18162e3a460c8a715a22304462c56f150d230645e87e70fd21fcc74787490f2639fc10c8a86917b163c2d448b7957203cc5cc48a595a23d0459a489594ea302c576486b912a2a1a286ca7501e62bb20c3c58122ce077a075c0eb081e061a075c5a3003e061c07580a30942167c1d69019045e454407b85ad1bd21f9c3f9850d1dca1e4c79888a510b7))) (q (q (ReplayFast.packedGroup 6 0x33c443880c10f121e2c3c681831d1e1d24389822319c603dc09e864316ce0d7c827808912dd190e0c182e70aca029c1b081250e4e12720c3c529095a061a31fc3612281142e45d876d16ae142c59845fb96b22c8c77b838f055e0d5c5ab8cf110e21e2c0c1874919c604f41b085fb0d7246922fdcb5916a61c9c24e8b4707f645f22fcc515102117c612683630d8d16be2948ffc8acb2ba45c48b670a170d5c8688eb919e10176243871d00b914165b984fb15d113f656c84fb167904a61cd8363025113ee1a8850a89e723dc57444d382960b641518cfe855f12a415744c1978243445d244ab8b2244ba248c64b0d0911662b884450a090bf637d86f91fc618dc66f86bd0a024582076c39701d90aee2cf886682531ccc6e9866482330ec407a8fc703fe3c8441382bb025102360468991011a046469d8a48823302345148a49011a298c1d18119143228ec1cd887f053e0ebc53382fd080a12445288357186e030476282b320ca198c15582d508b112460d088b714d22964662850a88b31654222838f0aea0e8c1ab8c3719e2030406187890f160acc74787490ee21ed4120822319c6115417980fb09a61e8438442fd811a0a7c1cd849d14b617b45f582fc8233432451d408d8232023451544298af607f41ce85990e561bfc64c91130c2219d432a86570052159c83d850121d510061a4850a86a715d48ef408d94661bfc1d790850d5a023433b8703073a0e5c1bc838b06a626048528a1a86a728d45168a0b06ae15d42ca8445074630dc1d980c501861e243c58e8f1dca1d24111848b041603dc0a187f1046e21b451741198fa20464520434f87d2122a196c0351d7e37ea162c29f04d60b148bd824680df0e6c03742fd87360cb417e8946865b3c247d591be85fb193c037c67100dd0bc614f83a70f5d04661cd87030232434c4c141bda082365208cc39b04861c0c37f857b0dc603b41bf839f023105062b2863f0051046634b8a0d147e0e3c2d983510f1630dc3b880c1056609048c08eb5147904460fe8399011d03f60e080fc81170444605403186e6022c0de8031003e168c0a0811913d2063417885a106a60cb2178c1c110b104662c5840f05e20bf408c80dd069e15141028ad0869f42fc5684119869e084c61d813d11b60754582873f0d5e046217ecaf706b6319409e8401166905065d48017081e2c1c85f86c1187603745a5408b8062022c4cf8141003e022c00b8b810fe61e4c2fa41418062022c0de89e881170bf4214845906e60b9c018801f01162a1c0a08a96828f151438c408b831a162c5c087e70fd61f3c3a187130d5e0d4c4378eaf0be213f436684fb03ae051c03085f9081612ac045869b10021c7a17ec4290b1611641b981bd0062007c556838f0ade2e043f9879306b608a417e814110c510a60de8031003e10a222cc1bd0062007c22c82f1092213042fd8a74898301645c04491955a07dc57b445988b22af2214cba9157a0d4c1d084c10d690cb60c685890b1607f435785ad0fce1fac3e787430e2613ec0ea886f094e04f434b8567065a084a1b9c491081e06f4018801f107613cc2c58373171e2a941d086b486e7162c1b982d7074215a4214878889e713cc55e4491806206f400f883b09220bc42d78b8f15da17ee1028545217d16be1f08327027e2bdc3c482d7085112465d48b07173606242c7838d10e10dce5f38aac85e306340c58af6837b0dcc20781bd06e607f4018801f11820bc432185af1d5612441d1893a8b5f47cc74787e716f647e2178cad11d562b820dec3730062007c2d781bd15da17ec17841bd837a16b22fdd0c915a106f600f8031037a16be5838b9b076b0e8c1da43738062007c1b985af0bf60e5c61682d903fe0eac3238b810fd21d247bc8889169219661ae82168c8f07fc321c3ab109a2d2a2d7c3730062007c2d785fb933e2a1c4668a968b5f15bc27991f90fd21d246058b5f13be233443544f397362f9c260c58d17690dce018801f06e6130455e8a75228647ca260c031003e15bc22c8b810fce1fa4747874923e63de458286a706ba129456843738062007c1b98abd14ea0c9c55243738062007c2b7845923f21f9c3f48e8f0e920dca22cc1f7160d0e961f683ef09810dce8f9889485ff3b8475742f1864e26c210bd0810d4e196418882ab1e0108161d286af102906161aa88d482331f3c757411182923fb207ec83b06ca3612063c1c11b11019e1f986c4806300c420780310ada007c033858b0b521f9c3f98e8f0ef21e4c8f980fd0f322b342b6801f0062019c2c585a90fe61e4c3f487b50fce3a3c8f980fd0fd61c4c3a187c50ee20eac564835b1d1e47cc56984450c82116422a80c104d2084c09e81d903aa060c0888acb071a04fc453836d06de0dc417880c70fb504461ae8f1881fb007c01880670ada162c2d487e71d1e47cc3f987930ef203f43cc90c9135d03f6018839d03fa168c1d580fd053e023c8648eab05be128476891991be6085c6f440fd875615b42c585a90fce3a3c8f9835b0fe61e4c3f587130e861fa43e287b50ee207f45718641109a11144d590ef22162b6c06e838d027e229c109836d06de0dc409e87db03b2075417880c789e611d45ef406780ce0d6c2b683a90b521fac38987e90f6a08145a8890115ae0e8c895871701f6061432080c680cf432400b40318232) (ReplayFast.packedGroup 6 0x5345a68b231a262b641ab8ef7052221c2285c52310aa3ee2091c49702450bc62c2835f090e0bc48f74487872e0ebc352848689cb0ebc27283770dee0d1416084de89cb0ebc45983c70f923cc2270c8af21e6064a26fcc2f0e9a1c44351867b0b9d12162d086690cde0b042428fc707a21b5481444cb8d4e33da23ecfe3099511ee23d847d07ba112c01544c1898219a4337873b0a2a1a7c40844c18b0a47bc617829d0d4a19ec2ef44af8b3a14a425683db027a082c2a18221030612ba1edc4ad0b0a13941ed87aa895f3edc359873b0d461fba0cdc1450335121e34f83c707a23c9c4a5827704c10a460c1836105210e1645985850cf219ec26f83d1085a06042578f8b0dde0194274838508c10a465e58377014e09a489682990522183c1e3445986f21fc2209cc33044616545df43c78b0a137c4a583c4866f09a445a84df05990c96060848685e321cc160c6690cde0f12158c14d073a1c8c5a6425d86b6319212dc4971fee148a0ebc38905820d120bac66f053905360ba8b3d0742053456c844f01120724662840f07622a3c68985750bea213c61c878b16ae2cc43a490810b020e5c353820b027a2c8c08490310cea185430983171dd20e0c09a417587560534227808915b20d6c0ff840f151e344c2ba8b23021240340c1808b24222cc45ab839705b240848408f6d054a19d430a88aa829b113c04482b104b6072466283a316460ebc5a98ef7167a0974598844503120edc3aa875306ce344c38a87fd0e861df43898325065220c43568b590b3a05d437e8b570cee122c46d81d70c82053424887a280b70e8c5d0805b172d0b161b390b48563096c227808916460ac435d887316610ac65a98b3116b233041b58c2b1a2623045ab42ab89be1be212dc25b071a113c044835507460ecc3c48e8f04bb3bdc7a08b3c84b72c8c12d86bb089e02241c6835507460ecc3c48e8f074e09a477b88710446060c07b88a884b7113c044832716b109662ba8c38849f0df410dc38305ba2fa2093c101014e056c0f54089811202340938b09169a05545bf41278112023410d90c9157e093c5d5812709f62ef44228b7e824f093c5d590c9157e0e3c1a8920f09f61e245de87790b3a2dfc0d08bb7173a165441582d710e22eec0938cd6849f063c5bf421b81122d320f9c39b053e0ad476283af19a609643ae867b0cf2209c2ac846e835714bc24e4193872245ba0aac935021206740d18247090d043e1a49180811306ac0468089031e432469d83af0d82043c53e8193162634ec0d08af3031e0e6c14f83af061a21142ce90c914fa2bfc053825d049e086c06080cd0eb2055458885291f6e07cc374827d0c0505560aa8ed7214d086e1cd82aa83270ebc10d819315e5086e5878445071e063c57f82d704361e24907410f875e063c360829f07360e8c087859d108a0684186825b0aea47d406082ab9d8a41943e18103090d096e1d7818f0d82432456184450b2a43240d08aab031e2ac41cd829f075e0c34422859d014e01bc12e8241049e096c34b8699158a160429486e709c2139419b82b12132104c095425b85ae0e3412d82f284bb0e6c78d8f7b019a198c00087c284b72b0c2ce876f0ee23b943bc880b04ba049c79885190cee0d3a093c6ad0dd246f412f8602821f063c0938647098216540874127875e432456381271556064e669819284373b943bc82aa83270a7c34d4127831e432455883af053e0e6c16b8bd121c61e0407b87d7220a0b247d2867b0cf22b1409381810b0201bc1628be90dcd063e1d7829f073617cc08385ef05e23cac12d82770cf6180a044c08d08b202240c78b7306a22d9c63085750b6647d43c580c10e92338c09e85f0831f15d4173915f170a2dcc0c78ae90b421f9480c8fc107623c3c5c580f70202060c0ce82bd048e1644357809d0f2a1dec3bf87710f6a1c540aa90c1171219fc13290ef049e0f1c02b418f96e6248c5c28c61071e15d410d859519e219748fa88710f16167406280c30306063c0c98749099245743ad813d0ac9022604683ab199e02245748b670c863234426408987560e6c5c28ae906ae02220aac1550d8911668648a9e84bb14bc82186ce835702345a98b23035634ec56c85950746023412e8b3d0b660d443c48c371d1e030411180f7090d097656c83a30a1617ec5ac8b3106be0b643cd8b5710e62f2c35681831f1906ae5918a8f0b12103c768911d1d46444456c813d0c4209745988b57020e024c0608c11167a1b1c3b787750ef21ee45e8845916b22d1c0d5826b0105121e053812082d7121c5e3415b82b605ac01546c796ae2cf4362c69919f91a462c0839107364574106813d0182139436a8ec485570a7c1d785910d5e46f412f860312120b22087c29f075e0e8c1cd8c3719e203043c48ec505660f5c8328e8f0556088c07b8be90d22351c08744c18982191a360c29f22be334c34dc7d910c913062ca8445053e0ebc1d1839b071e15d461b8cf110e203043c4878b0f1a3b1483283d71d1e3b943a487b50e26023c1118ce301ee04f48828be90cee209c349848b0c76130427d84f5172e431c5d745658b661e34389878b0ee20d441c782e70aca14a42c084ad1f6e139435686970d921f848c0465d8a0a2e2a323cbbf09f62eb2321c3ab07362e14044834706ae134c5b340898b2a0e8c1c7808d186e)) (q (ReplayFast.packedGroup 6 0x31c0c082711ffe0d14144802d0241031e355847d015f1574672847f092e0f9202dc05b018e053408c80ae818f053404481c900b602bc44483b10b4209341cd90191f823c3c0638e4b0f0a0ad42f582470e6e0c5c36b8622818f406408085a1049a19ac33886d50db61134311888f104617e428a809f0baa484c61e40af80b602bc06380890392053414f839b075e068466281c11762037462682f918be187a06ec1c10ba1031e0a6805b015e031c8648089039233140de816301b906f6790824d07361b9437087851012154c2ac869f19c21bec37c8637010d058e044814d00b602bc06390c91e963c8433582ab037a1a7c1308163063630c41bf87e320460ccc75a41638392070413c40c7815e02240e48cc5029a016c25780c701bb09341cd8a7d16122bfc63785f5109e30dc3c58b1101821d243538eb519c60e0c76940c7829a016c126808903920e6c06385810d4e420406e831706fa0e0c16e82db1d6a1754451824704e6025414a8bd30c9a156c29f8c5281bb053402d80c72102198c00086a70112072425780af198a093409e8163043a0bec11682ad048e464404a86f30dda3e2c2ea8273052a18cc06e81d90e821d245bf8ce3153d08b602d813d029a420433180010b02022475a87370886037210ed0810d4e1ccc604824705ba02542ea827321fd031e04481c9095e02bc662814d00b609341cd84130daa3d4c34f86a51c96202415a80c101b20e1c116886903120874185842b06662f4c326859d0a82031a215c273102617942ad859d2155104e04481c9095e02bc662814d00b6093415591ef1c961e1440490b10aa6156406080d90f4a05ec00e881306662f4c11681891b1a19fc6588d8e845b31bc1164333829a016c126808903920a5408f80ab0a8237a2155c14d00b60934057808903920e6c3358671037a0aac0e087a50b3a145440883170baa0df416d833317a63c1c14a42ab8112072441e8d91029a19c4335805b0112072428a8811006a175435f8d891b1619342a04279839220f210ec39b0cca1e946c241bd815e02240c48b72805f32347a58f2105b20e6c126835d1b4e40ac6e283110d3e11446eb802f0eb61d940de837f10d209c47ff8631052506f61cd82b50566175406c861d04e23d240de8db2815f016c0a6839b075602bc42685590abe0aac60340af80b60eac0a680af070e2132057c3ab029a02bc00086631e6e134a06ec25d171502162c48c7908de0c2c35c82791ffd016e04284af082602240e49195029a0a7c1cd842b074203745ce8aab174216cc1c78575186e213c3c5805b01822e8c3a487b515e63b14832858119c6042403c85e7027a04d48c2863a81bb02141d7814d053e0374084900d0592060c12f883681bb0b5c1d08085075e02240e49195029a0a7c09f80dd043a1e22215c14d053e02240e4839b172e2ac45d5857504b20db463790bd03fe042403c8241026a124c1594413831e0532190c7370acd021604284af0112318419041d9895a3e8429140dd9612096453e408596fe02240e4919501ba12bc0a6839b153e2d9c57483ab0aea052412c85a118160db423e874b216642f43a187731712090417a85810d2e1b9c2ea81d917a6021206ec0890392465404480dd07460c865bf8a9f04b22d9a06ec089029a0374109813d04ba2e2c2c481fd074616747a1872f0d7619dc5bf8321095a458433e86390ff614640c1852709ba07544688c790e8a165433187fd09222eca190c84b027a09745c5858903fa0e8c0e4859d1e861cbc3ef867d02fe453c0098c790f86129c5b38b89027e15c43c3832086770dfc1c183610675083e107813d03de07ac0548538845b2ac461b8baa8113104c044822d20323f040ce8823029a08be3399172845b05341cd867301c23b14524413b857a15542a9822f045a0df40828823085604ea209c413011205341cd80e10ce63b1457484e5029a0e6c07086731d8a29241c7814d073603843398ec5089e31bc5c2892316e614142ca83510b662e2c43887890f16060c7478749044603e420e8b890ae6477c1058153000a411220ec59d083a3eda272c14d073603843398ec5029a0e6c3918a9e8827104c0a68ccf031e2922209c14d08260224760814d031e292426fc72f0eda22ec272441389be02240a6818f15d205340c78ec10d2e19cc0708e4b074603841c78b6706ae13cc3c4878d1d1e1c4c20986cf01ee192c0918b7889cb453c837867c89bf05341cd80890e46063c54f44afa1920532244c10322a9057616f815d21b103f65d880fc828f05240ea81470115121e054853503e90fae24b91ce876f1ba48f683d085e30de42754147828e1cfa091c0ab02450ac62c2887306ba0b0424391ee85230e841db41b589be1d34334866f0d3a0f442e7414d964634ec0da8b23029a2d341588a8f1a262b6459e83a109fa3bdc9078b59076e1e243c584c114763a3c3a48b31095e45b20dacb23029a2d341588a8f1a260a442c28b5302123f145ac8591091228ec8068183036a06bc1ad80db24222d5c242908108f62cc424b818501162d1c39f854507d64672148cad9164605345a682b11a260a4459882f1098228ec6608b58852305345a68b2315b23bdc1d182b1151e344c1ab83b310e21e243c581831d1e1d2411190d101ee2d5c1488a3b19822d642ce86bb095a142c27242918562) (ReplayFast.packedGroup 6 0x1fa407b8347030606440ca8749041a082c05380c1016204f401b8005024a07c402e80550e4a1cc40648157089e111424e84ab083610cc36886d317ca2fb432483a48277031c01781c900162b6c48581530336432454880e316c62d941c7858f11762d6c90783510f2221c43e5818308e610745af40e3871e15bc1d1858f222a04ec8958c9d0e2e1fa407d80f906a21d24071820c8337031c58a4153818e273209dc56f0746163c3f387e91d1e1d2409d41458c52106209dce7f04463a048ef8153028a015208cc15b03e9038e10580370335031e005802f018e038c0178119226a0e5c2c78205096e16a42e687e90fe61d243c9813b037a065c89a84b70b521fa43a481c71d0208648ef41c795260b641af879b038d06f654e8e810b660d8c126813d20562dc209dc58f226a081425b85a90fd21f143a487e70f9e17340c1912b07460e5c0fd8b21037a29fc46b819119c60d4c35a813b027a00dc061834705b21e6c1d5896f1fca015458f904f0d2e111425486ad078a1c2c26184f70ca21b441e583a4840b113c41681bda26a2c8409d91351642168c1af879b14fe15bc1c78b81225617343f48183032a06443a488d7041e3a0401b8419016218a209dc3f50f121e4474787cb18522e045494119805e005c89a89bb027606f416c835f0232275a0e3c119153506f60de84fb139d06f654d88e7152504a60cb820481c72b9c89a8a6d0ade2e043f487491d02477c09e80c10be22b22063c02f0016031c01781c70eda038c42e91350b1e2dec2d487f30f261fa43a487e70ef23a3c2ce81fb1cfe0fd40c181290b6608b454c4129a26a2a4c1b180a70252129487f8c1d037a1a7c428422d8b66483c1a88a9706d60d9c2228363014e43fc385825f1dd6129c7ef91bc843304f406085f083cb0e3c65340e38eda21742d687f30f2644d441683f4818f1db456e83a106a244d40f28a6c805f00bc51e800b15b607dc548858f073a0d6c1b98587139a037c4bb813d18ca236c5b2818303122d6c58a8ec10ce60adc30c80e3018e167435d84ad09ba14720f2c81d0d6900be00581e50432007c0188a47143a29042b685cd032e28ac51f835d04de134c0174219905a08b42d687e70fd21fcc74787490f262b2473f8a2b043229fa116c39712ee16b43f38e8f15920e8c73f818314561fdc5e18b1705d62c820a5c24d089e2014339853b1bee367c30082450ebe1fe433386510ca60a740a58df90c720704374820998b6376a0f2c9bb03ca2014018898283cb168c05185f70a76168c6f48c75094219cc7608df70d4a1a7c7a9867f0d0637e46fa86f10c5e21a20ecc5a1076215fc077888e83a71a4c172414d8012406c61e413b9e9605bc093c39306c61992077c5610afe0eec274400b829a002c0778ccf20323f045ad8cb716c2040415e81d90ade0e3c74387f3162a1e4c60f8347219903be00581d90016053451e8373076215bc5b08e870fd21fcc3a4879303a617d45ad8b15004a0e6c760867307060a8c15088b3030245cc1f983c51031035e1a88b248017053400580ef0276035c09384b715260d443f290191f822a7454c80f70306162c35785a50fce1fac7e4871320a104ee077800b0062103c50640ef801615bc1c780ef024e0ec42d087e520323c3c080815b02761fa43f987490f2608342d980c10be22c5a09dd1f916fa171c5c140ef83fe007c0188a4717021fcc3c98a2b0b660e4c51f83b10411002e077800b024e04ec5498a990b1a1f9480c8fc1153a04040c182bd0d5e132c54d82ff222904ee00583b10b4240647e08f0f0202067406d815b0be2002c09387e504e21fcc3c983c2801703bc005882d14fd002e2b7838f001609c43f487f30e921e4c1068e810b66030409e813b105216141cb85a103fe2c5c23e90211f820aa40d78efc82770e5c3538ec1098a2c5a005c1e5105a002c58f813b0e923a047bc822d147e16341d082508017167c0ff800b2102117478f42718ade16a45c0858d170508b641f8a42827715bc3c587e91d0e290c2fa8b6c80170e5c2d083b103fe1a9c84088b31e3e08b482a800b0cd2112c0bb84410a2a04ea133d2030b6508b62c2822c84a315bc1c78229193a0d445174127a2960d7c0d287dd024d08b63539081095a1184774421d8b160ef20f2c35d0f4d002e2d081ff1e3e112c22484ad0cda145442085c9118605dc005413b8466099c29184b51045035e751911701ae032c09d414d829a27320ecc40f152105360ff83b1029a44d41128997137621dc8fc87f30f2616cc42689ce829b26ec05181ff0299068627a8de682c7069c2cf85291f6e147c266414d876216844648fc0823309341c9830f181204f434b8ff081fb012c022812081bb2f443c1918c815f15fc41a4089833e0cfa029c05307c5016e0098c46805b053402d80e10ce6392c0a6805b1d82038433982b70c32009415082a3005a16841d8839b1d8a02240e49195015e06045e9917305761ea480c8fc1035e0d9465b82990156047429f8e26815f453c35581e50d1230f2016c14d00b603843398e4b011207248ca814d00b60e6c339858501c23b048b98025056e0dfc1518251005a0d94057818101fa36fc2ce8bd30d0636f2057c0e11d8a453c35581e50d1202bc37e402d829a016c0708673056e094401282a105460dfc1c1917307363b047628585078a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b41c787f30f2623dc1a387e90e9215bc8ef80c11d0204f43f38e8f1cfe060c2d180a703e206ac092407d86be010616c887300822f2a036c995138e20bc071405d832e21c2010c3d1075e008438082cc801b34ec001805d00d2312c2d083ad235e168c80c810b02b60e5c05680a10946003443081b7025e0c4c36a841680d307847e0405d80060d8c001805d2032042c086811880bb000c89a800320320434085815b0b420eb40f181ff072e0174034806d061e0c540ee82dd0d4a0f4461e833520f608fc14b406d8006094c241406985b2340202ed019021a042c0ad84c101e20d8c0b1852f001a3cd48e9400da076079a001c00d05ce00bc04288b7001a0b9c017808500da0a7c034801f043a256c02e800d05ce00bc036829f0006085c2d587e70fd21fcc74787490f2601f404d8c291422243c1a9405d803e0034173802f010a01b414f800300ba298452b835108e61fcc3c98cf112b6285a042c2e7005e00342d18085014a1a5475540bf806a361c27a8dd8814b01b4006887700060214173802f1092085c8fc87e70fe63a3c3c9809b1852261a04dc7b11441021600682e7005e142400685a300060b9c43b80a3029501a61d78cd3072603840349065011d01a61c9829f01c201ac0e382b907ae01a4015406d801a0b9c0178031053e19cc0d681f28083060c1df400d872e003400f82e7005e01041d382d900da07f4601915b223a0c147b6823902be0a9401580850daa19d430a835d195501b6006804105b20b9c01783a7072e01b4840866300021964182406d801a070c2c58031042e0b9c01783a7003e000c11c85a90fce3a3c50d835d043d010600680030062070c50d81290746054a006c00d0082168c7a588388083003404d84971be50036173802f05620034173802f01360ebc1cb86a7116613041db8003038212c41738041005d01ae15281030896033c05f4069820e086a020c4890c8a036c01583dd02ee027c8e940338b160ea2006c2e7005e0ac404d85a304be14ec00182e7005e07046c483af072e0294020916b1bb601ac0068dbb050609f41428d291b3e37d401985fd08163dbc124400da2d6376c00680ab013e0a1c1f28df51b96101c529400da2d6376c136826b18ea34a40348497001a0fac08181f480d3193c44b8a528083168c173853b000607046c48dab00da01a46948095051e02ac04f82891e1637d41f28d9f1bb640e46e585fd0082313a034c11300d2415c08b411385ce1d9c3b58f150e4223cc6bd83070616367c6fd860500660922036c2e7005e168c1cb83af0a7631d41168389054a3db400181c11b1236ac6dd824500da02540158113023a0762089c2cd04a21ba40ca406d863a01b451740a58bae17640ba409b83163d2c0c590810cd2198c1cb88b30d4e0b9c01783af0006000404d82c120421a841db82a5010e09dc40d8ebd0599026e0c5825f0006070435384bb05ce026c6c482191b7612fc20283d509ce372c18381131b3d026e173802f0b460e5c0c588b30d4e0edc12f8003038212c41d784bb0a7e0f54107809b04c20a2c5fb84210409026e052809a84c3062c12f85a30a7e0b9c017839711661a9c84083b7002e198c000866904de09844c0426f87aa15fc136916b010e10f4350845d0dd610ba130c00305ce00bc16680f70b5a1f9c3f98e8f0ef21e4c137420f84be168c29f82e7005e0e5c0c588b30d4e42041db8017000607042588663000219a42c583af18060c6404d820f04c2021c16e831105020b3407b82250b521f9c3f98e8f0ef21e4c4c0826f981a1e644d7409b813610d401582a5089642447a242618532083c135808700560a9462f425f85ce13040174233a0aa0c2c83b418b80060b9c01785a309820ac429d8017038236247aa818b031a2b3210cc35b1ea9085e2b7856d1429070e018801f147106de1d681ff02160434161885e836304241d68fcb036e06c411980db0379065617183d0826b07342ab407d942a16cc52a400380fa0b9c01785a3203204240018c40825f0eb40ff80f51f8e0b0c33d83b880fb103c0018031032a13b4173802f075a07fc03e8109021a3f04208898080fb0e5c1d681ff201a04d446f8f6d07120944097835d042e205c18b81c31db642bc03e8c81052a3f9c840421784a2095413e8675059a47bc374867b07a2155443d412f872e085c097413587060b6409a41d98b4614ec6f440038b46065427682e7005e0ac40019019021a08643538fc11e46076210cc1952032000c1cb8fc105ce00bc276810d02120eb40ff8183065610441c482c30b5a30f43f386ad0f9e30644e3400380063f02077c0ef0cfe1a0473640ef9ce61a0c737400385ce00bc2d182b10b420e5c0ca84ed075a07fc62c8c51203204341e7800310c2217c0778219058614ec5e988851bf10946352869f04c20f44831424584a6426c0ee422d87060b741e882ca81df15fc35380ef1d6508661d681ff1eda0984189420f84da193414c42059a4e37246ec8d9d0812044a0fac2bf10bd071e14f83931fb101fe03f814c837b0a948004195832a0b9c0cdcd3b005d065600b82e7005e130400f41298a8a15b40948a548323450c61441538e2e065c517413b8ade15ac53c405d8062289a017c0c700162b6c1d1819b02a6163c0fd890b005e07242d190c9152215bc1c7813b23f244ac64e87170fce) (ReplayFast.packedGroup 6 0x4474768808315aa04f406080d7159d032e004806915a2003c2b68009001a2b2c888911d15aa04f444187c50fd21cf456940938746163c3de4083a23a3b44310809322b6032c3ac81592222169c297874707ee10ec21f8893050a020a06bc56d0792035c3f485a50a92151c19840d78f6a1f142a740638746018a061c58b11f102962b691f880d316b4034800913520e8c05240af801a02ba05cd1fb1655029600691fd137901a6890800f814a163c00780f70746088c747878900d200348fd89bc814b01a400489a880d301a400780a501ee15bc89540afa22a2cb2052c0a500d2003c004800d15962b242b780f700120724081810715a63a1c3f387e90fe63b943a487931d02477c868856902a2050c56888b115aa2b341fc8857018602bc33b802b0e5e027456b835707de08dc0b5836104d234da057c19f02b90296034800f00122b242b780f700120034081810715962b4c2c68e870fce1fa43f587f301723b943a487130f2609948ef856901822b3407188bb159e2b5c1ab8951044e11d2036c361090d01a6057858f001e03dc1d182231d1e1e2400691fb1501003e0078995001226a404d80658746163c08b40638b1e23e201bcaed0b8e2bba007c0a5006e018c03284b70746163c25d81c9225616a438b87e90fe61d243c991fb001d01960048ac880c700dc052800d00c601a42b7856d00ca2a92034c0630b1e16a43f4874907461c5c0c1912b097607242d1800f071a01b464e8e8123be0d1c09e80c10e4e1274053812480c700340048acb0b5a1fcc3c98569159a16041d3863f06c209a43f88e3b11b20b34178833c806f029401b8069089e12ec031856f00ca00ba031c58f039244ac2e685a900c61fa43a4800f00da3a048ef8151028602c446b814480d300245648037814a035c01b856f00d2019603285ac806f113c25d858f0b521fcc3c987e90e920e8c38b818322560724007806d0ad23a048ef81510162106439280050c7e2392007c063001a2a0446e8e8123be00dc09681570162003a06bc0d70149038e29a85e881af16b43f98793001200345658569159a06d41b08e3a80bb0d2402e40658fce1fcc74787931cfe15a40c18064814b029455d80e30b1e0e8c2d487170fe61e4c8fd8183001a01a435a802f0c7e035a071c00901c6003456540a5814a03c41d1858f0226045e1ab86b4822701b42b58a8a821b0eac1a240f1814a0024071c0af0b5a02e63f4874921a22b52057c00914d5029605283a30b1e113c00680690ade44ac2d487170fd2018c3a48e8123be04b401b80b111ba0512052c009001a29bc09d85ad0fd21d2419291de80db0e8c2c7838d0e2e32740c1834900c901a60068a8080cb29fc31f8a828013029400485a3094237a403280a513750196036800900d2406429a85a10762078c2948065021616040ff80af099e13642b3844d20f6195c37383770f8102be0368529203204340a680a5001a14a46678c5d01c5019661e82c70bb900260368065014a26ec7e080f101720024036857f076216840ff81a50346067483d8c5d015e15842178bd302260f5421f901902161482089c0f1014a12fa078c0b900da02940068fc12032042c00481a5057a31741ee80e281cb33a477740e3876216842d180690a6a078c2518db91d9a200c5c640b980da029400685a3017102be2bf8567089602ba05ccfc7187a0ec42d08fc1199e06740718c551fc60b9405c40e39f8e30f42bf84830cf619e40b683dd03020e1462184e90dba128c26b40658a5212b42cf81a70a363edc31e81ff1e3e11240c0905523ce118c2308fcb06ea019205cc44b03fe08c466880b91f764622052c06d01c6029469d8b2081c7038c69d8ccf162d038e036822b1a76002c2c58a7f0ade1f542b440a5a29204140808265034e14a43a780a4819f42ec3c040a5895a13fa036c40f00d9021607283ad03fe44742c483f1073a2f541528729071101b6042806d138d0216042806d071e026c868874b0e921dcc3c5835707660db40c9409b801a26f2042c06d132901f61b0912c80db01b469d8b1e80db01f469d800b21a21d243c58ccf0fca1fa448f806c80fb34ec53f406d8ad22dc202ac2d7069a1382010c58b0805003617380c700060084036800300420d8c3cd8055001a168c8c984a3237236e2036c36302de1a9c8408bcd06323444386837d05ba0b6c12a83d117d21224446405580423d2c353858f000605bc1b18bcd1a221c341be82550b5a1f9c74783a304460edc07b82ce80831a0c7034021800644d4010800d14d62b5409d800300822b5c8fc87e70fe61f3c3c985b300fa2b32020c00d00061db41338acc8043163c0108a8b222a1fcc3c987e70f9e1de47728e8f0ad6000c73f818306c60154546819100822a0a02ac00306c644ac07b83a30b1e07ec2d1876d0b3a13045418a87241e0d441b58367117e19dc42d8445205a122c25383e90a361fec29783008043163c2b785a90fe61e4c3f48749072e000c1c7912b1d0223dc07b813d068e015416c8f5712de40ac7f2869f004101561c787f30f2623dc1a387e90e923a042b791df006e02c406087e71d1e39fc096813d0306018c07b81fb000607242d1806d0b66239459c89bf16760154264816b0e4a029c20c81f1024a111429c8427083612ac36886d317c22f941f681b880db000c26081c909da)) (q (ReplayFast.packedGroup 6 0x267a04ec583195d01fe03881be80f7275c157899680db0abc4fb4069a0123c2c032c07b0241002e032802100161efc2d6805d871a0d543f487f30ee21e4c09f836d14fe038402e406583360084890805880c70424806806b00d10166010800500b215bc5c087e90fe61d243b887930b7245748688569018204f4032806280d312143ee83f3035e0f7408180e5092e14fa032c109201a01ac1d881ff09da168c0128a2f146e0fcc091848507ba14fc0724063871a0084002835700d20db4515805d8ce60adc8738ec080b32834505805781c219cc1cd8ec4806f330412e838b08d900ce8908021806600841d180050006163c00f8031006e2934527856d08e6304c3f38a2d01ee3a3c2f98c29149500de0198021000a163c00f8031071a00dc530805d14aa063c51940378ada0084002800300660e341d1858f182616ac07b87e70fe63a3c3c98e7f11ee060c1a39141107500ce002801f0062291c0178031000a29041c68021074615b40614021800a00c401080332192286a019c40f00430014001801f006200845118a27143e162c50e8a1b08e61fcc3c98569031e2882010c0050006007c01881ff00420eb40848037006628b201bc005003e00c401b8a39006e00c40028a330b42001402b81f90b1604240ff80cb006211cc3f387e90fe61d243c990d10ad228dc517858123f60dc43f88a35054a0a9c222844d1d4a1f6a02bc031141500de08483ad03fe001400f8033804a4032010c031000a00840028033006228aa019c38d000a032c00f8031043a16ac3f48749141a07e4106820b21a2030409e8005003e00c410e85ab0fe61e4c3f487b50fce29041cd801f043a16840ff8a43148a47ec222858106e21f6c44085e6804b0a7c2f988b8804302e40058a1e800b002402b818f00c6035c1d7829f004a0e6c019858f004202a4202856f03920e8c03281e506a22e444948b8f1d0e111403787e70fd21fb48958e8f1dca1d243da87fd01ee03ec07c8e7f23be3a0488280c1018a04b433b83d120ca3b1400284f909161a1c8bd808f0cc61e5c40391a920fa43bc34292211aad00ce01080330012015c0aa829f004a063c06b803700b22baa019c0210012015c0aa829f0ade00940c780330a1a0f843de403380ae002403181550042063c223856f00da47e42e38033161a2be45858845095a15a475c869080db015c004806302aa063c1cd80210ade1fa43f987490f6a1e4c8ef8e810b66030409e8af915f63b14222853517d6198c335845503020c8a02bc02f00ae019401040338a5e00cc2d24057804201b402b84470ade2b8c04e82ed021d015e0318021001240647e087e50202041415e807f01b2015c2238b8680db162c01080630ade033c2d287e90fe61d243e28793115e457409e8ae500da043a067c4ed20323f04667810103060af403f80ce80af099402b40cf8042162c2b785a50fd21f14457874900120364031915d027a015c0678b6e80af02a429a83d9090e08f41458056813b2b9c45d8ae480d30e442b780c280c7018c034809d0b1e0024010856f031e035c2d587f30f262e34678409d80120554010856f16023a1c3f9879302aa063c2d98af480d300bc010806900c60e442c7856f122a0e8c18183570f161e4443891f523761d243e5915d1d0e12f2034c02f00c601a401083910ade3a840618adf0fca2dda034cccf15bd018e0048063053e168c012849d0c962fac037864f1bd5018e010809d00d2002403180210b5a1fcc3c9810f8b662b72034c069004202762b7858f0b521fcc3c9838f11ee0d5c01740698012018c0178357004215bc00480691d821a5c26f80330b521fac3898d0280d30d5c01084470ade07e42d1849d0b5a1f9c3f587f30e261e4c8fd837110422b8c572864b0b1a111445d86cd014e0d843ed847908ae13bc71140638b4640647e081050202067415e8247013a018c24e812a80c740640808fc1045e0af2010c0092192018c013802100c6043c25b8063021e01a4536402180c6044c0878a6d1f821f9466781830041044e031810f14da018c1c687e5199e01a455e8863018501a61738068821f00240aa829f004a29d40c78a77078229c2031c02f00c60e8c2c7811308e61f9c747822103063b942b6912b01ee00241cd829f0be6043c5508c2915520ebc8828845061a2a9c33b87fb088a0d3a089c00902262a94087802e82270e6c07086731d8a00ba031c00900c629bc05c810f8012035e1d780d719a607cc45086630ce2093c0008ea88043008454e856d1526033e35780cf0f29040e2bf847a81e3178c0a040e3871a043a06ec5db0bf1035e06c81c6819700c410b407983fe01e2063c13903a502e617380c68063072401840af84021f7a04dc42707f9024e31e83e681071bfc30d4069801219cc070839b1d8a3b0403490191f82040408282bd04ca0f7404e8d0880d341bc1d8914f0fca333c2d0867d1e261bf2031c1550015003e34c834d01b9002603180090b1e15b400785ab074647f2007c00f0135018e00780691385003e007800900d24444031856d012601a4004800f2222018c2b6911d1da2030409e83a30b1e00340578b2d01961fa43f980830f6a1f143c98b2f1d621a5c63c8663221602e2031c00d03762ca45a4856b00c5032e0068b2d01ae2c9a004c009135200240658ad7001e01a40048ad12222) (ReplayFast.packedGroup 6 0x10041578b39168607143568c96801b447c37f8083125d0026004800d001d009623590788043000c1ab89e6801b003400b802104760e642be84c71d16085474485c10b2e14b4443884b0036003400b81fd093e11343cf83f70132024c21f84db085d00860058199001a005c0fe859d00422ff463c86710cd6145479883d11da212cc06887c2804307f41cc808f0d1a0854044400da26a0024006401f81ee060c1d3826900fa0cec169400d8006279c00f800d0a9a0212006c00d001f000c4e5400d800626e401089f1001e0032010c01f222207f41ce808f05c2212c5f5806f010d007e0059123001100368888a048017000c4ed40098dfe3b448888bfd222618442c481fd0b32447c8a7906f0d56108c7a68ca9005100160c0902880070094004800d075e0a7c1c9801f001200940068003000a0a7c1c983af049a3ad40058f7b2122172c62f401f83fe317c005c393049a2fac2ea8f7a80130024012801f000a008402b80270016168c5168acb16562a042d681090b1a15bc1c787e904521d241d08e8123be3de4592813d01822cb47e28062804f002c51681f71501007e00480250042015c005840f15960e8c2c7800900420e744bb813d004a015c002800b145a0d6c01b88d1165e060c0c48b25006609a435d817311660272004c01f004a0024013800b073619cc14f8877133208948fc87e90e92032c8ef4027804a00240cc801f801626f2004c02500160024013800b0012007c00b858b0062277c4c2899908e61fcc3c985b313ba0d84003400980620022013c00b081e26b4012801f002e162c00589df0ada11cc3f38e8f1dca007c00b858b001644ac61480f7004e277c10889dc804f24745c8400980122612012c02f0017009c036804d001601641c6840f004200141d881ff01e60b442d683a100ba0424806802510a606c41178a82804b0094546400b804e01b4026805906ae0e343df840f00160424806818309da008400283b103fe168c16885ad07421fac0128743150607543ee81af027a036c0314059a406103c02c8021000a15a40358853145e015c51f406b94ae28e40c78a46809b01b4013806b009a3f040c1803106b20894051808b13290136035806d004e013403d80a39d821a5c43b867307360d5c1c68225018647e41b687e90fd61d243b8871305ea0bcc365813d04821ab415b8c3d01820e148ef8996809b01ec036801f002e162c1ab838d00d6009c2d1822523f2030c3f387e907421d243da80a30b0208942f3839b03fe0b9c047804d133627ac4f480c722ba16e409e80c10c763b12051c4a11dca0dc41b7898313a61eec4ea8445203206941b087db01ee3664278848c80db009c173806d00620294051840f071a03cc16885ad06da1fa43b885131515029603683590392009c17385a3014a05f40b28d791af63fac1b240a580da00c401380a5071a0b442d6836d0fd203144e340a5871a0d6417386731d8203a464a80a50d2e04f4405877105ed02964258ec103321a5c8a7867d0ba501b601382e700da0014010840f0146282c2238a3681470e6c07086731d823b14837914f0cfa30f434486ab0c320ada036c06d10ee01ea036c5ad0fce1fa43f987710f2601ac036807b80122602036d1fb06da0d5c1c6839b00da19cc760869705e6090415a829f00f501b6772807b0b1601b42b480a3088e27f410889ec8147266c10889a0811301bc355406b881e009e01380a500d60ed41c6803101e60b442d683a100ba29c40c78a6a80d7009c05280b9073a00c44bb80cf01120e340b0813d116624141ac8ac900d605cc015839d00620b442d683a1159a1fac17780a2819f0e3409e835900623b0434b82d1019e16b205cc02701720ed4069858d0f6629da069c35917ce29e40a7869901a502e6052802700620d641ce8977027a022405c869901a6151c31687cd0f261ddc4b240d38ad60e3488a8c9d019f1fa41b6877105e902e68648ad481130e34044802680671cbc35d859d073a25dc38780df03fa00cc09882e11e4a1cec337920d19d2096a052c027014a0ed40798992814b0e341ac8031073a3a2c768911d01a604f4052824b11660ed416880b90b5a0e7c1b683a1159a1fa43f58275078e1dc43a182f503aa1a5c0c19029068a0f4466140a5839200c4745839d071a1614173919901d63d941da82d101720e8419b8acc81130e8c1684033875e1aec0eb872e804f02240028033004e286a019c03301120084002839b01c219cc7628a1d004219cc1cd80e11d8a0d5c002858f07461ad450640a3878e09d404e40338066022204ecec90ec20432044c0a301123a2c004802712fd02260518089003e005c1ab839d004e25fc4d8809d014a03043f487eb0f6a1c4c32083688113028c2c4839d05ce033c00f80170146162c1ab838d23ba47e464e87eb073e0e8c1d0871312fe26d44d78699218e3fc4356813d0112084a067c0092332008c5ea400780de001a044c36101121ac40d4913c8147028c00f80170b160e3411280c323f20e8c1d087e712fe26c44d589af1dca002410889b281470d5c0518877001225fc4be858f07461ad2051c225071a030c8fc83a30fd225fc4c989ab0e920024106839b053e19cc065401f803e028c00440cb81820ae2062c7710a2502e616883a31591019e16f8066800f45fc1348006815318d41a0406d80da))) (q (q (ReplayFast.packedGroup 6 0x142078005001205c409e800b075607f41ca902100ba008403e83a323623b4400b80b50d760342007d1350009002e00480050b12002c751805c80170014049858900860e840048005184204f4073889880130014004804d001e466488e81310222002a026c0050b06003c1cc807b001201741aa838d03fa013403e8e8b064e23dc3038e83002e1e3409e874300b2024c25691e120e61cba02cc35503120752026c40f0009010e207807c803f05240614007808601642cc86ff000e434c2e28428800f010c37f859900b2013400385c516e9001e0268b190736010c03b837f0dfe43c434b8243000e007c2ba80630f161d243b891df01820acc12080e3009a09345ae40638086090c00385b3003d01664e8804d875e010c3b483af00861664026801f071e1bfc03b80ed0df61be45678b41164e18dc33c83a30b2a0c0c3c5874921a22d0c851871114620a4412c800705822cfa026c3ad008601dc02190a51381010e0168058807f032c0014033807e04d404e401f80da1bfc036801f06a20d5c00388471545007e03690eb006629cc6e2801f1e8607141d5872b156a1ab4076838b154623dc660878d14261c4c29990c71565007e03690eb006629cc003801f06ca0e5c3818a94806700bc4ce401f8a5a14cc55988e71569001e0448b690e060e6c5994005800a001c03e806b0042007c00b838f1b8a34d427d805d06c2024a00fc06b071e001c03e83a3004200146e283b30f161d240318f4301260e3c2ca8291001601748d683af0cf20c6c0c3808521a20d8c03d40058016001403d8021000e01f41d1806b071e0ecc3c58749003e02142b98f7904160174007813d024d007e03d8021003e005c2ce804d001e1a9c840866b01ba175200fc07b07460e3c1d987891d1e47cc614805d0f36024a002c021000e01f41d1806b071e0ecc3c587710e9243440428005012613ec00b800b003e023c0198cfd0d2e3b040074033827a05241ed852900b9007e1c783b30f161d248688085095a15d412c800f00ba14a43484005801601ac010800700fa0e8c1c783b30f161d2486880850f123a3c002801723e6309c619801f00b9001639786bb0b3a013445d8679000a01740c08259040e023c060866f20aa1c12003c00f008600cc003800a8087024c019806b071e00847e081830086017490880850bea1e343a1800f00ce061403d4067900a33ca021c0332032010c61e90890016003c60f848280871f941d885a11d0a31747e0819d076207fc005800f00f22fac41291a880671684033809300d60e3c010803306c601747e09019030603dc9088085008619dc2d9808b0f123b9407486e9006a1abc00b84ad0a4e08cc0318519011e0fa4222848e81d301ac019838f00420d8c02e8fc1030648447a580848117017402c8677071e00847e081832422021404985b30f1e1ff432588f10d09010e0498fc10306008461e86ad074216cc3c4877906520b5480c83b103fe003c1c98ea9008500ce033806b06ca1f94049807b0b661e243bc8033002d019e010806b06c20d7402e807b0b4240647e08183011615d4047800b00ce003a073c59500c5039614382cc81c3189c0b38e96817b02f41c440df831a43da068c1b3209d019e085829f00f20e6c3398ec105c2019c61780d101ce198435540db8af600b206bc3df239621f2069c5b71f790346459869d0db1033e011844c819735ec69481cb1b11031e30b8624810f30048028028800b001404340c5870e0c82061c359236102e60a385430115029685080168147047480c408d9cbe1a0c72d403da23e1264001402f805a00bc37f90a50aee40641d8859b03fe255437d8c450b86196c32a8832805f00f401790eb223e126c29e403d876242942cd81ff22a200f2037c38f11fd00f62bd86ff05fa43aa006c99500de1bfc0068a6b076201bc852859b046207fc07a8fc712aa00f431b8fe31f9e196c2ec857b01da43ac36f84d50d55003603786ff001a028c505806f0a5a43aa006c0a3141601bc5468995001a16648518a8b095201bc2cc85c5150e15ec1cb911f0dca1b8c544849b0cc61a5c0468a84814702940518a8c814b0e8c03791f319821d4c1b3838b0efa20c43958a82814701bc37f835b1e862a0c0c4806f14fe1c0c1c58a890b2a21c204ec03f1a3607446bb402180420d1c04e82d9001e0e4c11a800a813b0d440494099886201241f2408d888a15c41e4875080bf12b42bd85970fa6077c0c385670cae017c28a842d005218e42d7400380060232049c00313e1023e00189fa8113000c5d340858006281203ec003137101ee00189e680df000c547406d80062ada035c003134d018e0018a0080bb000c4c84059800627ca02bc57d1d460022026c6b71a1900f68528c44806f0ebc842402d800600b2019cfc10d5e468a006c00d000600b444d803180060e6c0168703073615ec37f86e50dc619ac8a7811b1f9e00a2006c003005a15ec00690eb223e1bfc29985370932026c5968b2708d22ca2006c003005a03fc006802f800600f40164027800643ac016400d800600b42bd800d15a243ac88f86ff0a6614dc04d8ad5159e1a641e4864b005d0036001802d1136000c01690eb0a6e003401390ea801b2d2c5a2800d16a9009e88f86ff0106009c5458a850d32192c01783c9150d00be71b84711c89009e1ab83a3071a) (ReplayFast.packedGroup 6 0x1da40264119a186013201bc037009901de03b804c822f152c0264113882a0132014c02900990446381804c8107020c026410f99320132086c32f0099042e648804c821317040264105a1420132081d0eb009904067d4804c81ff165c02640fd8b62013207dc525009903e6299804c81ef14c402640f58a5a0132079c52b009903c62bb804c81db14dc02640eb8dfe0132074c59b0099039e24d804c81c7126402640df8b860132069c5bd009903062dd804c817716dc02640b98b6a0132059c57d009902a62bc804c814b008c18f40938b32013201ec03d009901b688f804c808301340368e011bea16f4020400b887e002a02bc0571a5101d631c80659e1201d4032406f9c1619fc7074055813e015202bcdbb039e3622024c361019600c600f80a90c9d007e0658ecc800b00144ef805700610016002806f133d0016002801f13ee0abc4158017018227a200fc005012626c41d1801f0006012400b887913d2090c4e1401f800a1bfc00f80a481270ec40028077138501be002876900af0ebc4e94055809e04aa016c05501960ebc76680bb0de9003600686ff0009003601680170126003405989c7017226040378f43137e062441589a900ae26f205cc0050af6430a059d0a10009024e002839d0e0626ea02ac0cb101900b601689bd000a0e5c02a872b137d015601689bd00aa26a402bc3b1006101563578351000a13ec2c9800d00ae26041628290805b00b402a8980805b0e34002802d0126037c4df839d016633044d44093805a1e043ab91f3081e26a2016c357001a00b44df86af031a02e202ac00500ae003401689bf00aa226c4e3402d801a00141ab802d1302052463289a90dfe07143568517017100b61ab839103f2001485b89a90b260abc4e3857b0b321bfc29981c5003216fc3568677060621c43c4878d0f263b943898093005a270c4e28575088a122c2788cfb0aa1027672080d31a99009e04e8026818b39140628d50815702ac21b80e18c5e0376065864e8157107c0558dcf1c0201446ef40db9c92398c02c8d5481a303446e440d98cfe398c7108e1d1c92485c6ba40d78cfe39da069c0591cad034669380591bb1033601480371969032e02686090c161bfc80f40c7801238e2062c0591cb9030e0368dea81831bfc7a140bd80163cb405e406b868601aa05ec06d1cd902ee65a8f50816f354c73080591c8d02d66b98e7d1cc233ac6cd40a39a9238f40038e6c813b02f42b340999a9238f402c8e5080f701ec693409380da1b32045c4ad103d02266ec8dc900a237aa042c0351b761b0c6fa4071816e01c203dcdeb000e372203cc07900f5020662e8ecc80fb01e4699407b9a4634ac0288d2480f301e46e680591bb901e602f80071b8d01c622f844c80d702041a0406780220f92031cdf51bb601446e54007881a001a02fc40b000d0166204800680a3101c00340498dfe017a022c60d013100c6076804c805b125c24a8004804f197c2b34023805a43ac016806b093600c401183ff0bae178c804811f20ca126406d839b0b7a419c29286e30e6e3ad435540238062029c1cd80db00d600b401385bd0dc616c4018811f0932434c01184dd0089008e1cd80db005a01ac24c8031023e009c2d885bd0dc61b9433580670006126c0249065023a001c02884d109aa1494062844d00f2008c019805900c6189a02cc02d00d6126c03640518736036c016806b093200c408f80270b6216f437186e50cd6019c24d80070a7a0144325800300b2018e6be81cd1b150146016806b0932036c1cd80270b7a1b9433585b1015e00c402882431e0d0166057805900f20a8404f809500550166070800680a301ac0518030808b0114031404980920162019c0711db63b2c0df4031805a43ac0288031005a01ac24c80db073616f42d886e50dc6198c335800100f6159c26a8f4d1ee612e409981eb0066000a028c031005a01ac24c90d301b60e6c2cb80270b7a14b429286e50dc6000c331866b000202bc03d80d300661d8c0bd80d900a20acc1bf8cca806300b406d839b006243b202ec133026e00fa018c02d0b3200c2028c05100ba03f2018c07d011202143538031005a01ac24d849921a6036c1cd80c50bda138c04586630cd61b5400090a30ace1134009802302f1022e06d802d07364372044c02d00d6126406d839b0ce2186437282b50b6a0312042c0db005a01ac24d839b0932035c01880890b2e022c8a7830b010a023e91a80068117001c32783fb1a79022606d802d00d6126403e8031018a02242b385c3005a01ac24c839b0daa0ae415a80cd061241bc2264089805a01ac24c80db018a126c1cd80d7000e0e042f780010cc60ad479b828b229e1aac48b83fb0d120ba2042cd1f007f07b401f407d805a036c1cd90dd0ab600c401680db0daa170a018c02d00d6126406d839b0b7a16c437286630cd6000403d80310acd01ee232844d01760482018c02d00d616f406d839b0dca126c268868b0062175418480f117f214f4280921311c501e608f8f7080db192c003406ba23e00b2033d06508720a3404f80950566179439b80af09aa14f2031c17d23d6031475a405d81b23c6c02d40599e5a031c1f1404d805a0012021c0db0af60012010c00704ae375a007c6131ec1002e69e800680130f2400340058012003c004800506ba002a002c005223a)) (q (ReplayFast.packedGroup 6 0x18c04480d30041004e081800781d6001a007c0eb0045001e003800f01da00540768022800f001c0769218800f001c076812d0196007c00780f90026008c069801880270004009801c800f003c076801b01a6009401680ed000d009600d80d3001e03b400ac0151a65006e07680c2801f078400740159c0e017c6f3400f81da029c07a9009002a034c0078089003e006607a80bf002d003e07a80ed014e005406981e901f23ec40078d872012011400b8ded003200d43748502803313d42834015815a37cc00a8019004a009c00d80f901fa00ac7b0802918b900ae00c801f20120082014c7ad22621a3c095401b804a02a400d4027806e0052012cdf3014e127a00ac0a7002a006607a802502320fa439a4015815a00641b0806b003202b4024801506c207bc031900b101d006600a8017012e02b404980df01e202a4240801901020d0c031401980523fdc1044015815a049c00b8015015a008c07c801918ba009a00cc0ad1be6008c07e80f90032008465a8f60804f3d840104023803e0384014401d81a204b403d401b8126037a00ac03503423652009c00100aa0f92008c00100d9001e07a80f902163c2c2eb80668003006c00380e301ce00440008425009e01a420f80a501f603ba000c00101ce038c0088bfb17e60102000c0eb0026005400e8057005e039c00d804300220a3c0158095013e03742f080fd01f20004082811d01e2038c01181bf019e00ca011c0dd0bae00c405a401d81c6039c05280dd01ce008200ac0130036041400880e30156029401186551f9e176c06686bd0036004408e84590859004e008811d002a01c400940158cc6006c25d800700e635946b88e450162114c01d85ff07a60322009c011023a039c00e80dd051a18d406c4011800e039c09080270022005404780d3002619fc06d401381ce038c008800702420054047801301ba029406980b68027001c09080150022004c00540158036001c07180e7009e01a443a85e1108600f2009c011009a006a008c0270022183430980ef01a6010a008c027000e048400d80e301ce014c1f18013002a00440238051007a012c01f4051908644ec2f0805901a60374021c043003a014202cd1f11d3203ba01fc0e3007e006c078808d037e03a407580de809703c407e8f6a804f039c0708065000e048407180e700960b1c14a8f17004e1854011404b80ca001c09080e301ce32d401180271e2e0f8c909801100ba016a013c0e7001601cc06980268037039c00d80e10096038c05280e701ba006a025c06f01a6012c6fb405781ae39d2013c0571a9e390c02c8e588037006c0758e068037039c071801b07be01cc07580a50046013c34080268047038c011809080e7039c03986830156028c069806500f901ce341805101a603ba028c6811cf9010e00e8e78804f39240288e62803b1a0c33f8e7a803717642eb80930036021406686fb06ea010c08d401b8036034c00e401b803602ec00ec06500f1006e0738cb500ea041c071801b1e66033400e83af0126176c003808300f20484039838306f20e1c01385010971020e7dc900505920e1c287407581ce03847fb807901a601d4010407980ea039c070806280eb039c041407181ce0382032c00701ce01d202ec0e9052a0a6c13d8efa809f001c0738064809b001c07380fb00d2034c03e403d81fe022a015c11d01c9001e073802b01fa013408f80ff000e47fc05c809c800f00ac05c80fd000d00ae01580bb0182013408f80e7007a04b404e403d81760304003c04d023e039c6a68e71000e3902015c0e7005601c42f0810301a60374026811f01ce00b6703804f1a6500ae01e80a101ce00ac069802c8057039c06e862f0c66013408f80990cfe394c0158e3e807b026c2b1804d023e039c01e80d300f2419c04340578d06031201ec0bd0142026c026811f01ce028c005803d200a012e33f8df8807b039c026811f00163ee4071805d007a12b4288803f009605fc02b803f060e0a5205ec09b0206013408f80e701a602f42f1810b00f902f607a80f901a6013408f80e709720074785807c8143028407180a501ce0372050c0e701c60294026811f01420fec03c40a181ce03ac06f809b0ac6013408f810d00f1026e2b38c750ace034c646404f800e375a026c0e301ce1ffc83c8f17009e3f542ec80f100e2013407e84cf0ace07f41bd8387013623ea026d06101ce038c026804f023e02f434190611be901363ff85d900e2175c7ea8f1720f23c243db80ff020a12b402681fd06f60e1c04dc2b523ed023607c810280ff010c04d403383c2159c7de81370066208c03f408581a6040a015c0591a95009607f80f5014e1f940508097010a02b413f8101008a120487c83e50bae0ffc0548109004a116c0b4802b022a037c834808d0dd20b1c23b8292805700ac06a81bd137504060808105095a127c22d8116811b0234340867f1cb1021609480ad025e427c07a8131015a0ffc042832d06c6453a098c0ad01ea03fc256879d03b61ce2097c129015a03d40314129819602b407a864f0c6638bc05680cb0c9e18cc00f862f01ea04a40ed8287051e0a3470f8e251c32360c7298e550c561fd4131412d8c660372095c0a904063b0a094c0dd003e0ce2026d22d00990336066804c824f486c02641258e0e0132019c0330099021e043804c8247) (ReplayFast.packedGroup 3 0x22000c08180fb01ee03ac007800080070034008839b000604444eb4003802612ec00a8019001200440498007000602cc2d38123021e03ac1d583af2226184400289bb139e19ac4738189002e365435480f3204602bc1a58f07001500260088019002a048c1d789aa800b00440038005001203ac08980c68033005400380030022001c002857100da03ac0818c8f191601fc0898009079a10d4219841b01e634cc7038de7002e018466c871b1eba00e42228c2b09561f1c4c94015802200341d88076800f0044092800c8003021c06180070a7a005400080fd01a63234233849e802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29939 : (runProg 6 (evenMask 217) (s29939,get4 s29939 0) p29939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h40 h44 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1221 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4878 u8 8) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R (R Z6042 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R Z5089 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,(R (R Z6338 u16 16) u80 80),Z1976,Z1976⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z328,(R Z4345 u22 22),Z328,Z328⟩,⟨Z1342,(R Z5269 u103 103),Z1342,Z1342⟩,⟨Z2218,Z6662,Z2218,Z2218⟩,Z3317⟩,⟨⟨Z511,(R (R Z4736 u8 8) u22 22),Z511,Z511⟩,⟨(R u93 Z1491 93),(R (R Z5559 u23 23) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4925,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1852,Z6114,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R Z7629 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4155,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),Z5115,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6398 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2982⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4399 u23 23),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1370,(R (R Z5425 u22 22) u23 23),Z1370,Z1370⟩,⟨Z2240,(R (R Z6782 u16 16) u80 80),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z542,(R (R Z4760 u8 8) u103 103),Z542,Z542⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5627 u103 103),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7405 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4970 u23 23),Z883,Z883⟩,⟨Z1870,Z6194,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z7753 u44 44) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4207,Z247,Z247⟩,⟨Z1187,(R Z5166 u103 103),Z1187,Z1187⟩,⟨Z2156,Z6526,Z2156,Z2156⟩,(R u60 Z3056 60)⟩,⟨⟨Z463,(R Z4483 u103 103),Z463,Z463⟩,⟨Z1410,(R (R Z5465 u22 22) u103 103),Z1410,Z1410⟩,⟨(R Z2294 u124 124),(R Z6848 u40 40),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3433⟩,⟨⟨Z561,(R (R Z4803 u8 8) u22 22),Z561,Z561⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5838,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z7440 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4068 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z5023,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1956,(R (R Z6298 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R Z7790 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z289,(R Z4319 u22 22),Z289,Z289⟩,⟨(R u93 Z1293 93),(R Z5226 u23 23),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z6578,Z2183,Z2183⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z492,Z4596,Z492,Z492⟩,⟨(R u84 Z1447 84),(R (R Z5513 u23 23) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),(R Z6951 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨Z600,(R (R Z4830 u8 8) u103 103),Z600,Z600⟩,⟨Z1760,Z5991,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z693 u16 16),Z4904,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4130 u22 22),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1029 84),(R (R Z5094 u22 22) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1996,(R (R Z6343 u16 16) u80 80),Z1996,Z1996⟩,(R u113 Z2921 113)⟩,⟨⟨Z334,(R Z4352 u22 22),Z334,Z334⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,Z3321⟩,⟨⟨Z518,(R Z4742 u8 8),Z518,Z518⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5567 u23 23),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3980 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,Z4932,Z768,Z768⟩,⟨Z1856,Z6134,Z1856,Z1856⟩,⟨(R u49 Z2589 49),(R (R Z7711 u40 40) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,Z4164,Z185,Z185⟩,⟨Z1091,Z5121,Z1091,Z1091⟩,⟨(R u45 Z2084 45),(R Z6422 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2992⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4421,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,(R Z5434 u22 22),Z1383,Z1383⟩,⟨Z2272,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2272,Z2272⟩,Z3375⟩,⟨⟨Z546,(R (R Z4769 u8 8) u22 22),Z546,Z546⟩,⟨(R u93 Z1591 93),Z5674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),(R Z4974 u23 23),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1905 109),Z6210,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7765 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4219,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1195 u88 88),(R (R Z5208 u22 22) u23 23),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2160 u44 44),(R Z6541 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z471,Z4495,Z471,Z471⟩,⟨(R u32 Z1414 32),(R Z5474 u22 22),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2303 45),(R Z6864 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3452⟩,⟨⟨Z565,(R (R Z4807 u8 8) u22 22),Z565,Z565⟩,⟨Z1723,(R Z5923 u40 40),Z1723,Z1723⟩,⟨(R Z2487 u80 80),(R (R (R Z7445 u16 16) u40 40) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z5042,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1962,(R (R Z6307 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u126 Z2768 126),(R (R Z7799 u40 40) u44 44),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z293,(R Z4323 u22 22),Z293,Z293⟩,⟨Z1321,(R Z5230 u23 23),Z1321,Z1321⟩,⟨Z2187,Z6594,Z2187,Z2187⟩,(R u127 Z3242 127)⟩,⟨⟨Z498,Z4604,Z498,Z498⟩,⟨(R u29 Z1471 29),(R Z5522 u23 23),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R (R Z7076 u16 16) u80 80),Z2329,Z2329⟩,Z3501⟩,⟨⟨Z611,(R Z4840 u8 8),Z611,Z611⟩,⟨Z1765,(R Z6002 u44 44),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z4909,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6078,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2553 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4135 u23 23),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5102 u23 23),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z2001 u40 40),Z6350,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z348 u103 103),(R Z4375 u23 23),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2230,(R Z6698 u64 64),Z2230,Z2230⟩,Z3328⟩,⟨⟨Z525,(R Z4746 u8 8),Z525,Z525⟩,⟨(R u29 Z1506 29),(R Z5590 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3990 u8 8) u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R Z4956 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1860,Z6154,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z7740 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4193 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R u109 Z2116 109),Z6438,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u65 Z440 65),(R Z4439 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5438 u22 22),Z1396,Z1396⟩,⟨Z2279,(R (R Z6791 u16 16) u80 80),Z2279,Z2279⟩,Z3412⟩,⟨⟨Z551,(R Z4775 u8 8),Z551,Z551⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5693,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2466,(R (R Z7421 u16 16) u80 80),Z2466,Z2466⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4986,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨Z2681,(R Z7777 u44 44),Z2681,Z2681⟩⟩,⟨⟨Z281,Z4232,Z281,Z281⟩,⟨(R Z1199 u88 88),(R Z5213 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2165,Z6550,Z2165,Z2165⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z476,(R Z4560 u103 103),Z476,Z476⟩,⟨(R u60 (R u32 Z1420 32) 60),(R (R Z5482 u22 22) u103 103),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R u45 Z2312 45),(R Z6873 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3462⟩,⟨⟨Z579,(R (R Z4816 u8 8) u23 23),Z579,Z579⟩,⟨Z1736,Z5958,Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),Z5061,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1966,(R (R Z6315 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u126 Z2778 126),(R (R Z7822 u44 44) u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z297,(R Z4332 u22 22),Z297,Z297⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨Z2204,(R Z6610 u40 40),Z2204,Z2204⟩,(R u127 Z3246 127)⟩,⟨⟨Z502,(R Z4631 u103 103),Z502,Z502⟩,⟨(R u29 Z1476 29),(R Z5526 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),(R Z7162 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3564⟩,⟨⟨Z615,(R Z4844 u8 8),Z615,Z615⟩,⟨Z1788,Z6014,Z1788,Z1788⟩,⟨(R u113 Z2519 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,Z4916,Z722,Z722⟩,⟨Z1848,Z6094,Z1848,Z1848⟩,⟨(R u113 Z2557 113),(R Z7532 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z4143,Z176,Z176⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5107 u23 23) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2071,(R Z6374 u44 44),Z2071,Z2071⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z352 u103 103),(R Z4386 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R (R Z5421 u22 22) u23 23),Z1359,Z1359⟩,⟨Z2236,(R (R Z6749 u16 16) u80 80),Z2236,Z2236⟩,Z3341⟩,⟨⟨Z533,(R Z4755 u8 8),Z533,Z533⟩,⟨(R u93 Z1534 93),(R Z5617 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7345 u40 40),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u8 8) u23 23),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R (R Z6174 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R Z7747 u40 40) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4199 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R Z5157 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,Z6498,Z2133,Z2133⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z452 65),Z4451,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5447 u22 22),Z1404,Z1404⟩,⟨(R Z2289 u124 124),Z6809,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3422⟩,⟨⟨Z557,(R Z4779 u8 8),Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5796,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R (R Z7436 u16 16) u40 40) u80 80),Z2473,Z2473⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4061 u22 22),Z88,Z88⟩,⟨Z927,Z4997,Z927,Z927⟩,⟨(R Z1948 u40 40),(R Z6266 u44 44),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2714 113),Z7782,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R (R Z4314 u22 22) u23 23),Z285,Z285⟩,⟨(R u93 Z1281 93),(R Z5217 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,(R Z6566 u64 64),Z2176,Z2176⟩,(R u126 Z3197 126)⟩,⟨⟨Z486,Z4571,Z486,Z486⟩,⟨(R u60 Z1429 60),(R Z5494 u22 22),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4820 u8 8) u23 23),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1753,Z5974,Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,Z5066,Z982,Z982⟩,⟨Z1972,(R (R Z6326 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R Z7836 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z315,(R (R Z4338 u22 22) u103 103),Z315,Z315⟩,⟨Z1335,(R Z5250 u103 103),Z1335,Z1335⟩,⟨(R Z2211 u44 44),(R Z6646 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z506,Z4675,Z506,Z506⟩,⟨(R u93 Z1486 93),(R Z5546 u23 23),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4870 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1811,(R Z6026 u64 64),Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3850,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4883 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),Z6046,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z139,Z4104,Z139,Z139⟩,⟨(R u84 Z1023 84),(R Z5090 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1990,(R (R Z6339 u16 16) u80 80),Z1990,Z1990⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z329,(R Z4347 u22 22),Z329,Z329⟩,⟨Z1343,(R Z5277 u103 103),Z1343,Z1343⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,Z3318⟩,⟨⟨Z512,(R (R Z4737 u8 8) u23 23),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z5560 u23 23) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z7258 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4928,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,Z6118,Z1853,Z1853⟩,⟨(R u49 Z2586 49),(R Z7697 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z182,Z4156,Z182,Z182⟩,⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6410,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z401 u80 80),(R Z4401 u23 23),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1380,(R (R Z5426 u22 22) u23 23),Z1380,Z1380⟩,⟨Z2241,(R (R Z6783 u16 16) u80 80),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z543,(R Z4761 u8 8),Z543,Z543⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5633,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨Z2435,(R (R Z7407 u16 16) u80 80),Z2435,Z2435⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4015 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R (R Z4971 u23 23) u103 103),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨Z2626,Z7754,Z2626,Z2626⟩⟩,⟨⟨Z256,Z4208,Z256,Z256⟩,⟨Z1190,(R Z5167 u103 103),Z1190,Z1190⟩,⟨(R Z2157 u44 44),(R Z6530 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u60 Z3061 60)⟩,⟨⟨Z465,Z4487,Z465,Z465⟩,⟨Z1411,(R Z5466 u22 22),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6849 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3434⟩,⟨⟨Z562,(R (R Z4804 u8 8) u22 22),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z7442 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4071,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z5024,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1957,(R (R Z6299 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2734,(R Z7793 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z290,(R Z4320 u22 22),Z290,Z290⟩,⟨(R u93 Z1299 93),(R (R Z5227 u23 23) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z6582,Z2184,Z2184⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z495,Z4599,Z495,Z495⟩,⟨(R u84 Z1453 84),(R Z5514 u23 23),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2324 109),(R Z6991 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨Z601,(R Z4831 u8 8),Z601,Z601⟩,⟨Z1761,Z5994,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z694 u16 16),(R Z4906 u22 22),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1828,Z6066,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4131 u22 22),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),(R Z5095 u22 22),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1998 u40 40),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z340,(R Z4369 u23 23),Z340,Z340⟩,⟨Z1349,(R Z5285 u103 103),Z1349,Z1349⟩,⟨Z2224,(R Z6686 u64 64),Z2224,Z2224⟩,Z3323⟩,⟨⟨Z519,(R (R Z4743 u8 8) u103 103),Z519,Z519⟩,⟨Z1500,(R Z5572 u23 23),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3983 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R (R Z4952 u22 22) u23 23),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1857,(R Z6138 u40 40),Z1857,Z1857⟩,⟨(R u49 Z2590 49),(R (R Z7717 u44 44) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4167,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,Z5122,Z1128,Z1128⟩,⟨(R u45 Z2095 45),Z6426,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4423,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1389,(R (R Z5435 u22 22) u103 103),Z1389,Z1389⟩,⟨Z2273,(R (R Z6787 u16 16) u80 80),Z2273,Z2273⟩,Z3378⟩,⟨⟨Z547,(R (R Z4770 u8 8) u23 23),Z547,Z547⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5675,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z908 u22 22),Z4979,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1906 109),Z6218,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7767 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z275,(R Z4223 u103 103),Z275,Z275⟩,⟨(R Z1196 u88 88),(R Z5209 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2161,(R Z6542 u44 44),Z2161,Z2161⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z472,Z4496,Z472,Z472⟩,⟨Z1416,(R Z5475 u22 22),Z1416,Z1416⟩,⟨(R u45 Z2304 45),(R Z6865 u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3454⟩,⟨⟨Z567,(R (R Z4808 u8 8) u22 22),Z567,Z567⟩,⟨Z1729,Z5935,Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),(R Z5058 u22 22),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1963,(R (R Z6310 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u126 Z2769 126),(R Z7804 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z294,(R Z4324 u22 22),Z294,Z294⟩,⟨Z1322,Z5235,Z1322,Z1322⟩,⟨Z2188,(R Z6598 u64 64),Z2188,Z2188⟩,(R u127 Z3243 127)⟩,⟨⟨Z499,(R Z4623 u103 103),Z499,Z499⟩,⟨(R u29 Z1472 29),(R Z5523 u23 23),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3505⟩,⟨⟨(R Z612 u80 80),(R (R Z4841 u8 8) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z4911,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1845,Z6082,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z172,(R Z4136 u23 23),Z172,Z172⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5103 u23 23),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z2002 u40 40),Z6358,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z349 u103 103),(R Z4376 u23 23),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1356,Z5298,Z1356,Z1356⟩,⟨Z2231,Z6702,Z2231,Z2231⟩,Z3333⟩,⟨⟨Z529,(R Z4751 u8 8),Z529,Z529⟩,⟨(R u93 Z1531 93),Z5591,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3991 u8 8) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R Z4957 u22 22),Z776,Z776⟩,⟨Z1861,Z6158,Z1861,Z1861⟩,⟨(R u113 Z2604 113),(R (R Z7741 u40 40) u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4194 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z5150,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z6442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z441 65),Z4443,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R Z5444 u22 22),Z1400,Z1400⟩,⟨Z2281,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2281,Z2281⟩,Z3413⟩,⟨⟨Z554,(R (R Z4776 u8 8) u103 103),Z554,Z554⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5763 u103 103),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2467,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2467,Z2467⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4992,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1943,Z6254,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7778 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z4235,Z282,Z282⟩,⟨Z1200,(R (R Z5214 u22 22) u103 103),Z1200,Z1200⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z477,Z4563,Z477,Z477⟩,⟨(R u60 Z1423 60),(R (R Z5483 u22 22) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2313 109),(R Z6877 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4817 u8 8) u23 23),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1737,Z5962,Z1737,Z1737⟩,⟨(R u49 Z2502 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4091 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z972 84),Z5063,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1967,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1967,Z1967⟩,⟨(R u126 Z2780 126),(R Z7823 u44 44),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z298,(R Z4334 u22 22),Z298,Z298⟩,⟨Z1329,Z5242,Z1329,Z1329⟩,⟨Z2205,(R Z6614 u40 40),Z2205,Z2205⟩,(R u127 Z3247 127)⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨(R u29 Z1483 29),(R Z5527 u23 23),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),(R Z7166 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3566⟩,⟨⟨(R Z616 u80 80),(R Z4863 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨(R u113 Z2520 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3898,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R Z4922 u22 22),Z724,Z724⟩,⟨Z1849,(R Z6098 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z7538 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4144,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5108 u23 23),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2074,Z6378,Z2074,Z2074⟩,(R Z2971 u62 62)⟩,⟨⟨Z383,(R Z4387 u23 23),Z383,Z383⟩,⟨Z1360,(R (R Z5422 u22 22) u23 23),Z1360,Z1360⟩,⟨Z2237,(R (R Z6764 u16 16) u80 80),Z2237,Z2237⟩,Z3351⟩,⟨⟨Z536,(R Z4756 u8 8),Z536,Z536⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5619,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2412 109),(R Z7391 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z6178,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z7748 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4200 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨Z2136,(R Z6502 u40 40),Z2136,Z2136⟩,(R u127 Z3044 127)⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨Z1407,(R Z5448 u22 22),Z1407,Z1407⟩,⟨(R Z2291 u124 124),(R Z6840 u40 40),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3427⟩,⟨⟨Z558,(R (R (R Z4799 u8 8) u22 22) u23 23),Z558,Z558⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5797,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2475,Z2475⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4062 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z928,Z5016,Z928,Z928⟩,⟨Z1951,Z6270,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z7783,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R (R Z4316 u22 22) u23 23),Z286,Z286⟩,⟨(R u93 Z1286 93),(R Z5222 u23 23),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,(R Z6567 u64 64),Z2177,Z2177⟩,(R u126 Z3198 126)⟩,⟨⟨Z488,Z4572,Z488,Z488⟩,⟨(R u60 (R u32 Z1432 32) 60),(R Z5509 u23 23),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R u109 Z2318 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3488⟩,⟨⟨Z593,(R (R Z4821 u8 8) u23 23),Z593,Z593⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z5067,Z988,Z988⟩,⟨Z1973,(R (R Z6327 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R Z7839 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z318,(R (R Z4340 u22 22) u103 103),Z318,Z318⟩,⟨Z1336,Z5251,Z1336,Z1336⟩,⟨(R Z2212 u44 44),(R (R Z6651 u44 44) u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z507,Z4676,Z507,Z507⟩,⟨(R u93 Z1487 93),(R Z5552 u23 23),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3574⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4871 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),Z6030,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z671,(R Z4884 u8 8),Z671,Z671⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z141,Z4123,Z141,Z141⟩,⟨(R u84 Z1024 84),(R Z5092 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1994,(R (R Z6341 u16 16) u80 80),Z1994,Z1994⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z331,(R Z4350 u22 22),Z331,Z331⟩,⟨Z1345,Z5278,Z1345,Z1345⟩,⟨Z2220,(R Z6670 u64 64),Z2220,Z2220⟩,Z3319⟩,⟨⟨Z513,(R Z4738 u8 8),Z513,Z513⟩,⟨(R u93 Z1494 93),(R (R Z5561 u23 23) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7296 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z750,(R Z4929 u103 103),Z750,Z750⟩,⟨Z1854,Z6126,Z1854,Z1854⟩,⟨(R u49 Z2587 49),(R Z7698 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4159 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),Z5118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2082 u120 120),Z6414,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z402 u88 88),(R Z4403 u23 23),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1381,(R Z5431 u22 22),Z1381,Z1381⟩,⟨Z2269,(R (R Z6784 u16 16) u80 80),Z2269,Z2269⟩,Z3372⟩,⟨⟨Z544,(R Z4762 u8 8),Z544,Z544⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7409 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4972 u23 23),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u45 Z1873 45),(R Z6202 u40 40),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,(R Z7758 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z265,Z4215,Z265,Z265⟩,⟨Z1192,Z5173,Z1192,Z1192⟩,⟨(R Z2158 u44 44),Z6534,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u60 Z3067 60)⟩,⟨⟨Z466,Z4491,Z466,Z466⟩,⟨Z1412,(R Z5467 u22 22),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6857 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3436⟩,⟨⟨Z563,(R (R (R Z4805 u8 8) u22 22) u103 103),Z563,Z563⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5899,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4072,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5030 u103 103),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1960,(R (R Z6305 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u56 Z2746 56),(R (R Z7797 u40 40) u44 44),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z291,(R Z4321 u22 22),Z291,Z291⟩,⟨Z1304,(R Z5228 u23 23),Z1304,Z1304⟩,⟨Z2185,Z6586,Z2185,Z2185⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z496,Z4602,Z496,Z496⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5515 u23 23),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7026 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩,⟨⟨Z606,(R Z4832 u8 8),Z606,Z606⟩,⟨Z1762,Z5995,Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z695 u16 16),(R Z4907 u23 23),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1834,(R Z6070 u40 40),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4132 u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),(R Z5096 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1999 u40 40),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z343,(R Z4371 u23 23),Z343,Z343⟩,⟨Z1353,(R Z5286 u103 103),Z1353,Z1353⟩,⟨Z2225,Z6690,Z2225,Z2225⟩,Z3325⟩,⟨⟨Z522,(R Z4744 u8 8),Z522,Z522⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5588,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2384 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3616⟩⟩,⟨⟨⟨Z35,(R Z3984 u8 8),Z35,Z35⟩,⟨(R Z772 u80 80),(R Z4953 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1858,(R Z6142 u44 44),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R Z7733 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4171,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1131,Z5129,Z1131,Z1131⟩,⟨(R u109 Z2110 109),Z6430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999⟩,⟨⟨(R u1 Z408 1),Z4431,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,(R Z5436 u22 22),Z1392,Z1392⟩,⟨Z2275,(R (R Z6789 u16 16) u80 80),Z2275,Z2275⟩,Z3382⟩,⟨⟨Z548,(R Z4771 u8 8),Z548,Z548⟩,⟨(R u93 Z1593 93),(R Z5682 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z4982,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1920 u103 103),(R (R Z6234 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2664 84),(R Z7770 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z276,Z4227,Z276,Z276⟩,⟨(R Z1197 u88 88),(R Z5210 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u44 44),(R Z6543 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z474,Z4555,Z474,Z474⟩,⟨(R u60 Z1417 60),(R Z5476 u22 22),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2305 45),(R (R Z6868 u44 44) u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3458⟩,⟨⟨Z568,(R (R Z4813 u8 8) u23 23),Z568,Z568⟩,⟨Z1730,Z5939,Z1730,Z1730⟩,⟨(R u49 Z2492 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z969 84),(R Z5059 u23 23),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1964,(R (R Z6311 u16 16) u80 80),Z1964,Z1964⟩,⟨Z2770,(R Z7818 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z295,(R Z4330 u22 22),Z295,Z295⟩,⟨Z1323,Z5238,Z1323,Z1323⟩,⟨Z2189,(R (R Z6602 u40 40) u44 44),Z2189,Z2189⟩,(R u127 Z3244 127)⟩,⟨⟨Z500,(R Z4627 u103 103),Z500,Z500⟩,⟨(R u29 Z1473 29),(R (R Z5524 u23 23) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3506⟩,⟨⟨(R Z613 u80 80),(R Z4842 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1782,Z6007,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z4912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1846,Z6086,Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4139,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5105 u23 23),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2067,Z6362,Z2067,Z2067⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z350 u103 103),(R Z4381 u23 23),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1357,(R (R Z5418 u22 22) u23 23),Z1357,Z1357⟩,⟨Z2232,(R Z6706 u64 64),Z2232,Z2232⟩,Z3335⟩,⟨⟨Z530,(R (R Z4753 u8 8) u22 22),Z530,Z530⟩,⟨(R u93 Z1532 93),Z5592,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3992 u8 8) u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4958 u22 22) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,Z6162,Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R Z7742 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4195 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5151,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6446 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z446 65),Z4444,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5445 u22 22),Z1401,Z1401⟩,⟨Z2283,(R Z6805 u64 64),Z2283,Z2283⟩,Z3415⟩,⟨⟨Z555,(R Z4777 u8 8),Z555,Z555⟩,⟨Z1659,(R Z5790 u103 103),Z1659,Z1659⟩,⟨Z2469,(R (R Z7434 u16 16) u80 80),Z2469,Z2469⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z4993,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1945 u40 40),Z6258,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),(R Z7780 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨Z1254,(R Z5215 u22 22),Z1254,Z1254⟩,⟨Z2174,Z6558,Z2174,Z2174⟩,(R u126 Z3195 126)⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R u32 Z1425 32),(R Z5488 u22 22),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2314 109),(R Z6880 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4818 u8 8) u23 23) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1749,(R (R Z5970 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4092 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z5064,Z979,Z979⟩,⟨Z1969,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R (R Z7826 u44 44) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z299,(R Z4335 u22 22),Z299,Z299⟩,⟨Z1330,Z5248,Z1330,Z1330⟩,⟨Z2209,(R Z6630 u44 44),Z2209,Z2209⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z504,Z4655,Z504,Z504⟩,⟨(R u93 Z1484 93),(R Z5542 u23 23),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z7169 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3568⟩,⟨⟨(R Z617 u80 80),(R (R Z4868 u8 8) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1799,Z6019,Z1799,Z1799⟩,⟨(R u113 Z2521 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),(R Z4923 u23 23),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1850,Z6106,Z1850,Z1850⟩,⟨Z2575,(R Z7563 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z178,Z4151,Z178,Z178⟩,⟨Z1042,(R Z5109 u23 23),Z1042,Z1042⟩,⟨(R (R Z2077 u103 103) u120 120),Z6382,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u126 Z2978 126)⟩,⟨⟨Z386,(R Z4388 u23 23),Z386,Z386⟩,⟨Z1368,(R (R (R Z5423 u22 22) u23 23) u103 103),Z1368,Z1368⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,Z3352⟩,⟨⟨Z539,(R Z4758 u8 8),Z539,Z539⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5620,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4003 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4966 u23 23),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z6182,Z1867,Z1867⟩,⟨(R u113 Z2615 113),(R Z7749 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4203,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),Z5159,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,Z6514,Z2144,Z2144⟩,(R Z3049 u124 124)⟩,⟨⟨Z459,Z4475,Z459,Z459⟩,⟨Z1408,(R Z5449 u22 22),Z1408,Z1408⟩,⟨(R Z2292 u124 124),(R Z6841 u44 44),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3430⟩,⟨⟨Z559,(R (R Z4800 u8 8) u22 22),Z559,Z559⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R (R Z7438 u16 16) u80 80),Z2478,Z2478⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4063 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R Z5021 u103 103),Z934,Z934⟩,⟨Z1953,Z6278,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z7786 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,(R Z4317 u22 22),Z287,Z287⟩,⟨(R u93 Z1287 93),(R Z5223 u23 23),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,(R Z6570 u40 40),Z2178,Z2178⟩,(R u126 Z3199 126)⟩,⟨⟨Z489,(R Z4591 u103 103),Z489,Z489⟩,⟨(R u84 Z1441 84),(R Z5511 u23 23),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3489⟩,⟨⟨Z594,(R Z4826 u8 8),Z594,Z594⟩,⟨Z1756,Z5986,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),Z5068,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1974,(R (R Z6330 u16 16) u80 80),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7845 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4343 u22 22),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1337,Z5252,Z1337,Z1337⟩,⟨(R Z2214 u44 44),Z6654,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z508,(R Z4733 u8 8),Z508,Z508⟩,⟨(R u93 Z1489 93),(R Z5553 u23 23),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4876 u8 8) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),Z6034,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3856,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),(R Z4889 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R u49 Z2532 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4124,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1025 84),(R Z5093 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1995,(R (R Z6342 u16 16) u80 80),Z1995,Z1995⟩,Z2893⟩,⟨⟨Z332,(R Z4351 u22 22),Z332,Z332⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z2222,(R Z6671 u64 64),Z2222,Z2222⟩,Z3320⟩,⟨⟨Z517,(R Z4739 u8 8),Z517,Z517⟩,⟨(R u93 Z1496 93),(R Z5566 u23 23),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z767,Z4931,Z767,Z767⟩,⟨Z1855,Z6130,Z1855,Z1855⟩,⟨(R u49 Z2588 49),(R (R Z7705 u40 40) u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4163,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),(R Z5119 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,(R Z6418 u40 40),Z2083,Z2083⟩,(R u126 Z2991 126)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4404 u23 23),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1382,(R Z5433 u22 22),Z1382,Z1382⟩,⟨Z2270,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2270,Z2270⟩,Z3373⟩,⟨⟨Z545,(R Z4763 u8 8),Z545,Z545⟩,⟨(R u93 Z1590 93),Z5667,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4973 u23 23),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u45 Z1880 45),(R Z6206 u44 44),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7762 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4216,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1193,Z5178,Z1193,Z1193⟩,⟨(R Z2159 u44 44),(R Z6538 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z470,Z4492,Z470,Z470⟩,⟨Z1413,(R Z5468 u22 22),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z6863 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3451⟩,⟨⟨Z564,(R (R Z4806 u8 8) u22 22),Z564,Z564⟩,⟨Z1712,Z5903,Z1712,Z1712⟩,⟨(R Z2486 u80 80),(R (R Z7444 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z960 u20 20),(R Z5031 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1961,(R (R Z6306 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R Z2759 u22 22) u62 62),(R (R Z7798 u40 40) u44 44),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z292,(R Z4322 u22 22),Z292,Z292⟩,⟨Z1307,(R Z5229 u23 23),Z1307,Z1307⟩,⟨Z2186,Z6590,Z2186,Z2186⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z497,Z4603,Z497,Z497⟩,⟨(R u29 Z1469 29),(R Z5516 u23 23),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3500⟩,⟨⟨Z607,(R Z4833 u8 8),Z607,Z607⟩,⟨Z1763,(R Z5998 u40 40),Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,Z4908,Z696,Z696⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6074 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2552 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4134 u23 23),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R Z5097 u22 22),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z2000 u40 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z347,(R Z4372 u23 23),Z347,Z347⟩,⟨Z1354,(R Z5287 u103 103),Z1354,Z1354⟩,⟨Z2229,Z6694,Z2229,Z2229⟩,Z3327⟩,⟨⟨Z524,(R Z4745 u8 8),Z524,Z524⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5589,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2386 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3989 u8 8) u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R Z4954 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1859,Z6146,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7734 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4172,Z189,Z189⟩,⟨Z1139,Z5132,Z1139,Z1139⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z434 65),Z4432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5437 u22 22),Z1394,Z1394⟩,⟨Z2277,(R (R Z6790 u16 16) u80 80),Z2277,Z2277⟩,Z3385⟩,⟨⟨Z550,(R Z4772 u8 8),Z550,Z550⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5688,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z7419 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4985,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7776 u44 44),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z277,Z4231,Z277,Z277⟩,⟨(R Z1198 u88 88),(R Z5212 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z475,(R Z4559 u103 103),Z475,Z475⟩,⟨(R u32 Z1419 32),(R (R Z5481 u22 22) u103 103),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨Z573,(R (R Z4814 u8 8) u23 23),Z573,Z573⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4087,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z5060,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1965,(R (R Z6314 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u126 Z2777 126),(R Z7819 u44 44),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z296,(R Z4331 u22 22),Z296,Z296⟩,⟨Z1327,(R Z5239 u103 103),Z1327,Z1327⟩,⟨Z2203,(R Z6606 u40 40),Z2203,Z2203⟩,(R u127 Z3245 127)⟩,⟨⟨Z501,(R Z4628 u103 103),Z501,Z501⟩,⟨(R u29 Z1475 29),(R Z5525 u23 23),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R Z7127 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3563⟩,⟨⟨(R Z614 u80 80),(R Z4843 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1783,Z6010,Z1783,Z1783⟩,⟨(R u113 Z2518 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4915,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1847,Z6090,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7521 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4140,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1039 84),(R Z5106 u23 23),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2069,Z6366,Z2069,Z2069⟩,Z2946⟩,⟨⟨(R Z351 u103 103),(R Z4384 u23 23),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1358,(R (R Z5419 u22 22) u23 23),Z1358,Z1358⟩,⟨Z2235,(R Z6710 u64 64),Z2235,Z2235⟩,Z3339⟩,⟨⟨Z531,(R (R Z4754 u8 8) u23 23),Z531,Z531⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5593,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2409 109),Z7323,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3994 u8 8) u23 23),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4959 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z6166 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z7745 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4196 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5152,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z6494,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z447 65),Z4447,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R Z5446 u22 22) u103 103),Z1402,Z1402⟩,⟨Z2286,Z6807,Z2286,Z2286⟩,Z3417⟩,⟨⟨Z556,(R Z4778 u8 8),Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5791 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R Z7435 u16 16) u80 80),Z2472,Z2472⟩,Z3674⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨(R Z1946 u40 40),(R Z6262 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,(R (R Z4313 u22 22) u23 23),Z284,Z284⟩,⟨(R u29 Z1255 29),(R Z5216 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z6562,Z2175,Z2175⟩,(R u126 Z3196 126)⟩,⟨⟨Z483,Z4567,Z483,Z483⟩,⟨(R u60 (R u32 Z1426 32) 60),(R Z5489 u22 22),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R u109 Z2315 109),Z6881,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4819 u8 8) u23 23),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1751,(R (R Z5971 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,(R Z5065 u103 103),Z980,Z980⟩,⟨Z1971,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1971,Z1971⟩,⟨Z2787,(R (R Z7829 u44 44) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4336 u22 22),Z300,Z300⟩,⟨Z1333,Z5249,Z1333,Z1333⟩,⟨(R Z2210 u44 44),(R Z6638 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z505,Z4656,Z505,Z505⟩,⟨(R u93 Z1485 93),(R Z5545 u23 23),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3570⟩,⟨⟨Z618,(R Z4869 u8 8),Z618,Z618⟩,⟨Z1800,Z6022,Z1800,Z1800⟩,⟨Z2522,(R (R (R Z7469 u16 16) u44 44) u80 80),Z2522,Z2522⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4924,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1851,(R (R Z6110 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R Z7598 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4152,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),(R Z5110 u23 23),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6386,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u126 Z2979 126)⟩,⟨⟨Z392,(R (R Z4392 u23 23) u103 103),Z392,Z392⟩,⟨Z1369,(R (R Z5424 u22 22) u23 23),Z1369,Z1369⟩,⟨Z2239,Z6770,Z2239,Z2239⟩,Z3355⟩,⟨⟨Z541,(R Z4759 u8 8),Z541,Z541⟩,⟨Z1553,(R Z5626 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4967 u23 23),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1868,Z6190,Z1868,Z1868⟩,⟨(R u113 Z2616 113),(R Z7750 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z4204,Z244,Z244⟩,⟨Z1186,Z5160,Z1186,Z1186⟩,⟨Z2154,Z6518,Z2154,Z2154⟩,(R u60 Z3054 60)⟩,⟨⟨Z460,Z4479,Z460,Z460⟩,⟨Z1409,(R Z5464 u22 22),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R Z6847 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3432⟩,⟨⟨Z560,(R (R Z4801 u8 8) u22 22),Z560,Z560⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,(R (R Z7439 u16 16) u80 80),Z2482,Z2482⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4064 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5022,Z936,Z936⟩,⟨Z1954,(R (R Z6294 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2726 113),Z7787,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z288,(R Z4318 u22 22),Z288,Z288⟩,⟨(R u93 Z1292 93),(R Z5225 u23 23),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z6574 u44 44),Z2182,Z2182⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨Z1442,(R Z5512 u23 23),Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩,⟨⟨Z599,(R Z4829 u8 8),Z599,Z599⟩,⟨Z1759,Z5990,Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),(R (R Z5088 u22 22) u23 23),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1975,(R (R Z6334 u16 16) u80 80),Z1975,Z1975⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4344 u22 22),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨Z2217,Z6658,Z2217,Z2217⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z509,(R Z4734 u8 8),Z509,Z509⟩,⟨(R u93 Z1490 93),(R Z5554 u23 23),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3577⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4877 u8 8) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),Z6038,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29939 ok29939)
