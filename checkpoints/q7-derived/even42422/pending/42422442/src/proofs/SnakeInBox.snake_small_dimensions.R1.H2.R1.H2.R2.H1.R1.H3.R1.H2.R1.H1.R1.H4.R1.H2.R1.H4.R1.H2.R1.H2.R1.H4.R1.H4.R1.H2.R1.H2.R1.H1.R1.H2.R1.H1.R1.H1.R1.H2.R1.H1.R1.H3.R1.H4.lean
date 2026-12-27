import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848892573876252) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651596) (lf 12080234548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 8560181044298291658772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986667575)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 15033303136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764505) (lf 8707836070477622345764) (lf 119311441764505) (lf 119311441764505)) (lf 3490077)) (node (node (lf 47832447000599) (lf 810733702350274588) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 1062940781927301158) (lf 1548349) (lf 1548349)) (node (lf 141302345490649) (lf 1108016358136594480) (lf 141302345490649) (lf 141302345490649)) (lf 3359067)) (node (node (lf 6509813789) (lf 954849989938020382) (lf 6509813789) (lf 6509813789)) (node (lf 117661100425350) (lf 1130538760359821392) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638249700) (lf 9003056051943247773766) (lf 15638249700) (lf 15638249700)) (lf 85769423708188))) (node (node (node (lf 106501) (lf 1008900884195442732) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 8560036930209727168534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852466233)) (node (node (lf 96217938911371) (lf 98966247473176) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 1044920335231418382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 9076626837863919976486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522863)) (node (node (lf 118208171532423) (lf 85769423798300) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 130852286480432) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 9076770962947600744504) (lf 1876163) (lf 1876163)) (lf 3457393)) (node (node (lf 3557138469) (lf 864785691690139692) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877828) (lf 140754334629998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856700463) (lf 9003074071839315427408) (lf 62129856700463) (lf 62129856700463)) (lf 963877534184423468))) (node (node (node (lf 4764852231) (lf 105562780532800) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 123158187999296) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415255) (lf 1153040261929697302) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719085)) (node (node (lf 7748434236364146507923) (lf 8265096191712208519192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532537) (lf 1130494776001740822) (lf 532537) (lf 532537)) (node (lf 1810525) (lf 9076897053841562697766) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 119307280507029) (lf 774706002561171486) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292319) (lf 1130512371275055172) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 9076689904751377694788) (lf 15638241477) (lf 15638241477)) (lf 3441021)) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472298791108) (lf 1153040261258608652) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 62129722695729) (lf 1153055659521900632) (lf 62129722695729) (lf 62129722695729)) (lf 589891))) (node (node (node (lf 13624270987) (lf 14362476630) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 15033172046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401685) (lf 936838887815643172) (lf 5973401685) (lf 5973401685)) (lf 3482023)) (node (node (lf 117108525703317) (lf 7822131141761518780444) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564861) (lf 1062939682415673380) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1071971067906097200) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 85837127663780156267462668) (lf 810734801861902366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1062958374113345606) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153051260133146692) (lf 15638257863) (lf 15638257863)) (lf 1597584)) (node (node (lf 860217) (lf 954858786031042606) (lf 860217) (lf 860217)) (node (lf 62128917192783) (lf 9002839848374808018958) (lf 62128917192783) (lf 62128917192783)) (lf 8389566517) (lf 1597552)))) (node (node (node (node (lf 1138821) (lf 810734804009386014) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 117659824472116) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726246480931749908) (lf 9002947938064399990804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 135805928259766)) (node (node (lf 10537246853) (lf 711652308840333336) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957911) (lf 1130484879725854732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905638552) (lf 9076843009546522525732) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211553)) (node (node (lf 100615582834835) (lf 819740899323330588) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389140541) (lf 140754334040102) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474257) (lf 7674728341350577111096) (lf 141302345474257) (lf 141302345474257)) (lf 3375457)) (node (node (lf 4362313753) (lf 117658348077086) (lf 4362313753) (lf 4362313753)) (node (lf 4899528773) (lf 1130537661385048152) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 9076870049835984470086) (lf 16040960235) (lf 16040960235)) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 95667175931950) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 1008911876090298432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 8560172038198548529174) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338057388088)) (node (node (lf 783713206245908618) (lf 7896071238244798824472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772813337) (lf 738675560972320788) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 9076689888258703278118) (lf 2056413) (lf 2056413)) (lf 3506485)) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091037) (lf 17181925424) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 9076843020541638803512) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 810742502000967812) (lf 9298023798844391161900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027415749) (lf 7305649320498383061004) (lf 14027415749) (lf 14027415749)) (node (lf 131407344877742) (lf 1153052360450097232) (lf 131407344877742) (lf 131407344877742)) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 105562780860480) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 639048) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 9076870023447705403414) (lf 135804653068487) (lf 135804653068487)) (lf 9335178535360133824700)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 1044920335768289302) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 140749836845104) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 118757524684948) (lf 9297933719155262193694) (lf 118757524684948) (lf 118757524684948)) (node (lf 141300197744825) (lf 1044942876092203076) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 8707800059272789360708) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 7046750245) (lf 98967723868206) (lf 7046750245) (lf 7046750245)) (node (lf 1062970471896088716) (lf 1153049057351761932) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577312605488510795824) (lf 1153051262549065832) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13087146062))) (node (node (node (lf 1206980094170578948) (lf 1179760) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 1098968476816900132) (lf 53332287348761) (lf 53332287348761)) (lf 3227913)) (node (node (lf 99516339626117) (lf 6641602571436743295004) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1107975676541976612) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1071975465952673840) (lf 6510338079) (lf 6510338079)) (lf 3244369)) (node (node (lf 990895282651873420) (lf 864777994706092062) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1130537660177088582) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8560226107782356140102) (lf 16040911015) (lf 16040911015)) (lf 83567716098072)) (node (node (lf 11611234443) (lf 1008901981559586862) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078771784) (lf 8781623034677966864398) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 139104664576181) (lf 711652313672171544)))) (node (node (node (node (lf 1138823) (lf 954849992085504030) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 138550545711156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 1153040261795479572) (lf 117112149942421) (lf 117112149942421)) (lf 7986913385)) (node (node (lf 43433863667727) (lf 8264916047727113371672) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 882790748511567884) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 828753594659766310) (lf 761939) (lf 761939)) (lf 3326247)) (node (node (lf 118208171548823) (lf 864776895597117468) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 108862053597232) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 1153030368606601272) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490145)) (node (node (lf 1297071879068287000) (lf 10604118046) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7047028807) (lf 1071984265065775208) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 8707836094666878156880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954849988058832926))) (node (node (node (lf 13221601413) (lf 98965710815284) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 1135012667535769664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 8560181045397803286550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2056435)) (node (node (lf 114358941237388) (lf 954846689523990552) (lf 114358941237388) (lf 114358941237388)) (node (lf 466999) (lf 1130512368053829652) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 1153040263003439142) (lf 2056415) (lf 2056415)) (lf 3424567)) (node (node (lf 1253401) (lf 1008892085954936860) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 936849887965347896) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1153055657374416952) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 1008900880974069804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713357) (lf 972854491231944716) (lf 13624713357) (lf 13624713357)) (node (lf 131407344877742) (lf 8781695132953935151192) (lf 131407344877742) (lf 131407344877742)) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 9664593992) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 14227767368) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 7969741127546529169444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304157438144)) (node (node (lf 86321931657363) (lf 1134990677303492632) (lf 86321931657363) (lf 86321931657363)) (node (lf 864792845495992472) (lf 90170355744804) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843421) (lf 972886377069330480) (lf 1843421) (lf 1843421)) (lf 3162439)) (node (node (lf 253979) (lf 8264925058224903012382) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 1130537660042870852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8707836088069808390212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9664266307)) (node (node (lf 466983) (lf 7822284274044454305838) (lf 466983) (lf 466983)) (node (lf 61028197523471) (lf 8560027918612425900046) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 1153055660595642472) (lf 16577896691) (lf 16577896691)) (lf 14227767363))) (node (node (node (lf 86321394720907) (lf 6641530511643681980440) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 1135023662652325972) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 1153022670682914852) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 7084333436405832597532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 1130511269750145062) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1071984262045827120) (lf 15101321431) (lf 15101321431)) (lf 3473749)) (node (node (lf 86441664369572064459407374) (lf 864777997390446622) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14295801989) (lf 140754334302278) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 1153035867104346182) (lf 1908841) (lf 1908841)) (lf 13087473688)) (node (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 8781695092272004923406) (lf 14430150867) (lf 14430150867)) (lf 139104664330421) (lf 83572547977240)))) (node (node (node (node (lf 1597579) (lf 783720902826508332) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 12214403126) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 9003074038853966594068) (lf 134704470204565) (lf 134704470204565)) (lf 7986815033)) (node (node (lf 96216999387275) (lf 95667712540696) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925158) (lf 738675560569667598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1071947978161651750) (lf 778267) (lf 778267)) (lf 3359023)) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 138003205521456) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 9076734934150581715000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 1368227) (lf 8264952087519248678956) (lf 1368227) (lf 1368227)) (node (lf 7047028805) (lf 1108013062084804712) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 9003056057440805912656) (lf 16980484325) (lf 16980484325)) (lf 10603749406))) (node (node (node (lf 882795696851353733) (lf 12080775220) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4362477615) (lf 116561118134336) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748119) (lf 9076734915458884042774) (lf 119311441748119) (lf 119311441748119)) (lf 14020088513050675347516)) (node (node (lf 10134659219) (lf 10201137176) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1098963531162615828) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 9076843010646034153510) (lf 1728667) (lf 1728667)) (lf 3473723)) (node (node (lf 204821) (lf 138548935098396) (lf 204821) (lf 204821)) (node (lf 12953575607) (lf 1130531062167699512) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 8560181070686570725444) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513037) (lf 9002902897670079692812) (lf 15906513037) (lf 15906513037)) (node (lf 62129856913489) (lf 8781713147352444665944) (lf 62129856913489) (lf 62129856913489)) (lf 954868679756505152))) (node (node (node (lf 80396297311661228071944203) (lf 1179726) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308920467) (lf 917576) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 9076545771971115532324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 117108525670547) (lf 6420178592157042720796) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 891802896575283236) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 140750776483888) (lf 16980353237) (lf 16980353237)) (lf 3375433)) (node (node (lf 1269907) (lf 810734799580200990) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 936857584546742342) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 8781695121958818873412) (lf 7986798663) (lf 7986798663)) (lf 123154966773795)) (node (node (lf 466981) (lf 105564793733166) (lf 466981) (lf 466981)) (node (lf 100949364644899552838074382) (lf 1044913185855242254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 1153055660998295662) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135030259721961539))) (node (node (node (lf 10537246859) (lf 7895909108658213191704) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 9002902910864219226148) (lf 6510288969) (lf 6510288969)) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 810733699665920028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 1130517866820010022) (lf 1400987) (lf 1400987)) (node (lf 6510321753) (lf 1071986461069115440) (lf 6510321753) (lf 6510321753)) (lf 3408215)) (node (node (lf 999903581552459918) (lf 10603790366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217785703672605851654) (lf 1130533262801600592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860233) (lf 9076770970644182138950) (lf 860233) (lf 860233)) (lf 85767142006812)) (node (node (lf 59926672416781) (lf 9298023803242437673012) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929188018558074372242) (lf 6789140490831622602772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1135041812513849524) (lf 10201727000))))) (node (node (node (node (node (lf 155653) (lf 1008892088102420508) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 8265096207105371308084) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 8707754996888236507156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805995245751)) (node (node (lf 10537279629) (lf 6346391613663047041048) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 1153040262869221412) (lf 123709622509721) (lf 123709622509721)) (lf 3522845)) (node (node (lf 47830836371463) (lf 9297969746852769595420) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575925) (lf 1071947981182058534) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 140753461166128) (lf 141302345490641) (lf 141302345490641)) (lf 3391835)) (node (node (lf 4362330137) (lf 9298113863140357341214) (lf 4362330137) (lf 4362330137)) (node (lf 126457193447558) (lf 1044953871208480856) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908966) (lf 9076843028238220197958) (lf 1908966) (lf 1908966)) (lf 107212853608476))) (node (node (node (lf 172037) (lf 94567664582700) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 123157516910646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 1107967979624464406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7047159865)) (node (node (lf 96217938911367) (lf 100065759117336) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515577) (lf 1071941932995690510) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 7969876236634862157862) (lf 1827037) (lf 1827037)) (lf 3375413)) (node (node (lf 118209782210711) (lf 10469621788) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 138004682096688) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1153040264211398712) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 29140078338053) (lf 7822284272944942678060) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 1130538762775740532) (lf 1663051) (lf 1663051)) (node (lf 61030076637231) (lf 1153051260938453072) (lf 61030076637231) (lf 61030076637231)) (lf 11543273516))) (node (node (node (lf 4764917767) (lf 105562780581952) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 1135012667536048192) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116164807) (lf 8781695096670051434518) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 954846691403137048) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 85222217875478) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 1153055656166457382) (lf 6510321749) (lf 6510321749)) (lf 3473729)) (node (node (lf 119309428007063) (lf 7822194193255813709854) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 936856485035114564) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1153030369411907652) (lf 15638241445) (lf 15638241445)) (lf 3473789)) (node (node (lf 8486322024707295297670) (lf 11543642156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990906280788394124) (lf 8707908114877520871436) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129722499121) (lf 1153056759033544792) (lf 62129722499121) (lf 62129722499121)) (lf 1597512))) (node (node (node (lf 13624500363) (lf 123154966904928) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 917582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 972867685371478052) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 99516071190661) (lf 8264852999531353325596) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 1071946881670430756) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 140751447654448) (lf 1826911) (lf 1826911)) (lf 3490127)) (node (node (lf 846763051944411276) (lf 9297969747952281223198) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 1130533262130511942) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1153052359644790852) (lf 15638257831) (lf 15638257831)) (lf 878287699444989976)) (node (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9076626824669780443150) (lf 62128917192777) (lf 62128917192777)) (lf 7852433461) (lf 16912449603)))) (node (node (node (node (lf 1204357) (lf 864777999537930270) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 9298167918430513791028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400518164) (lf 8560262109091584475156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 135805928128694)) (node (node (lf 11611119757) (lf 8264852997332330070040) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669491) (lf 738675560435449868) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311374647448) (lf 1153049058962374692) (lf 119311374647448) (lf 119311374647448)) (lf 3244321)) (node (node (lf 118207768879251) (lf 9297978754052024352796) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 101165472088112) (lf 4094074925) (lf 4094074925)) (node (lf 141302345441489) (lf 8560172056890246201400) (lf 141302345441489) (lf 141302345441489)) (lf 3408225)) (node (node (lf 6509797401) (lf 1008893185466564638) (lf 6509797401) (lf 6509797401)) (node (lf 57729796874311) (lf 1130538760896692312) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 1153052359779008582) (lf 15906726091) (lf 15906726091)) (lf 810734798842003486))) (node (node (node (lf 4630683653) (lf 1008901983707070510) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 12885491776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 9002893895968383074326) (lf 65426915254295) (lf 65426915254295)) (lf 1693417238545760312)) (node (node (lf 783713206245908614) (lf 8265006119719660945432) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 1130494775867523092) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 8560226090190170095654) (lf 1810587) (lf 1810587)) (lf 3522869)) (node (node (lf 7896026205551489900690) (lf 8265105201110486532124) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564735) (lf 1130511270958104632) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1153049060304551992) (lf 1892515) (lf 1892515)) (lf 3375481)) (node (node (lf 1026919682631049378) (lf 105564659515436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15906513099) (lf 7969732107153134878732) (lf 15906513099) (lf 15906513099)) (node (lf 131407344877742) (lf 9076897076931306881104) (lf 131407344877742) (lf 131407344877742)) (lf 864790088998453300))) (node (node (node (lf 13355835527) (lf 12886081600) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 1008922871206674504) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 9076897045045469675542) (lf 122609976533143) (lf 122609976533143)) (lf 141304224555201)) (node (node (lf 46732801187861) (lf 1008889886931681304) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719513) (lf 140747891458070) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 891820483057057840) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 118759605084310) (lf 94568603549726) (lf 118759605084310) (lf 118759605084310)) (node (lf 141300197728441) (lf 1130531062973005892) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 9076734940747651481668) (lf 16443547845) (lf 16443547845)) (lf 107212585435160)) (node (node (lf 3825606695) (lf 819750794525327406) (lf 3825606695) (lf 3825606695)) (node (lf 1062970472298741900) (lf 1153052355886694412) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13577312605488242360368) (lf 9076870068527682142312) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 639043))) (node (node (node (lf 1206988890263601156) (lf 16912613500) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702322573461) (lf 1008922872280514644) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 140748494602276) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 117108525670533) (lf 8264916049926136627228) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 140754334023716) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 1108004263508508720) (lf 6376054863) (lf 6376054863)) (lf 3375445)) (node (node (lf 8117414155484147122316) (lf 864777995108745246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 1107994368239648838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 8707800060372300988486) (lf 16577781959) (lf 16577781959)) (lf 107212584845336)) (node (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 9002983963562884136974) (lf 15101206673) (lf 15101206673)) (lf 134706483601589) (lf 774702708455473176)))) (node (node (node (node (lf 1204359) (lf 1008893187614048286) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 864791188845625398) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 8707908119275567382548) (lf 134704738771141) (lf 134704738771141)) (lf 7986913369)) (node (node (lf 9961448981879698046982) (lf 774702706307989528) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 1044920335097200652) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 936839987327270950) (lf 761931) (lf 761931)) (lf 3391789)) (node (node (lf 100615582834823) (lf 8265006121918684200988) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 138001997414448) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 8560226100085774745656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795)) (node (node (lf 1297089473536049176) (lf 138549069316126) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 57729796874309) (lf 1130534363923857512) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8781623070961850581072) (lf 1941613) (lf 1941613)) (lf 1008893184392585246))) (node (node (node (lf 11074183301) (lf 954862086713409588) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 12885540928) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 9076689879462610255894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056427)) (node (node (lf 114358941237388) (lf 963853888912949272) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825655833) (lf 936833944576983060) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 8707908129171172032550) (lf 1826971) (lf 1826971)) (lf 3522871)) (node (node (lf 1677910037) (lf 123155772080156) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 1130517868027969592) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1153056756886061112) (lf 1990851) (lf 1990851)) (lf 3506553)) (node (node (lf 3691372583) (lf 94565516820524) (lf 3691372583) (lf 3691372583)) (node (lf 14832771269) (lf 1044912086343614476) (lf 14832771269) (lf 14832771269)) (node (lf 62129856946281) (lf 9003056061838852423768) (lf 62129856946281) (lf 62129856946281)) (lf 12214362166))) (node (node (node (lf 598041) (lf 1179720) (lf 598041) (lf 598041)) (node (lf 16308936883) (lf 14362001480) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 8560036937906308562980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304157438144)) (node (node (lf 99516071190675) (lf 10201464856) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717040857240) (lf 137999715532836) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980386013) (lf 1044943972181000240) (lf 16980386013) (lf 16980386013)) (lf 3211591)) (node (node (lf 221195) (lf 9297942726354516951070) (lf 221195) (lf 221195)) (node (lf 140750441922748) (lf 1130538759554515012) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 8781623064364780814404) (lf 1892455) (lf 1892455)) (lf 13087408200)) (node (node (lf 860199) (lf 7896071250339426730030) (lf 860199) (lf 860199)) (node (lf 100949364644900102929465414) (lf 747675606690611214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 1153056760107286632) (lf 16443662547) (lf 16443662547)) (lf 14228676692))) (node (node (node (lf 95117487743115) (lf 7084252369413516525592) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 14227996756) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 7305793448880598712356) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 7895990175650529263644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466539) (lf 891803996086911014) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1099005860212703280) (lf 15101321375) (lf 15101321375)) (lf 3490133)) (node (node (lf 855771350710796430) (lf 9298023791147809767454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 1130522267685158992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161865) (lf 8560262136579375169606) (lf 7584161865) (lf 7584161865)) (lf 878288799225069596)) (node (node (lf 1417261) (lf 864790089736650804) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1153049057485979662) (lf 14295916691) (lf 14295916691)) (lf 134705544077493) (lf 83572548026392)))) (node (node (node (node (lf 1597587) (lf 819749699845537836) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 12214452278) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406084) (lf 1153052356423565332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986683961)) (node (node (lf 87420906365063) (lf 7084360455804573614104) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925142) (lf 747682759824424974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1098969576328527910) (lf 680011) (lf 680011)) (lf 3408175)) (node (node (lf 118208171532435) (lf 954848888547246108) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 127553751547952) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 8560262128882793775160) (lf 1892581) (lf 1892581)) (lf 3375473)) (node (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 5973352521) (lf 1130538761970434152) (lf 5973352521) (lf 5973352521)) (node (lf 16980484269) (lf 9076843033735778336848) (lf 16980484269) (lf 16980484269)) (lf 13087522846))) (node (node (node (lf 188423) (lf 864791193677463606) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 963875880890449984) (lf 7583703087) (lf 7583703087)) (node (lf 122610110881991) (lf 1153035863883120662) (lf 122610110881991) (lf 122610110881991)) (lf 14020088513050675216444)) (node (node (lf 12013707411) (lf 83570400542744) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1130537656821645332) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 1153049059096592422) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 3825410069) (lf 6420241643651337650206) (lf 3825410069) (lf 3825410069)) (node (lf 12953575599) (lf 1130537659237564472) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 8707755023276515573828) (lf 7852564549) (lf 7852564549)) (lf 3375485)) (node (node (lf 819750800901554310) (lf 8265105209906579554348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906611397) (lf 1153030365653811212) (lf 15906611397) (lf 15906611397)) (node (lf 62129856913457) (lf 9076870059731589120088) (lf 62129856913457) (lf 62129856913457)) (lf 1135012667535679552))) (node (node (node (lf 9597722763) (lf 1008922874427998292) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 16912449608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1153012775078117412) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 117110136283283) (lf 6641539521041959993372) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 1130512369127571492) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 972891874627551280) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 1269899) (lf 7822230222052832739358) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1130517868967493702) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9003056050843736145988) (lf 6912794663) (lf 6912794663)) (lf 9664593987)) (node (node (lf 860197) (lf 11677532206) (lf 860197) (lf 860197)) (node (lf 1712209) (lf 1071934784022118414) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1153056760509939822) (lf 2007157) (lf 2007157)) (lf 15033172035))) (node (node (node (lf 86321394720901) (lf 8264843990133075312664) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759956) (lf 14362214486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 1153030367264423972) (lf 6510288921) (lf 6510288921)) (lf 3277077)) (node (node (lf 7822230220957885309060) (lf 810733700068573212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 1130522264866586662) (lf 2056363) (lf 2056363)) (node (lf 6510321745) (lf 1108015258624950320) (lf 6510321745) (lf 6510321745)) (lf 3473751)) (node (node (lf 8191210140077751713934) (lf 954849988058923038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 1071971070926241872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638249700) (lf 1153040265150922822) (lf 15638249700) (lf 15638249700)) (lf 107212853329948)) (node (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1044916484390125588) (lf 1744981) (lf 1744981)) (lf 1103514964915290292) (lf 711654512695427100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10470162460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 8560226080294565445652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805189939383)) (node (node (lf 11611021453) (lf 6641539518842936737816) (lf 11611021453) (lf 11611021453)) (node (lf 93696104703966975552176150) (lf 16912449648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622493337) (lf 8781695104366632828964) (lf 123709622493337) (lf 123709622493337)) (lf 3359007)) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1130534359494672422) (lf 4362575917) (lf 4362575917)) (node (lf 123709890961617) (lf 140753863868464) (lf 123709890961617) (lf 123709890961617)) (lf 3440987)) (node (node (lf 6509813785) (lf 116558836432926) (lf 6509813785) (lf 6509813785)) (node (lf 1035945575395639430) (lf 1130531064315183192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908964) (lf 1153049061244076102) (lf 1908964) (lf 1908964)) (lf 1134992876326379548))) (node (node (node (lf 303109) (lf 11543904300) (lf 303109) (lf 303109)) (node (lf 96218744414351) (lf 12214730806) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834291348) (lf 9076626829067826954262) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1693418338862825528)) (node (node (lf 711647915559436422) (lf 864774696171208728) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953558581) (lf 1130534357884059662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 8560172046994641551398) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 118209782145159) (lf 7896161312436369653788) (lf 118209782145159) (lf 118209782145159)) (node (lf 12684992669) (lf 138005084799024) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 8781695115361749106744) (lf 1925351) (lf 1925351)) (lf 3506545)) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925323) (lf 140754334679156) (lf 1925323) (lf 1925323)) (node (lf 61029808201775) (lf 9003083079038570184784) (lf 61029808201775) (lf 61029808201775)) (lf 13087637548))) (node (node (node (lf 4765048839) (lf 954868683783176256) (lf 4765048839) (lf 4765048839)) (node (lf 7583834161) (lf 12885819456) (lf 7583834161) (lf 7583834161)) (node (lf 118211661586583) (lf 9076843001849941131286) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345000124)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 466969) (lf 891797948437413910) (lf 466969) (lf 466969)) (node (lf 8389402717) (lf 1044936275599491120) (lf 8389402717) (lf 8389402717)) (lf 3506497)) (node (node (lf 119309428007061) (lf 8264916051025648255006) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 972885282054144068) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 7969930296323065118788) (lf 16443613413) (lf 16443613413)) (lf 3506557)) (node (node (lf 3288653861) (lf 138550008840236) (lf 3288653861) (lf 3288653861)) (node (lf 1062963874826322060) (lf 8781695091172493295628) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129454063665) (lf 8781713156148537688168) (lf 62129454063665) (lf 62129454063665)) (lf 117653516173379))) (node (node (node (lf 7453250302387237781643) (lf 1135030261064368224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 16912449614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 1044925280483147812) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 117108257235077) (lf 711654510547943452) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 1130534359360454692) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1044953867785797680) (lf 6510338135) (lf 6510338135)) (lf 3539279)) (node (node (lf 990878240020267148) (lf 98966650126366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 1130534361642156102) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1153055658179723332) (lf 16577847527) (lf 16577847527)) (lf 878288798956634136)) (node (node (lf 3154485291) (lf 8265105211006091182126) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791076936) (lf 7969876223440722624526) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 68727329169461) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 86871082860574) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 123157382692916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 8781623037976501747732) (lf 119311307530437) (lf 119311307530437)) (lf 1112522164304265398)) (node (node (lf 6346382602072256233604) (lf 711652311524687896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505339063) (lf 747682759690207244) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 9076861023945032040484) (lf 123159866687640) (lf 123159866687640)) (lf 3162407)) (node (node (lf 87421443301511) (lf 100066027552796) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 138001057775664) (lf 4094074909) (lf 4094074909)) (node (lf 9445746397716005191888) (lf 9002902921859335503928) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440993)) (node (node (lf 6510092317) (lf 123155906297886) (lf 6510092317) (lf 6510092317)) (node (lf 5436416071) (lf 1062977065811017832) (lf 5436416071) (lf 5436416071)) (node (lf 15906726059) (lf 9076897071433748742214) (lf 15906726059) (lf 15906726059)) (lf 878307491057238046))) (node (node (node (lf 10000375941) (lf 95667176210478) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 954868679756595264) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 1153029266813255702) (lf 65426780905495) (lf 65426780905495)) (lf 1024123)) (node (node (lf 783713206178758790) (lf 864774698855563288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 85222083657748) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 8560262118987189125158) (lf 1827027) (lf 1827027)) (lf 3359031)) (node (node (lf 7896026202252887867526) (lf 963856089681149980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592311) (lf 891813891691561016) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9076870042139403075640) (lf 1990891) (lf 1990891)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 94565516771372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027415693) (lf 8560036924712169029644) (lf 14027415693) (lf 14027415693)) (node (lf 16040935598) (lf 1153055658985029712) (lf 16040935598) (lf 16040935598)) (lf 1008905279020490804))) (node (node (node (lf 11208417415) (lf 9664315464) (lf 11208417415) (lf 11208417415)) (node (lf 7717953587) (lf 116555749425224) (lf 7717953587) (lf 7717953587)) (node (lf 135804116066455) (lf 747687701318516772) (lf 135804116066455) (lf 135804116066455)) (lf 17249042656)) (node (node (lf 83418980840616371656237074) (lf 9298167903037351002136) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115288703129) (lf 747687708499165220) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 972885277557686320) (lf 8389369885) (lf 8389369885)) (lf 3195205)) (node (node (lf 118759605084308) (lf 7084333437505344225310) (lf 118759605084308) (lf 118759605084308)) (node (lf 106115624304824) (lf 1062957274601717828) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 1153035866970128452) (lf 16443547813) (lf 16443547813)) (lf 85771571191836)) (node (node (lf 401447) (lf 7896026214343152943150) (lf 401447) (lf 401447)) (node (lf 61028331806791) (lf 6125057700878335901710) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312604388730732592) (lf 1153052362060709992) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1597518))) (node (node (node (lf 1206988891270258698) (lf 5829873772398985314328) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103916265447589) (lf 9298167936022699835476) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 8560118002699601379364) (lf 48934106505241) (lf 48934106505241)) (lf 3391755)) (node (node (lf 117110136348821) (lf 774704905331245084) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 91269867372582) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 140751984590896) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 1302559) (lf 7822284265248361283614) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1130538759688732742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 8781587036667273412678) (lf 16577781927) (lf 16577781927)) (lf 1008913529116033048)) (node (node (lf 11745452171) (lf 11677859886) (lf 11745452171) (lf 11745452171)) (node (lf 15034097808) (lf 9076770939857856561166) (lf 15034097808) (lf 15034097808)) (lf 139104664461525) (lf 783709907710230552)))) (node (node (node (node (lf 1597575) (lf 1134993977180651550) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 864791189248278582) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307415701) (lf 8781695095570539806740) (lf 119311307415701) (lf 119311307415701)) (lf 7986913337)) (node (node (lf 9961593105863866925062) (lf 94568200896536) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135801968320663) (lf 1130531059214909452) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 972868784883105830) (lf 761883) (lf 761883)) (lf 3457325)) (node (node (lf 118207768879239) (lf 864776897878818844) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107741) (lf 114359611818032) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909264) (lf 8781587028970692018232) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162467)) (node (node (lf 319523) (lf 8264925065921484406828) (lf 319523) (lf 319523)) (node (lf 5436416069) (lf 1099005862830047336) (lf 5436416069) (lf 5436416069)) (node (lf 68726792478765) (lf 8707908152260916215888) (lf 68726792478765) (lf 68726792478765)) (lf 1008913529518686238))) (node (node (node (lf 13221666949) (lf 1008905282241953844) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 954868681635692608) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 1153030366324899862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2072701)) (node (node (lf 13959831694) (lf 1008889885857742872) (lf 13959831694) (lf 13959831694)) (node (lf 4362543157) (lf 1130522263658627092) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 8781695105466144456742) (lf 1728715) (lf 1728715)) (lf 3359035)) (node (node (lf 1677910037) (lf 1134992876326748188) (lf 1677910037) (lf 1677910037)) (node (lf 4228309023) (lf 1130522266074546232) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 7674737355146901635140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539321)) (node (node (lf 88859811120685952352403462) (lf 11543363628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513093) (lf 1098955282677366796) (lf 15906513093) (lf 15906513093)) (node (lf 62129856946257) (lf 9076843038133824847960) (lf 62129856946257) (lf 62129856946257)) (lf 13087719478))) (node (node (node (lf 1188989885655072772) (lf 123154966773838) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 12282388627) (lf 123152819290184) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 8781397866791225835556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248813248)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532897432) (lf 828752501791981604) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101304989) (lf 1062958370958917680) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 140750642962500) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 1153040265016705092) (lf 7047274567) (lf 7047274567)) (lf 116557896908867)) (node (node (lf 401445) (lf 8265006131814288850990) (lf 401445) (lf 401445)) (node (lf 100948774286038799349235726) (lf 8560036925811680657422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 1153052362329145452) (lf 16443662515) (lf 16443662515)) (lf 14362001475))) (node (node (node (lf 9731940491) (lf 702645109585575960) (lf 9731940491) (lf 9731940491)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 8560172045895129923620) (lf 5973385289) (lf 5973385289)) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 8264925057125391384604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466523) (lf 1130512369261789222) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1108013059601662000) (lf 14967038111) (lf 14967038111)) (lf 3539285)) (node (node (lf 999886538786652302) (lf 105563719991326) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 1130531063778312272) (lf 1630279) (lf 1630279)) (node (lf 925801) (lf 8707836089169320017990) (lf 925801) (lf 925801)) (lf 878307490923020316)) (node (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 9003083042754686468110) (lf 16309215443) (lf 16309215443)) (lf 1135041812513980628) (lf 954846693550620696)))) (node (node (node (node (lf 7158066364012550996100) (lf 864785696119324716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117540287063797563540) (lf 1153055654958497812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852597337)) (node (node (lf 96216999387271) (lf 810731500642664472) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076626847213796245654) (lf 85221681004558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 140748628820006) (lf 1007691) (lf 1007691)) (lf 3457327)) (node (node (lf 118209782145171) (lf 85769423749148) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 138004279394352) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 8781623057767711047736) (lf 1925349) (lf 1925349)) (lf 3408241)) (node (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 7047094345) (lf 140754334580840) (lf 7047094345) (lf 7047094345)) (node (lf 1135037413930598572) (lf 1153049061915164752) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 783720904101576748))) (node (node (node (lf 319495) (lf 1008906381753581622) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 117660629778496) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 8560262110191096102934) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050138345532)) (node (node (lf 14161191059) (lf 10201186328) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 140754333892628) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 9076861025044543668262) (lf 1663131) (lf 1663131)) (lf 3375425)) (node (node (lf 466969) (lf 6641602572536254922782) (lf 466969) (lf 466969)) (node (lf 12953575583) (lf 140754334187576) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 8781541999571487998020) (lf 15906709733) (lf 15906709733)) (lf 3391869)) (node (node (lf 1035927981531652258) (lf 117659287601196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832672909) (lf 8707800028486463782924) (lf 14832672909) (lf 14832672909)) (node (lf 62129856716849) (lf 1153052360986968152) (lf 62129856716849) (lf 62129856716849)) (lf 12885450816))) (node (node (node (lf 11476770955) (lf 1135023663994601556) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 14227767374) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 828752495148138532) (lf 53332287348821) (lf 53332287348821)) (lf 3416479)) (node (node (lf 86321931657349) (lf 7084261378811794538524) (lf 86321931657349) (lf 86321931657349)) (node (lf 417835) (lf 1044925283906158628) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 1044949469739221040) (lf 2072797) (lf 2072797)) (lf 3457353)) (node (node (lf 1286173) (lf 7896017198347805163550) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1044943975603830854) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 9076843027138708570180) (lf 16040927463) (lf 16040927463)) (lf 138548129792067)) (node (node (lf 466993) (lf 963865983540903982) (lf 466993) (lf 466993)) (node (lf 53331750412361) (lf 7969822180245194080270) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 1153056760912593012) (lf 8389566579) (lf 8389566579)) (lf 15033983072))) (node (node (node (lf 95117487743109) (lf 702645112269930520) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 138552827412566) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 8560226089090658467876) (lf 5973286937) (lf 5973286937)) (lf 3391773)) (node (node (lf 1237015) (lf 7896017197248293535772) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 1044926383417786406) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 140753326932016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490135)) (node (node (lf 2080612377) (lf 1134993975838097438) (lf 2080612377) (lf 2080612377)) (node (lf 127008023044231) (lf 1130537660848177232) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638249700) (lf 8707908146763358076998) (lf 15638249700) (lf 15638249700)) (lf 954848888547205148)) (node (node (lf 90671650296583557193433100) (lf 954862082686779444) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327403610181) (lf 1098959680723877908) (lf 64327403610181) (lf 64327403610181)) (lf 1135041811574325428) (lf 864776900026302492))))) (node (node (node (node (node (lf 1106053) (lf 783713206245113886) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 8265105214304626065460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974708232082422267924) (lf 8707800032884510294036) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 135805928259798)) (node (node (lf 95118293049477) (lf 7084261376612771282968) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 698136016963354636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 9003056033251550101540) (lf 123159866687700) (lf 123159866687700)) (lf 3440927)) (node (node (lf 87421443301523) (lf 819740898920677404) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575901) (lf 1130537658029604902) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 140753998102576) (lf 141302345474265) (lf 141302345474265)) (lf 3318163)) (node (node (lf 6510092319) (lf 8265105202209998159902) (lf 6510092319) (lf 6510092319)) (node (lf 57729259987013) (lf 1130534362850115672) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1153051260267364422) (lf 7449976939) (lf 7449976939)) (lf 10469531676))) (node (node (node (lf 565253) (lf 864786795630952494) (lf 565253) (lf 565253)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 7674728322658879438870) (lf 1761367) (lf 1761367)) (lf 1693418338862694456)) (node (node (lf 783705509597364358) (lf 864774696573861912) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655861) (lf 698140415546802196) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 8560181054193896308774) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 6715326495144419672198) (lf 9298113862040845713436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091053) (lf 138005219033136) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 9003056044246666379320) (lf 1990887) (lf 1990887)) (lf 3539313)) (node (node (lf 99517413499013) (lf 864785693971841068) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663115) (lf 140754334695542) (lf 1663115) (lf 1663115)) (node (lf 16040935654) (lf 9076870055333542608976) (lf 16040935654) (lf 16040935654)) (lf 11677491246))) (node (node (node (lf 10134610055) (lf 1008911879311720512) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 138551351017536) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 1153049058022850582) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513899808129212)) (node (node (lf 46731190542357) (lf 963853890657894424) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 936833944711200790) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 1098979471933243440) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 101165338640532) (lf 774706004842872862) (lf 101165338640532) (lf 101165338640532)) (node (lf 11806208975238779568176) (lf 1130522266879852612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 8560226106682844512324) (lf 15906676933) (lf 15906676933)) (lf 3539325)) (node (node (lf 319525) (lf 8264952088618760306734) (lf 319525) (lf 319525)) (node (lf 1062970472298791052) (lf 9003056020057410568204) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13577312605488510992432) (lf 9076861061328427384936) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 123151745400899))) (node (node (node (lf 1155085) (lf 15033565280) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 963886876006727764) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288983) (lf 1071946878650023972) (lf 6510288983) (lf 6510288983)) (lf 3178761)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548443) (lf 1107975678689460260) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 1062968266563715120) (lf 6510338127) (lf 6510338127)) (lf 3178833)) (node (node (lf 990895282651873428) (lf 100066161770526) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 1098987171132375110) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 7969930297422576746566) (lf 16040911047) (lf 16040911047)) (lf 878307490654584856)) (node (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 1513271052884099144) (lf 8560262105793049591822) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139104664576213) (lf 702645114417414168)))) (node (node (node (node (lf 1597573) (lf 86871082909726) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 12080513076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 9002983966861419020308) (lf 134704738771155) (lf 134704738771155)) (lf 135805122822326)) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 85221546786828) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866671256) (lf 1153055656032239652) (lf 123159866671256) (lf 123159866671256)) (lf 3211559)) (node (node (lf 100615985504407) (lf 864776895194464284) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 107762541953072) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714764496) (lf 9076689898154307928120) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473761)) (node (node (lf 6510092313) (lf 1134993975838375966) (lf 6510092313) (lf 6510092313)) (node (lf 5973286983) (lf 1130533264412213352) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 8560262142076933308496) (lf 15772246187) (lf 15772246187)) (lf 86866250981406))) (node (node (node (lf 11074117765) (lf 11678122030) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 105560633098304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 7674737329858134196246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 9731948684) (lf 105563317338136) (lf 9731948684) (lf 9731948684)) (node (lf 4362543159) (lf 891797948303196180) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 8707836071577133973542) (lf 1827019) (lf 1827019)) (lf 3408183)) (node (node (lf 7896026205551489900678) (lf 117658213859356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592303) (lf 1130512370469748792) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 9076897063737167347768) (lf 1925315) (lf 1925315)) (lf 3424633)) (node (node (lf 1026919682161262724) (lf 11543314476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906463941) (lf 891789696731316236) (lf 15906463941) (lf 15906463941)) (node (lf 16040902830) (lf 8707908156658962727000) (lf 16040902830) (lf 16040902830)) (lf 12080144436))) (node (node (node (lf 13355901063) (lf 123154966773832) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 1135023662652096584) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 6789149506826970382372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249042624)) (node (node (lf 83418980840616371656237060) (lf 123155503644696) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532897460) (lf 1130494776941264932) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305045) (lf 1044942872669356080) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 237595) (lf 7822203200455068467230) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 1130533261996294212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 8560262135479863541828) (lf 15369543845) (lf 15369543845)) (lf 107212988088350)) (node (node (lf 7046832167) (lf 100067235512366) (lf 7046832167) (lf 7046832167)) (node (lf 44535523106831) (lf 738668407435853838) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 9076897090125446414440) (lf 7986913395) (lf 7986913395)) (lf 1008922871206674499))) (node (node (node (lf 1206988891270258692) (lf 6346382606463792283672) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101716973625493) (lf 123159530176596) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 9002839860469435924516) (lf 5973401625) (lf 5973401625)) (lf 3178765)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 137999849750566) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 1062977062656868400) (lf 6375989279) (lf 6375989279)) (lf 3424597)) (node (node (lf 2080563215) (lf 8265006123018195828766) (lf 2080563215) (lf 2080563215)) (node (lf 15369674949) (lf 140750777180230) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 9076734941847163109446) (lf 15503777959) (lf 15503777959)) (lf 10201096216)) (node (node (lf 15772016811) (lf 138550143057966) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 1153040261392826382) (lf 5839167571) (lf 5839167571)) (lf 139104664461493) (lf 864774701003046936)))) (node (node (node (node (lf 1204363) (lf 10604380190) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 105565330604086) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771093) (lf 9003056024455457079316) (lf 134704738771093) (lf 134704738771093)) (lf 7986815065)) (node (node (lf 87420906365067) (lf 8264925054926368129048) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010591510958326464662) (lf 1062934733606715404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1044926379994775590) (lf 778323) (lf 778323)) (lf 3522861)) (node (node (lf 118209782161559) (lf 9298023790048298139676) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 138002668585008) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214430691536) (lf 9002947957855609290808) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309923)) (node (node (lf 1351843) (lf 7084360466799689891884) (lf 1351843) (lf 1351843)) (node (lf 5973286981) (lf 1130537662458789992) (lf 5973286981) (lf 5973286981)) (node (lf 68727060930605) (lf 8781695128555888640080) (lf 68727060930605) (lf 68727060930605)) (lf 107212987826206))) (node (node (node (lf 13221798021) (lf 1135006071808557108) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 9298113881832055013440) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748167) (lf 8560226081394077073430) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347548)) (node (node (lf 13959831692) (lf 83570400493592) (lf 13959831692) (lf 13959831692)) (node (lf 35737953542169) (lf 1130531059751780372) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 9003056034351061729318) (lf 2056403) (lf 2056403)) (lf 3391803)) (node (node (lf 204823) (lf 10469900316) (lf 204823) (lf 204823)) (node (lf 4228243487) (lf 1044936279022436408) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 7969885260326791331908) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 100617059360903) (lf 8265096202707324796972) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027366541) (lf 8707754992490189996044) (lf 14027366541) (lf 14027366541)) (node (lf 62129856946225) (lf 1153049062452035672) (lf 62129856946225) (lf 62129856946225)) (lf 107215269199936))) (node (node (node (lf 1006739467) (lf 9664593998) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 15033172040) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 9002758795676143108132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304157438144)) (node (node (lf 99516339626131) (lf 6346391615862070296604) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532881048) (lf 1130511269615927332) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810645) (lf 1071965570347876400) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 1302683) (lf 7084360459103108497438) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 140754334285892) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 8707908145663846449220) (lf 7449927751) (lf 7449927751)) (lf 117657408553027)) (node (node (lf 7046832165) (lf 9298023799943902789678) (lf 7046832165) (lf 7046832165)) (node (lf 100949364644900102929465358) (lf 1153012773601722382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 9076897093423981297774) (lf 16577880275) (lf 16577880275)) (lf 14362894422))) (node (node (node (lf 95118293049483) (lf 702645109988229144) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 9298167937122211463254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 8707755005684329529380) (lf 5973385241) (lf 5973385241)) (lf 3162383)) (node (node (lf 7822230218758660702340) (lf 95667980976156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 936839992360697894) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 140753058463792) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 999903581552459926) (lf 86866653675550) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834058006599) (lf 1062963871671484496) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 8781623065464292442182) (lf 7584161865) (lf 7584161865)) (lf 85766739353628)) (node (node (lf 59926672416805) (lf 864790092018352180) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 9076897040647423164430) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980596) (lf 1134990678645768216)))) (node (node (node (node (lf 1089541) (lf 954857688666898476) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 8265105215404137693238) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002018649834406036) (lf 8560027923010472411158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852597305)) (node (node (lf 96217938927759) (lf 8264952076524132401176) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651826838) (lf 936833944174329870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 8560118003799113007142) (lf 614427) (lf 614427)) (lf 3506479)) (node (node (lf 100615985488007) (lf 10469572636) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 129752774836272) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 9002983986652628320312) (lf 1990885) (lf 1990885)) (lf 3441009)) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1108016358472204398) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999)) (lf 878297596391964716))) (node (node (node (lf 581639) (lf 12214992950) (lf 581639) (lf 581639)) (node (lf 4362477613) (lf 1008911877164236864) (lf 4362477613) (lf 4362477613)) (node (lf 119311441649815) (lf 9076770944255903072278) (lf 119311441649815) (lf 119311441649815)) (lf 114852565098911132447113276)) (node (node (lf 14161207443) (lf 7896161310237346398232) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 738675561106538518) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 9076870032243798425638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408193)) (node (node (lf 101715094462613) (lf 7084324430306089467934) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 891820488761327684) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 9002902928456405270596) (lf 16443580645) (lf 16443580645)) (lf 3416479)) (node (node (lf 1035923583015338118) (lf 9298167914032467279916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906414733) (lf 8707836057283482812428) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695761) (lf 9076897081329353392216) (lf 62129722695761) (lf 62129722695761)) (lf 13087801408))) (node (node (node (lf 13624254603) (lf 14228258900) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 14362001486) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603593) (lf 891802890870849572) (lf 48934106603593) (lf 48934106603593)) (lf 3449251)) (node (node (lf 99516339658901) (lf 711654507863588892) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558540946620442) (lf 1130531060825522212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 1062963868517138480) (lf 1810589) (lf 1810589)) (lf 3359055)) (node (node (lf 1946329101) (lf 8264952079822667284510) (lf 1946329101) (lf 1946329101)) (node (lf 680003) (lf 1130531063107223622) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1153049061109858372) (lf 16577798375) (lf 16577798375)) (lf 1179715)) (node (node (lf 860209) (lf 11677581358) (lf 860209) (lf 860209)) (node (lf 62127843434569) (lf 8781478919489890746382) (lf 62127843434569) (lf 62127843434569)) (lf 8389566549) (lf 917571))) (node (node (node (lf 9731940485) (lf 9297861658262689251352) (lf 9731940485) (lf 9731940485)) (node (lf 31339772698647) (lf 1135030259722092640) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 8560262117887677497380) (lf 123709622509781) (lf 123709622509781)) (lf 3440925)) (node (node (lf 47830836387863) (lf 8264952078723155656732) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 1130531060959739942) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123710025179345) (lf 1099009158747635760) (lf 123710025179345) (lf 123710025179345)) (lf 3539287)) (node (node (lf 4362330141) (lf 10603839518) (lf 4362330141) (lf 4362330141)) (node (lf 126458200121538) (lf 1107999867945271376) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638249700) (lf 8781695123058330501190) (lf 15638249700) (lf 15638249700)) (lf 1008913529384468508)) (node (node (lf 90673421238059478307651620) (lf 12080185396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 7674737328758622568468) (lf 64327135043605) (lf 64327135043605)) (lf 2023543) (lf 85771571281948))))))
set_option maxRecDepth 524288 in
private def p22385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b6026866c9c8b01447224e1989ba3862780c01d0a5206fa108c1070039082e10582e504213bfe2b38e629c0b0cfc70246918d761a4277ec5650c0d395e0cc82951cad3bee0cc82910ada06f275fc4df1d7d3b860cc8ee09d8715ac7614ef98e161bb639f86ec8ba7174c25f80bf07f1391e0288e469d9f02f425f4c7d9d9e181a1b6c35906d9318663e8c608def066414786f680bf017c25f4ee980963922770c56d1dc131f60ef8c7c88931124774473789ae107a33bc7370ced3b6e2a084151db51ad63a486b505bd31f62c18c7c9def1744304442583321bda210c421094a10921b9c36106e53bd626d81649de712d4257844e9de30bcc1144eef8b02147c3034eed86720a5c171834c85130a2417f4eeb877a0ec425f4ee9888612fa773c11702953b962b0857a838306640e04ee38ac204ba770c29103813b6e1b08eda9dbf14f42bd4edd8ba2181a76dc03506e519b62b18e7680b319b402c4ed98ac615ea76bc3610a820dca76ac41501e53b4e36686d281ef105c13980f69da312bc1e04ecf8a5a16c222bc59d0a5a17d222ac455095a115a766c035028d39660288e589d9712042d7c3f108a515661b085ae853f1564216837a853b0a74175829e86ff0d8c1bf438380960e0a764c4cf09e2143a37bc0510ded3b1e08884f508a53b1607084db083d3b0e21e837e825f15042bd412b825e004c0954ec1832e00bc0d4489b858a0b0444d45fd817203c22fcc5fd0a3e17e275fc01700f237ea75ec7430d2b1c8c34a4ebb8bc2178c51b4eb98c9e145234bc7471c121b2434b4eb783ca088a6c9c54f03611cf6111873d0e7e1a6a670c33f052d04a605c81288c1f364c6c785b31b21182e30585270c1d337e66f8ce10b663372759c59b0c993a2616f8e890e75036606c8eb28a2f0cec72645158a2e128c28a46b18e621ac275ac60111453ace26d8de09d631824303829508a13abe149845082d305540b44ead89e6143a755c05b01493aa619d834c9d4f156c1bc4ea58ad216aa1bcc35b06f13a8e751861f0c3a3482751cd2f0c4636fa750c5670b4d3a7e1ad804506f53a7612782fe9d3718543098d1a9d3306642b48534887302fc21c83f89d2f0b9c25f48339d2e20dc2ef88329d2f17842f1885c9d2b3a0437346d18da21cdc3334b25964a18445934e9396fa18445c04e9183ce08a2747c4011d1b1d04377c7310ddd37b63168dec9d1714d431885d7097d3a263a486b49d0f0cbc1a3472f8e82189c32fc65f0e5d3a163008d6e9d070c2431c436b86b20daa740c7370da1243e25584bd0785237e48788df030621d231cc62d0c7139fe3f4817f0fdd18de3168636954f04e409b8aa69cfb18b418786388ba718c42e9453786b214dc1c9836a8ba7174c25f4e7b8be219126f9c3411be539e62f685e70a6905de0ab81768c8f130c23884fc86af137432340fb8c5e191432385d10a8a14d207ac0f5001603ea1aac35705c20d521c2c04f06c611342b583848aff150c2bf4e7783320a3c0e04e7584ae0bfa739c24f053139c600b812887030d8c1c04e6f86c2065c01b801c954b0fc425f4aa3954a2a8c25f4e6d8ba218321c0c43f070139ae2b08e629cd302ec17f406582b60192733c061014939961b183809cc70d8c1c14e618ace397e2b7822a9cb30d8c72c4e5d899a131c4df49b189d213bc4d84e5b8b12169a72cc56f0705395e2b681c0838706640e1468189aa1a0272ac32502cd1b7e36f87490e11394e07580d90039394606a80e50039393e29685f69c9b079c117416789b6059a725c4d7083939261b183849c8f0d8c2b783849c8305547204e45833215bc0e146cf86360d4a339c6cf0e5219ca71fc1551c7d1c663a486de8cf71c6433d46ab8ba217d2332c6650d55390e31786468d9b1ce436646f78ade0702370c7490ded198633086e08d271cfc34946fd8e261bf271bc1551c6d390626f8e3f863605a271ec4dd079138ee18c8e1e8117137c045467f8d4e1cc433f4e3789c238da71cc15702b6029271bc32902d138d62f0830f0c7538ce2ba81a118c938c635387310e8138be2b285a69c5b079c1154e2b8a7e17dc293857a8b0b146c30445838b06146c2c24e298a4e14b42d3471d8a3614742d3465d8e7a165c32e871d0b99381e2ae85828e43198439043118622381a713c319069938561868e149c4b0b346f14e23811205a2710c19b033a0bfa70fc1e70419387608b81489c370e9c25f4e198c5e0c9c2cd86489c2f15d42e54df78c5a37da70ac62d099a178431d4e13865a37e233ec73f0cf938466ff83469c1f1afc352c73f0d4938361b28367097d382e23083ef080937ae6f585cc9c13165c1004e07899a165c31e4e05849e380e0f3831f05fd380631682b90bc20d1c31c8dff9bd21afa6fec32101be37826fdc16902ca0c8407b4df984920a0a6fbc4cd0c7537d6073814c9be7055c08781768d1b14fc2bd45af8a960dca2d6c7370d1902ae2d685250b5d02a6054801101551c561f588528d8f199436346a18cca1a8232cc6590e2a146234ec7230d391a663a486989be302e400e417982ae05e26f7c3f1083d37b62e4863d1bd71c746f4c73f0e791a163a486849bcf0b8c14c4de589260f5a6f1c3170699022e0aa808b0d030c940b446638cc61a020b3c15501c2059a6f0c15502cd377e11e85a10b9516462c882f9097d) (ReplayFast.packedGroup 6 0xad615a8245068d01ce039801c9f6b0fac042859b1c113ece25783c69f63151c1b9480d811620327d7c6010e013eb6708863a9f57199437a4fa9830e295a7d3c2491f4b17943434fa38992189c7a9863a9f430d1c6ff863c9f3f021405b4f8f8aea18a203bc4d50c8a3784016807701a20072358c2490d0f0c3c7c74283866a13b4082860102e20a0c35886869f3b120c28a4f9b809208ba31fc3250c7d3e5e1f980c09f27071c64b4f91836e027411446838d061bd2406c17f123d1fc636387348c7f13547a546258102058c106820701ba3e4a132c8530fe205447c88a5b04ca295c4068f9b0596286419a82cd13fe17841658a1904920a8c26683150c5a0c6470a8a590e761d042ba86b50d4e197c312862b03c63e5c130860108b618fc061819f14a62944104820707e2133c1df841c9f370c64713834d13b60ce47c0ca1914b2160c7c04f9989de02440b842659f22296c18c8181098a247c0b3808114a2058c06180df13fe0c3c2f2863b0e821a9c7cb834d05da0ce41038a19033e09241324f9785460b2c131824914313e561038f938a9206ba7c8cf9114ae06047c4891e9f23192c7c689db14b2160c2ba823b19ed3e3e13186a70e8218ea7c6c3191ed13e2e1f884509f13020471b428183660a02354c4cd0d513e1e27884830a213e160428f8387d602da7c0c57504760ac46624e099c120f1a514c0e704f525a6024801c842b085414047f18fe222e2420c7450de613f23f8c131030605f40c2885310821fc246fc0850419222626486c88fe322243f884d51451210652b880d923e020471f47f191be22247a58841101a060c3f848df86320c94444c8df12d206240bf888892d322940be89689eff13cc6f94f7d863a3da27aec3431eb93dee2b5837e8d53092431fc30f0bca032c13186a90d4e198c3a081610c7e019c2c9820c9ef3032c60e4f779bd21b227bac17d13213dce03381609ee313242ef863a9edf177c6fb40ed81da37827b6c8c302fa26027b5c6ef080136261bb8d889ed30cec1a94f6788d635e27b2c33b045d3d8e26a8eb09ec3092435a4f5989e23d627afc0cb02c13d7604f873e9eb7121426785109eb311fc2884f57813e08ba7aac56303791b9635086e49ea7197c3a04f5182fa251a7a7c54d03553d363a0865f0c5530f65f3816f18793d2e04081689bc70ce41638de29e9300cc0d44f478a8606aa71fc4d51c7d3d1626a81689e87013c7324f4186720b2c1a84df18fe61fb404887e88dd7011c6f844098d721bac2044f0d80923c3216fc2230d3a0b7a79fc04b1dfd0db61ff836c9e7b0c6c1a64f3b805e06b2796c54f1e593ca60198f289e7313d40bc4f37800e06ba2eac5d5033939de0268e7684eb00cc2a68275035d3cd637c842e8897112c7244f3386723892798c52d0a3a17ea796c03706e510ee21d8437097d31f601a8c7c9e53150c6e3c26f035d33ee127829a997b15841c14c8d9e5a371c7948c8d0a8633ec0e68ed919793cbe2b781be9e5b077c67d4f2b8aae00fc01083cd0da20de2794c1d519f51b4636880549e4f15340d74f258946114a791c51b03593c8618f8e1e9e3f039c6f74f1d8216030278dc4ad0a1d3c662a781ae9e2f08d43f54f1586320d34789c2ed04193c462a781ac8797037c19084df1bc10f161e284a707953c3e36a86e907cd3c36113856903853c2e165834c869f0ce41a74f09849e09da339c1ef0a69017602e81f086d70cf41a940298a72015c01481f900d619cc1b54e9589be3ac233bc67701250f967538e9507c9096e269825a9e0f0b940b44eef81b603021b6c53b06d93b4e25785129d630c6c6f04e9b867a05ca73dc251018138d62af8eee9c4709540604c4f989e073c62e4e1389be059229bc0290aaa14dc1bdced306f53826257850e9bf713cc0ba4c7d8832156256dc3a700c922ce56c8adb097d22ae233847b1165222e2aa837887d33a541f4487b80e200723a4ce291df91cfe27981788e73157472d473189aa05920e5cc650396314a394c8ab111605fc43d45d39c1a174a391c56d1d611c5e0aa8dfa8e27159463e45918c661642388c3131c1103de0a280f6853f0d6c14f47078c223a6a382c62f1cf51c0e26f8e228c7f18b431f4161829e0582380c2a51c2505c60a88170836b06540da437b86b60dea188c62d06211b263168e348c7718b431d463d8c5a18f2359c6c90d651a0e36486828de71c4c38846e38e261bca35dc7130dc519ae35d866a800b1c1c00246dd8e461b72353c7310d4d1ade39f86b68cb71cfc32d40598e7e016235cc7490d711ab63a486ac8dd31ca4374468b8e521a2a338c7390ce1146638b851889431c1425046b98e02128235bc70309410b7e35c82de8cb71adc16f40058cb6001222bc6410a8a115a782c52d0b393bd60aa8ef49e07159c1bf4ec988fe3b221c1c3630705364e0cb8d9288730d9c21c4ea7808a3a9a1abc62f06ad389e19d8e268703013c1c046818ac615fa322c1550d0103060ac80c08bb318c42ec41f1833607c20dfc199037d06f60cc81bc82c705540b1416582aa05920b5c15502d506c60cb81b0835f065c0d741ab832e06aa0d6c197035906ee0cc81ba8c8718bc322425b8c5e190a0cec19d04b50fe61b383f88353065c0d4417582ae05d20bdc15702f505ce0ab81728c9318bc3244df7862a37da72bc04d1cad)) (q (ReplayFast.packedGroup 6 0x2b1c5bf83890da100960ac815b004a39bc013403b961e40d425e8159096612ac25c815b00760e341ca8b3f1cde0754459403b961e397c0069031207214f401d81cd1db22a3201dcb0f03aa00ec0108b0f1cbe40c481a9039097a0be40ac82e7096612ac25c815b007a081c459803f03ba40bc545829f033219b477086d7157e1164573866b085a01543d08127003a2a5c487403d9cbe00f21f3c5bd079a0f9a01dcb0f1cbe40c481a9039097a0564255815b03ea00ec3338e810aae40dc14fc4bd096612ac25c88b315aa00fc817866d1dc22afc14f8ae68aaf0774587403d897a0564255815b206d00ee5878e5f206240d481c8557007e00f401d8af3158a19b40ee8b2c8aaf2c3c0fa80211cbe40c481a903900aa07340ee855715e62b64596866d1e522b1409a8aae8aaf2c3c12081f51cbe40c481c800d02b2056c54383e70dce3a041bc8557206639bc39c8ae2950f2c3c0e681f502b2056c1e683cf206639bc5668ae3150e089c54c5039897a0564255815b03aa2b7481bce6f078540d68188b0f1cd640cc0ad81591cde2a8a819c90f1cbf2c3c818858320660be455482ef1cbe08bc0e68f2f15f940ce8188583001a0ed45ae8b49166f0e242bf4a9183ba2cda013c021004e2a42416c2e705de0d32411c82d1046207411b8848904708d411e8822905b2064819882c9c9f393c2ce50338486209a545c1d503ba2b52012c02500422a2a554c00d20622c3c8198e5b0ad22aa2819c739001940c60ef8b0e9cbf0be4177815b02ae02b472f83829dcb162474c4b1585221822368c29f026a1b42587c583163600342bf8399073a2c3c1da8b14960700fc01e803b16222bb437b8ac28f3b076c568421783c2076c5858dc715a1003610b800d0f3a2c3c01b8ad103b6071c58d8aed1537150476c479d897a12ac1b483c88aff055c132400d801a085c3ce8037025f0754570402980ae01aa006c029001a077c549855d152607542bf8a8a8053003410b812f153600a40ef8aa1206a089c554c1cd15f900a60ef8029169200dc551c1d515b900a61c4802895373bfc0ef8b5c825f00342ae84bd095604bc1e4400d895612f410b84b30972164417c82ef153608ac0ea81df03ba00341e4413b8a863b92006c00d001e0bd425c803715ba2b542b185411dc214d434685d8824f05640ab8131027604d456a8abf051e049a54dd03103aa2a1a54bc03515512a1e81781df037e158c56e479d897a12ac1e445318ac606fa10bd031206614c417382f9041a12f40ac82ef0956056c1e48361003a06641159035042e1e7454d8a87152d2a6e0fa81f915c1085e54d821b042e2c0a54dc4bd096612ac25c8a9b04322a8a81ac15b02ae02b2819c53105ce0be410684bd02b20bbc255815b02ae2c7c5478b2115a207ec1e48361003a06641158aed0f3a08740568a9ca06312f40ac84ab02b639bc1e44a87951a2a1c545821703ee1e72298c15902b614c400e879f8a521e7a298c52b0a62169a817c1d5039a2b323cfc52f0b4d1e760ac815b0f3e1e7400e470589b20c8c382502d84e206aa815ce37005a38c2090c11b02420072814c1ed045d17be1b08365078117a62f485ef0a69409e1a084f5024605da812c5270a3617ea811c341021e05ca810c4f5022205d280fc3d50cc21bea80ec4f5022205da80dc341023e05ca80cc54b18fa0dcc80bc08902d5405625a84af08a5404e27489748ffb1ff40c0880aa023351c1c48d68a01f061c3b2500d9a9a0e746af5003882a0f0a7fac3290c853ea61f784630809099613289791fea3ea45154fff8d7e0d1a718c4e11ffd099e718826684631384801422d84620bb4116500b81c23bd27f4c3211fd13fd613289791fea402a406c2411019402e429891f0e2a402604180b6a00f023c0b8500589aa37f2801c0df1ffd40060418e369fff0ca46f04ffd865238dc1dc83569faf178418985970c721d043a186a70d2a3f5a7fdc08302c93fe632785109fef13c4241850e9feb05fc5154a4f8bc2178c52746a38d5a1a8a7f0c4d31fc109961328a589fe715b40de4ff1898a1b227f2c5e504c53f761fb80c0909b0f84426426584ca214a5fdc31d0c963d02132cfdd12f209945fd89ae9fab0c5c16683509f0301240dd4bfb97f63e047b48fd50b0602ac2ba8dcc9fab3f544ed4fdf83ca02441114f819fca192c52d85971f020b342c18fdf13fe3f647194f8197f63aa47c04fbd9f7a1d027eac5a114913e067858f8113b53dce7b980b697f72fec18b8fd513fd2fee1a58ff0976715d41208e3303523b040198bb302be2fea7f8c5830aea090467b4fef8c9a0d527f2cfcd1fc93fb6332862a9fd70c2c0d082bd04cd3fa606f81629fcf15240d64fe5923e060452b46e584461b941eb4fe3867638927f0c64b1c853f767f08fdc9c6709047194fe19f9a214a7efc583048215d46774fdd92f2247c0be88b89fb71cbc6fb4fd98a9206aa7acc4cf1eb13f5e12081a103fe0b7616e82609fab09042ba82bd0b0633127e9c31b06a13f460d58fcf8a9a15243244fcd810639027e5c0ab1b993f2619481669f8f0b641304fc5868e0b641314fc389163f0627885129f7f105c24546658cca1cd27dec6ef080933860db8ce084cb09944bc4f0b86723c2a7ddc4fd1f731bcc399480d8aea1732132c265101a28aa7dbc3eb09a2143a039c07d00e5) (q (ReplayFast.packedGroup 6 0x11843134efb86e200e224cc2230dca1a6c24c865a9dc3135c25f83b1084529b62f18a6c99c30c9c2cd8ce11c31098612482609dab18c412c82fe9d87179426480c90d0d3afe3268f8c9c9f393c4f54eab867a0c641a94ea38196178c1314e978ac214d2727caf715012cb61a08b2c95fb043c77645458a8a393a259d023021e2bf42594e7f836e08a2737c02f0a8606ba72fc0cb1fc9391626680cb1f49380e28d85f69c03076c6954d93806e3c6233fc67f04c5347e266868699c30834104802f1e4d3326017802d04ed31965118c4d8c0229e25ecc60119d52abe1918aaf0c912f4e117822b00923aaa5e7c3230be22e6626c864881df0dc40778e4a96bb135c1e484b50845292e19080df16ba3fa245ac8b508fa11dc52548b5918211d445a4b8d8aea2e347b84b91862e3aa25c6c4770bbe3d3256dc1ed00f22b6a5bfc6b30e69066e0cd819904552dee292859c823f047c08c801c8ad315a4026822884a718c41294569845e08a42b481c0954b135c5524b77800e029a5b0ca23036627aa2eec5dd0cb103a626f832101d116162e885850be92a8e1fb84be951f03b4190815509be0f2c3818a8b15462a3a5aecb5d1e7609da5aec2770a9a09ea5acc04f02592a5e1278a96955f09e42a48aae969b0c4c7b84b4389ba192259fc4f502f52cc626580c708ee102a596c4f5024605ea590c33d1c492bf657e829a963f12dc254841c96372c6c7c98c649637074c0ed8c4c84d3044c6704203863e09a41014b11818e3ea2587c33d06a12c360ee81df039a327a585ce77153a05ca14bc24f052d080e10182fe96072c340f08b1c960306cc1588c9095fb15b402481be95ef16845304af399d233942d98ce688ab3fcc72281bb009a1152576c3090c752b9e183830511d508062c9820095c715cc31540fb9c1a03ea0cfc5930c8207fc0cf827895c30abc5114add9eaa331256cc0470291033e0a18176819b396422a4003819e000c0664ad5894a12d41e44ad189463eca0f5c63303d60bfa108c10d04212b360838f96814705641288e028143028c0504ac98bbe11dc7d140e981d2405a563c17900b62a6a562c0d701d200724a8c32f06622542561c3a715352afe17982e505f219ca050c0a100392ace069801c955f09e413d8aad806606b2554c7210d852a8e06b801c954308ac54e822e953f0e941d381f08ce7388433982fe953b01240e0425384a60bfa306c51f0a36183254dc17702f2011c0534017802e04b254cc26905fd19ae26d866a952f0d0417f4a9385823322076c32101d92a4625a83c0951f0c846f0477f89ba1dfa546c4d31f6914de1c585369517002475f4a87857a3f5a455c38d1e55054e23c88aa80b3054c02c436d8a9a40b2015c02b06d9112e2b3844a93bb0c947a540ed89b603b24b4c3631d85243e19e873e91670c2470048739c2239f2436cea30c22186430b8d1e8e070554381426b8636059a05dc26b017520a601b8f108f430c747f0479d89c23fd23cac0371b251dfe31783b507523a5c72142dd867a40720fec2dd03f91db627984850a2119ae6f0816900b6394a2ecc32301ce17c413d45d589be406203bc32500ed16260408fe88aff020c80545578642059a25ec23d1d0d12ce0878341052d12ae0bc826488b308ac117805b12d10eee1848f70875f137c0b443578b360d5a143c3af077612fa142c28705b20a121e8c4eb07de407c21840bb8176175217ac2f503be074c5e942f597b207345ea42ef979e071c5e9409582b2056c04a421b8a16193210bc047015904d60c6818710d904be0c08872812b065c017801c805300342c18127012a081401280510b0602541028025097a049c024804d05f212cc17784b9026a077c5ae8ac91542085c01484ab045e2e4422c8b99043604ba10bcb5d07a2085c5c841358b06049c04a8205004a01240268b11153a04d41e88b21042f15a472d4095812a1e7458d409583be2a8a014c5890b060bd425c81270ad212f473b813503be07545ae8aa115ba00fc2a48205004a2a4c00a80070042015c74c81af035a09c40f985d91df6084c04a86790ce200a209ac583097a155c5618b1116362c0c0ed855515a20de42a482050dae0094547866b000e008402a8217026a2ab225ec4bd03c2077c58544bd95222c6a102c02f040912ae17c82ef1df63e6c7704219806a0862216c42d15fa071c56e442d83a6076c56642058a9208140d6413b9cfe1f9a01ec15902b600f2097c42d13b900360068b01039a2c7a006c57f025e2d34006805116c20e4454d8b8c825f055c132839907122e345b0813b001a005400384ab1602071c570400d801a12f45c6812f16ee055c1328399076e2d3225ec12f16ee39ac5b08157004a0edc5a6838904c912ae0ac815b0332014400e412f963e1db4097408d897a0554255815b011a00c41e0476d8afe0e341ce8b6102762e32373c48306fd1b4600380ac8ccf012405645ab899a0c5431e455796360e44588429f80a23cba10cc15902aa3b52093c12715da077c57e4127839a074c58d40b3813a16aa01ec5210a46007201dc39304c9009e3b6877f02fa1e52012cb0f05f20bbc0ad81571cbe40d401d8b5915522dec012822b15ee02b410c80b3153e0f4441440259cbe00ec81a8b59004a2c3c8189039007e05640ad81d503ba31845988e6f1e5219b47708b431566) (ReplayFast.packedGroup 6 0x1a3c13e860b084e1b3474f468f8cf62cec33a868f15791b3636686d28d1f1b343474abd808a19ec2aa867500062c7c0da46cd8d9a2af258fc913174115365a58ab700560ffc36585ad1d022bec2a9856d0aca2bfc5c980451d3e3a9c213854d0c152bee31886070c12109c1488e9f15fd2ad62c1826f028a0b4c148907b03a62c2233dc21b0b060dd40018631096212a425b8b85168e2e2c2aa8b3b08362e2433d8ab516a6146c3038eaf0c1119ee1ba8631096e12c43918afb008a00ac1ff86cb0b5a3a047538e9f084e1d243058b870a9b09f40da85a114e509d62a6827484372c7c33d821b0c2219d4595421b84362c7a33dc583173a17fc33d8b3b16792af65d28b5720ee2af25a9c0331b8d2cae59d8b88963f160c5c286751739086e2ff821b167919ee5ce8611174909d6318862f04ea19ea489ca490b42296233dcb1f0be919d628586748007160c00146758c5e1932011c4bb09520f0c10283c080072d4c595906f16be20a46c98f2d071e0e340f9825d07f6244c5ba83b7082a2a5455b802302be04e403780030cf619d25a9c39116560e745ad839920fe2d02595d07920fa2cac5a58b51a0fa065c2a78b358ade41ea595d079073a0e7c595882920e22d4430c8611166a2cec1068b7c96a312c41b18197095218cc25d82fd0a9e3a2c414820d17012cae3188b4716563a5c5a94b2b8c3218445958b3b16a141fe1068828a0f30e6483c46918d2206d283cd07920fb065c2a18a88a0f30e5c5c2838120f2109483dcaff039a2c7283cd07905e20bdc72c82a08adf18cc31883630add40fe7968415207d41e63188e96a0ef0e1c0154e978ad610f43034e6d8c223232106c2fb05d2083259dc6310c5e09c4736420d876e0ed41064a898c6618c41b18e96804700840118a88966b18bc3088b351676104c80f421b8c5e086c59a496f87220e645a0491387222e12471c38916ad200e1a6864e8e531fec409884702fe200a097c12f0e52238c0c1817d1225238e4b7818911c52cf659e8619174d41d62b58382966b186430b8b34a0e7146c30350718c6618c40cb83610a9e14d2837cb5f07122d2a321c31d0c852eae0fb8baaa0db0c6c0b1506b82ee0992834c4f3067a05da833d0671a860e5c6bd5067871e0e246aa43c581060f1202ac02100a93a7e2ad8e9ea0cb068415d8c5ca0c7135c20d5061810a082a439c3030486165c43946438c96190a6f7c4cf08fe37ba82fc31d0c960d4a82ec575056218aa82dc2cd1fdd28a612782c914512bb63978aeca0b30c6478550578e421c3a82ac243068d414e2638804a0a30a941a347338dfa1cca827c56106fd41362cc85ed0c91412e27b865506ad3ef644485e51f793cde0de81bb0a363cda0e0c1a90356001c28d81c095fb0b2c57e4a8b82aa2a2a587c31b161d2b3606a8acc8edb133c3b6444b809e112a22cc2f90052164c173820c8337066c22c41fd861607f2312c3250c493b560eb81c5195531460ac8ed497632ec46285049a0921dcc0c58764a09306040c28762a08f239c0c5888ea08b0cbc19689ce84f306143c6427784f231f413b5043862618ea820c2e105353c060cc8f00924f034c493503f882609ea81ec04f1c9115be2b785349caf395c227503b8646192281cc2eb05c209e281bc0df029903ce05e80f2a06b13843245033963609b458e901783a62bba581d017160540c6246841c84a30fcc1284d458732351254bc157152d405e0ee81df16712c365628de083a32c340e84d379a6e353c1c48d729a6f0e441cc8d36924f0fdc4934f1d8a7e150c13c4eef839a077c6564d67898a130c51b4c9f8c0230fa371c6e30d89325632f86289923205c636c1850ff1318e233847314d117a619185e90c91314663181c719292ec60ea81cd18a12ace03f801c84a30944777492784a23c7246ec4c5098e130c4934887805a2aca09acd670722363a097c135025e04d4443818b11b904d60c78134825f06140974a99a02e2ec245fc47b08ce11cc45f426d84da2a62627c14904de052a0e5c1cb18da076c6274c6d83c2072e0e581d9038e327a0e5c1cb18d931fe63f81db03a6314263fcc7f038e32b20e8c1d11922078464b41d183a60744662502f8a4e0fe23fec2510ff940b62ef8fda8ffb034c0604297808e012414b47fb8ffa06340c387faa03f149c28d85f4a03311cc4c143af81060eba5d8c94d101708cc49f47ef976207ec631428186660a023f4c7e9030a063c40547e98fd2061c3f75017847224ee11f893a885f139421740178022005a7fac4db13b93fce009800701f11a8e3518262844308cc0f282209fcb313467a4fe190523f6476083c49faf0b2c1aa4fb5834209046354fb3928a05f44484fa9919e3e964c6817d1265347e2f08d1e9f47044c0db829c9eab17e45368d049cdb15342fb45d18ba217dc28d8e6c94db3d545368a0a9eab17847aa4f9b8a9206c2043c08701ba058a5bbc00916ed3e4e004800701493d7e18684cb1ebd3d260a7815111c5059626f80dd02c937fe18482a5111237fc7434c9d83a632725aecf4916b93d562ef8a028c73165c31c4f4b8606098a380c0fd0e013cee2cb88b282cb02240b24f2f861218f2745c56b1d152b0e2578ac286d70c6c1b546398bc218e212fc6930cb6097c0ff4357864e0d5a795c32705fd085610a86b49e23152c2fd46278c02)))) (q (q (ReplayFast.packedGroup 6 0xd8c3ee87a90e9605b40c083c10a411d2e3cd861d801e1d841b18eab0c3a1932283c3390a0d1ba61638e728a5315d467a41c3801e1e7c29481c30676079c4458aa08387003c2948015038514ce2d087cc8a5f0cec71645218ee602443bd401b8102081a007c01b0f120d8c3ee818b001e1dc2283c2c719f50f067e6876080373f3400d800f06c61b7c3a94361838e076c65d401b9f9a006c29c875280373f3426d815506c2383400783630fba123427a874a801f0f04007801a895313141f3c6c908ce210200dc36307d9003e00d8355059a148400781ad0f4a1f847da87b0803714a47e685210afa0d8c3ee878900361e0a0f8c2411635067642081dc8037003c29081ad06c214bc00d80150a6600640ab833d07ce38940f88f0115fa067417f834b03950f9e19e879f0a52027c1178e9b045a0b9473b834c87cb1dc40c5878887831f0c1f286e906c61f741ee83e30f910d9618d8f0a86c3168c25884a906c219d42e743618c5e14bc29084a906c20d942ce83c086c714bc29085a30eca192c28583630b3a0f9a1b1c8ab0f3e0d8c2d187650a161404283852106c200641f3859300523834178896f153638b476c874f0ea525be294852106c60d842bd874f04c922ae2d187650a02141c04288aa8ecf0bec3b3476589a2168c29485210af6173c27f84f30eca0992471c4c907de03247de476586c21d92455c015004a383417482fb0006081a445c2cb1c4d0d3e18b834e8faf31ac64581cf18b51e5e0c6878887fb027c1fe478d85ca0a3c114478383021e6a1e1c36506c20f0a2eec79d082e38c22aac5550bba1dca3bac7b50c021f5a3b3c00304111d963748763872a40323a7c96f20dd0f0e26f83c284f309e4807876684f3063c13c474b8e9e06143a547238f2e06043c146cb810638dc36546e986c60d84374839120211ba61b183611a6a0e646b446df891e14e236bc6df09f91b5627e8f770e15108e26b842286a30b1c1a846d389961b362f18e0a842b092410a43c381060f0a365c52f0a420d941b084df01060f244ee859c8d2308ec58d468f8aea349233dc32902d50d3e163834e84f70c5c13d465989be3fea321cc69039a315a30ec36506c2166c0428e3c8c230c247d64609861e384444445ef8c5e05542708e0c84f7093c163827a8bbb15543c681890ec9173e1b085cf1c1a2d541b18b3716dd173e3e1836316e20d8447145ad8e1613f22aac5550ece05f43ba4555830605fc3b1436789a618bc1b2836702ae15522d4c4f108a1168e29c87c28b0f0cf479c456f99aa317c0fd8bae8adb0bb4103455d86763a420e1d0590385156e27984d50a21155627984be8aa70d0c80e454d89463782013d049004d14ee0fa8bbe8a730d841b183e5088334dc1c7839f072e34e21fec34302f10f9e26885ee87cb14a4290857a86f30d0c0bb43758476385a17ec5070a02383213ac31706a5086e18d8f68841b13cc28842058be228a20eec3130b2e131431e41b5899e143a0cac355069a0c74326402b8aea15e452a402389a6190a001c02b000606d45b9802320e2364c0ee8b3304e22df430e86130329077630d8623032b2e042af8b748057008c6c982e905ee40fc001802320e2364c138802b0ada065474981b5a0fe008a0cac02320e200ac2b18003105208345ba402b8006008c414820d0056160c5ba402b8056000c0118829041a2e046c982710c222df2015c02320e2157c0018829041a2c5c57c81cf16e9000e011800300562d44011907116be158c58981cd15e900ae00182750046364c0cb854f0ade15c40ca4003804641c400185631606008c2a78b531b2609c431983610c62000c74c90710ada158c01581df164900ae0158b8f17262adc102813911562a52001c1dd000617142de81b50046086c8384003804641c46c9800305fa065458e42fd95de18bc2ae8b23079a2ca41f284f70c99077601190710006077417e8b1d15de157459183cd1e1e3a9a17ec02320e2077417e821b8aba086a17ec03f004641c42a98003039a2c141e683790daa1ba41f341dd8ae2008c0ca8d92836b2c8c0e68b04832b0bec17e82f11606077c819402b804612ec2c983db105212a41e380850006214a011c375036a008c00183fd16822d7c1ac85390a8607747948b3b15622da401586cb0afa154c2ae855f0ac62d945b68af50b0e173c0ca865883bb008c597802303ba2c4a1fec37520fa2c740e68e5915fd0dd60ef83751cb2405a1bac023162506d601181b50b062d7c13ac1df162506d60cb907d036a2e3c2a48b348437073457f41b59cb2010e0ef90168047010c011404580820f3c44540438b0606d45a5804308b6000c254862f096e09d420d8b97149e18841fe861313fa2ce45cd826f008a2ada0dac04308b60dd431884b1096e187430b82751746074c3918b068087160c581867b1676010c33a8ba4808719ec10d80430cea2e9a022cb4b0a760dec57f80450ab606541ad84a90c5e12dc06183ff0056108c36585ad1d022bec74f8ea70aca109c5c9860b04fa06d42d185dd14e90dee318856d1629010e33d8b3b0b06000c3198631095212dc33a8ab5084615342aa86cd0c0e1824213844104fa0a4402180450d1e3a7c2d486d704261a42021caf115562b04015804306f51b3633d86750ada2c242b2867b1676000c2c18675156a12a425b84230a9a) (q (ReplayFast.packedGroup 6 0x107255fc0310ab12af602184be956f41d42284ab582fe1e6235bc6b71e692ace2b983a08dfb1bf43624ab18d6e1be42184aab899a0d641af8f6f0bbe3a3a54dc7990ea61e1a204c62d06b20d7c1ae84c90bbe102254ac0c302992a3e1ac835f0bbe132474783ba95131e1c2bf875e949f13245274a558bbe13242004a4f86b20d7c1ae862d0bbe12867b584a094930d7c1ad80ff086128a62ed8022880f101c248840a93fb2cb430349dd93ba357c1c48d8493bb0e641c88d428d6f0d741af86b68c93134c32449ad86ce3c1c032496f89e6047c0bb491b860a4152458c1cd03aa316244ec7670a4121d604f822c8e971d2c44e8875019622c244ec0c50192246a3a5c8f9113a031c4fe4197832e1d2a3b0c1970ec119d60cb86748e9f065c3a74753832e1d4a051c19701450d9e0cb83668783065c1e0400f832e003a475c197151119ce0cb86728bd3065c2f4466b832e19aa30ec1970c39047e0cb811e8423065c10845ef832e17ba050c197014103ee0cb80fa8b3b065c2ce4121832e04822a4c1970a9114d60cb853480e7065c0394077832e01da28bc1970a2d0fa60cb83e8803b065c00e48df806e1e6a46bc1cd03aa2f3236ac4c508f2139c1ee86d4915713547fb4887836632fa441c321075d21ee2cb83e1098a37b23b1d00d0ec60e646ce47d79962071c641436186c21f5a42bc4c510822222428c7410e8e1a9c3638fc490530ae4308445387e211fc2294421905200cc210484d884a395a2a6c54d02ed200e2a78b528fcb13142f0872f0d911f8615f85e11e9a18e23eec32920691f4e165860a87670dcc1d983a9081a12fa3cdc2711e4d18960058007025916262c486248f2f12043cb46d381961b4a286c4cf0a191bae3cd86ea8dd30ce437443e5899e0f92102c32304091f3626e904c85f70bb417d47c980062b3a12fc30b04bd03ee31780fa8ce70c843394639861618e22d1c2431e75160618a8e5e8407000c101426d800609b217dc2fb0b4514ae193859b11bd148e3178f2a80370c9400d4199847a168468141978b02148c0cc81971635148e29585230afa07340cb819903aa077c629473d854a09247a543cf83ca168439e8310808b0f3c022479f87d61e7a3e1c4f302ed1efe327876c8f6f13242ef846115d91ed61248ec28a1b13c423f850c8cf7138433d47b183ca3a223d4c40d1dd51e965da815f17f9160629585230b01190e32181d5038e326a3cfc4d11c111e6e0aa862f065238823cbc5f11e3d1e263c1884d10a11e0e1f183dd10ad1556117855504511dee19e905e8eeb04141558601066a37e23b0c011000e1d823b9c3771ecd1dc627986ca8ed70d0c39f47678686027c0b94765846a3a1a3b0c4f30422026c0ba4753863613547a28de120d21d2c48742fd83ce08a470f82fd040d1d3e279873f001e05da3a5c05b005a003a391c17905c205a2375c4d309e60ca46f08f4520561cfc0bb805b001d1b7e0258e648d9713441f585128ceb042408983c0801f003c3754673801e2c322f4c00f0bd119ae00788868c3b003c562411f801e047a108c00f042117be0078a8e8143003c05045cf801e19ca2d1c00f157d1676007866a8337003c0cd4555801e3b9203bc00f00ed048600781208a93003c7284535801e394a039c00f00e5145e0078e7887d3003c29a401d801e0072022c38b07d20112255c3ef06f713247de40438c5e145c02182e905e2200a021c0430b06155458e404383be010a15ac2b51f6623aa021c0430a2e12ac577837b0cea2c9c30b8b18895707240e7c00315a5010e25580430b06073c58e44ab839e160c2ce84b105e22c7458b8549073a12aa2a4c4b105e23cfc7868549051e41aa2cec583039e167458b8b230b462c4c1e68a488b47167425882f10dee41aa2cece590a932c7458b838b1625073e0e78583000616742a481df15be07dc5c74549800615542a485550b4617141ce89ac8aab000c2aa459d8b4618cc31785470b39168e00182fb05d2081c1df8766839f160c00181cf0aab075456f41cf8006073c2a4c1d718c1073e2a481cf0b8a076c1c980030c6612c4428826507fa3a942908ae4839f000c0e781d7159d152600181db15ad14e60018aef038e2b4a299ca5f13ce168453d45219226276a28bcb290006075457543e587e211fc20d40a3801e0cfc0f3824f1c0a028c0ad84591992007414b8e7e878700dc4148f211e310f06007807515650d9e007807b10f50d8e1df8f110c910bf600785491dc90256007809500490ad615a88d70316220a15ac181030a21ba00cc3030569003e00786cb0ec1003e17e87dd0b46116c0078485090600643c487d302fe1e6c7bf83670f6a1dd43f282af20590bf63cb801884f3027c811400f801e1d820e1c09f06863932013c3431ead005627a83fc801f00543ee85a3001e070c31783670aaa05542f782fd09fe009a0e1c0150fba0d8c2d181c3091613c413c4363801e193a13cc4d10b9d070e00a87dd0b46003c32781c309fe13cc1e185548387133c2e74015801e13dc0e185390dbe123413c83e509ea136c00a85ce8387003c3db818f0ed5009e2d1800f09a60d9c289855509e238c47df879c8033003c3df40158caa003e00a8761001e0d8c3cf85170a5e027c0e183c1004d00561b187dd0782187439187a90a421e7c00a8019015a14cc11d8bda8a43) (ReplayFast.packedGroup 6 0x1baa002c1a3034a00123d1c5a11d6d175e2eb80bf07f11e6619d87938c9a1b3a2a6c10701a215323c8c51f1e091e3e2688503157906d624281b48f170b845634787855e12f23c2c6b9095a03447114777865e1dda043c325010d1e061888ebd0e210d660448e40800b00141ac477d89be39040b28eb100f2034410886b8893f127c16f47798aea0af431545198c6239d21acc3590a3100161ac8004892b15cc314428986760c640f382891c4d10be190842e84bf37a43168f2f1d06125412f4777865a27323b7c0a115b51da6189887a8e07390438180d900f2047c35c475f89ce297a3aec4770bbe3d347b746fb8bc220a236dcf810376013474d44e38aea3fac15e8fec885f13547a28de1005a0d044b7805b0e7d108671881971c6d100671880d11c6e40ac35c807904210d7e0d48f4f08410d762b983df1bbd0d6e18e8f0a86b30d64200818d0f7a1da41ac84010316131c0a7835f06b60cf43b7875f203a1f5436d87cb08ce0d7430587b30c02138c217875d16d61bec5cf86dd0fbe3d0c562889c86bb10043b4833d06b2062c3b7901d0faa119c3af87cb0db6131c8118279011e1e9c3ef85a106b91da61ac840103021e6236dc6db08011d761ad8f0316d51d360f6811e8e670b1c5c8458b8b16390a1eac5a1066e3f7a1acc3d506b21f6a37cc33d09ea1d342c3412189ea04840bd45d59c1e1cf229fc3290e66175437c867a811301e4044801c8a7b14fc29e87dc8eb7059c170901c86b30d643ad847b08f21da23adc359151211cc3e846db89ca1b6a203c16720160b8c170807b00e2101a218c6590106137c0b280d10861017e27a83f109b605540ba81790e460484178805e8e6700d463e8fb10fb91be61df87dc86b30d643c386f90e661f8a3abc4f50b0e0cf471b8e310e9b065c0bb473395ca1e1a37cc7d508021be43cc84c50ebe409c3d984f507fa1e9c1998fcd0f7a2a3c15787d11fea03b43d187af046a178430846f982a213a40c38185149e1ef43b7826b0fa11b6e27387c48db30fdc08d80d71cf51b5e1f084fc86bb0d6c1ae83d907c21b5a1acc3590f0d1286084811306cd101e56686f1042205ca1acc40707aa137c3af857f1f9a020c6fe8e370cb2059406884310db21e4c3ec84a10f9e1eb40a883588db3030c36c86db0fc510c60b482e10de205cc391810d08620842378c09b012e007236dc35f0f220dec3c546d989ca1b640c387ba8db305440c387b906b21eaa35cc343014205ca250c3d509d61f1a1acc62d06b20d7c1ae84c90bca1282203c4070edd1ade330834109b605cc0bc8119095e0d9c4d684ec8cc3026c80d44ed8a6a3bd2218c4af1359102604d8ad2880f0f543ed818f0f0e1d7c7e687bc850b06cc14244018fb60f561ea8ab10e9a1e1a1eac75b081213b4330840107aa03fc3b743d59562102433084ed080204143d9833901fa0f54265814f080e0b2c7a08bfb05c61f8c35b829a88030f54265814f15620d641af835b08621d5c37c862d0dda1f8c51484008cc311841ea440987aa19843c78461081119861ea845f0f32102635c8ab107aa0d6c1ae890f20d2023c07e83d10f95101e35c84091562192c1ea84070faa1f043f187870fbe117c7b786610de1102655883d502ba135475880c30db21d6c54d815109da102236ccab10c961f8a35cc7c10f960f7c3ef46b78c5a17fc27146619bd21b6a1eac6d90f7a0f543e88787156a1adc242876f0cc21f8c3bd817d0f31198655a86b708b6053c3e084070cc21f5235bc14f0f82101c3ea85150c961f7c3e587e308d618b426686b88cc318b426687df0d721f2a271c35f06b61ada1eac75b0fa2057413580ed07aa192c3ef87e315361dbc3e087af08d60afc2b985e109da2924399862a87ab09ac18d84d502ba0d6c1ae875d0a22145454d876f0f82138c1ed846d14921f2c37d866107aa02447b487a68ebb03b413584d51d620574203835906b6105c2ee841515361dbc3d787e301fe17846158f431a7d1d6e20387d48eab11ac132475187d63ab2203c75f09e21b2c567847f0fa2101c5678ab10c96116c55587e2880f101c3a887770f020f7c3bc475195621d367e6875e8de30d641ad8ab2880f101c37886dd0e9a2ac4567845b06b20d6c7e68751074215cc3ad474d880e1bc436e8acf08b60d641ad8777074215cc3c0440795622b3c23f845b09e2101c3be87850e9a192c365440795622b3c23f84071f9a1d52203cab109aa3ac40618acf08b60d641af8403080e13242ed80231f9a1d723c2c78506b20d7c52a4ad789a6192c2884acf89e2134455a850e95631ef436cc6d90fbd1d5e1af835b15611b663e58acf09a61d5c3c386d903121dbc7fb8ab587d61d7a36cc7570f821e1c1ef835f06b60d743ea846b09d62b1436c87190dc20f54218808f01fa37ec55a4acf8f822b3c56b87e2959f0d1432787570f821f8c5678f590fa12b3e31687870f961f540a784cd08d61ae23abc7c10eae2b5c575475795da1f443ef87c10ae60d142bf8fc9090a193c7ac8acf08d61d5a576c08b0fbe1f042b9876f08fa1f443d180ed0f5e1f84575c7e315cb40043af4adf8cb2020c8014ad788ea2a3a35cc35f06ba2b1427586b90db12b4e04b85350cb11c5626887150a1d2b3e1ac835b1b6e35ec7718d54958b0d641ad857307be0e82229c4f108a52b062a4801d06e2))) (q (ReplayFast.packedGroup 6 0xb8c06046d183b6071c65b456387360e7c50a4217808e39c410b43279b5e074c657400980121b42007c563064e166c70c8b5120c214ac176800f04e20d32007c56316a214ac0f482ed064e02142cd8e1f09ba393c05590611f123864374813116d202bc0078a3f1b262aac56a9030947f04c424788b502723032007c0f5006610640078e3d095e05da4f4c52b05da0c9c1a649d593aa091411c89e893ab275411d8a3e96d3158c7c48fa50dd103c600380f096b7164c5ad4b5196a22902139c14b04e605225b2c27103292d6e2ed8b988dd3158c042859b064e387c5a888cf150229044f580ab15ee3c2c83086e91e6e2d8411d8c988dd3081c16689eb04761ba25aac6650349249e81089270de119ae10884a5094605dc0ba82eb01361bc433580c096a3158c1ab83450ca92cf6811810f0cc20b245a8419f8646067a585c48107e22d5a580c5671cc51abe04c902884ab095406a8f968cb7196c357828093f327e41e0487596aa24ca2ccc23513d5158e54089c10b3221d418e85631fc62834580858316b63d3c5a14b019fb22b862c18e3295bb3b040574875938227ac2cc8563167a0b3479982370dd3288c2ba8b0105622b72347c575057a2b822b1c599063a2da45b285631d5200543b38de30cda182c4e08a23048215d47f2466d9c0e19b443a45638b322d9419e831d01562bdc347834d13822d841208575193233c42b18b0a8d1f16645b4831d058e1ba457b80ab119e0b1434746e9858e093c78e857d1db2157c3744b6996ca2cf400a8b69091a226c3058a2314c229e452b8c4d0ee52da659e8767013e198408c8b3a967b2cf44e04b6596ca166259ec59909ba0c747e880ab141a2bdc4f5823716792d967e68fa896b738cc5064b4b84822cf257bcaf713d52b866628f4718b916665208a81138216648008b5a83df07bc717459995c2166404f8767119e04340838b3b878202ba573c7951fb20f22570d00116762b9c570824316ca1af434c89eb144629842d082209677400457388cf0b32408c330810f012e2cec1648b4a9677408c0478b3b0572283259dc24316ca2cec35e4b659d0e27aa59dc2430d3227ac530832f0f4516662cc898c966b1b4c7d58b3a892b11ac24a4599a0022cd22c5c5990b152d7e2b983df0b992d6e0c4893289c33bc415041b1865213847e781b096af28dc8104b5582fe26325a3c6a5168d2d4604b8b4b81a6051a5a3c6bf0e45292e1648a4a84bf0c24152825f1ffd2d0619280870102058c05780d1160912862508146967b06846334b3b861a3a8a341cf5f0d061b4a59cc767013e2cde083810d00e602ba525c24f14952cd60bf893296671b1c48dc2b9123512f615c84bc81a7034c071801c965f134c3258512965715cc6e647ed87de1fb2594c6011a012c9e37686d2964b13c4464489b91360dfa591c64b1ef928566a383971b1d284e1c180b491371b7c2b347e58f8222622b3c5671cb208b235bc2bd1135187630087e4833b0f840ce4351862e0d420b5c61d02d5167650a8377142513b633086b7012e1674276853505c601ec1b3811f1f2d2c7e15d8bf891db08f44764b1d83da2c1a58cc3050606266a3a6c74d152d10ce080860108652abe163824f155d2c0e19c8b02962b0cf40f38b14962f062c48c4b15813e15a43b34b13820203fc4b3475f89ca1d7a586cde903b907fe0d081fe9613139c5194b07867e3a72582c099013a0072581c6cf1f12193257fcde312092bf6379869e95f7168411b876895f33d343644af5a0ae0dd2110c33303660882578c18b11ed2bbe4388181110911c6238885695db06144734aeb8302223a572c18111012a2623c84fc91af07947b042ef91ae0bba4b7c5c31511238e1a0896e88c7118c4714a4f8606293a103ce2703ce0cec22c8319040d0f3e11b83ce81470c7c0514ad3865e0cc44aa4acf865a2892563c91507c224423b2c4e712fd1c8e182876489b7063c0c6888080bf136c27a805f00f61c8a562c8af030a25d20d8c1b1006600bc33d4ab7905e205c0488858956b21b46d941c983923182559c82f047621a22bdc53d0af5180e0ef81cd19750dbe26b836f083907ae301860503d5072676a8c930392337201cc13f00721f1a136c5e31305081e136820683d70a2c0f54ab189463b42555c33d05ba409c169834c954715ac77b4a9b898e130c4944a91894612bc1e44a8f99be2a246ca85bb1b3d2a262db85c11b2d29560ac8e6883d707ac1f44a4f861e0c3448b479789b21e5a3ecc4a5152117ce2f987d88bd30fc4227804f0b5d162e26e85e881f7162c07d4a4987ba214a51bc11109ea2adc7634a299b3a16cc6d149f982b22a8a4fac035029104961928de0823b049408e801c939b3aec4fc85df13e926b6273885890f712947924829849e0a82403c4c5098621723f6c5df08091f8e8088399072234d23efc7df11460a9445047df855a0adc4f847db9b263c9c20d47d986de418a3eace591e7e38b23e3c1150f8d1f46239847b11891ebe3d781810f9f022c402428185620a023e5c4c509ce168427e90571c2d1ebe3d788168f8f042c00e47c5900e06143f647c18b4222f23dec84b0f6b063c3fc468784920a9434342a985521ed23ddc473146d1ebe04587af0f73212c3d9c18d10091ebe16e87ad900a1eae0c587f88f4f3ff428a41a588ea178c31541a38686) (q (ReplayFast.packedGroup 6 0x1e5c2ec87fa955f109c30589670aea0ac40d986011a523b6465047fb884e182c27b89670c02121c67547cb84ba1f2c7f1807c8f9717644a5472f8e5e410a2ecc7cb0bb205b43fd486f878202da3e5caaf0bb317640b683cb06a33f3464841e186760b1c0f083508bb306140c088810f9617640c3818510de08c4457486f955e17662ec87eb2002176463647eb830a2b922ecc4f7059a17643f5825d1fc601c41188b888fd706140c08b8b0fd6220c4374b8b830208c44774917922e077448a45d98bb20bac0ca4b8588f2247a5b2c59300520a1a0d3c2c9034d2cee1f08a32963b103414341e1972219420ecc1d91c0231c20ecc1d903c2322a579c24f04d22bcc069476589d21d92579c15b16392b6e04f8b3a951734140e68cc2945f0bcc73041b9837220a204cc4f70f3101960f68099074e01d403249e9816a02dc04e83c08b17146c28e858a8ce7137c545867292ef398477448e1871a35ca301c603193a33da3f4c4270c163ad427b8489117e370a17ecaf305fa16dc2dd8dae85fb36e42e08db084a702d41dc80ae8387027c1a1815703ce0c7c0e1808504a60bf236cc8d307c222f2077c3f101dd04861f0885881430d0c36c80e901422b6c09041058f2e01f43f4810515ca25da082c7e911c203b44478427117e13dc2448de30256182c4518105193d25de3f4888e91c3223c0c388ae8fd306143f4818b16ca061440b47e989ee1c6c3f44507a03e3b742834879930207744a1480b87ba28ba3cbc79712ee01f44c481850302218440587cb131206140c08861101608c4497480b9f9a21e23cbc9770942202c47087cb170a0f2c0c082cd0f2e27a447747978f2e0f2c5c4c181170f0cdc27489371252248c23980910d420f842d0866a970b0f2c595c18110092386405897718da06040c28fcd1101202e4bb84a100fa2cac40b82cd09ee3fbc16689e916fe0f2c3cb88e104ca26443b2880b08f215cc27e870f0e42172c11b894a8cbb19740ee4b819322252c57d897e96ff25fc2d08990832f065c0a54b2b92ee01f4595881696cb3f344734b2b9f9a411a4bbc97700fa1fec557c181030e24624bbc07d12ee25d24fdc18d11cd260e239894292ef06343fd88e691c3131c26188e091db0da471e47fb91061fea46cc4c50986260a323c64704c91fee3f483cb0ff521060c388e690170f841f18976900f202c11e8235128d1f163c48ce2894301c44e441a781be12847f44071834e01f43e28955030201c413588f680f713140ee83e3108101c64178955030223dc16684f700e2121c81b4071859a037c836814700e201ec3e347cb89ee416a3e2c1a700fa1f140c3818d079623623e2c94d030223c44418826834f272403e81a711321f147e68185031623620d3c07d034e13dc38dc883025d069e3f4807d834e01f438d89c9164227623abc57505621d5a3d1c64d04e91d5e27e8fb90c511c6e03e871b139222644418af08e3701f441746a1846e1e8a293c5271c0501f603e86a101561d5c16e8a01141e28242d0871b13360c6478589f10c1608ec594471b9402283c2d083e109ce0b74504846706ea1c6c39286990d760884047902313e11d5e03e87cb0eae3f3435047cb920a062c4504409881202c23abc07d10711a8603e81a713f518462ba86108cd71aec34f46118c020ac41428b7f0c510b7e1588f8e84671b9424e82de80fb069c308875716422cf450b84f7146601f43058a3d0c02195452280ab11d9087e350873480fb28cc199866b123240840478a2b0366087c03e89aa843f131c0f28233043e1a7c3798a888eaf18440d38b2110951c7e300883e8d771bcc35d8de509f918460d386110eae2d944408b65100e0cf427b892308f60b1449b85a107c208ec2ba83750f961c6c38f89390d32197c26e8b2b0c5623bc2ed8221155e24325b2cfcd100f220c48c47578c22069c4258807100a13dc07687570fa212242f7886101562d943058859107e21a42d086011b752df63008a1a96eb168451948079096201c3fc4b65867a0b1c14b901a900f1f3c18b88070df22012403c86108d22d9440284df1d62030c412886b100e217c18987ed1d1a3dc25b2c0ed10091be626f8eb10df205a2308c4c70c22062c469823b0aea1f041f085cb0e4a1bcc54488b8965738642cd8b6520c12a2627383dd151118460c588bc834f06343088b2b034e2dd23d9c2af0f652dd621889049657069c0c788a0834f18440d38883124f063447b487f86ee35ea0d3c611068a13dc0d38655031a21fa476c5a11bb521fe33589370156248c2d0891f0b062caa3b4c46708e624922b6c9bd0c02267a0d3c1a70ada022c26d456d910606342b6818f0ed121de27389228ed321fc43788770ed221f22b6c23511d9069e0c69001031e220203ec31f124e407403e81a70ad919ae6fe8fe900f601c43354b73924e038c5b8c11102911846308882e8f6718043db4611907218443da82310f652dbe2338860903f11e42398a508e0b195438246118f66022c1e586108fef08d440f4611865e1fdc262818f01da3c5c3fa85df058218423fbc18f0fed1da62d08768805b17f401680ae96db0cdc7cc4b6b8eea2dfc3134ac189ae2b025b4c67504aa0f025a8c1cd03be2eb2573cec115cd099e44485e50196099a0e9c1d3179928fe04887a280bf102402f46d18da2321c0e98c568dd3) (ReplayFast.packedGroup 6 0x134336807d09ee0a94110866d015603ec16e831d0a6628844de87cd0db606ac11140fb8caa03ec51e4221884e182c27282a5003e013433680ab00fa10c427b8401063a1f3436d81ab0466053c263830d0442286c512846707c21684244caf509f9088612483330c0212ac1108489138512ae1998249136a12260f281a115d2196a119c23311dd1006213860b0caa29145198401142d0a96026866d086213dc1a28655054a03ec0c6892e81f718bc26b815701f50a9605584270c1613dc1a28655054a063449b8923080316843008dda87a70b8c566435b809a19b427b835b07a6100431784d702ae274c32a80fa88072764200c2dd13cd0f4e3368431070f139403e88f713be273c4f684c707c2119c30082ab09fa1c342ba8c9486b710c449340fb89ea4074088848107e211447638aa505c215ac07d42a5831a243210fc9a3145a2bec51a404d809a0a9442f420182ca0804083876f042108061a186b902ee03442a684ad0dd105a610f84fc8243215c435404d854a05a402682dd109501360b4804d054a137c430875f18c60fbc201807d024221ac244884a8243100c03e8e310186130c36688690dda04842d64169809a0a9426f84c306b640742a9902705c201f46f081690186019c100886b107e17943434201904a20bc100883e86b70d1402682a5098621841ad807d070e030c718882f065e21ac41186fa870f0e1c197882e870f007c58c83450986208c15c86cd0dc60d1a1adc04d054a318c430816508020e1c1e9886b06b620fa244ceb108bb030c1bd44038efa212a1e9c01f10710e1e6f9810f0f090a96218804c843f3be4366420183ca08d418182a5168e1c8c39e86bf0bb61a4c10087dc8127178c049419d88ce0d6a026ca9b043e0634026819d070e211416e8b6e870f117443082dd0f71067602683870f720b7443084e503390e1e02687b9063a3c2c02687b905ba1d5c43042538596065210fc04d1009024e1558626809b0134049866d00fa0b7410f83d304a629a453a8c63143a0d6e155861c84a7032c6318253144229f41558fa684a7032c1f7837b0142289a10fc2dd04a619b403e835b01561b6c10f860b14d2287452e8a730c0208862d08886843f11cc3af8387137a14cc53d8a210442178c10f905c870f100c1c380a11435100e0508a24870f0f8427e8b270e15094e33689e305ba19b403e83d313ce02844e74093809a024c336807d05ba094c3b483d312520e1c47743d38cda0cf41658f0b05c612ca1c3c92f127224342f282ab0c021cba129c66d00fa007c26e831d11de02ac7e8835b0db608ce4918937121a1684111c1a103663152049c66d11ed0136336809300fa01340c689d9044628e4813818d0196291c51e845d0955088e03e8a4f031a28e40a78a47142e26ac316888903c30ccc12487b081af291c5198a4515f626aa049c66d009a063404940a184920aac59a409380fa024c6f99023204e12bc04789d9161228cc51c8a45135628f41f080cb0b4208dc22e83ef09fa1aec38587250cfa1bb42e48f5f0806164c03388ec812701f4186814f13b2024c810901d011e0cac5848a33142e29144d583e10492168411b81e50465024e4ec8a45135608dc584830d029e28cc51c8a17148a26ac51e80cb066609241f085a103ca11741f784fd0e121c2c38787190d6a1bb4390849d0806172c1e9838714550136336804d2046409c047891910ee24a449188ef126e23dc49781e507c2090c19785a108ba19ac111404d8cda24a448c807d0606411443b892311de24dc48688f707c2090c15283470d7a1b1434c86f30d4213f4047845d204224ba00fc01f09860784026809301da220c3fa81851021024e0f0804d0fd6411a026c1e1009a03b43d6825d03c2041402680ed003e131c2628939013e094c5e7404d83c2007c27c84c3098a130454d83211106378442e867304ba041406b80e90d72013405084f70b1612243e54069859a3aa200fc071003e07843de401f84ba078408284f700e21c6c04f8767002a019410985d909b6047c00f807f091a054c7a186550b062fbc5e08d7b1b6e015c02080930cf219c4034818b031a22b42b988a489b709740f0810509ee01c438d80150ebe220c32a87970e0a136c294874d09fa11ec23388a88f2f136c51e8b170fd11d363858de91356245c0c588ae8a532b1c0c588ad07c2229a0f0c52903c2097403e866d8ece041c0868ada8a530f2c29445ef8b262032294c5d900e208164fd897483c30f2c3dc807183c23f3412e8071020a07846f18205002a1d9c18b8ea909ee19b424681530a52062c30588ef126e2434497824117b114a630588a311a622544648601048214a20cec859104a21a40ce886a83c31e5c1028071062e1be4430825d020a03b427b88bf09121d3432681e1161e1fa409c81370bde3044620804d04de1f5a3a6c0ed062e1be427b8489117e0974082862f1c6240ac06b86b90e9a04b4026858b0f972ab45d8479780e21eb2102c2051f9a01c42ec9046840b176440b4071862e097416687970bb2081412e8fe3170201c23cbcea900f9081659082048eaf21a41fdc4e5107e1e243008756840b176412e8fe30f2e0fec3e5820513250fee2328264840b17644c883fb0bb21fec10289848ff709747f1879700e2162c1668aae87f73ccc2ec899104ba3f8c038823707f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c418c852b080100060678001024208141f1847903020004263876504661222102c00103022642090c18112a9033e23c804d016241641a28001098e13dc16e833d1d56033c3af81950c9a1b6c2c1809b05463994090820507c615cc27e870d0cbe18ac2ed8e18840b298c5128a7b06ee15e40d98ca6824300040ae8387080502c6090800102ba01340c68181040a291c05886d514650d5e59c8264844300040c68a2a819f2cdc74d40a38592028a000c04d09ee00040678357126e033c000804d09ee08841abc64d06931b3c176858884430d24067804d000241641108349019e24e42f08ff10e82197c5c2905c8693033c00084f70c9a0d5416689048443242448586d5120d033e0268f89126e08840268001010a38642cd9061019e09c478a4221809a07a60f3852a819f3e2431780851c3213742cd835720c214ac22c80ab1e2a0d240f48f2711be160c057800b000e2b541e480ad095e0b7406782210ed20bf2228c45115810006026808b123201340458841009a022c000440b8992102a265c2c915e510ce237843284cf0c3413344bd89921fb2259c4c91f4d128631f8b0284c30c0c130447389962c420f5c31b0df1070622d856283330c0c25e41918fa222d2082c4a1138d01be12e810480db0a340f54001809a2ce40b68085038218d40f9813109ee194c0558199122a064448888f10d1216843388bcb00de00040364199926e070431a84f70ca6013459c80ab11ee066449141c1838206340908a46838324e4090d04b009902c659c807c809b070402680b10302252a058c1c1016204841afc26b11dd095603383db016d07060e0818101620484135891f0966048400f84f704aa1e540d48f4703560d7c003851b0902392432689dc84ab007c058812104d612cc2398901120623e412083e304a912ce05881c10242007c18e84d91fa20604135890508e7160c1358e33126d11c62bc82bd1e9901ee272807a854b11e41f184e51f76088a0e0c1c1009a26420e0c1c1054a0134238436d8f2a0db47ec8ec116b911c65438992880319347b441c182421364058831d054a013400f8fd115c22642090c1c1024220920e0c1c11f9a02c20e0c1c10302048447741c1880204860e0812110bd07760a8882f03ba20fa0b4c4c309ca05a21eec2cb029508ce5bf89548243070442981c108e6013400f823308e204841ee41a58cbe0692090c4e90f0604821eec4c3106e20cc82187450de62a2441842338466070400f88391c62030c1ee44719012205436a880e846707040268b2b102d087e10f87ef03f22eaa10fcc810a76339a0cbc1970299077619a88d68383207c0588fcd043e02c427b864d1fae007c026821f09ee19340ee85f9046606840e042338bc2178c53a41c1991e070454541dd91ba284450781dd0e8a1bcc1ad8232843f02c47e684f5043e060449b421f89ea060427a847101620c7410f84b31219087e49485e3043e199482e447189ea007c23844f581623f34026801f12ca239c4c2897901960f7226dca75054e289a260c2bd034215d46378f471a4d12ce1658ea9170e23da238c18112090fee6b28795191d0f762f182bd0af22d547f542a78bc60aac5b5421f8616068410f42818baa09861969050843f0a9c13040b18162212c0268187102e02c614081650cb20344041804d0afe0f741fd89a3202640044d4801f132e22243a286f309ea02c458289a1134e0f8410f440b8bca2224746840a87f712cc2608281200215fc1ee804d003e0fec26d821f04ca2cec405421f850215fc1ee821f009a404c238826489b727dc29489f287f7359c5218a3113ae1eec1fd421f843e2742259c2810cb203440b280830965130614090010afe0f7402690130cb203440b28083003e255c49f896d12e625ac44487450de613d40588b05129a2bec4b844b3960a02ba1eec187050240042bf804d003e0f7449e8947128225244a184e707c2260c42b43dd850201342bf9001030e23641d783010cb2034406181650106007c057808f160a0f7426d84b3098215342f282b910a115364b089590a532bec25044f587b6191a26dc18712fa263c4a984e707c20cbc2d086a10d3e406435d44c1930225ec57d894e8967007c0ee863b10f217944b044ab8902387212ac5770cb90426084825488cb0684482445182b60882200c04d12950fee19b823706b62bf451f42a5809a0a921eec80712750d6e27386d6854b007c4b24281809a0a0448c818112e90a060c3820484fb03e40ac8ece846725640c088fa8443135c25f83a7158103ee24083f109ea04442288ecb0ad6055c3178aa5074a145c8318a37050e2cfc1708b42809b013407d822104662182129ca37165908ce16e875b0f71088607d804d09ee08847e4826b0402193441183ed0f890886119833d09ee094c11080fb107d08ce07d87b8844303ec11084c704fa21a423383fa84470aac3008494844303ec40241e18286065203dc46500f503ee026801f086219b403e810f01f62c2c11089e7061e18b44978a21137a3fc40a781e08443013400f866d00fa043c07d8b0b0ebe13140ce8a1b07ce0f7450c410f89ae37cc8118661021e12bc04b8b6904aa2b9c00e85491df503ee02680fb04422c2c53e42218cda03ec4f7807d086224e45328a27098e092430082210d5a0a02110c7091512296a07dc35b003e) (q (ReplayFast.packedGroup 6 0x18d412e832500ee39540438de1002204341d08049009605440c0885e830b0c3c2f082811439060638f82b90f6d0546213860b0bf227341f38cc1189636342148dbf028a167413f8d2e824b000451141039112216a038c82f013201c44354099800a01343a9884a803f023c3504005902e001400f809915a613540818e55068a208c00284d5003e02645698103090a395415c830f0c5a0d1c41286bd03020772081c2b9068a217c067860901860494411405988d62b8a002c0011026000400f809912a206140a8830f0c5a20ac3ac85e1057221540488e552016208403381e5046a1c8c37d88b30d7a1afc24985950d0a1a6435a86930d4a01645b68eb7049a092c0fe81030b4a00120c2c00112a220ac42d82b9047218220c0d00b01c2042404481130291054e0008c6481af030c0674099905e026400f80d71ec6030c13580cf10bd035e04c801f061e212406b88451caa402c411881d00ce079434b863881af132442484d50d92033c3a180c30d2a1cc46f08067064a208c40e81e50e21026604c801e819f0fbc230837a813300042f0884710c609ac42d888908c21d0403ec65f0ef101ee00089ea803f21ac417801f00e321a47e4885f057206642f184610d82197c315857310a5007e425886b09be3ac40688165003e192c01187a701ee0d5200fc00104d629bc1b2801e80df0004530405f80022902026c00110cd007e0008a23054e2632000c06f009a000400f818f030e0634440888f11924004441865900be409c46a88a10186231445187df096501be0268001003e063c0c381c3111d013600f87b50003007c000804d031a1f3a00fc01f031601c403d806f02a601c406b801e80df01c400f818b02ba033c102806e80f7007c0ae87ad00e301c404c804c80e301c403e8221009a0c6478580010f5e2184037819d107d01c6038801e80df007c03d87ab031601bc06b8153802a070c464406f803e01ec3d580d702a601bc00f807b0f56062c0e1815d019e0c3444c88d3117a232436c88950f82139c813858703ca08dc451808f066501be0c581c300de232418c8aaa82a7007c0c5807b115d035e0c58aea80f7007c026807b01ae02661108f8d1fc6026206bc001030201f440b407b809a097403d82211f1a026602681e709ee3384326407b803e08840268319000221ac4348ab30f1215d4000804d0f5e218423384e5098e13f4385870f0e1a1bb4390865f0da617343bc8b5b10bd01c60008181102d007e00f84c505be01ec04c81850f5a035c0388403002a23ec47e849d05122404204835a81af06143d680d70ece097404f802d1102005431a84f70c9a054c24681391821061644081850f5a081c03e838681af2bb44404099923201ee00f80d700f618d404c407b81ae0dd44258015147a007c0458a45135601ec51540d781ae3f3442c8a4901ae3f3400f82df06a207ac43089ad095201f206bc08b003e18d406b89d886eb2b1416fc45900022012110c001109505a6025804f1d35007e00f84f509d200048008919110224bc49b8185208e00542c388f7011e4004000888112460f842d0887708f60dd200fc16909d205a400084e5044212bc8008881126e061423490471246007c482847906b6124421986e10e560b7a00fc001003e01ba23cd001126e2414386865f05bf088c48f416989ca0884257886b100a212c434878902d21fe423488590e3e11e41ad849108661b8439582de88f311a4386865f05bd05a671880c3084e09ac1188c6310be05a441c42218a52139424f847909d200048008919110224dc0c29047124608846f181e9013e160c4828add1c6623ba23cc4c309f213ec4359053109621a442f8e370652116406c87f90112061440b847920362164417808f0b420dd635d872506e914a627a80010a5240047e68a468a5322044978185204e411a27ac805109621840f5881708b231b2257ca17107e3f34486449f893e12bc274ca4709bb3f3449c44af8002400448c8881126e0c7423482c50aea248c1f0835b0e1e1c34390865f0c56176c70c8b430bde23ba24fc86b100a212c3c4849f107208c4399806e893f119c71880c310d2139427e81690e1e217c3908fc90ff2061440b847910b220bc2d0837485131d9c1fe84b102ae0a2458a449d88d2070a24cc0851c751226121882488f30c6c381446582aa037c1648f0900062c1a22cc08b009910263858b0d11d1100e577818b030a236a169c2d306a90cce12483330dca127424f849887c705fc4c240c981ea220449483e301922c7a200c2e320810f9e3008a1682e739947a1804b02e50e861088174844302ac11081c3000211a427b8af10b420e821f1c46511dd0e86213848d0b060a962ba8db08443070c0c5893683870004110807d1142007e0e1801e8443088400088d3117a131427283e107cd0886000822107c6131c000846711a622f41ad870f0dba1b6421384f7091a22e4152857306ee228c1d0866106d239942c1844087c700044404387800213dc09788db00e201ba1abc0830811081e2628ff10e8a1bcc4918a89123d01c60388085040d033e03780cf030221c2110d00111a9081645e86d51171048675a88c8819f01bc03e8884816318043144001809a00041ab8001009a02c482c82651432276c16e80ab0a42182c52986db0c02221a058c2210003013427b800103ce) (ReplayFast.packedGroup 6 0x42449485e300b2247a084c10912460f5447b83eb13d10286305877280fb06c448240198002006453c801900fa29f40a881c3003206747ae8f7f0eee13cc05084cd0df608f44f340a191e608f415c86090112249200cc00100fa0064541801902a201f40cc8f7f09e624e43278f5b0141066600c807d03ba006403e8938803300040e18151003206940a78e150e8e1b1c0cc89c1167227aa0d2c00110e9053e0008932803318b40e1815100fa193c00c814f1c2a1cec3a087470dde1b1c369819902fe06947bf8f5d0eda07020d2c98512aa12144bf8979113611ac43f401980fa193c00c8f7f0eda06da00cc07d0386054400c83eb0349070e53d81c300fa2a12050ca27014229d20eec17f1325070e000815100fa2a0449b8e150e821bbc36987470d8e1cec0a7862d02063dfc7ae87bf03831ab415c830313c628748228e870c0208520dbc9290f6624320d2c4851d71054603e8a1114120004506807d120a06c47bf87bf02a102261f581b480fb0004007808900fa24140d281b182fe25920d2ca0f14121d847bf8b391cca182c07bc9f1139202ac4ff8a010c0216846c4407d80fa00040078485151901f607b810300fa0676497817f131101f60ce81e9034900664738929066211842f1807d0031069647b817f12a906760cc86bf0d861bb4390819d12460d7448f419d8da60f8a081c99102fe24da07bc001001e1d847bf8b390c16399407b848502aa040c52f8a5313ce066e1ae8aa90331040e055819b139e276c08189de833708f40cc86c30d821c8432f819b14320d7450d419b8c02088c4898d0082ab29ec52c8a2514c6040e300877281ef0c0c06b80e114d224bc51089e70196178c11e828081c3038448688f7125208f404340e181c206644e780a113c5038635f86c10dda197c3698a1d0446294206bca7b144a29cc05089368113266c000800f01121d847bf80d7090a26f4477899f014226e206bce65136a26f430589af0ada1dca044c94b02fe23ba03bc001133226fc44489b680d301a44ad85df12c501a62f0826c80a301dc26a800510c20144034407980f22ad44368d270c36373a03cc5db0e0e21b46da86211a510146002886102aa01dc27884d50c5e3fdc71b83ad097e0fd47e4832900a214f42fd83b90c91014603b832900a2192471b84d5000a21841dc8ff680a301dc7e48f31204a001443084f109aa38c41948e3702aa18bc7fb808b075a12fc1fa836301a206c4002886109e2120c2d38715011211040258051045a208c58d407781c2022c0028861020601e406b80010ae2099441a80f700ee216c0d28740820703847e486550f3a40942bd40e1800a2184081807981c2120403c4103800206740cd808b000a21842fc8a6d036e035e81385530206035a0dbcdd104ca0e640ed83fa80f305940a48e1300f21f1a0cec651033719540008fc90a7e3ff43b1884e831f07040c78a15072a353a0c7c39d1a8905be0008a56820700044238821046a20aa07bc001106a0ae442340dd988605bc5f840d7800220d4415884710ca20f46ff885a80ef000441a810310c901a627884831ff100460008f54800b01dc190800500d2004204cc6fd068d004603b900501ae026406e8a4b0021037606b8077200a0c8400281e708ca004404c40d7846201da049c46101ae2d3203bc83900ee09ac002804d01ba3d8c0618753012603dc18785e1019e28744c2818784920aac351877481ef136c4c940dd9ec6034406e833b0c96008c7e980f70f4d024e7b180c304d62fec44582cb0bf2024c2f080cf02cf29cc26089b881272a1453a8187138901de002804d02ce08040cd8077031e18044b38a2509aa0cc404985a3143a39544cf419b80ee0f9c0c7c04d084e01dc30581670c6a193c2f08ddd0bf212143b687551b85059e03b804d10d600140d188171f9220fc153885e81270cc415c87b3019e182451280c304863784192881a810f024c3f8826080ef066c002804d02ce01dc7bf8087132226141dd8f53031d021e434804d000a059c03b85e103360cc415c808710e620920cdc005009a059c03b8a4509aa066c54389aa83370c946f080c3019e28e20b3c33f1efe13547e480e1090a059c805864f05ca1444256841d1d8a152c2fb8e2917a501de0268f7f00ee264403b804d1efe022c4c98e310186252c0c38984831f11842f1877880ef01dc43441818bc611846e081451a6101de42f8077010e0cc415c83030bc61184244834700fb01f43604087800a0cfc02684d502aa0c940f38de10186217c2f18087048e148c17f864f0bf22e92043c33105720c0c2f182630d4a1afc00c407780ee3f245234077947201dc2308a471c6e38c406881b1205600142138089036e021c0a28bb0810f0cfc1348fa305e6095c77e819a80ef013400280770c8a28e42f18a47036e004c0aa833f064a079c28c808703361c740c085fb0c8506360008a82831700044c641878bc611842714185800227020c0c1af005e037433d4151940a1ecc4f84005809a40140028838821b118406bce8d097902660008864802303b400088470022216a038c0011419004600087b31079001606b8011009a001408680e113c5004606b809900220014038804d1efe043406180e10fee061206bc005009a01c406b810d89aa13cc398878b1bc100460028071009a13543a98f7f09e6))) (q (ReplayFast.packedGroup 6 0x1d410881091d35026e0438097001e02bc04d81098de20b7419e864d090e0f4c1a9409b8162021c057809f01560c3416e833d02e6025c04d8371090d026e19e800f03c205dc548809b1dbe08247598eaa8137026c1c883891ab1026e6bf83991a79025e0588087001e042416e8553022240845ab8653061a02ac04d809707ee36f400e89f5072e358a084c0870232003c3268108820b09fc5a5810482133f5c1aa87d30056042208cc0870232022621880888233021c0078653167a04620a9c3031a050466015860b0213054c2c18dd2810f04642418f7f016205bc1c384850ec23d740558e65010e120c305823d0212288452f835d03361c9c50486c7200a24bc183878682132ca450d83770212142c6c54087847a1684299825f14ba0abc30084950f66021c39a8a6514021b1c2698dfd0f0e0c1c4914119816200fc0b78387047a3dfc7ae81190c160a3c299825f08d62f62147cf5d015633a43b081191cca3d74055838f19ad097e2d08a1a8327328c6a9821d17c905be7bf803f070e3d7405884d107d63fdc5ba80ab0c1605bc1ef8a3282df369c08dc3e714790466241819281630a3c0b780b10c7e247c183811914320e1c08d87870d7a1ab412f81891171097e50c82af01fa04445298601050902c608c8a1902de0e1c147811b135e0c1400c845b04be247c15787870d82197c0c488b9022215d40588a5284bf05bc1c389af03ca046450c828f065e08f4800888314b627fc2cb825e823305bc1c3828f065e08f47ae83410e7e14840478119135e3adc34e86c31efe22e43918189056e247c21789fe8237046c0b784f302ea023c0bb834106560bb4170889d007e0e1c1478a190ee20ebc327891f060e1e1c35e86991d6e14ac4d7428f82de00fc515411b82de00fc08d83868327409c0888b73059e052a08cc16f0cc213cc1a08177023201cc7c1413d8b2e0c4c1968243055a3e8208dc23d1455041e2e08d0280ab04e460a403f870e13cc0838df30aea00fc48980530f8100fe7ae9069121e046c19e8173020e025c47181190156160c04d834502da35fc01f813d03260fac1e0868b1b2e2f14334838d00a904f609c813d182a3494019828f190a071c65a410782363d744878097013641a407e833d070e06ec08386250e9e0e8430580ab0b060b4c2ba83ba8743168448987c108fa0e821ddcc151b9604e475a42d3815614cc5108575036632d2083d069121e041c04d83eb10dd09d613a82d282370fac48790690236026c43743a1874214ca1dcc031016d0e863088a1a870f0e1c1d083eb1d910e861d0833d02e63d741f589df13ce276c1ef83770ae6160c6b44387870e3d7444c83bb07720e841b58f5d018e23da1ddcf5d13c50ee67ae89df07420dac7ae88f7070e3d7444c83b91eba3dbc2ef83bb0e821bbc2398533204e273c4ed82b30ae61d721ddc3b9062a132400c845b0742243c04783871ede177c39d87410e8a1c64377866308e6101459881610936125c1eb83d907be0eec159875d007e14da1ddc01909163d7481389ca87730e843bd8f5d13dd0e861d084f3077205dc1dd873e87733d7417083d5075e0ee21eacf5d070e22621ddc3871eba22647ae83a10ee2193c21083b9831223da1d0cf5d13b10e1e1c3848300310e1e7ae89e713be1d8473289db07be0ddc7ae89e71efe273c1f5860b1d0908160fe800f0409035608580d51fb9081e10a8207150e092a1bdc1b7150e070a17ccdeb0b55082628d8b7a811b056404e83c1004900a6012809505f20b9c0148593041202321bacf4d0c6d0dae3a9804d06d61d4c1b3c00f0c990d8e1ad822081bf001406f8861022e051a1adc2c300bd0d464b78a8f0b7a17146e2434796360754199c1cd18a50c960e68cb6837f18bc1918a97068213cc0ab84d30a5a14942c6858f0c0e40ec5e784bf0ba60fe44148013037d06e619f8605037100060008e4e861b000457b43038002275216fc00116c1003e000800e808b0004022402b800200aa153c00114d90a260008f4885030004448427f8002265213cc001112d09b60008a7e84d700044604269800229ba131c001137509860008a78832700040c9425d8002257a12bc0011315093600089988497000444f42318002280a111c0011415088600088ce842b0004465420780022332102c00110410806000899c83fb00044df41eb800225120f4c0011349077600089b68387000447f41c1800223d20dbc001126106c60008a6a834b0004540419da03e1a320ccc0e70be2107a0aac84b0306205a0a8cf590099043e26a8dfd00a104261bb83df1ad9040e068876106cd03de318863307d1038611d82391091035e1708f128113004402f401989a21d42008c00100320044044800f140e24ac53b82b91c2a1cec3a386ad0d8e05fc391898713ca09e43b38a1f02a61c02044c01101123d7450489e714f6294c0cd8a5e81130674008c00100fa003c00c8651034a19b400081a5001e035c044823f0021035e00081530c161664683408983e6043a03ec07d1eba3dfc30580f701ae0384279808881af3dfc06b8f7f0ec21214732815481ef01f47bf860b1eba1d845078e6501ed01f600c810300fa0ae4084817f02a226143698b350dea0b645994151848612144bf83eb12f211ac1ef8cda8213090c15c88e70662246c35e86c10d321ab432f8775121a) (q (ReplayFast.packedGroup 6 0x57416580f5099a0a8c19f8135141e178436487410e8a1a9c3318f6d04ce16040658f5f048e2ff455d8ab905fe075c0fa81e70eba224a09acf5d1bc618d42fc815d059603d41518135118a05f44c241358bbe3dbc3a0865f026a13442ba862b08b61184592850e826b177c3ae80c7181217145fe402d804e0b2c1518de31f9a24dc0168881120a24a41878b8c805b378c01382cb1f9a2414440802d026a3b247e68937125e11bc2f08a870ef223bc3968de91cfa164c24c413587d600b2080cec1016d00b6016821b029d00b631a864c804f378c19f8f3d1d52389c18e802711de00b449b8a87120900b648181531269009e754831d02022a140808135005a3aa41728f65011e0cfc171829b01fa009c1808e2714c6270c4c881a1057a13bc2f08e150e761d0434286a71f8e05c2080cde31c4e3aa418e813502a6040454389b48203378c0168e271d520c0418e833f05c60a6c17280271eca04d407e808f02a605a427781011c2a15d42f082bd0e761d04342865f02fa05c4315889505b2116c54a8d1e8203165c188873b0e861a1434a817105b604020b4ca871295054e4e281a104821a3a09acea9063a047e6f18a111bc6389c4cd8de3141e165c18887430e4228041208b5f13fd02be1118597141d00b619f8f3d1bc63aa4171831d06320a6414d822715ba0444057802d00ca0ad4103811903420aec8328bf9048203140db411984ba05f40e140af8cea02ba088c3eb0169042619f8f90820b0cfc2704097812e28a42da85b91b91027e007818c80af027c02b8766820708dc6814101848207fa075c0eb17aa071c5e840eb83b6074a06cc0d9073a0e6c47040d9826a0e7c1c78d688113022452240cf894a3c6a050cec906e5026e04d839d0fc5006600c8a6681371f8c1ca838d1a7102660008fca812f37546e685bf1b5102265ba89d8810f129c769403b9b5a374401d8d6480fb21ec7fb40458906245449680190112011410a809907d640041ab80871119011600c804500fa06dc203825680fb00642bf8019090a011421388e512423dfc3b08a251cca026c48e4045811200642138345010e025c2698fc9090a01f40cc84ad1f6d006600c893702fe011204cc08910f901165398a59132206940228f7f1eba026407e80a106ee298a050c46107de28944f682af0c0210d437f86b3050902667bf84270c1613cc7ae876102ea39945318377144a27b43008f81036632a2022c99111a606240224019834a026400c845b02ba02241a280a114e6033c71b8e3102062642067c3ef1106283c218865908ba263a050c88d0ee2400432740198132069400c899081371804050409982ba02248008087950a24dc04b83311106021c1a28309141e0ae450785e107d60ebc2bf86591d720b8c17085f9018605140a080cf030e293468b8a25071a0a6c4b48d0c810f220c50785e10c7e109c1a2889307d6020c32c8eb90186033c46180eb082e10541e288b71176164c1048f9b06ee021c4594097836e08541e5800f068a195c50782b90afe06c42fc81810cb1022602281831321021e1bf8c7903ea2ee2022c869010e025c02283410dd624da022c869010e025c0448a25126e0404156813108de29cc300832910d240ac213860b068a03b406c8a0f05a21bc47d78d21184a2f8c35685dd0a162d643958d191a1e01143144097868a193c161846f010e04c42138345012e026451286011b8634cc168893701da122a04cc427126e02642ad4097884e182c1a087c3070a0a4c6888d23012e0266276848a812f24841bb891c810f02240988427068a06dc0d8800f06b6195c07684ed04da283c51282d10bc2021a044c1a501120d0449b842f0dd6283c2318a8481133d741f78a25159e24dc4f6863f13860c1411a82ad14c613ac04c8432810f180469985d11a6101ae278848315ad01061228021848207a200ac021067a010400a8173013e003c04380b1016a02bc1db864d012d01963b3809f067a003c02bc64d032a1e341a94041801e1934055830d0042026c00780b11d56340c0208d8b072237347a3823b020901060b48e631cd608246e685c11ba900860078021061a02ac0444021801e194c1098343013e05bc38e8e2900ca079c11485551cb204240f980b102da0214830868102222fcc6c28bc90082015c010811900d5042672c80b120c21a0408440658336021c0a78065001e063404f876702a6047c03f80ae8337027c04180ae82df021c01382e5075e05ba0a9c4cd0335026e043809b061a054c441816f82de053a0cdc221030a017c09e812482df08840c4805e82a70d0c00787a28137003c04d833d0f45026e043809b110602ac00786531a06017c11e81c1031209e204dc00f0ca602c404d809f045a39646c580b5015e0edc1c48d62823319dc33741118b820e446c3410999b20e4467b409b8ece0ff42258015013e003c3298087016202d405783b7012f12348334087810e19b40554087810e2c8404b40898ca6054a043c0870136025c05585530111025e0438097061a0d0c04f8767205202bc03f8210812f021c00786530162025c6b18399071237346c58cbd0ac240841bf4097810e003c3298d030162025c6e6839d0b8236a41da8dd4812f021c00786531a06025c76d8c1b02122f2c0af8431029d04261df83b71baa170c6d4409b810e025c007809b00fe) (ReplayFast.packedGroup 6 0x6620cbc34500a100fe22385d6802b00fc00a41919646003a0c7c119207503c600980f082170fc42f485af021611420c3c80102fe21120c0c80502fe212a0bac84302fe1ffa0b4c16910d105c671f80830ff105be434816b86a22a3c0c38a8f0b7216fc67c416990b216844174167847209144f041618ae602c20aec18f0161006600c8a3482330464269804c82a7000c79683a9154904d61bb80b082531c7c430411f8ade047c5d481f7176d047e0fa81f918ed014e02980b081b3036405841019eba03de00a81a48137026c05840f5888202c206fc32102d5035623e80b08197192c7fe8b2e8163099442980b114b101ce796827680df02d43944009809a003c326800906920132004c04d06323da403d83191e82049418c835306aa0b341518f691d563d0417682eb001e053c0c5807105be01bc0c68315099a09242f086a901220a0c13482610902035422a8bd705da00240398f9501ad01ce033807315b2030c33f816080db01b450740c989060522062c0c10319018e03182fe8183003c02640af8592037a04fc4f11f6d01967c28f5d04ca027c1f58ec9004e3d74057812b00ca0bcc05a80b71136160c04d841500623e5c582409f87d63b247ae809e815f0fac7648f5d090a027e44d858301b20992032c3eb004e3b247ae80651fc604ac12889e880cb019404f84cf011a0cec82f848513d2033c20f8159008602bc1b785f70f3e3144714834b032e08ba032c9e91d92009c7ae812b011a027c19d905f02b23e5c1f982f704b202d44bb80c10a02019477080b680cb104c715806481831cdc1b785f6815f151439b84230a020a1a04fc3eb013e02d419d84151d9225dc7ae858300c9027e1f580b5013a02dc1e080bd01b60cec267808d20be009c7db84b114aa0d2c04f83bf0a8a106a04fcec90c162ac420c858300f1023619d835506a60b8c04683eb0d9627a428a84ad02860514060408d8676009c13a40658136099202cc51f20e5009e19d806500b20d3417281091c4e02bc1f58fcd013e417c7ae80271bc6040404680c9019603142f08935131e05f43a488d10d5e08ac2a48485052a0522065c5271db903262fc806d018b0af463781a1138502361f581011d9217e403682bd18de331c0eb85831a4d01b62f085e314e10166013833b0522016418c8e2d0aba1d2438e808d00d901661658065015e3f347ae805911de3d44449405980ca027c18580c509a2009c14582cb0522019405783eb1f9a027c7ae833b0222023407b822b05ca0d4c49b84cd026a3b247ba8059118d031603280af0676417c54240af9f9a019419d905f1eba02bc06482cb1326031446a40c980ca02bc04f833b20be378c7138152818b05f449c40af813e17847e680650676417c7ae80271bc60fac0578e27020203143a4811e818b0fac26885e11fee13c47648fb70bf203d4064858308b6059c065840b04ca305c1c98c08815f01941f584d1013e17841878fcd0676417c0138de305460a44165828b0222023407b852f04560b941a980af018a3b2409a8929171a220208fc0c5015f157c2938209015d03de19d85650e921c747148fc101ee0d2c2e74111845207bc11640c59dba181c28f87910afa02be1a88a8f19e616e467f409f9f9a2bfc6f1809f00ca3d7405782cb110a0a8c19d905f12c6009c2ff828b0522283c062834b022224f4716855d0e3a38a42b2808d01ee173a088c575062a2b244ad83110b2e09043a082f90cbe0f6c3148ec908de2572062cde306763e341a982e502ba08aa04fc0af0596027a057c0650676417c08f409f9bc605f44504069831605f40a74065801e0cec3c9806502e2027a032c09f1bc601a4032809f1bc6003c3268fd7034a05bc038406986f623ba02bc0af049900b63e481cd039d009e013800f00ae0632013c027005a0cec82f82cb018a01a426e40c58676417c46a406982fa00b47ae833b20be264a016c0270596378c016806902ea05f40888de3004e0b2c016806902ea0cec82f8f5d054602740b4822703220604714871d0bee0fac7648965099a0c5406285e10d92347c3a282470cc60a840b0812900ce30243d285c3183106467ae899082d33d744c880691bc6009c165802d02ea06041f58f5d02d2160c132847d05f905a6266831508b6160c132857902d20d44547818799de16d4678416982d2283a0c0c3eb1bc63d744b2802d062a13342c9863d0e8a198c6f18027059601a40ba80c51ee505d645083eb1d92133418a88c900b30a8c02c41698bc211c431d40598bc218ec46987410cbe016445c411989a6003a02bc027005a01a431a833f00ae378c16586350c9a05c408c816882bb381c38e81ab06c104660ae817d023205bc12b41718c6a3afa0b7c15d150e0ad20b4c24b042a0a041b68fb480d300b40ae8635004e0b2c6f180f50bf205a40b78069054e05c40ba823082e3378c31a82a70bf2057416580f5018e3072034c16f02d2378c31a80270bf200b40ae82cb01ea3d74034817102eb031460e41718c6a17e460e80c702fa256a034cf5d02de00b46f1863502fa01a20b7c1691bc6009c01682cb02de0fac2688fc30a2905be31a85f902ba03d4153824b1ef209aa0b4c027005a05a46f18635054e37dc3a0865f0bf2057416582a301ea123c0c8862b181e15e43a54169804e00b41f581359eba0d2c6f186350bf2)))) (q (q (ReplayFast.packedGroup 6 0x13c404c83f107ca0ed41d4864f04be09da010c0ab00422a641198cf0804302ac61e80dd011207cc0b38b1a801f025c04f8583005606940b08097001e010c81380991ba20084153402b8076025c0078fd7008602641f884810536418c1b884d7076a160c3ed802b20c2010467b409782a2045c0268483042a3e1c10380c90296040c05186051fe6398a037c291019900ee0378f9d015e01bc04c81170182013405b80b500b6069401d8481095615240f3809d060500ee05b80b500b603dc04b81011426012c2b080ad054e00ea04bc3bf00623b5c1b9871d012d079e1188cec815f3f5c037c06f090602bc084c2cb00f902be037848300fa160c0378481022e04240578e5901363b341b9410980de120c2c180af1cb2026c2a382830a3a146c2d88027009902be2408117053a10f404d8f2d039501be08b806f02960b2c0818ff700fb0304328406f822e3964037829d059601f432a406f8886094c3028e63022e02bc1c1814b14260b24165805100dd02be08b88ab1fee3b240a480a31fe50266057809917f609d40f340998132042432741e7815e120c08b82730bf1042608480af021e079c0578483022e0524139858318fa3fcc8128e6301e9079e0578099090613c42698641022e0fc42298f8b0bce17b430290751cb20fa40a583a50b220a3408880aa821302bc04fc483013d02be04c804d001e02bc2fc8f330ca102be007811709020f743284099850e013405782cb05920a1c00785f91c56149c240802b1b6e33dc04c80410386079c6c281091cc502be14380f70532013400785f90086008605780208203085c080429b81ee155c0104299822e12040a542879eb20a6416482870bf10a662418ee6852b05f440b426d857e09b20cbd005032d0a4e6b88217034e3614147c3b91dad0a2e242828b1ae2069c10b8d851dae00c405b826b84d621a2145c48505260a3c1458d42852713fc365428f83fe160c6c2428b876e0ed47968c7b1776361c0fd820b10490a1e2698f8684eb11fc08b83dc84cf079c3ea822884bb099c13a424585ae097207bc0f700990386070824510d10a161de89f8850705ac0d2404180820692140cbed0c2a2faa080c1011a9908162f08204814f03546f8406189a2029c030805b079109d613a8d4884ff04dc00f40018002340a113c50b044d09e628d8a1284ef142455e4275836e35aa136c0d50bc22be20fbc1f7136509ae0fa885884cf07040f78d3a84cb0fac80442618306007a12fc2e70c91097612f81ef04b9097e68481ff1a2509760d38d0a84af30dc0f78c28849f07046ba42399e86052211acc1f038e308210bc1c103de350a0f2c58301e9067e0f78d9483373d0c07a417982f2073c0d88d74832313c4212884d0b51063e0ff8d4082f336bc0e18d7c82e305c46a881b11aad05c60ff80b11b5d018e03184be82db360c0db8d5c825f08e453d40ad837202b2051c0a30906045c164814a8147013405184df029e3ccc59e8121831605fc02f41038946129409040a3814604646f1865081470d3c26f9027025d00861a7816d034a160c0158d2b19ee0d8c18180a3020600820b6c2c7059204ba090ceaf089d040e0d28657048a2a4a080c1b71ae102461f5805d842e02d2016c02d03aa14e200fc7f9002b04844698091111e040444c8103112a079400a88af046a0c14110877107d61344151816d003e1a6c34e86930d86193c3c382b90c5e228c450902703360c8c127819f00ba2a5a0b6c2210122223c2798015115e05e41a082af1145048646981610241007e4698103112a00544578091111e040444c832f003d048600a8091111e08843b8864f115e040c44a83050202226411a8e870d7a1a640b686c10cbe1b0c39088d307d61344756845b0c5618a42ed81211d9223142f188a1031e164c3f285c682db234c0818895002a22bc048888f02022264197822109e60d040bc801f803e22f2081cf850441024600a88af0442040c44a816d0c7e02420b6c16d002a040c12b88948207040c46a8015115e0cc4469817f11021fe444185a31141040e3fc8015115e4004048c17f11010056110825d112a064444c801511aa192c46980ab0fca040a00ac8d30322226445e8015111e024419b825d112a08840b883cf1101064612e88bd0442097c46987f907d602340328191118a115c46a82090bbe07d40b08edf1b31097e11087a111aa097444a88bd0ff20fac03288d3118a165c0fa85df02c236840ce8d9484bb08847c287f884b3079411b8780802b234c00a87f884af022c09d425184a2186c3098be084a32fdc3108be284971c741b94247800a218211cc601144908c60f48ce282eb05d4407422b89e22a92053c0a9014e011c834422786ce0fb210dc00706e5043636f80b4818f031c086405d953e01741e3421589aa00147c388608427160c0fa813502c235a2086c10d1ee108460b08868840f21ec7c34187830e2042070c0e1104d07166528ccf038a31d203bc6350012093470a835f00ed02c61cb80b083ff0e6405841f587be02c20f9c475016107be1ca80b083d30e6c05841e188da02c20ebc46b0161074e22f80b0839f0e4405841c3871e02c20e0c38d016106fe1c580b0836f0e2405841b1873e02c20d3c39d016106862bc80b082171204085407d890601f20cdc1bf018102be0d380ae80230d14008419989b2) (q (ReplayFast.packedGroup 6 0x2f405183f8826301c4060800d026204e40f58415076e0ea40cf8abc83d7304c0e78c02833f00d405e871701e505c60a983690b0605c40cf81ff044e37220cfc58302a607fc0cf415382a639640f58cb3039a33ba0f5c24d02a60804006904f1cd6001c76b81eb07520332126c1530b06355a100cb8f169e15044754153840206c42b8824d02a6391c19341538362069c1268d91001a03240a981db190109360d3800d02fa09340598f2d03b63182126c00d02fa086c2098da112d239b210dce6504360dfa11bc0a3015e0424732821b8a36086a0bec07101820ea40be8abd086e39941bf8013205d08060d3857102e235241138d60826f04dc6ab81cf1a7504de0ff8136831f073c0c741f7839e069c6b741f1818a00520dfc1c30362360a083c1ef0382350204bc58301320054083871d013200540428293012e073c6ce41079e5a150c04d4097812e06fc0838dc919ee07dc6454107837e0f346e640ff85ae20a416a407b813201a403d858301b101ee04c807b01920432020c041046d025e07f8097020d05f605080c1081a2af209bc1b71af9041e6ea85bb19f903fe6e48097812e16cc08340979b9a16dc67b404183860102024c0491b0a07fc6a14087897212dc0434049839e0122043c40f0ba5017609a8200808b011451d8683141d01260db8d5e802b063404b80af049a007c00a898903e205f44974015831a025c057824d010e25fc0c68097015e005400f80ff010e093402e808d026e0ce41a982e30342311c71a82a10a62012405a4137831a025c057824d002a0174086860b16fa30cc0c68097015e093400a805d038230e2043c097026a0634057824d002a017400f810d026e30d200ac18d04a600540c68251010d005604b80af0029094e1288097015e09344ba408782fa021c48c4251812e02bc00a8097015e09340c1818911ce021e04b80a1010e2b7a02ec08d00b9093604f80970112028424542458d6e0912124c247025203741064243821a026a11dc10f041908de67281cf19a108ce6da81cf1af108c60eb8db480bf017c66780b119c908be0c4880482ab22c458d413b82aa04ea115c0c90f8e111c11041b3819a03dc1f883a9036508766568db1043a2f9a112c60f0b7216d46d7422384a20a045ee41f583ea21a2110c06902b6386a10bc3f11c950856051815c841b060440b420783e6061a102c195154605920bfca9902fe08fc47741978ab201e2000c19700010806145800080c301840004191832200020fec25b000107c6132800083d708ac000409181220002065c0cb0001043e087800080cb0194000408d811a00020f3c77b0001078e7e0800080d701ac0004087810e0002067c0cf00010116022800083bb3e1c00041b5836a00020d1c1a3000106ce3c78000834b2b5c000419588a600020c6c50d0001062e1068000830b1d3c00041678ed600020b2c3e50001058e6f7800082a341a40004023804600020a7d05f00010496487800082431db400041098dce0002081cff7000104063d0800081ef3d6400040dd9efe0002068cdfb000103367648000819313c400040c58a020002060c4ff000102ce23f8000815f121400040a389060002050c4cf0001027e2798000813b192c000409987d6000204bc51500010226289800081031444000407b8a1e000203bc509000101c6282800080df140c000406989a2000202fc1b103fe333202bc00109e20fac05b807f016a026c05083bf0762146c28e816b01660a12028cb1d1f61013602681ff03de366a026cd5d034e352a00dce6b1de5002601d84be800303040c6800100ae00240268051029e12847fa801b024a0aa4134401b80e2000400480f700d2017c02680c10f460bb402b831f0102058c137801a80af015c0a7805180a2002202bc0c100021e6403d81a5030a08dc0d28583018205843268cf6801300040048fcd0099002611080c10112416c0a780f7051202240268009018201bc013833b00ae07f40f58e5d04020934316831500ee178419a824905561cec35886b51c8a1a1435680c303c607743ba8263136212040a480fd200e15a202bc08900de0cec0268027029e00242c181a50182025c111805706221d0c39082410aea20342e38cef07b6167c1048fd9016a2a8411281f0812f02240a780090b062ecc0d2406f829e022404b80c100f600242c181a5047601bc100824d036615d41028c9719e6149c0de406f818201ec00481a50476160c2ba806f1766088a04bc0890596017a044c14f01ee048203ec3391bce3c2a037c1a5009a165c12c825505f1017e0608fee80a305f407b818a8003017c06081a50ca600040608653018a017c02880f700de062c02681a5018205fc0a78b41030a165c67e820902ca0ebc32c8e5b05c20b940688b05045d01be0d2805f00a203dc0268243031606145a0817f029d0006000823d00f5014607b805f0316060c11040418362334a01dc04b1ccd00060558000805733740f48ce4804320941208868801f0084007810900fa0ce40ca4021813e003c01d85090906010c08b814b05920b2c2c1805100560084241814909e216a407a84b513ea09f2010c03b001e120c08b814902960b24165809f00a200ac7f9806f0b0614242788f7f00860264731851b0c0a193c5a990151c3209f47c98b0103420082015c483022e003c01d814b0596) (ReplayFast.packedGroup 6 0x182c0058fe3004e04a46d54027803602bc419800b803602bc01980990022009c0468fe313d2010c06281590016226c036807100a2160c04d406d8bf2182c097806d1b5500d606e860a803b0584118401b80f6160c01a8033003a01cc00d8d930c1604a40aa4035803a01da00dc2cd003500762c180330596052c1aa801d00de03641c28e4700f9007603982cb029a0d946f18035029602e407c84110226007478582e9044101de2c1803300f6391c0bc886080e7160c07a80331c8e01cc1658eed070a01f2039c58301ea00cc44d80330c16160c07a8e4702ba0264055812900be05a40e68cbe80d71f4c019c58300ee02644348033059a01cc6c982cb00d6028c2ba80bb07e206441a340bb8bf220cc64381d519e501de01982cd00e6364c165806b014603240da80cf0bf2064403b807990661b4203bc0a300f501ce03b803300d6028c07a82cb059a0814039407780660b2c05182cd00d604fc10b80738bf2057404c80f5084a21a44198575064a33ca031c0a30192085c1b8810a8067010c05180c9029a052c08a803301420c5c069806904420774222806301ea0bac03940338146052c08a814d0172010c064835900660394085403381f200d401980f51cb2072a031c0a3029a052c08a80d301c60c5c08b804300c608ac0cb406382b6032407a815d088a113403b80790176018a00dcb9100f605a403d80e70bfe006a073c2cd00f62c840548355013a378c05580a101ce161455b8bdf17ea18845f440e7859a0d5404e80ab014236ec69686230c42372c0ce8dd6803705a46f18129059a0d5408180770192039c18b8e2505d63c741788b210152027441680a10296045400d84bf07ea17d40ca410380d2040a073c0e701560b34692861b1b61039e05582cd02d2186430b8d1c814302840cd80af179e06641da80ce8143039c057814d059a193c050410b8456042a050c583015e01ec07380a107960774090886103860b3411c81be838702bc6fa41bf80f608440ba813503ae35ca0cfc64f0101066e05780e7042e05242c1819a832b2adc111418f83f2209206dc58301b505fe245807a82d7082c0b541798c161c7c0df823282e309246bc416d81462dc20b5c21f1049059616082b11075057e0c7816c8267028c123820c8237027c106404d814608dc026407f823604cc03f40f183aa076c66e40ef826a0f4203fc07f1862069c61740db8166057405880f5042e036c0b283f10142032455e83a5074e0eac1d680ef01e20df428b8e410c9e03da077c0b3042e057407a80991cc614d42b581950bfa00cc105802100bd036e0b285eb07e202cc05080db0be603bc064858301ea051455e80b182be2e0c0588b4882bf06c40ff8b44828b0e941d383e906fa007209cc1370146021208dc11b180207046024137807a0e0443088690426216208fc1010915046e0e781a717fd025e0fb8d9b0382360a01ec11b020202dc018c03106e6147c21c811f016a010c023803d1dd603141df8096823f10fc81e851b0089046e1c0809a820f095c0ff81a7184d01368278f7b009904060578084817b0a54402408580a6007a03fc1c1039e30da03ac0990169019e059810c80af026405b4019813207c2008c5830132028c12180af0032004404c80b5008a146c54e81d0808b02641dc83728023160c00c8011008a3c2c05780a301320ee41b98059080219d405b4011803202bc04c807f1e5a0ee42ac8fb1016e02d402b8067010601d433a8011028e40e414b80d280ff0064022c0a3013202dc05a809b1c8e012c724856b0cea0a7200cc099016e02d4057808500fe006416682cb035201141df8ed7157e0dcc08080710a362a7403686d0808b006404c80b700fe021416681a901461f4c16581ef0132160c04d804d1c8e04bc0b081c48033026405b807f010a02bc00c8f2d1fce02f200cc099016e028c00c83bf0b06090a00cc099016e01fc0a2865900ce02bc05e8ed700ae041c008c0a3002202bc0228018820f026405b807f015e0dcc28d8ed7010a02d405182c90c1a2a7410d810702362c6c11f856c820f02640fb8cf503aa322205ec099016e01fc04281450cb202d40a180af01461f64086809b017a047c16487fd13d21bc40bf8e350236041a08fc099016a32f40e08099051e02f405b81ef03aa39bc63940bd83de07046654057801a010c2df85c3013205ac0e08cd300ae3c0a038c0990b0605ac05a8f3f00e2026a02bc09900ad01c604c858302d60ee41254057816a3cfc02b400d817a05c4038825d026e01a476b803115a2047c0068088823f01c40b8811f1ad6070c6c8411f82e207a4127400d80e202f40b8825d026e01a476b8031078e12ec01a8f2d001a04c409c81c1023d04e67098d6b177a301c0af81390ffe1f9c09a80a310c104de0bc813700e207040e18d910166218409a817104ba02f476d8c07015e04e43f94179817a05c4038825d1ad607a41278edb015e300c09c801e823f082c08f8824826f05c4038825d017a003403d817916c604da0bcc0bd00f605c4038825d001a07045bc8137802a04c6062828f0f5202da05ec07102e202f40d381c11af902f66ca81cf1ad501c60b8858302f204dc006807103d604c404c83b71c26007c0518861017a08446be40bd839e04d45e1815f0ffd01c60218071018200d420a83b707520ecc55e851f033e))) (q (ReplayFast.packedGroup 6 0x3603d8019081a010c5b28413013200340fe8b4305ce04c2006c64f00f6006c04c8015091601a40f140098016007a003c0070b06311a003c007039e30d2003c007001230ea003c007038230d2003c00d03de30b41ed8e6b209e001c0c68ed6801b069c6234009959606c40ff8c4102fa30b2001c0850012000c6c980a11e59000e001801103c900262c180110006002406c83b701e90026001801101ea03641da801b0082082c01040038b0639640e880090046000c2c18013001e001c017809500ae001c01380071dfe399472c8f9316ee05442978381001a017a013ce59024a2c0455b82f4801f002400580230b06004c72c800f004e00a4092855d005900a672c8383009638e479f851b0a5e06bc0548061067a080a013c023001e06a40d6826f0a3614741c18e590b060bd40048125001600a47508169042201546f8400f81323e7c7918a128013008c0018583002639640048099003601ec01e802b019210dc11081d1048a0b5481380388013160c0048e5903a100262c18013001200ac44d80328013008c2c18013001200440078215021e0b3c137816d004e313a004c0c90046000c16a82d7001211140918221027603a408e400980460b5c16a80030b06004c72c8069007602c40198035067e06e483a89fd001100ee16a8e5912d203fc01a8341015200b601682f4807301d41c1804b0159008e011803780220212016c0531be100a619d80388047004c2c180231cb201ec2168c7f006e00b402f80290676099c00680390706012c05281ed1cc100e672c8567045a08a438e82fa801b01ec0ae80c91cb201a40a8812503ce11141c18209097e00341d6818f16a100a60058e59085a0324034802902a20cf45618445157900a60548028801301ec72c80090072112408282a1145e0e0a01cd01500760442004c0c9009e11140048b00806f01ec00985830046032472c8069085a072c0ae8c7f008600cc0248037009e111411084bf075a00e416a82d70246037c09d404982ba010c72c80690ad641d422483a507560fa42a88ef7051a044201bc07b019216bc01a82cf05aa0f2c1bc8206806b003c19f80fe806701ec070805e804739647bd8f43005601ec01188608057004408f402398fe06c401140139dc6396403480130132006c03d802d009a0ec405b4029814e03aa009ce5900260ed40148f2d020200d4015803303d20122014ce59005221a2009c01302de014472c81d1076e01647968037035a1e6c40183c30202035c39b8163095a1b7c7a1886105ea05ec43482fd03c205246f8405980a20edc1d4836902a639640168069085a2c6c1058b5103f2016444d822d01922a9425f8373088a0de47c9405990d21a4440c40519cb2146c2a78e63070610b458d82ef009e08b40b7817d01c22ec40058151014d004e009851d1d41004e77f800700263c0c0648e59005a0dcc0a2812715490136080848b1e5a10b421d4049839a32aa019c1df005700cc01540359dde00cc672402983922c6c0ea85c5066500960ac8025078200a2019c1b1034e336a00dc07b0023004400d8583013204e200dc0110146002c2c1801b044e092401980dd0c160e0404b4033801604ca00dc035023200cc044809f003500ce2c180350022028c0268049006501360608119076a1dfc1d4808703f90126051801101ba182c1c085830016028c124815e806b002c32780af006a3cb42c180110286076201ac58300920e04008c5830016028c0088099018200cc06e80d106f205dc124860b0dbe0b84176815f044e0264057800b1e5a0ed41db820f1046341a008c1a100a2004405180350016028c028801104920132028c0a300a225a46cd810d0016028c1244035806a006a028c0af01363cb40788c608067089c005810f014621840ba805d001608447bd82491ba5009e0058175004e028c1c0822700ba2182013c00b004e21847a181be804f00cc005804310d20584007802702ca061c68d813f059e302c02880f51a9e1bdc1ff8c7f04e236ca028cf2d076a0edc0b540338016010c0eb820710c2009e03180e50192042a011cc7f046a10ac65c81c71911006e11d800b8b06006c005822700a1002e019806b0046009c005826b015605a46cb86191a2900ce036805b0046009c005801b015e00cc389858300b21aac135816900e2089c1a788331bb101c66cb8d150c3e3692035c027001601ac00d406d804e00cc09480330036182c013800b00d709ac05581691b4e089c6ed405b813a01461aa8023804e006c02d8227015e002c16682cb0046160c30140238b060a7c0de81bb0a364094003802306e6014202dc06b0596009c01981290036160c026c04d012d009e005801b0132004401382cd0596160c05a8f9f1fc23e040e44027804e006c04c8583007a051a013c0990016006c0a080b7016a054402d85830cce0742005c33b029e006c013822706763f547c6800b0b06006c05785f9006601b40848e470a3606ac03c406d8bf201a403684b515ce01441db83b5001a20cc1088c87178e07ec41240518bf220cc028406d818217e4419804300d201441d484bf172a073c5b34051842236040db8d5a804f009c005826a804f009c2c1801b015e00cc09b80510a0e17e2028c0270036010c0058583015e014418b84cb04f5014610888331b31009e00d80af004e3f8c2fc40278066) (q (ReplayFast.packedGroup 5 0x40058005003e193c0044005801a217c005886b0992001c0008005045e003400388690116409c412813d107d002e006800110be0014005801f001a001c00781a3045d003e006800708ee00dc434882f047a05a40558ce88017003401b88690aa605a4055858303e60a92000c00d000e0d1440b820d001a001c0008260800b001c005800d10c2205c006834503060604002801e801700dc005800d015605a4430885f10b220bc0e981351aee413c72386df0436003a005c00d068605cc005885900060034430813503ea217c0e98007068a010c0ab803700d20de40b380fd011e0624009801f074612fc01f8170801700340018007068a00dc0348081100a068c3274007801a001c4258003001601a400f8011002a02041628020802b004481380b31bc6000c006885f0016007c41c82bf00450046001800d002221ac01581a480230034430800b003e005442f8011100a3a5404580c30126209200ac00d10d2002c00f886108de058400a8805099a09b46f18838802b00344348161011603b441287e11071001e0068019001620fc00f82b3000e04940a881e7067a0dac023886b100a005443081290c4a005c096846f00223f6c0c280bf10be176c0158736802b003400381e710d6055c005801f107e0acc00a801b10bd001e001800d0016007c41f82b3000e008407b885f0047006c43580cb01790086006800b003e03544348161013a21ac01082270036217c2c180db170606ca00dc00d0016007c06a886902c2006a010c00d013a21ac005801f01aa21a40b080cd10be006e2ef84c90eba0dd440285970116209200ac1b301b5001e0068129000d004e0e980ee80230c5406340098022062a001c00d0026002404f80bd001a006c009800908de21a40018e410042005403780c50b0605741df8224802b006c009801506721b3a010c01b00260024237831b002a0ce41a9800d10d2000c062808b104a090467440039c52000a00dc00d0192218200ac00d0026032404f871f000d004e00680c90026091c08d4013802a027c0094007800e0024589800d10c1001e305800b0256001c61c8c23001a21a42e285bd0b86311462487391919001e005812b0c16002406a8c3f044e001a00cc00d1095005600682611095004e0068816801f08740ff8192801b160c03d80990272003400d827f020d003600d801f013202dc04180150086004c00683b900f6006c00787a91dd600c4079807e801f026405a801b0432003c012401580f6006c064801902fd004e03d809900ce026413c8044801f011c553400d81320a3c03d801b003e3b6c0598019081a0034032804300ae3bac0ab8091154d) (ReplayFast.packedGroup 1 0xd00060004002803710d2014c00f80dd01f604a430588610b060072001c003006e001c1a28069033d0016003834500d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22385 : (runProg 6 (evenMask 217) (s22385,get4 s22385 0) p22385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4761 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1119,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1119,Z1119⟩,⟨Z2157,Z7259,Z2157,Z2157⟩,(R u60 Z3009 60)⟩,⟨⟨Z287,(R (R Z4920 u63 63) u127 127),Z287,Z287⟩,⟨Z1382,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1382,Z1382⟩,⟨Z2272,Z7547,Z2272,Z2272⟩,Z3456⟩,⟨⟨Z522,(R Z5123 u120 120),Z522,Z522⟩,⟨Z1500,Z6430,Z1500,Z1500⟩,⟨Z2467,(R Z7683 u88 88),Z2467,Z2467⟩,Z3733⟩,⟨⟨(R u16 Z781 16),(R Z5294 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6624,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7784,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4808 u8 8),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1170,(R (R Z5697 u63 63) u127 127),Z1170,Z1170⟩,⟨Z2186,Z7326,Z2186,Z2186⟩,(R u60 Z3068 60)⟩,⟨⟨Z340,(R (R Z4990 u63 63) u127 127),Z340,Z340⟩,⟨Z1412,Z6146,Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z7586,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3543⟩,⟨⟨Z556,(R (R Z5168 u103 103) u120 120),Z556,Z556⟩,⟨(R u93 Z1532 93),(R Z6478 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z7716,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3829⟩,⟨⟨(R u20 Z894 20),(R Z5456 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1839,(R Z6700 u64 64),Z1839,Z1839⟩,⟨Z2797,Z7809,Z2797,Z2797⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4849 u8 8) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1214 20),(R (R Z5746 u63 63) u127 127),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2225,(R Z7382 u64 64),Z2225,Z2225⟩,Z3195⟩,⟨⟨Z455,Z5037,Z455,Z455⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6244,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2329,Z7630,Z2329,Z2329⟩,Z3616⟩,⟨⟨Z595,(R Z5214 u103 103),Z595,Z595⟩,⟨(R u93 Z1591 93),Z6536,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z7739,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3876⟩,⟨⟨(R Z986 u84 84),(R (R Z5502 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1971 102),(R Z7021 u64 64),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2853,(R Z7831 u64 64),Z2853,Z2853⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1329,Z1329⟩,⟨(R u60 Z2245 60),(R Z7504 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3335⟩,⟨⟨Z498,Z5066,Z498,Z498⟩,⟨(R u93 Z1484 93),Z6382,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z7663 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3684⟩,⟨⟨Z696,(R Z5243 u120 120),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6582,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7762 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨(R u20 (R u4 Z1009 4) 20),(R Z5568 u120 120),(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨Z2038,Z7125,Z2038,Z2038⟩,(R u60 Z2959 60),(R (R (R Z4720 u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4771 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),(R (R Z5642 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2161,Z7269,Z2161,Z2161⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u102 Z291 102),(R Z4927 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨(R Z2291 u124 124),Z7555,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3470⟩,⟨⟨Z541,(R Z5130 u103 103),Z541,Z541⟩,⟨(R u29 Z1504 29),(R Z6448 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2475,Z7689,Z2475,Z2475⟩,Z3758⟩,⟨⟨(R u16 Z789 16),(R (R Z5302 u63 63) u127 127),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u4 Z1822 4),Z6644,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2708 113),Z7792,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4818 u8 8) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R Z5712 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z7356,Z2198,Z2198⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z350 u103 103),Z5006,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1416,Z6178,Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z7603,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3569⟩,⟨⟨Z560,(R (R Z5177 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1536 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z7721,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3854⟩,⟨⟨(R Z930 u84 84),Z5462,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 Z1951 102),Z6950,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7814 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4855 u8 8) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2232,Z7393,Z2232,Z2232⟩,Z3209⟩,⟨⟨Z475,(R (R Z5046 u63 63) u127 127),Z475,Z475⟩,⟨Z1442,Z6270,Z1442,Z1442⟩,⟨(R u45 Z2335 45),(R (R Z7642 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3620⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5220,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1639,Z6546,Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z7743,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨(R u20 Z993 20),(R (R Z5520 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u102 Z1975 102),(R Z7026 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2864 u64 64),(R Z7836 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4636 u103 103) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1335,(R (R Z5842 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2249,(R Z7509 u88 88),Z2249,Z2249⟩,Z3353⟩,⟨⟨Z502,Z5089,Z502,Z502⟩,⟨(R u93 Z1488 93),Z6395,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z7669 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩,⟨⟨(R Z721 u80 80),(R Z5258 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7770,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4083 u100 100)⟩,⟨⟨(R u93 Z1076 93),(R Z5577 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2055 u8 8),Z7154,(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z2979,(R Z4734 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4777 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R Z5652 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2171,(R Z7277 u64 64),Z2171,Z2171⟩,(R u60 Z3054 60)⟩,⟨⟨Z320,Z4961,Z320,Z320⟩,⟨Z1395,Z6062,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z7567 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩,⟨⟨Z545,(R Z5140 u103 103),Z545,Z545⟩,⟨(R u29 Z1508 29),(R Z6458 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2484 u80 80),(R Z7704 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3762⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u4 Z1828 4),Z6658,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2731,Z7798,Z2731,Z2731⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4830 u8 8) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R Z5730 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z7364,Z2211,Z2211⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z5014 u100 100),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6200,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2320 109),(R Z7617 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3575⟩,⟨⟨Z565,(R Z5183 u120 120),Z565,Z565⟩,⟨(R u29 Z1556 29),Z6502,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z7731 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3861⟩,⟨⟨Z934,(R Z5483 u103 103),Z934,Z934⟩,⟨(R u102 Z1957 102),(R Z6975 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7819,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,Z7494,Z2237,Z2237⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z486,(R Z5052 u120 120),Z486,Z486⟩,⟨(R Z1462 u124 124),(R Z6354 u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7653 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3642⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1655 u80 80),Z6560,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z7749,Z2574,Z2574⟩,(R (R Z4011 u8 8) u100 100)⟩,⟨⟨(R u20 (R u4 Z997 4) 20),Z5535,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨Z1996,Z7089,Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R Z7841 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z275,Z4908,Z275,Z275⟩,⟨Z1348,(R Z5848 u120 120),Z1348,Z1348⟩,⟨Z2253,(R Z7521 u64 64),Z2253,Z2253⟩,Z3373⟩,⟨⟨Z506,Z5104,Z506,Z506⟩,⟨(R u93 Z1492 93),Z6412,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z7674 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3712⟩,⟨⟨Z750,(R Z5264 u120 120),Z750,Z750⟩,⟨(R u102 Z1756 102),(R Z6600 u64 64),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2628,(R Z7775 u64 64),Z2628,Z2628⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z1091,(R (R Z5597 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u109 Z2110 109),Z7159,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2991,(R (R Z4741 u8 8) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4799 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1155,Z1155⟩,⟨Z2182,Z7284,Z2182,Z2182⟩,(R u60 Z3061 60)⟩,⟨⟨Z329,(R (R Z4978 u63 63) u127 127),Z329,Z329⟩,⟨Z1408,Z6114,Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z7574 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3536⟩,⟨⟨Z550,(R (R Z5147 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1528 93),(R Z6468 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z7710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5438,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u4 Z1834 4),Z6666,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u102 Z2777 102),Z7805,(R u102 Z2777 102),(R u102 Z2777 102)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z1206 20),(R (R Z5737 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2219,Z7375,Z2219,Z2219⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6222,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z7621,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3594⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R Z5192 u63 63) u127 127),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1580 93),Z6512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z7735,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩,⟨⟨Z980,(R (R Z5493 u63 63) u127 127),Z980,Z980⟩,⟨(R u102 Z1966 102),Z7006,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2846,Z7823,Z2846,Z2846⟩,Z4527⟩⟩,⟨⟨⟨Z218,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z218,Z218⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z7499,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z492,Z5059,Z492,Z492⟩,⟨(R u29 Z1473 29),Z6366,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3652⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5239 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6570,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z7755,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4029 u8 8)⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),(R (R Z5541 u63 63) u127 127),(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨Z2003,(R Z7112 u88 88),Z2003,Z2003⟩,⟨Z2942,(R Z7850 u64 64),Z2942,Z2942⟩,Z4703⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4915,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1355,(R (R Z5856 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u60 Z2259 60),Z7536,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3384⟩,⟨⟨Z510,(R Z5117 u100 100),Z510,Z510⟩,⟨(R u93 Z1496 93),Z6420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2448 16),(R Z7678 u88 88),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3718⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1788,Z6612,Z1788,Z1788⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7780,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,(R Z4159 u103 103)⟩,⟨⟨Z1111,Z5606,Z1111,Z1111⟩,⟨Z2133,Z7204,Z2133,Z2133⟩,(R Z2995 u124 124),(R (R (R Z4750 u8 8) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4763 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,Z5633,Z1128,Z1128⟩,⟨Z2158,Z7260,Z2158,Z2158⟩,Z3041⟩,⟨⟨(R u102 Z288 102),Z4922,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1383,(R (R Z5868 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2275,(R Z7551 u64 64),Z2275,Z2275⟩,Z3458⟩,⟨⟨Z530,Z5125,Z530,Z530⟩,⟨(R u29 Z1501 29),Z6434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,(R (R Z7684 u64 64) u88 88),Z2469,Z2469⟩,Z3735⟩,⟨⟨(R u16 Z783 16),Z5296,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6630,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7785,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4809 u8 8) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1172,(R (R Z5701 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2187,(R Z7341 u88 88),Z2187,Z2187⟩,(R u60 Z3072 60)⟩,⟨⟨Z343,(R (R Z5001 u63 63) u127 127),Z343,Z343⟩,⟨Z1413,Z6154,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z7590,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3563⟩,⟨⟨Z557,(R (R (R Z5171 u63 63) u103 103) u127 127),Z557,Z557⟩,⟨(R u93 Z1533 93),(R Z6480 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z7717 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩,⟨⟨Z900,Z5457,Z900,Z900⟩,⟨Z1871,Z6704,Z1871,Z1871⟩,⟨Z2803,(R Z7811 u64 64),Z2803,Z2803⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4851 u8 8) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,(R Z5748 u120 120),Z1216,Z1216⟩,⟨Z2229,Z7384,Z2229,Z2229⟩,Z3205⟩,⟨⟨Z459,(R Z5038 u120 120),Z459,Z459⟩,⟨(R u60 Z1432 60),(R Z6246 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),(R Z7631 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3617⟩,⟨⟨Z601,Z5215,Z601,Z601⟩,⟨(R u93 Z1593 93),Z6538,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z7740 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3877⟩,⟨⟨Z988,(R (R (R Z5505 u63 63) u120 120) u127 127),Z988,Z988⟩,⟨(R u102 Z1972 102),Z7022,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2856,(R Z7832 u64 64),Z2856,Z2856⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4894 u8 8) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1330,Z1330⟩,⟨Z2246,(R Z7505 u88 88),Z2246,Z2246⟩,Z3337⟩,⟨⟨Z499,Z5068,Z499,Z499⟩,⟨(R u93 Z1485 93),Z6386,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R (R Z7666 u64 64) u88 88),Z2382,Z2382⟩,Z3686⟩,⟨⟨(R Z718 u80 80),Z5245,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6584,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7765 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4052⟩,⟨⟨Z1042,(R (R Z5571 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2047,Z7126,Z2047,Z2047⟩,(R u60 Z2962 60),(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4773 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z5645,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2162,Z7272,Z2162,Z2162⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u102 Z293 102),Z4932,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1390,Z6046,Z1390,Z1390⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7556 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3471⟩,⟨⟨Z542,Z5136,Z542,Z542⟩,⟨(R u29 Z1505 29),(R Z6450 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2478,Z7691,Z2478,Z2478⟩,Z3759⟩,⟨⟨(R u16 Z790 16),(R Z5303 u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1824,Z6648,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z7793 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4821 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z7359,Z2199,Z2199⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z351 u103 103),Z5007,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1417 60),Z6184,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),Z7606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3570⟩,⟨⟨Z561,Z5178,Z561,Z561⟩,⟨Z1553,Z6496,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z7722 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3858⟩,⟨⟨(R Z931 u84 84),(R (R Z5463 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1953 102),Z6952,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7815,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),(R Z5769 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2233,Z7395,Z2233,Z2233⟩,Z3306⟩,⟨⟨Z478,(R Z5047 u120 120),Z478,Z478⟩,⟨Z1445,(R Z6290 u64 64),Z1445,Z1445⟩,⟨(R u45 Z2336 45),(R Z7643 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5221 u63 63) u127 127),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1645,Z6548,Z1645,Z1645⟩,⟨(R u113 Z2556 113),Z7746,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3976 u8 8)⟩,⟨⟨(R u20 Z994 20),(R Z5522 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u102 Z1976 102),(R Z7033 u64 64),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2865 u64 64),Z7838,(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4903 u8 8) u63 63) u127 127),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1343,(R Z5843 u120 120),Z1343,Z1343⟩,⟨(R u60 Z2250 60),(R (R Z7511 u64 64) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3359⟩,⟨⟨Z503,Z5097,Z503,Z503⟩,⟨(R u93 Z1489 93),(R Z6400 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R Z7671 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3707⟩,⟨⟨Z722,(R Z5260 u103 103),Z722,Z722⟩,⟨(R Z1735 u38 38),Z6595,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2615 113),Z7771,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4084 u100 100)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z2071 102),Z7155,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2982,(R Z4736 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4779 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R Z5653 u100 100),Z1148,Z1148⟩,⟨Z2176,Z7278,Z2176,Z2176⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z321 u8 8),(R Z4962 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1396,Z6078,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R Z7570 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3528⟩,⟨⟨Z546,Z5143,Z546,Z546⟩,⟨(R u29 Z1509 29),(R Z6460 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),Z7706,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3763⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5312 u63 63) u127 127),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1830,Z6660,Z1830,Z1830⟩,⟨Z2734,Z7799,Z2734,Z2734⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4831 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2212,Z7368,Z2212,Z2212⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z5015 u100 100),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u60 Z1423 60),Z6202,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z7618,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3579⟩,⟨⟨(R u16 Z566 16),(R (R Z5186 u63 63) u127 127),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1564 29),Z6504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z7732 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3863⟩,⟨⟨(R u20 Z941 20),(R (R Z5484 u103 103) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u102 Z1961 102),(R Z6976 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2841,Z7820,Z2841,Z2841⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u93 Z1287 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,Z7495,Z2238,Z2238⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z488,(R (R (R Z5053 u63 63) u120 120) u127 127),Z488,Z488⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6356 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),(R Z7654 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3644⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5233,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6564,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z7750,Z2575,Z2575⟩,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R u20 (R u4 Z999 4) 20),Z5536,(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨Z1998,(R Z7095 u88 88),Z1998,Z1998⟩,⟨(R u113 Z2927 113),(R Z7842 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z276,Z4910,Z276,Z276⟩,⟨Z1349,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1349,Z1349⟩,⟨(R u60 Z2254 60),Z7522,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3375⟩,⟨⟨Z507,Z5109,Z507,Z507⟩,⟨(R u93 Z1493 93),Z6414,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z7675 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3713⟩,⟨⟨(R Z771 u80 80),Z5266,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1762 u100 100),Z6604,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u60 Z2645 60),Z7776,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4124⟩,⟨⟨Z1095,(R Z5600 u103 103),Z1095,Z1095⟩,⟨(R u109 Z2116 109),(R Z7162 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2992,(R (R Z4743 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4801 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1158,Z1158⟩,⟨Z2183,(R Z7289 u64 64),Z2183,Z2183⟩,(R u60 Z3062 60)⟩,⟨⟨Z331,Z4980,Z331,Z331⟩,⟨Z1409,Z6118,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7575 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3538⟩,⟨⟨Z551,(R Z5150 u100 100),Z551,Z551⟩,⟨(R u93 Z1529 93),(R Z6470 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z7712,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5442 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u4 Z1836 4),Z6668,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u102 Z2780 102),Z7806,(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4838 u8 8),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u20 Z1208 20),(R Z5739 u120 120),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2220,(R Z7376 u64 64),Z2220,Z2220⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5032 u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1427 20),Z6224,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2325 109),(R Z7622 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3613⟩,⟨⟨(R u4 Z579 4),Z5208,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u93 Z1581 93),Z6524,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z7736,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3873⟩,⟨⟨(R Z983 u84 84),Z5494,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u102 Z1967 102),(R Z7008 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2847,Z7828,Z2847,Z2847⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4884 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1304,Z1304⟩,⟨Z2242,(R Z7500 u64 64),Z2242,Z2242⟩,Z3325⟩,⟨⟨Z495,Z5060,Z495,Z495⟩,⟨(R u29 Z1474 29),Z6368,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z7660 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3653⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5240,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z7756,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4035 u8 8) u120 120)⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨Z2030,(R Z7114 u88 88),Z2030,Z2030⟩,⟨Z2946,(R Z7851 u64 64),Z2946,Z2946⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z284,Z4916,Z284,Z284⟩,⟨Z1356,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1356,Z1356⟩,⟨(R u60 Z2261 60),(R Z7538 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3417⟩,⟨⟨Z511,(R Z5119 u103 103),Z511,Z511⟩,⟨(R u93 Z1497 93),Z6424,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2450 16),(R Z7680 u88 88),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3721⟩,⟨⟨Z776,(R Z5285 u103 103),Z776,Z776⟩,⟨Z1789,Z6614,Z1789,Z1789⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7781 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4160 u103 103)⟩,⟨⟨Z1114,(R (R Z5607 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2136,(R Z7232 u88 88),Z2136,Z2136⟩,(R Z2996 u124 124),(R Z4751 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R (R Z5637 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2159,Z7266,Z2159,Z2159⟩,Z3045⟩,⟨⟨(R u102 Z289 102),Z4924,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1384,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1384,Z1384⟩,⟨Z2281,Z7553,Z2281,Z2281⟩,Z3460⟩,⟨⟨Z531,(R (R Z5126 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1502 29),Z6436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2472,(R (R Z7686 u64 64) u88 88),Z2472,Z2472⟩,Z3737⟩,⟨⟨(R u16 Z784 16),(R (R Z5297 u63 63) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1817 u103 103),Z6632,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z7786 u64 64),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,Z4183⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1186,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1186,Z1186⟩,⟨Z2188,Z7351,Z2188,Z2188⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z5002 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1414,Z6156,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z7591,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨Z558,Z5172,Z558,Z558⟩,⟨(R u93 Z1534 93),(R Z6484 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z7719,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3831⟩,⟨⟨Z901,Z5459,Z901,Z901⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6708 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2806,Z7812,Z2806,Z2806⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4852 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1219 20),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2230,Z7386,Z2230,Z2230⟩,Z3207⟩,⟨⟨Z471,(R (R Z5041 u63 63) u127 127),Z471,Z471⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6258,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2332 45),(R Z7637 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3618⟩,⟨⟨Z607,Z5217,Z607,Z607⟩,⟨Z1606,Z6542,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z7741,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3878⟩,⟨⟨(R u20 Z990 20),(R (R Z5508 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1973 102),Z7023,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2859,Z7833,Z2859,Z2859⟩,(R Z4627 u103 103)⟩⟩,⟨⟨⟨Z244,(R Z4896 u8 8),Z244,Z244⟩,⟨Z1332,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1332,Z1332⟩,⟨Z2247,(R Z7506 u88 88),Z2247,Z2247⟩,Z3339⟩,⟨⟨Z500,(R Z5069 u120 120),Z500,Z500⟩,⟨(R u93 Z1486 93),Z6388,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z7667 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3688⟩,⟨⟨(R Z719 u80 80),(R (R Z5246 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7767 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4056⟩,⟨⟨(R u29 Z1044 29),Z5572,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u38 38),Z7130,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,Z2965,(R (R Z4732 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4774 u8 8) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2164,Z7274,Z2164,Z2164⟩,(R Z3049 u124 124)⟩,⟨⟨Z294,(R Z4933 u120 120),Z294,Z294⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨(R (R Z2293 u100 100) u124 124),Z7559,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3498⟩,⟨⟨Z543,(R (R Z5137 u63 63) u127 127),Z543,Z543⟩,⟨(R u29 Z1506 29),(R Z6452 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2482,Z7702,Z2482,Z2482⟩,Z3760⟩,⟨⟨(R u16 Z793 16),(R (R Z5306 u63 63) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u4 Z1825 4),Z6654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2714 113),Z7794,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4822 u8 8) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R Z5725 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,(R Z7361 u64 64),Z2209,Z2209⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),(R Z5008 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1419,(R Z6186 u88 88),Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z7612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩,⟨⟨Z562,(R Z5179 u120 120),Z562,Z562⟩,⟨(R u29 Z1554 29),Z6498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z7728,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3859⟩,⟨⟨(R Z932 u84 84),(R (R Z5469 u100 100) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1954 102),Z6965,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7816 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4860 u8 8) u100 100) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1261 29),(R (R Z5770 u100 100) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2235,(R Z7489 u88 88),Z2235,Z2235⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z482,Z5049,Z482,Z482⟩,⟨Z1451,Z6350,Z1451,Z1451⟩,⟨(R u45 Z2339 45),(R Z7645 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3633⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5224,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6550,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7747 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3979 u8 8)⟩,⟨⟨(R u20 (R u4 Z995 4) 20),Z5526,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨Z1983,Z7082,Z1983,Z1983⟩,⟨(R Z2866 u64 64),(R Z7839 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4904,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1344,Z5845,Z1344,Z1344⟩,⟨Z2251,Z7516,Z2251,Z2251⟩,Z3363⟩,⟨⟨Z504,(R Z5098 u120 120),Z504,Z504⟩,⟨(R u93 Z1490 93),(R Z6402 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z7672 u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3708⟩,⟨⟨Z724,Z5261,Z724,Z724⟩,⟨Z1736,Z6596,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z7772,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4104⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7156,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z2989,(R Z4737 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R Z5655 u103 103),Z1149,Z1149⟩,⟨Z2177,Z7279,Z2177,Z2177⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z323 u8 8),(R (R Z4965 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1406,Z6080,Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z7571 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3531⟩,⟨⟨Z547,(R Z5144 u120 120),Z547,Z547⟩,⟨(R u29 Z1510 29),(R Z6462 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2486 u80 80),Z7708,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u4 Z1831 4),Z6662,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2743,Z7803,Z2743,Z2743⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4833 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5734 u120 120),Z1203,Z1203⟩,⟨Z2213,(R Z7369 u64 64),Z2213,Z2213⟩,Z3158⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z5016 u100 100),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u20 Z1424 20),Z6208,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2322 109),Z7619,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩,⟨⟨(R u4 Z567 4),(R Z5188 u120 120),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u29 Z1565 29),Z6508,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z7733,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3864⟩,⟨⟨Z962,(R (R (R Z5487 u63 63) u103 103) u127 127),Z962,Z962⟩,⟨(R u102 Z1962 102),(R Z6979 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2843,Z7821,Z2843,Z2843⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),(R (R Z4878 u8 8) u103 103),(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z5779 u100 100) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,Z7497,Z2239,Z2239⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z489,(R (R Z5056 u63 63) u127 127),Z489,Z489⟩,⟨(R (R Z1464 u84 84) u124 124),Z6358,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),(R Z7655 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5234 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6566 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z7753 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4023 u8 8)⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),Z5537,(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨Z1999,Z7101,Z1999,Z1999⟩,⟨(R u113 Z2928 113),(R Z7845 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4911 u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1353,(R (R Z5852 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u60 Z2256 60),Z7525,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3376⟩,⟨⟨Z508,Z5110,Z508,Z508⟩,⟨(R u93 Z1494 93),Z6416,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z7676 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3715⟩,⟨⟨(R Z772 u80 80),(R (R Z5267 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z6608,Z1765,Z1765⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7777,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z4148⟩,⟨⟨Z1107,Z5601,Z1107,Z1107⟩,⟨(R u109 Z2121 109),Z7167,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2993 u124 124),(R Z4744 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4802 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5692 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2184,(R Z7291 u64 64),Z2184,Z2184⟩,(R u60 Z3066 60)⟩,⟨⟨Z332,(R Z4981 u100 100),Z332,Z332⟩,⟨Z1410,(R Z6122 u88 88),Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R (R Z7577 u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3540⟩,⟨⟨Z554,(R (R Z5153 u100 100) u120 120),Z554,Z554⟩,⟨(R u93 Z1530 93),(R Z6472 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z7714,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u4 Z1837 4),(R Z6672 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2782 u120 120),(R Z7807 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4844 u8 8),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1210,(R (R Z5742 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2223,Z7377,Z2223,Z2223⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6232 u64 64),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2326 109),Z7625,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3614⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z5209,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1582 93),(R Z6532 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z7737,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3874⟩,⟨⟨(R Z984 u84 84),(R (R Z5498 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1968 102),Z7011,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2850,(R Z7829 u64 64),Z2850,Z2850⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4887 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1307,Z1307⟩,⟨Z2243,(R Z7501 u88 88),Z2243,Z2243⟩,Z3331⟩,⟨⟨Z496,Z5062,Z496,Z496⟩,⟨(R u29 Z1477 29),Z6378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7661 u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3656⟩,⟨⟨Z671,Z5241,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6578,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z7757,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4043 u8 8)⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),(R Z5560 u103 103),(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨Z2035,Z7121,Z2035,Z2035⟩,⟨(R u60 Z2947 60),(R Z7852 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z285,(R Z4917 u120 120),Z285,Z285⟩,⟨Z1360,(R (R Z5862 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u60 Z2262 60),Z7540,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3452⟩,⟨⟨Z512,Z5121,Z512,Z512⟩,⟨(R u93 Z1498 93),Z6426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),(R (R Z7681 u64 64) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3722⟩,⟨⟨(R u16 Z778 16),(R Z5290 u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1811,Z6620,Z1811,Z1811⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7782,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z4163⟩,⟨⟨Z1116,(R Z5610 u100 100),Z1116,Z1116⟩,⟨Z2150,(R Z7235 u88 88),Z2150,Z2150⟩,(R Z2998 u124 124),(R Z4757 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4770 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z5638,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2160,Z7267,Z2160,Z2160⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z290,Z4926,Z290,Z290⟩,⟨Z1385,Z6030,Z1385,Z1385⟩,⟨(R (R Z2289 u100 100) u124 124),Z7554,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3463⟩,⟨⟨Z539,(R Z5128 u100 100),Z539,Z539⟩,⟨(R u29 Z1503 29),Z6440,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,(R (R Z7687 u64 64) u88 88),Z2473,Z2473⟩,Z3756⟩,⟨⟨(R u16 Z787 16),Z5298,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1821,Z6640,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z7790 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4815 u8 8),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1193,(R (R Z5707 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2189,Z7354,Z2189,Z2189⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z349 u103 103),(R Z5004 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1415 20),Z6170,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2315 109),Z7599,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z559,Z5176,Z559,Z559⟩,⟨(R u93 Z1535 93),(R Z6488 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z7720,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3832⟩,⟨⟨Z926,(R Z5460 u120 120),Z926,Z926⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6712 u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7813,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4854 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5752 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2231,(R Z7387 u64 64),Z2231,Z2231⟩,Z3208⟩,⟨⟨Z472,(R Z5043 u120 120),Z472,Z472⟩,⟨Z1440,Z6262,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R Z7640 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3619⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5218 u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1628 u64 64),Z6544,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),Z7742,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3879⟩,⟨⟨(R u20 (R u4 Z992 4) 20),Z5516,(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨(R u102 Z1974 102),Z7024,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2862 u64 64),Z7835,(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4631 u103 103)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4897 u8 8) u63 63) u127 127),Z247,Z247⟩,⟨Z1333,(R Z5839 u120 120),Z1333,Z1333⟩,⟨(R u60 Z2248 60),(R Z7508 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3351⟩,⟨⟨Z501,(R (R Z5072 u63 63) u127 127),Z501,Z501⟩,⟨(R u93 Z1487 93),Z6394,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),(R Z7668 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3689⟩,⟨⟨(R Z720 u80 80),(R (R Z5257 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6590,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z7769,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4080⟩,⟨⟨(R u93 Z1070 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u8 8) u38 38),Z7152,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,Z2978,(R Z4733 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4776 u8 8) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1146,Z1146⟩,⟨Z2165,Z7275,Z2165,Z2165⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z300,(R (R Z4936 u63 63) u127 127),Z300,Z300⟩,⟨Z1394,(R Z6054 u88 88),Z1394,Z1394⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7565 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3500⟩,⟨⟨Z544,(R Z5138 u100 100),Z544,Z544⟩,⟨(R u29 Z1507 29),(R Z6454 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2483 u80 80),Z7703,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3761⟩,⟨⟨(R u16 Z796 16),(R Z5308 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u4 Z1827 4),Z6656,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2726 113),Z7797,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R (R Z5728 u103 103) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,Z7362,Z2210,Z2210⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5011 u63 63) u127 127),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u60 Z1420 60),Z6198,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),Z7613,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3574⟩,⟨⟨Z563,(R (R Z5182 u63 63) u127 127),Z563,Z563⟩,⟨(R u29 Z1555 29),Z6500,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z7730,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3860⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1956 102),(R Z6973 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7818,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4863 u8 8) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z5772 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z7490,Z2236,Z2236⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z485,(R (R Z5050 u63 63) u127 127),Z485,Z485⟩,⟨(R (R Z1461 u84 84) u124 124),Z6352,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z7646 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5228,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1654 u88 88),Z6552,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z7748,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3984 u8 8)⟩,⟨⟨(R u20 Z996 20),(R (R Z5531 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1984,(R Z7083 u88 88),Z1984,Z1984⟩,⟨(R u49 Z2895 49),Z7840,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4655⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z4906,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1347,(R (R Z5846 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u60 Z2252 60),Z7519,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3372⟩,⟨⟨Z505,(R (R Z5101 u63 63) u127 127),Z505,Z505⟩,⟨(R u93 Z1491 93),(R Z6404 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),(R Z7673 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3710⟩,⟨⟨(R u16 Z729 16),Z5263,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u102 Z1755 102),(R Z6598 u64 64),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2617 113),Z7774,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R Z7157 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2990,(R Z4740 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R Z5662 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2178,Z7280,Z2178,Z2178⟩,(R u60 Z3060 60)⟩,⟨⟨Z328,Z4974,Z328,Z328⟩,⟨Z1407,Z6082,Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z7572 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3534⟩,⟨⟨Z548,Z5146,Z548,Z548⟩,⟨(R u93 Z1527 93),(R Z6464 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2487 u80 80),Z7709,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u4 Z1833 4),Z6664,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2749,Z7804,Z2749,Z2749⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4836 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z5736,Z1205,Z1205⟩,⟨Z2217,Z7371,Z2217,Z2217⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z5017 u100 100) u120 120),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1425,Z6212,Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z7620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3591⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u29 Z1567 29),Z6510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z7734,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩,⟨⟨Z979,Z5489,Z979,Z979⟩,⟨(R u102 Z1963 102),Z7004,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2844,(R Z7822 u64 64),Z2844,Z2844⟩,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4879 u8 8) u103 103) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,Z7498,Z2240,Z2240⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z491,Z5058,Z491,Z491⟩,⟨(R (R Z1465 u84 84) u124 124),Z6364,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7656 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6568 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z7754,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4027 u8 8)⟩,⟨⟨(R u20 Z1002 20),Z5540,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2001,(R Z7106 u64 64),Z2001,Z2001⟩,⟨(R u113 Z2933 113),Z7849,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z281,(R Z4913 u103 103),Z281,Z281⟩,⟨Z1354,Z5855,Z1354,Z1354⟩,⟨(R u60 Z2258 60),Z7534,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3382⟩,⟨⟨Z509,(R (R Z5114 u63 63) u127 127),Z509,Z509⟩,⟨(R u93 Z1495 93),Z6418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z7677 u64 64) u88 88),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R Z773 u80 80),(R (R Z5269 u100 100) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1770,Z6610,Z1770,Z1770⟩,⟨(R u20 Z2647 20),Z7778,(R u20 Z2647 20),(R u20 Z2647 20)⟩,(R Z4151 u100 100)⟩,⟨⟨Z1108,(R Z5604 u120 120),Z1108,Z1108⟩,⟨(R u109 Z2122 109),Z7170,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2994 u124 124),(R Z4749 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4806 u8 8),Z35,Z35⟩,⟨Z1169,Z5693,Z1169,Z1169⟩,⟨Z2185,Z7314,Z2185,Z2185⟩,(R u60 Z3067 60)⟩,⟨⟨Z334,Z4986,Z334,Z334⟩,⟨Z1411,Z6138,Z1411,Z1411⟩,⟨(R u45 Z2310 45),Z7582,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3542⟩,⟨⟨Z555,(R (R (R Z5156 u63 63) u100 100) u127 127),Z555,Z555⟩,⟨(R u93 Z1531 93),(R Z6474 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z7715,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3828⟩,⟨⟨Z883,(R (R Z5453 u63 63) u127 127),Z883,Z883⟩,⟨(R u4 Z1838 4),Z6695,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2787,Z7808,Z2787,Z2787⟩,Z4316⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u20 Z1212 20),(R Z5743 u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2224,Z7381,Z2224,Z2224⟩,Z3183⟩,⟨⟨(R u65 Z447 65),Z5036,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),Z6238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2328 109),Z7628,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3615⟩,⟨⟨Z594,Z5211,Z594,Z594⟩,⟨(R u93 Z1590 93),Z6534,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z7738,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩,⟨⟨(R Z985 u84 84),Z5501,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1969 102),Z7017,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2852,Z7830,Z2852,Z2852⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1316,Z1316⟩,⟨Z2244,(R Z7503 u88 88),Z2244,Z2244⟩,Z3333⟩,⟨⟨Z497,(R Z5063 u100 100),Z497,Z497⟩,⟨(R u29 Z1483 29),Z6380,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7662 u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3680⟩,⟨⟨(R u16 Z682 16),Z5242,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7758 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4047 u8 8) u63 63) u127 127)⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨Z2036,Z7124,Z2036,Z2036⟩,(R u60 Z2958 60),(R (R (R Z4719 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4919,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1368,(R Z5864 u120 120),Z1368,Z1368⟩,⟨Z2269,Z7546,Z2269,Z2269⟩,Z3454⟩,⟨⟨Z519,Z5122,Z519,Z519⟩,⟨(R u93 Z1499 93),Z6428,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2466,(R Z7682 u88 88),Z2466,Z2466⟩,Z3724⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6622,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7783,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,Z4172⟩,⟨⟨Z1117,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1117,Z1117⟩,⟨Z2156,Z7257,Z2156,Z2156⟩,Z2999,(R (R Z4760 u8 8) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22385 ok22385)
