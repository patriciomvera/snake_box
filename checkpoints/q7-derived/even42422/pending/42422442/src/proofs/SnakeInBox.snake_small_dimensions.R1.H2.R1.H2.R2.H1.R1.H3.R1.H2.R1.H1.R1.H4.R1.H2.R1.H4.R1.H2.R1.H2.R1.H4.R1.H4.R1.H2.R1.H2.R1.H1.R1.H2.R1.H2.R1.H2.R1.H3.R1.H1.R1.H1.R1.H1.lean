import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 1099005862830047336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839069255) (lf 8560181059691454447664) (lf 5839069255) (lf 5839069255)) (lf 15369543845)) (node (node (lf 110511187370117) (lf 6715425574329711493144) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122169894) (lf 140751448113160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 1062968272603676742) (lf 121510062301325) (lf 121510062301325)) (lf 16577896691)) (node (node (lf 99516071190675) (lf 891797947497889800) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 936856484565254164) (lf 34638307581975) (lf 34638307581975)) (lf 12618104422856248672278) (lf 3293449)) (node (node (lf 119309428007061) (lf 15570526312) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074909) (lf 134153707094086) (lf 4094074909) (lf 4094074909)) (lf 6241755165) (lf 3293509))) (node (node (node (lf 2483134469) (lf 105563719991326) (lf 2483134469) (lf 2483134469)) (node (lf 15637881009) (lf 6051198663690790535176) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 936856486981173304) (lf 57729259970569) (lf 57729259970569)) (lf 16577781959)) (node (node (lf 42333143932939) (lf 116558702215196) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450033) (lf 17181016076) (lf 1450033) (lf 1450033)) (node (lf 1504262754990080014) (lf 1099005866386817128) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 134706416615604)) (node (node (lf 7822230220957885309074) (lf 114359612309516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 936849887629606934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798002144061571270) (lf 3473693)) (node (node (lf 10478020865789331144716) (lf 882796796832153638) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 134155988795496) (lf 12953575599) (lf 12953575599)) (lf 1827031) (lf 3408215))) (node (node (node (lf 1105927) (lf 112161863598126) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 17180983304) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 1098997068683182136) (lf 119310502109321) (lf 119310502109321)) (lf 15772246187)) (node (node (lf 7527046286980775231620) (lf 7527172396562072010796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 13959806990) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 1108019663248212084) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1112522164304265398)) (node (node (lf 118207768879251) (lf 891797947900542990) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 135250937036836) (lf 106115288719513) (lf 106115288719513)) (lf 1008925627905638600) (lf 3309863)) (node (node (lf 105014031999119) (lf 882806692436803640) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389105) (lf 140751985213476) (lf 106115691389105) (lf 106115691389105)) (lf 9445746397716005191888) (lf 3162467))) (node (node (node (lf 13355835527) (lf 1671244) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 972878683709046792) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1044953873959944260) (lf 15772246155) (lf 15772246155)) (lf 7449960495)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 1098997065864609806) (lf 134702322573461) (lf 134702322573461)) (lf 134704738771141) (lf 140753462083774)) (node (node (lf 7896026205551489900678) (lf 1071941933398343700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 13960151096) (lf 1564861) (lf 1564861)) (lf 1810643) (lf 3473719)) (node (node (lf 99517413499013) (lf 118760544624710) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266820) (lf 1107999868683468838) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047258181) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 1245208) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 1108016360619688046) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 118761215885360) (lf 127008023060679) (lf 127008023060679)) (lf 7986864231)) (node (node (lf 1006739467) (lf 100065759117336) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1098997065461956616) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 140751985492038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880243)) (node (node (lf 86321931657349) (lf 1107970729612066824) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104703966975552176150) (lf 1062963871201722388) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804250415315) (lf 3244301)) (node (node (lf 972878684850667668) (lf 16510050422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 15570960488) (lf 12953559197) (lf 12953559197)) (lf 14832804045) (lf 3293511))) (node (node (node (lf 4630814725) (lf 95669054717996) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230564) (lf 8707529810309797806088) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455614661) (lf 972886383511781432) (lf 114912455614661) (lf 114912455614661)) (lf 860263)) (node (node (lf 9887797121270128132100) (lf 95668115193886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477613) (lf 936845488911941644) (lf 4362477613) (lf 4362477613)) (node (lf 15034097868) (lf 1099008065410072684) (lf 15034097868) (lf 15034097868)) (lf 134705476960436)) (node (node (lf 1237015) (lf 1071941932861472780) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 936856484699471894) (lf 3825655861) (lf 3825655861)) (lf 9076798002144061472918) (lf 3490079)) (node (node (lf 103914386137229) (lf 1044926383417786406) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 135255768875116) (lf 12819292319) (lf 12819292319)) (lf 193520556818524) (lf 3539287))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 8707601867903835865096) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 1153051259327840312) (lf 128107132035209) (lf 128107132035209)) (lf 7315742765)) (node (node (lf 9961448981879698046982) (lf 117659287601196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1089971177462849682) (lf 8781388847497343172622) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12544200348022960848916) (lf 1153055660864077932) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7852597305)) (node (node (lf 100615582834823) (lf 1071941932995690510) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 14496874534) (lf 12416622745) (lf 12416622745)) (lf 1008925627771322520) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 1071957876786708536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728433) (lf 936849888703348774) (lf 141300197728433) (lf 141300197728433)) (lf 1153045214564909264) (lf 3359083))) (node (node (node (lf 7305658333200028598407) (lf 5829873772398985314328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 1153029265873731592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 140751985475652) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 936831195797438484) (lf 103915996881045) (lf 103915996881045)) (lf 121510330671253) (lf 3162371)) (node (node (lf 31337759301641) (lf 882790749182656534) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 17181376568) (lf 1564851) (lf 1564851)) (lf 1827019) (lf 3391803)) (node (node (lf 56628540203047) (lf 140750777180230) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 1098997067475222566) (lf 112713432342661) (lf 112713432342661)) (lf 7852564549) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 8707493781512778776584) (lf 15637733513) (lf 15637733513)) (node (lf 117661167575174) (lf 140751448440880) (lf 117661167575174) (lf 117661167575174)) (lf 6912794663)) (node (node (lf 11476770955) (lf 86871887822876) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 9003074032256896827400) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 1153051260267364422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679253)) (node (node (lf 117108257235077) (lf 698140415009931276) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 9076897043945958047764) (lf 135802102669463) (lf 135802102669463)) (lf 135804250415303) (lf 3195157)) (node (node (lf 1269787) (lf 828752501791981604) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 16510484598) (lf 864795044384964764) (lf 864795044384964764)) (lf 794719) (lf 3457357))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432214152) (lf 8707538817509052563464) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912455614601) (lf 1062963873617641528) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481)) (node (node (lf 95118293049477) (lf 109961766567966) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 972886380558991372) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1062977069904658536) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 47832447000599) (lf 698139315632504846) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 1107999867609726998) (lf 35737953542169) (lf 35737953542169)) (lf 119311441764505) (lf 3227941)) (node (node (lf 990895282651873428) (lf 828759098861748272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564831) (lf 972874287541518372) (lf 1564831) (lf 1564831)) (lf 23623114844) (lf 3318163))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 936839991085285384) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1153030369411907652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307900154029)) (node (node (lf 86871016292486) (lf 112161863598126) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864357) (lf 972878684111699982) (lf 64325255864357) (lf 64325255864357)) (lf 119311307530437) (lf 206715971502136)) (node (node (lf 118208171532435) (lf 738675560972320788) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 13960085552) (lf 499763) (lf 499763)) (lf 778323) (lf 3522863)) (node (node (lf 1315106069726666756) (lf 114362363895876) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620231151800) (lf 972885282792177702) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1892581) (lf 3441009))) (node (node (node (lf 1188989884648439812) (lf 6715326495137909162008) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 9002902895471056437256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 118761216065606) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7449944113)) (node (node (lf 29139004497941) (lf 698134917183275016) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 14496727060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 84122774184073) (lf 1071941933532561430) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 127556503011396) (lf 1466523) (lf 1466523)) (lf 1663131) (lf 3408193)) (node (node (lf 1324114369164140550) (lf 134154378502260) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125908377247941) (lf 972878686393401392) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 94568603549726) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 972855593964519432) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1098997068146311216) (lf 1646665) (lf 1646665)) (lf 15638257831)) (node (node (lf 13624500363) (lf 7822284264148849655836) (lf 13624500363) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 90169349013516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449665551) (lf 130856380924014) (lf 7449665551) (lf 7449665551)) (lf 13724904574675183108148)) (node (node (lf 117110136348821) (lf 792718755963994124) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 135249997512726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 118211661586583) (lf 3490073)) (node (node (lf 1286299) (lf 1044925283906158628) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 15973679214) (lf 4228309039) (lf 4228309039)) (lf 778271) (lf 3391829))) (node (node (node (lf 11074183301) (lf 98967723868206) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 13959757832) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 140751448506424) (lf 119311039013061) (lf 119311039013061)) (lf 16040960235)) (node (node (lf 774704907278172292) (lf 7527082324569524437036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 936831195394785294) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 140753059381352) (lf 14295916691) (lf 14295916691)) (lf 16577880247)) (node (node (lf 47832447049751) (lf 747682759824424974) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 96768029491236) (lf 106115288719541) (lf 106115288719541)) (lf 123709622493385) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 118759068229680) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 972886382169604132) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 123709890961617) (lf 3473761))) (node (node (node (lf 11208302727) (lf 116561118134336) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 936845488643506184) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181279307) (lf 1071971073677705284) (lf 7181279307) (lf 7181279307)) (lf 1067481769849749676)) (node (node (lf 783713206178758790) (lf 105565196386356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 1071971070053826574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 117112149942421) (lf 17249001663)) (node (node (lf 6715326495144419672198) (lf 882790749048438804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516139) (lf 130853695766576) (lf 516139) (lf 516139)) (lf 1007699) (lf 3522869)) (node (node (lf 11611185285) (lf 1098986071620747332) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 118761215803430) (lf 1613893) (lf 1613893)) (lf 1990887) (lf 3178869))) (node (node (node (lf 10268778631) (lf 7527046284777389129752) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060943) (lf 1062963870396416008) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1098992671576195142) (lf 112713566560397) (lf 112713566560397)) (lf 202317522337840)) (node (node (lf 46732801187861) (lf 738675560167014408) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8707601874500905631764) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 3482023)) (node (node (lf 119307280507017) (lf 13154607172) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 17181474884) (lf 4362575925) (lf 4362575925)) (lf 6510321741) (lf 3522881)) (node (node (lf 15503581351) (lf 130856380489838) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 972885283463266352) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906676933) (lf 86871619387416))))) (node (node (node (node (node (lf 90119) (lf 105563317338136) (lf 90119) (lf 90119)) (node (lf 12416508069) (lf 1108013062084804712) (lf 12416508069) (lf 12416508069)) (node (lf 6912925767) (lf 8707755012281399296048) (lf 6912925767) (lf 6912925767)) (lf 1892455)) (node (node (lf 13490004101) (lf 7084360455804573614104) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 1044953869933412360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1071975471858434118) (lf 130306155323533) (lf 130306155323533)) (lf 16443662547)) (node (node (lf 117108257235091) (lf 114359612276744) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 9002893894868871446548) (lf 65424633159703) (lf 65424633159703)) (lf 12618104419007622332438) (lf 3326217)) (node (node (lf 119309428007049) (lf 15838961772) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 135253218738246) (lf 4094009373) (lf 4094009373)) (lf 15101305045) (lf 3342661))) (node (node (node (lf 4630618117) (lf 109961766567966) (lf 4630618117) (lf 4630618117)) (node (lf 15637815433) (lf 6124985639985762959368) (lf 15637815433) (lf 15637815433)) (node (lf 1477237857281687620) (lf 972885284000137272) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 16577781927)) (node (node (lf 24740957888517) (lf 94568603549726) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416622125) (lf 936838891842076684) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 1108013065641574504) (lf 123709085556937) (lf 123709085556937)) (lf 134706416484532)) (node (node (lf 7822230218758660702340) (lf 118757658820620) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 972878684648570902) (lf 1515577) (lf 1515577)) (lf 8191327264458147414166) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 891803996086911014) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 135255500439656) (lf 12953575583) (lf 12953575583)) (lf 14967038111) (lf 3424599))) (node (node (node (lf 1006706695) (lf 117659421818926) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 6125057697579801018376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595131529) (lf 1108004267937939512) (lf 128106595131529) (lf 128106595131529)) (lf 1071986469458493610)) (node (node (lf 918828892453707908) (lf 7822338316140471222316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 14496677902) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 140753864687732) (lf 1744981) (lf 1744981)) (lf 7986913385)) (node (node (lf 87421443301511) (lf 114359612325902) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 17181212708) (lf 12416639129) (lf 12416639129)) (lf 1008925627905638552) (lf 3326247)) (node (node (lf 999886538786652302) (lf 891813891691561016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744825) (lf 1153051257985663012) (lf 141300197744825) (lf 141300197744825)) (lf 1013431976714764496) (lf 3195235))) (node (node (node (lf 11208417415) (lf 1736788) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 1153022668803866632) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 1062968272469459012) (lf 128656552321162) (lf 128656552321162)) (lf 909415)) (node (node (lf 12013723795) (lf 112163071557696) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1108004265119367182) (lf 103916265447573) (lf 103916265447573)) (lf 119311307415701) (lf 135255903944894)) (node (node (lf 7896026205551422750854) (lf 10403102742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 14497022008) (lf 1548467) (lf 1548467)) (lf 1810635) (lf 3506487)) (node (node (lf 125906229502117) (lf 1044943975603830854) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 140751448358950) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7047258149) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 86871887822876) (lf 1138821) (lf 1138821)) (node (lf 15637815463) (lf 140753461534830) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 1062963873080770608) (lf 118210990497927) (lf 118210990497927)) (lf 7449927719)) (node (node (lf 2885804043) (lf 7527136356769936703512) (lf 2885804043) (lf 2885804043)) (node (lf 131404458762415) (lf 1108004264716713992) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 8707908146763358076998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16309182643)) (node (node (lf 99516339658901) (lf 140747891343368) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407757334) (lf 1107999867475509268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 119311441748119) (lf 3293453)) (node (node (lf 7969822186296669536392) (lf 16509788278) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 15839395948) (lf 12685058221) (lf 12685058221)) (lf 14832803997) (lf 3457353))) (node (node (node (lf 9463472261) (lf 98967589650476) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 8781316786604770230280) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147973) (lf 1153030368606601272) (lf 128106595147973) (lf 128106595147973)) (lf 860261)) (node (node (lf 95118293049483) (lf 7084369466302363254814) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381430828) (lf 972874285930905612) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15034097864) (lf 1108016364176457838) (lf 15034097864) (lf 15034097864)) (lf 2023543)) (node (node (lf 17044108140563) (lf 1098963530625744908) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 936857584211116054) (lf 35737953558553) (lf 35737953558553)) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 121506572181645) (lf 1071947981182058534) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 135255903092846) (lf 1564855) (lf 1564855)) (lf 193520556818524) (lf 3359067))) (node (node (node (lf 1543626759) (lf 112162266251316) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 8781388844198808289288) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 1153055657374416952) (lf 128107668906121) (lf 128107668906121)) (lf 7315693645)) (node (node (lf 96217938911371) (lf 7084369475098456277038) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 972868788506902542) (lf 1482805) (lf 1482805)) (lf 12544308438262509879316) (lf 1693418338862825528)) (node (node (lf 118207768879239) (lf 1107970730014720014) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 129753513033766) (lf 12953526425) (lf 12953526425)) (lf 778333) (lf 3359023)) (node (node (lf 1351717) (lf 1107986673805738040) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 972878685722312742) (lf 141300197695665) (lf 141300197695665)) (lf 1153045214430691536) (lf 3391851))) (node (node (node (lf 1122313) (lf 7084252369413516525592) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 936857583271591944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153092) (lf 1153051260133146692) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 131407344877742)) (node (node (lf 15944596496403) (lf 85221547401228) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 8707538824106122330132) (lf 134702322458773) (lf 134702322458773)) (lf 134704470204565) (lf 3187075)) (node (node (lf 31337759285257) (lf 891797948437413910) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 108864805060676) (lf 1564843) (lf 1564843)) (lf 1826971) (lf 3473723)) (node (node (lf 1324087980348203014) (lf 14497218715) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125908377215173) (lf 140751985229862) (lf 125908377215173) (lf 125908377215173)) (lf 7852564517) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 5460875831733246869512) (lf 12416589989) (lf 12416589989)) (node (lf 126457260597382) (lf 1044953872617766960) (lf 126457260597382) (lf 126457260597382)) (lf 16040927463)) (node (node (lf 13624254603) (lf 6641602571436743295004) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 9003083039456151584776) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 1153055658313941062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679221)) (node (node (lf 117110136316053) (lf 10403020812) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 1153055654958497812) (lf 135801968418967) (lf 135801968418967)) (lf 119311441649815) (lf 3277077)) (node (node (lf 237595) (lf 882795697320525860) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 2097360) (lf 4362592311) (lf 4362592311)) (lf 6510338079) (lf 3359055))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 1153003977105915912) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1071971072872398904) (lf 128107668906183) (lf 128107668906183)) (lf 128108541542600)) (node (node (lf 112710479093893) (lf 112160789856286) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 1062963870664851468) (lf 12953460909) (lf 12953460909)) (node (lf 7718215763) (lf 1071984269159415912) (lf 7718215763) (lf 7718215763)) (lf 7986667575)) (node (node (lf 30238650327059) (lf 698140415144149006) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 1062968269382451222) (lf 4362543157) (lf 4362543157)) (lf 123709622509769) (lf 3260709)) (node (node (lf 990895282651873420) (lf 882802294390292528) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 1153022670682914852) (lf 1581121) (lf 1581121)) (lf 123710025179345) (lf 3375457))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 972868788104249352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443769480) (lf 118761216049220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307497500845)) (node (node (lf 95667109314694) (lf 7084369478396991160372) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 1153022669206519822) (lf 64325255864341) (lf 64325255864341)) (lf 134704738771155) (lf 1007731)) (node (node (lf 100615985488007) (lf 747682760227078164) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 14496956464) (lf 499755) (lf 499755)) (lf 778315) (lf 3211569)) (node (node (lf 1315106070263537668) (lf 118760410406980) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151792) (lf 1153029267886997542) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1925349) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 7084261376612771282968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 1153030365385375752) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1044949476047650886) (lf 114912724082885) (lf 114912724082885)) (lf 7315726385)) (node (node (lf 46731190542357) (lf 698136016694919176) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 134150351650836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9002984002601856041108) (lf 3326211)) (node (node (lf 101715094462613) (lf 11007123492) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 129755526299716) (lf 1400987) (lf 1400987)) (lf 999920077649821850) (lf 3440961)) (node (node (lf 10847144912193109417990) (lf 135253890130038) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 9002839867066505691184) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 95668115193886) (lf 1409359877) (lf 1409359877)) (node (lf 15637880997) (lf 8707502788712033533960) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 140751985311792) (lf 57729259987013) (lf 57729259987013)) (lf 16577847527)) (node (node (lf 7453250302387237781643) (lf 7896071240443822080028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 96766418878476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1504262754990112838) (lf 134154915807348) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 134706483601589)) (node (node (lf 117110136283269) (lf 828747552983023628) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 17181098006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135804116164759) (lf 3375389)) (node (node (lf 1302683) (lf 1062939682415673380) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 16376332404) (lf 4228309023) (lf 4228309023)) (lf 15101321431) (lf 3490133))) (node (node (node (lf 13221666949) (lf 100067235512366) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 14496628744) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1044953873154637880) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091)) (node (node (lf 918820095354028164) (lf 7822230229749414133804) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7717969971) (lf 8781325797102559870990) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 1071986468182671468) (lf 16309215443) (lf 16309215443)) (lf 16577781975)) (node (node (lf 84023517546404981246148614) (lf 792718756098211854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 107763145932836) (lf 12416639157) (lf 12416639157)) (lf 123709622493337) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 1044931880975925296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 9002902910864219226148) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 141302345474265) (lf 3490145))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 972874285662470152) (lf 130303739125925) (lf 130303739125925)) (node (lf 614411) (lf 1098992671441977412) (lf 614411) (lf 614411)) (lf 130307833036972)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 140751448162318) (lf 101716973740181) (lf 101716973740181)) (lf 134704470319253) (lf 17248936127)) (node (node (lf 7895918115861830975622) (lf 891797948303196180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007679) (lf 135251742343216) (lf 1007679) (lf 1007679)) (lf 1007691) (lf 3359031)) (node (node (lf 15369347237) (lf 1107993270875504708) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 1062963872409681958) (lf 46734412161093) (lf 46734412161093)) (lf 1990891) (lf 3195253))) (node (node (node (lf 110511187370119) (lf 94568200896536) (lf 110511187370119) (lf 110511187370119)) (node (lf 25841409253391) (lf 1071971069651173384) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1107999870830952518) (lf 121510062301381) (lf 121510062301381)) (lf 202317388120112)) (node (node (lf 83418980840614172431630340) (lf 747682759421771784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 9002749779680795328532) (lf 31339772698647) (lf 31339772698647)) (lf 47834326425623) (lf 3547567)) (node (node (lf 119309428007063) (lf 13288824902) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 13960265798) (lf 4362575917) (lf 4362575917)) (lf 6510321693) (lf 3547567)) (node (node (lf 12282290311) (lf 134154915373172) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276696404100) (lf 1153029268558086192) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15906676901) (lf 94568200896536))))) (node (node (node (node (node (lf 155659) (lf 116558433779736) (lf 155659) (lf 155659)) (node (lf 15637733541) (lf 140753058881640) (lf 15637733541) (lf 15637733541)) (node (lf 5839052807) (lf 8781541988576371720240) (lf 5839052807) (lf 5839052807)) (lf 7047274567)) (node (node (lf 13490135177) (lf 98966247473176) (lf 13490135177) (lf 13490135177)) (node (lf 97318524510351) (lf 1062968268442927112) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1098997069622706246) (lf 121509793800333) (lf 121509793800333)) (lf 16443662515)) (node (node (lf 117108525670547) (lf 118757658787848) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 936857584076898324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 12618104422856248573974) (lf 3457291)) (node (node (lf 828746454143238280) (lf 15973179502) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 17181491270) (lf 12953559221) (lf 12953559221)) (lf 15101305037) (lf 3162439))) (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 7305577260705321746440) (lf 15637880969) (lf 15637880969)) (node (lf 1477237857281687560) (lf 1153029269094957112) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 15503777959)) (node (node (lf 42334217805837) (lf 7084333437505344225310) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 972867688861040652) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734856) (lf 140753059315816) (lf 123159329734856) (lf 123159329734856)) (lf 1103514964915290292)) (node (node (lf 7822230220957683957892) (lf 1044920335097200652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 9002839852772854530070) (lf 35737953558581) (lf 35737953558581)) (lf 9076798002144061571222) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 114360350629926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 17181769832) (lf 1581247) (lf 1581247)) (lf 1826975) (lf 3473751))) (node (node (node (lf 1543577607) (lf 1425454) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 7305649318299359805448) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 140751985377336) (lf 128107668971721) (lf 128107668971721)) (lf 1941613)) (node (node (lf 1171471) (lf 112161729380396) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 129751902421006) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 140753998905462) (lf 64327135158341) (lf 64327135158341)) (lf 7986913337)) (node (node (lf 100615985504407) (lf 118757658837006) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 107763280150566) (lf 12953526453) (lf 12953526453)) (lf 977398781112287384) (lf 3375405)) (node (node (lf 999903581552459926) (lf 114361558589496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744817) (lf 936845490656772134) (lf 141300197744817) (lf 141300197744817)) (lf 1153045214564942040) (lf 3309923))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 936856483759947784) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1071975471724216388) (lf 1679437) (lf 1679437)) (lf 909359)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1153051256509267982) (lf 101716973625493) (lf 101716973625493)) (lf 134704738771093) (lf 17248821441)) (node (node (lf 1253401) (lf 738675561106538518) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 129754720993336) (lf 1548459) (lf 1548459)) (lf 1810587) (lf 3522871)) (node (node (lf 1026919682631049348) (lf 1071965573368102982) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 1062968270456193062) (lf 117111747322053) (lf 117111747322053)) (lf 7315693637) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 1108019659154571380) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 1098992670099800112) (lf 127008023044231) (lf 127008023044231)) (lf 7986798663)) (node (node (lf 80396297311661228071944203) (lf 7822284261949826400280) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403519221903) (lf 140751984984072) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 8781695123058330501190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1108019665060905138)) (node (node (lf 117108525703317) (lf 698136016963354636) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 1044953870738718740) (lf 101717107957911) (lf 101717107957911)) (lf 122610110881991) (lf 3162383)) (node (node (lf 972878684850667656) (lf 2097307) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 15973613678) (lf 12685058205) (lf 12685058205)) (lf 14832738461) (lf 3375437))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279761125512) (lf 9002677715489687502856) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013063) (lf 118761215950904) (lf 119311039013063) (lf 119311039013063)) (lf 860233)) (node (node (lf 112710479093899) (lf 100066161770526) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 936849886958518284) (lf 11879702701) (lf 11879702701)) (node (lf 123159329734856) (lf 140753461969006) (lf 123159329734856) (lf 123159329734856)) (lf 7986896983)) (node (node (lf 30238650343447) (lf 1107970729880502284) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 1062963871335940118) (lf 4362543159) (lf 4362543159)) (lf 123709622509781) (lf 3178789)) (node (node (lf 846763051944411276) (lf 1107976778201088038) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 135256305746036) (lf 12819226783) (lf 12819226783)) (lf 193520556818524) (lf 3440987))) (node (node (node (lf 2617368583) (lf 116560312827956) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 9002749773083725561864) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 936857587298123844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315693613)) (node (node (lf 96217938911367) (lf 100067235512366) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 972874286065123342) (lf 31339638579237) (lf 31339638579237)) (lf 12544308434414017740820) (lf 206716105818168)) (node (node (lf 118209782161559) (lf 140747891392526) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 135251071254566) (lf 864792845495992472) (lf 864792845495992472)) (lf 761939) (lf 3457327)) (node (node (lf 1315079681447600132) (lf 140749837656120) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 869299194305118384) (lf 1153022670817132582) (lf 869299194305118384) (lf 869299194305118384)) (lf 843877) (lf 3457387))) (node (node (node (lf 40133852209159) (lf 7379400274593406222360) (lf 40133852209159) (lf 40133852209159)) (node (lf 8707709976289488486540) (lf 972886380290555912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1153052359644790852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7449976937)) (node (node (lf 29139004465171) (lf 130852286586990) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 101165002326036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9003002018649834406084) (lf 3195139)) (node (node (lf 1261038683667218452) (lf 114359612391446) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564827) (lf 13960249412) (lf 1564827) (lf 1564827)) (lf 1728715) (lf 3350935)) (node (node (lf 1324114369164197927) (lf 127557308735592) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111478853765) (lf 1153051258119880742) (lf 117111478853765) (lf 117111478853765)) (lf 6778560549) (lf 3539321)))) (node (node (node (node (lf 80273610948740) (lf 116558702215196) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879620745) (lf 6051171642093026263048) (lf 11879620745) (lf 11879620745)) (node (lf 1035945575462789254) (lf 1062968271127281712) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577798375)) (node (node (lf 11476787339) (lf 7527046286976412385308) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1153052355618258952) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5033746447) (lf 127557846040680) (lf 5033746447) (lf 5033746447)) (lf 7852564533)) (node (node (lf 99516339626117) (lf 738675560435449868) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 13959872534) (lf 135801968320663) (lf 135801968320663)) (lf 135804250415255) (lf 3162391)) (node (node (lf 253979) (lf 891802896575283236) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 15571026024) (lf 4362592303) (lf 4362592303)) (lf 778327) (lf 3457359))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 107761266884616) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 1098992670636671032) (lf 119310502125705) (lf 119310502125705)) (lf 7449976939)) (node (node (lf 112711552835717) (lf 116558836432926) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 1062968268711362572) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1099005866923688040) (lf 14430150867) (lf 14430150867)) (lf 13798700558169410289718)) (node (node (lf 47832446984211) (lf 10403037198) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825639449) (lf 1098997066401480726) (lf 3825639449) (lf 3825639449)) (lf 123709622509721) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 891809493645049904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 972885282657959972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 141302345490649) (lf 3408225))) (node (node (node (lf 9597689991) (lf 1490998) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 9002758780282980319240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443753096) (lf 1044949475913433156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307833233612)) (node (node (lf 95668115988618) (lf 7822284277342989189172) (lf 95668115988618) (lf 95668115988618)) (node (lf 64324987297813) (lf 118761215606798) (lf 64324987297813) (lf 64324987297813)) (lf 119311307530389) (lf 1007723)) (node (node (lf 118208171532423) (lf 792718756500865044) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 127555160834096) (lf 1007677) (lf 1007677)) (lf 1007711) (lf 3391797)) (node (node (lf 10773348927599370608644) (lf 1044942876092203076) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231119024) (lf 936857585284857894) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1990885) (lf 3482023))) (node (node (node (lf 1188989885655097350) (lf 7526983234382605828120) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 26941189316623) (lf 118761215557640) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 1062963874557165638) (lf 130306155323595) (lf 130306155323595)) (lf 202317522370664)) (node (node (lf 46732801155093) (lf 698140414741495816) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 135249863294996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003002017000365523092) (lf 3350935)) (node (node (lf 119307280507029) (lf 11141341222) (lf 119307280507029) (lf 119307280507029)) (node (lf 855787295240175770) (lf 130855037943876) (lf 855787295240175770) (lf 855787295240175770)) (lf 1810525) (lf 3473729)) (node (node (lf 12282355879) (lf 17181573275) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964864197) (lf 1153022671488221232) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638241445) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 9002650693891923230728) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 9003074054247129382960) (lf 40136939708425) (lf 40136939708425)) (lf 16040911047)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 13959790604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1504253957554880526) (lf 135254427435126) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 134705544077493)) (node (node (lf 6641530511650192507012) (lf 882790748511567884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 936839992024809494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804653068487) (lf 3391773)) (node (node (lf 1269907) (lf 1071946881670430756) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 16510550134) (lf 4228243487) (lf 4228243487)) (lf 1843423) (lf 3539285))) (node (node (node (lf 13221798021) (lf 105564793733166) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 127552476479496) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 1062968271664152632) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819)) (node (node (lf 918828891447050372) (lf 98967589650476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 91268994875406) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1099008065946943596) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 87421443301523) (lf 828747553117241358) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 13959987236) (lf 101717107974297) (lf 101717107974297)) (lf 119311307448473) (lf 3227943)) (node (node (lf 10551960982613777399822) (lf 1071953478740197424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 1044953871812460580) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 141302345474257) (lf 3514795))) (node (node (node (lf 10134610055) (lf 112163608428616) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 1153018270757289992) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 1107999870696734788) (lf 15772262603) (lf 15772262603)) (lf 130307430383788)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 1062968268845580302) (lf 134702591025331) (lf 134702591025331)) (lf 134705007239381) (lf 140753999085790)) (node (node (lf 7896026205551489900690) (lf 114359612375060) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 17181311024) (lf 417835) (lf 417835)) (lf 104576584825608356753915930) (lf 3408183)) (node (node (lf 12148056197) (lf 140750642962500) (lf 12148056197) (lf 12148056197)) (node (lf 11953868503918762827780) (lf 1071971071664439334) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 133056612319460) (lf 3277173))) (node (node (node (lf 13490004103) (lf 7084333434206809341976) (lf 13490004103) (lf 13490004103)) (node (lf 34637770711055) (lf 1098992667415445512) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 140751448621126) (lf 130306155323589) (lf 130306155323589)) (lf 7986913395)) (node (node (lf 83418980840616371454885892) (lf 792718755695558664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424767508519) (lf 936839991890591764) (lf 65424767508519) (lf 65424767508519)) (lf 52232641372183) (lf 3178761)) (node (node (lf 101715094446217) (lf 1704091) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 14497136710) (lf 4362575901) (lf 4362575901)) (lf 6241820749) (lf 3178821)) (node (node (lf 15503515783) (lf 135254427000950) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276964839556) (lf 936857585955946544) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16443547845) (lf 95667712540696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 117657945423896) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416589991) (lf 1099009161364930670) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504451858438) (lf 1153030368069730352) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047274535)) (node (node (lf 900803497552822404) (lf 7084369463003828371480) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 1071975467697684488) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1108004268877463622) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 1071941932593037320) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 972886381095862292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441748167) (lf 3195149)) (node (node (lf 972861642219094152) (lf 16509747227) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 1769680) (lf 12953559213) (lf 12953559213)) (lf 15101304989) (lf 3211591))) (node (node (node (lf 4630683653) (lf 1294366) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 936830095480487944) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477237857281671176) (lf 936857586492817464) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1908841)) (node (node (lf 9887652997285959254020) (lf 7527055295275178770462) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477615) (lf 972868788372684812) (lf 4362477615) (lf 4362477615)) (node (lf 14027423944) (lf 1071986467645800556) (lf 14027423944) (lf 14027423944)) (lf 1103514964915290292)) (node (node (lf 7822230220957885309060) (lf 1062934733606715404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 1153022669743390742) (lf 31339772813337) (lf 31339772813337)) (lf 9076770979996205891734) (lf 3473695)) (node (node (lf 10478164998020038606860) (lf 118758397141030) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 134156257230956) (lf 12819292335) (lf 12819292335)) (lf 1843297) (lf 3490135))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 972867688592605192) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 9003074058645175894072) (lf 119311039013001) (lf 119311039013001)) (lf 7315742797)) (node (node (lf 3154370575) (lf 116559775957036) (lf 3154370575) (lf 3154370575)) (node (lf 16308920467) (lf 135249460641806) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1153052362329145452) (lf 64327135043605) (lf 64327135043605)) (lf 7986815033)) (node (node (lf 118208171548823) (lf 1044920335231418382) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 13960003622) (lf 106115288703129) (lf 106115288703129)) (lf 1008925627905540248) (lf 3391789)) (node (node (lf 999903581552459918) (lf 118759605100600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557171377) (lf 972874287675736102) (lf 106115557171377) (lf 106115557171377)) (lf 1153045214564942032) (lf 3342691))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 972885280778911752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1098997069488488516) (lf 42336231399437) (lf 42336231399437)) (lf 16040943791)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9076870019049658892302) (lf 134702591025301) (lf 134702591025301)) (lf 134705007206597) (lf 17248813248)) (node (node (lf 13745439023113) (lf 747682760361295894) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 135252279214136) (lf 1548443) (lf 1548443)) (lf 1827027) (lf 3359035)) (node (node (lf 1368103) (lf 1107994370387132486) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1071975469710950438) (lf 125907840344261) (lf 125907840344261)) (lf 7315693605) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 15637880999) (lf 140753864188020) (lf 15637880999) (lf 15637880999)) (node (lf 126458200129735) (lf 1107999869354557488) (lf 126458200129735) (lf 126458200129735)) (lf 7986798631)) (node (node (lf 9597722763) (lf 112160387203096) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 8781713103371979554824) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 8781713137456840015942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007157)) (node (node (lf 99516071190661) (lf 698139315498287116) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 9003074038853966594068) (lf 101717107859607) (lf 101717107859607)) (lf 122610110881943) (lf 3244303)) (node (node (lf 972878684850651272) (lf 792723704772952100) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 16376266868) (lf 12684992669) (lf 12684992669)) (lf 6510338135) (lf 3391821))) (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432230536) (lf 936831194992132104) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035271) (lf 1044949475108126776) (lf 128107132035271) (lf 128107132035271)) (lf 15638257865)) (node (node (lf 112711552835723) (lf 105563719991326) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 972885281047347212) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 140753864622196) (lf 1728595) (lf 1728595)) (lf 7986896951)) (node (node (lf 47830836387863) (lf 140747891376140) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1098992668354969622) (lf 3825655833) (lf 3825655833)) (lf 119311441764553) (lf 3195173)) (node (node (lf 990878240020267148) (lf 140748629696550) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564847) (lf 17181884534) (lf 1564847) (lf 1564847)) (lf 23623114846) (lf 3473755))) (node (node (node (lf 4764852231) (lf 1474612) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 1153011673687425032) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 972886384317087812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315497005)) (node (node (lf 783713206178758790) (lf 105564793733166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 936849887092736014) (lf 31339638464533) (lf 31339638464533)) (lf 12544308438262509764628) (lf 206716105719864)) (node (node (lf 100615985488019) (lf 10403086356) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 17181229094) (lf 516157) (lf 516157)) (lf 761931) (lf 3506479)) (node (node (lf 1315106070263595045) (lf 891820488761327684) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 9445602264933595545776) (lf 936856485773213734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1594336947366314084) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 7526974227183351070744) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8707709974640019669132) (lf 8707754990291166740488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1153055658179723332) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7449976881)) (node (node (lf 46731190509587) (lf 135250333098102) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 13959856148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8117540287063797563540) (lf 3219847)) (node (node (lf 1261038683667218440) (lf 1044920335768289302) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466539) (lf 14497120324) (lf 1466539) (lf 1466539)) (lf 1728667) (lf 3375425)) (node (node (lf 1324114368627269638) (lf 130855843618926) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907571875973) (lf 936849889374437424) (lf 125907571875973) (lf 125907571875973)) (lf 15906709733) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 1277980) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 6124958618387998687240) (lf 15637815461) (lf 15637815461)) (node (lf 126458200121478) (lf 1071975470382039088) (lf 126458200121478) (lf 126458200121478)) (lf 15638257863)) (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1153055654153191432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375923727) (lf 129756869296236) (lf 6375923727) (lf 6375923727)) (lf 7852433461)) (node (node (lf 117108525670533) (lf 747682759690207244) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 14496743446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804116164807) (lf 3424537)) (node (node (lf 221195) (lf 118758262923300) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 15839461484) (lf 4362592287) (lf 4362592287)) (lf 6376054815) (lf 3539279))) (node (node (node (lf 13221601413) (lf 1409068) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 108860778528776) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1107999869891428408) (lf 128106595147913) (lf 128106595147913)) (lf 109412288176133265261412394)) (node (node (lf 112711552966797) (lf 95669054717996) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1153051256375050252) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1108013066178445416) (lf 16309199059) (lf 16309199059)) (lf 16577880279)) (node (node (lf 30238650327047) (lf 738675560569667598) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362543129) (lf 140751985098774) (lf 4362543129) (lf 4362543129)) (lf 119311441666201) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 114361021718576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 1153029267752779812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 141302345490641) (lf 3440993))) (node (node (node (lf 10134560903) (lf 109964048269376) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 1153012773199069192) (lf 97318390292645) (lf 97318390292645)) (node (lf 630859) (lf 1062963874422947908) (lf 630859) (lf 630859)) (lf 130307833233580)) (node (node (lf 95668115988614) (lf 7896071253637961613364) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568025198314593337380) (lf 1062963870799069198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134704470319301) (lf 17249001711)) (node (node (lf 118209782210711) (lf 828747553519894548) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 129754184122416) (lf 516147) (lf 516147)) (lf 680011) (lf 3424565)) (node (node (lf 12148121765) (lf 1071964473856475204) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620096901296) (lf 972886382303821862) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1925351) (lf 3391859))) (node (node (node (lf 1188989885655097348) (lf 86871619387416) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 61026184060967) (lf 1044949471886901256) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 1071971073811923014) (lf 114912724082829) (lf 114912724082829)) (lf 202317522370608)) (node (node (lf 29139004465157) (lf 10402988040) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 17181081620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003002018649834291348) (lf 3449251)) (node (node (lf 101715094462601) (lf 11812429872) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 135253084520516) (lf 1548349) (lf 1548349)) (lf 6510321749) (lf 3506497)) (node (node (lf 11745419399) (lf 127557845606504) (lf 11745419399) (lf 11745419399)) (node (lf 954875284611965060) (lf 936856486444302384) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443613413) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 1152999579059339272) (lf 12416589961) (lf 12416589961)) (node (lf 57729259986953) (lf 1153051258790969392) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015)) (node (node (lf 24740957888523) (lf 112160655638556) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 135249326424076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754990112782) (lf 17181638864) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 134706416615636)) (node (node (lf 7822122132367603810436) (lf 891797947766325260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 936845489583030294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135804116066455) (lf 3440925)) (node (node (lf 1269899) (lf 792724804284579878) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 2097368) (lf 12953575607) (lf 12953575607)) (lf 15101321375) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 109962840309806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 135249057988616) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 1071975470918910008) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787)) (node (node (lf 918828892453707914) (lf 100067101294636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148170899) (lf 107761669537806) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 140753462034542) (lf 16309182611) (lf 16309182611)) (lf 16577650871)) (node (node (lf 100615582834835) (lf 882790748645785614) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 14496858148) (lf 12953526455) (lf 12953526455)) (lf 123709622395033) (lf 3260711)) (node (node (lf 86441664369572064459407374) (lf 1107982275759226928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187618913452080) (lf 1062968270321975332) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 141302345441489) (lf 3539297))) (node (node (node (lf 11208351879) (lf 1638472) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 936849886690082824) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 140751448604740) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1071975468100337678) (lf 99517816152213) (lf 99517816152213)) (lf 121510599237781) (lf 140753998954686)) (node (node (lf 7896026202252887867526) (lf 1044920335634071572) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 108863999754296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1827037) (lf 3424567)) (node (node (lf 15369412773) (lf 114362498113606) (lf 15369412773) (lf 15369412773)) (node (lf 11953940561512800755716) (lf 1098992669428711462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1876069) (lf 3252619))) (node (node (node (lf 10268778629) (lf 95667712540696) (lf 10268778629) (lf 10268778629)) (node (lf 61026049777679) (lf 1107999866670202888) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1044953874094161990) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395719213236274)) (node (node (lf 86321931657363) (lf 882790748243132424) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 9002758786880050085908) (lf 30239992635415) (lf 30239992635415)) (lf 65426780905495) (lf 3211529)) (node (node (lf 119307280490633) (lf 1769627) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 127556637229126) (lf 4094074925) (lf 4094074925)) (lf 6241820701) (lf 3195205)) (node (node (lf 100617059360903) (lf 1071984265065775208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 972886382974910512) (lf 1630279) (lf 1630279)) (lf 16443547813) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p23220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c6f240778c72196203ac3af06e9000603a800100ed391e21586329c8b007c1f04dc78c7219aa294c5290ca91dfe6e3877e9c87183c18181f09c83185c21984129c7700ec71d4e3f8c2207c271ec3b10b4a1b7a71dc43f07f538e613a81ee9c6f0ec42d281c484bb138c08f425984ba09641ba4e359a7a1e1a719c6c10c363642287c7b10e81142e287850b0ae538c613b81ee9c5f195c294c5db0d3d149e29385670a5138b60338d609c5714c4714c4b50a49389e34085fd0bb938962fe84e11b79386e1818e1a9547007400c8aa28c1b183427f84068fbf01cc380c7b10e010c7e310805b08290c7618e8369063d1c3e13a81ef01921cf43ef870e9c47144c20a4e21801a00240ac4e1f8012056a70ec1ef1b9e01ca70dc60700a207c217bc06108250bce17b836305e538662c1859b0b85385e0a385a30a493856086858b09e1384e288840e9c2310ec2f986329c1f157c706c3ab0dbd05865b1816b15e105760b0801102b91aa61cb85931b2d1a8e06e811c8cbb1aa42ea86a28cb719742e9865a8e931f543a448e58d2e2392705c60103c9136626c85729c13023c05c4e078d021a82702c6810bfa1a820e3c36706c2167c0e34e038b3a170a700c3a7062d37fe010825103a137f604780ce9bf7023c05e4df98d120b22685c19b1a1615ca6fbc623040137d637285c888e30e842384df38b0616141fe45cb85660e1c1d283d28b93172c2af85c88ebf1f9c3af4df184d209c411c80ba836706640d94def8b3e170a6f6c08f017537ae0cf819901751f6e3f887da9bd3023c0684de7847200526f2c2fd03e1378e1d083cc9bc309cc3354ddf8c3e19aa6eeccc10d92310a6edc053080d3766023805314e11f763e787dc9baf0af41ba4dd582f6056a6e9c6c5187537461b3837304cd373e06b86fc9b9b039428584c09b97213c34b88629b9301c4397c72f1b8f1fc437f4dc589a215ca6e1c0710f0b1e143f786fc9b83004400980d09b7f08dc14a4dbd888236ee01883fa9b73177434385729b6f169c3734db5887e18ca6d9c40118e52226196888883ab34cc0ea47e5872a0ee237bc6f70fc936c63f787849b5f15942b8848a9b5b015c0434dab852a19aa403c807100204e43fc4da983ee19aa6d3c6130c65369638487308d071a0c2b94da3859e178c01281d29b4308dc04a80ce9b3f051c2d181c8818716941d886e0817f02fc00580c299e30ea46784d9d8b421afc36f4d9b832a0e6c09681ba9b3306541ce80c70379365e2d683bb1b2b1eec3de8776838b066c0e24d918b3a3642238c237055e0a6a236c46d0a9e11c26c9c5770b51364637283d7874a1b82093c5011a761c92090c121001a049a1eac3d706c20f52377c03b07ed1bb600386ef0dd9363e31e84629b1b024c23b80bc9b1701946c54d23855e348a38bc7e70e2d362e28f8d4c9b130ebc3714d878be60fd26c2c5e303a1139e26b84e70ae5360e16283749b030af418c4d7f985a32543638c9c9afb091415a4d7b807a00526bcc4b50ae535de2158d6c8e231fc43884d75929215ca6b9c601007a0fe23c0c7b10f0135c63f8872e9adf10bc6b6c617082535ae289842d082935a606f837485d700e417581228e6f144436046f58dea1cda04dc19f0135359e04b80d09aaf189414b472b83b2005237dc72b0b5a1bec3df47239aae1c8a6b2c6f90e4d0a1e143822c9ac7080430f86230dc5358631284129abf038c0ac4d5d8946170a66ac58719a9356e11b82ad053535661c781b08f2716442bd849d0b5a1e4c6abc7f50f65355608b81050029354e0818111002935462ed86a08363162c0d84d4f8b1213ba6a6c621082d35261a58d489a970d2c1c38d4985660f326a3c625082d34e60cc8d389a8b18941004d43896a13d2384c7df0e1134de0cc8d369a831fd43c947138f9e1c4a69fc6810d3d1d6637d87589a7b1fc43bf479f8fea1e7a3cac71d0f691be637c87948e8f1fcc3a347a78f7a1e9a69dc6f70f4534e62c68d37871206ca69ac2b1079d34ce3c087b10e69335e2c68cd69a63066c0cf80d09a5f18e432b4d2185623482696c237052d34ae30a86329a5308dc32981db04d1349e2f886a10bb218ca692cb950d922d8a3e9c6f90fa5348e1c383cc9a430d2c1e64cd9868e336268fc23704d93476062829e9a37117c2b94d198d862e5268bc39319f13456251885e9a271dc438ec7f30e3934461c58237055a075c687848304d1343e0eb838b04cd343606681c69a1703940e247558fe61d52684c0cb0029341e25884ca9a0b12c42804d03816a07841374d01857a33fe11b838b06e933f61c6810b0779208e063882299f706cc0d7838d024533e615c830699ef0d0c0c64cf5869233ce089818e99e3066c0a281c499df184c676c5f10c651f062fe83fa8e731cb406bc7ef0e71035606a800f01ad1de637d87788ea31bec3a846eb8dd61f042e74ceb829206323a6c7d50e991d2e3fa874a99d3037400a4ce78336071a672c4b509e1338e0ee822c99c301540684cdf8ede33763fa87228e531ef43944cdb868a33661c283cc99af066405b8cd5871e06ca669c5910b5906c60cc810d03610efe2ed85d7033607140a381450d810ef60cc81b0869f0efc1a783bc99a3064c2bd837d0349333e0ca8593072e06ea666c085031d16c615386650cf116be2d8854b0b5d332e19583930779) (q (ReplayFast.packedGroup 6 0x1712795c457093d3ca62ea8f0a87a70e1c1e94f278b3e33c2792c621081d3c8e07881a49e4317bc32a8f1f8bae18ca78ec3cd1cbb0dac13443d3874a1b941e94e339c66186c72e4f1b82320ef278cc3a107a5134e26985729e2f161c73a4f1582620c1a789c59b0a5a17123a8c7510f2d3c463108e6a9e1f099c11d86549e1b17dc3508f0b8bb61952784c1f505293c1e2c38d368ffb161c0d9445b80ca10421afc39f06820f42180c5ed1d7d0bfe3fe80c70ff10926021806e848f05ac75e872f000106ae0198125033206ac2b9408d8dfe1bf46b880d71b62074471f84070492091c18082ff026a0d7c376845b01193c162fa8da699d301746744f038c2207ba780cdc91d7d037e06f82c885d713941754e6980ba39a40b14eff803a37247774efd85061d341af4e9f9d3e1bfa77dc59d0dbd3b8e0308e809d1f131c74747699a7a011c00f85e10dda0f841ef845b0e8b15f424f86f90ed109f62f1801d0c0e010c37f86fd1ae2035c6c281d30f921fd40f882b906fe09ec13e87670e8a09526f0cde103dd0b3e2ec8e5c839b0b3c0e646018c023b8a77cc74108321c040384ef78bd60b54037872f03a539fe2f68e7e9deb168c6734ef3806e0fda778c5bf09513bbe2f18ebe9ddb180401e83fc9dd7024c6c7463f8c7e090a774c3c706e93b9e00c8ee5808601c2771c03d07f5141e28685070ae53b86239857281f703ec0e94edf88523a1a76ec5e11db11bbe27186ee9db717cc21d8e869a5300ec6944e87806e3a1a76cc3e107be15f42588ed788de1e443b44ed58bd63afa762c5f31d8938c63058e309da7182c3e34ecf85a23b3a6b6c0651ad93b462f683de9d8f185c7634ecb8c1600647654ecf8bd6074a766c45d0c851c4e15e831a81f71c4c07d4ecb84fe3b260388dcf03dd3b1e21782f69d8b10ac1fc4ec382f236b2760c055011e394275fc0210496074275ec027059e074a75dc05105f607c275cc5bf09553ade2af85249d6b05040734eb38ace170a758c7830dea074a757c0530c2238c2755c4191d553ab6017826a9d5717b40e88d3307c104ae09580069d5335c40e9443780b610da399c465094d1c4e38987329d4f042c1c6858d077939fe01483e103a6130c73f44938dce0f0c371448d891a158c2494e518c22014c06b8e5103dd3a96149861f040112fe25f868901cd135626f84d49d470d041e64ea1857a0bb274fcd3d07bd08fe11f85dc89d713ac1fe4e9d8bae195274dc6131b8d3a661d583749d2f187420b4e958b0613ba749c3b11d2316946734e278c72389a747c5e907c13a36098840686430d841904e8b8be60fe273ac3890779393e2c681ae9c3b15b424541c38b4a070a6e9c59f038534a627587c09a4b016c2084d1788be026a686c9950ae533ee0268e748feb181c0f747f38c3a1052287c50f1c7d1fc62f786328fdf17e41fc47e78b3e339a3f0c6e507a91f5e2c381ae8fab189420a470f809a1c3a3e7c0471c391f360cc8cfa8f9734945cd47c9808639d23e3c0471c711f160298e4e89ef014c27b47bd8d86374a0d2c193034906de0ca81b6837b06540de41a78326069a0d0c1930341068e0c981a28f770c9468b41bf832a06fa0ddc195037506e60ca81b88f630eb4686477b855a34a23b2c77b0ec91e6e3de87ba8edb1ef43cd47198f7a1c62379c76d0de51c0e3b687028de31ec437847898f621e22385c7b10e151eb63ea87ac811b1f5404647918faa1e423c5c7d50f151d5e3f387568cff1fcc33f47ab8fe61eaa374c7f30dd11e3e3f9878e8c6f1fd431b47058fea1c123adc7f50eb51ebe3e787e08e0f1fc438340078fde001a33fc7d70cfd18de3e486368f5b1f3431b47ab8f9618da2e7c7c70b9d1dae3e285ce8abb1eb42ae47698f5e1572382c7ab0ab90d7e3b5835e8dd31da41af408d8e0a0232003c6e9000d1bc637880068de71bcc0034e2f8bee38ba72cc1991cb13a2630e840e9c3314b470c4e3f80a638fa6ffc5e71bfd367e0cd8d9e9b3316646cc4d238742348a6b5c0651ad533560cc8cd481cf067407341ad833206b20d7c199035d06d60cc81b48387066c0e141c983360722736c6211cd936761d58d9c9a8b019c6a24e8788fe0fe2742c4b50a4109c609e801484d709ac1b282709d07016c740c61d082512162fc84849a030e9c6804e7f8596048a3a1c76d0e8539f600580d29c2718847094d478f6a1e663f9879889d3019c6a344d989d2136273dc27f03dd39e62fb86549bef018c18a8df69cef17dc69f47a38aba1e8c3f387ac9ceb181c71c4e738c7615ca738c6390ca914766e7806e8a2f147428b4e6f8c2e1064209443380ca10ca26ac4d50ae539b6032851f082939ae02d84128e1b1fbc3864e698026036271dc5f31c75399e20c86329ccb16742e34e3b89c638ea731c6190c651d9e3fa876706bd36d62f98db49c8f185c7234e61816e047a72fc5ef00ed39762ed866a89ef0bec71f417f82fe00b404344378c2e10dc20944f389e6158427b4e5b875e0a5a72cc58b035d395e2e9866a9cab15b42b485209ca70d9414a47158fde1c52242c03709090b6e17182db06e9388e06d813a8867185c2198e229ca309cc0694e4f8606183471f850f8a1e1e22726c5ef006e10ac242c48707f111e624284790ae5391e2f98e468a2f145c2b94e4b8b421b823e1c7f10f86173a724c0471bcb) (ReplayFast.packedGroup 6 0x15bc6868eff0ce2011c021804513ca268c4a0896b1d4a0c3c11848f59dfe19c4023804313f2269c7d9894490af34c4216897706e60d9c1b68371053620fc7d6862504021f546b585110636080c19f826710ae0a8c41848798ce225da027c977009e19c4483404f8006242c4c888ff120a23c44bb89030c72189c0cf819b0856240430286d71212273447d80d91b8e23cc30f804f0c1a101c47a84f910f123ee4f88053009e23ec14988f293e306740cd860d080e23d427c815b1f36058a4e6c0230bc21e1c69e8d7107be3bbc23288f9133717ec32a499192ee000c1b9819d06ce067c2fc8d7b04ce19c469789069177000c2fd8639033a15941b8856f033e114400a861d0072177436b84ef11761a324a6c47d00ed252e4a686d71295255e024840692571b5c4e64927924e281c50686d7141d249e2fb8e771ce2282248dc5f91129230e2eb8658918306740cd851302b522ee1b983671c5e19740f08266917317e421c889588fa0fe2449c5ef088a18ca43cc19d06da0dc40cd815b02c605ec18c48338e5e01ba001c9770006260a215c42d1d010b4e022816700dd000e001897e81d70224054400386ce0dcc1368fa11336000c47b80eb006225e42b2857100621244016802f049e11a4215895d08d215942b8849106ce0dc42238e811182256c20d895f0c2633b417a822505a510ae4be84471d02230421586a592f6106c4c0442b83322254016802f06ce0dc403f822510f20bb407888b881d715c41b3856506e223c4018802f005a12444938673124a03ac2158fa300fe089443c891b05da0cd445c442b8c26112467640eb921e245448e83670aca0dc42b7892b05ea13d445d40039226000c050c6731301000e127899b1f42005c1b3837304da15c40cc856506e21a940e585e71d7e1cb439a870111862644247800300923c04037841d13a227c401d82f512ba0b5444988b9014203ac00340038ae2159424785e71d7e1cd4380872d049e005c1b3837304da000c20c842b00de005c0cc8833101a3e8c050803b000e03ac4ae442b8086255a001c5e71d7e1cd438087310e12093c7808ee7000602a47d1894313be10ac77149918d4a179c75f87350e02266c7d08017033e066c6b789911e023b9c024804713b325047d789a29323184c20c8991083a276470889d293b3159430985711b6a12444ee85bf094926461b3824f06e609b44f085710aca36d424889cf08d22312461c5e71d7e1cc4384824f002e230c05480031e02106467748c38bce005c4618991083210ec2158f010092277a4c8c4651b0e13844a989ea92af250c77189de92a7184c70848c388d217c42f386131f4618cc20c842f1e0201244e746a59336184c1278fa1002e0d9c1b9826d0ae206742b2856f033e26447da8d7b007217d40ee821b09220b4c46184691f4627044d0895902d6011c03786fd01ae37944ed86810d4a18cc22284ee9187184c45c8ced0832230c4a9895912ae011c2f283351d3e01ba461c199112a15942b780f901e2230c43c853d09dd0b4e2b285710922231423489c113b2256416988bc9f6b093c1b3837304da3ed430985710aca2cf44628e1109213ed630984691326384459e4991933608144c88fb3833e066c7d7c29301b126464c8824f1f42005c49b8b3d01123ebc37f8707015211a44c9843b0e653ebe021801700e23ebc1244991840a083c4c848bb898e0b5445d47539ae21d4a4b2c19d033605940b581671322259418781589f63164c7bf4faf82d605a44a8899712ca00ec2198993083a26527cfc0d91ae9266e3378984924f266c7cf89269337092c127899a9f5b3eb413c827513553eb62b8856b0aca15bc49c82771ae93eae0cf819b01b13ea66e780709f4f0df47d2c39707713e8e490846913a13e860ce819f00293e7e12689149f3b02940d34f9b83ea0d0c1174f9982260d240c54f978bf217dc2764f958ebe1dca7c9c63d0ae53e462c580970ae53e3e2bd8f2282ab05440aa80149f1b149c29584b50a913e2e25a852f09dd3e261d485a302ae07127c3c5d90ba21a927c2c455089a185c20b4f838b46051c0e247238e4616ba7c0c56d0ad214927bfc6fb03793dce2988f7298ab12ac2464a7798aa29dc20e8c729efb07ec18e4f7b8c76118a284c5090ae53de608582f2853b07dc1134299853a0dac14c4f77821a39627adc38d1eb53dd60fa831c9ebf1afc7af4f73821a13ba7b8c14b03193cbe1998f2e9edf0ebc3704f6d86f60aa41db4f6b8b0e33f27b4c29b040e0a7a7b3c59b0a6a170a7b2c3a50dca3d8a073c0ff097a039a690c3a11a413d8e1c2834707a13d8611980c705053d7e0a6831a9ebb16742e242cd859a1d9a7adc10b03591d461418751093d3d660708f578d0e1302344c68901bd39961c283d08e9f1b94732472985061ca43a74f138b063c4a7aac1f5052d3d4e11982a504a93d461a18bf288df115c23741ff83fe380273cc6391cf13a8e1cf8ea29e9f0cfc1e647eb8b521e6c3f54f4d870e0acc7a5c3a507993d261c582bd1e8f075c1764f458bf20fea3cec6b30f751d663ac879c9e87115c2354f418b0e33541de8033015603fc00a4f3f8bfa0fe279ec3af05293cee25c80e69e730edc79bc7790fd93cd61a58079031935261c383a51a913cce0eb82ee9e330e1c1578f189e6312d42914f2f8d2e1b32796c59b0a6a))) (q (ReplayFast.packedGroup 6 0x106472f88fb1d4a07342108731134225a401c87c912b21d0438082d2839b3a9447d892512de26a40e680891d3d3a964a38421127d39de001806700c201940208009136e39dc4a1841900d6260c4f68a0712da24844d28f4513d60064044827509c603244ae86fd05a53a7e06489f70dfa00e4169895e9cef01040338daf80ca01844a1896d124226947378019011209d46d74e6f9dce244a72fc47d1ae537562418dea8c37186c3354dc9883201c26dac2731b6903ee2f582d501f536d606b81ee9b5f032437e4da584ea05a417d82491b9e07aa6bdc73903a135861b983670332067c05d80bf006a09a2686c19d033e019c00a470d8bda00a46e481d08267011c03840c98e1a035c0f580c90266001a677c53f0a6a103a551c9b713de38c44d249c599be0ee24bcc9bb083e26d2398c42113a509760ce819904b9119e30e8dc6809f11f4136402f88ce1c12001c97d009e000c223897e8007013c0ce819f000600bc00a40038006013c4be889512f225dc4e2891308ca008c4b9824b06021cc438480eb154524a601485ed12520c02551cd31126928261e688f0938b129c4be48958bf200c421e88948d4b1a944bc49299a660f7a47fc671125119662b8856b0aca15bc48f824b1a1907364a38275135103660ce819f00620052068c37306da23fa027c37306da067c0cd80d10cb2277c50489ef009e0a5c06c84991285013e06889030cb2277c0248d6112ee248402789ed033a067c6bd8b3d0496083c4e281cd002a0124677803b083a27420e6c9c512ba2a8c41981cc99df092c0388f010dfe17b46b889d1039a33ba6bdc0d1009e08144f64a09800618e402780d113da184c335837306da28246bbcd3105292826001804f01a227b41b98367141208141334a098bde397c5048dae9ac306740cf812b1af623ea6abc5ef1ce135462b883730ad60db42b2856f033e066c14b8f9e9413184c0ce819f002a0fa4319465981a2013c4f6857101a215946bb848b000619641b98367040a099c32d46598cb2034448146598cb203444904659941239bc32c4cef80762572551c95d02d6271228ec0470a3a38c232cc97701a2282400185ef0ae20dcc0ce83670aca067c551848b19de18e432c872b04cd33be00c89a5008e01c437e80d71c6227ba551cd771411034602780d1130100e60ce819900720b940c0811c941f18543714a0d9356268c505c499127103461b3837301a2099c0ce819f0e5523fe14b8faa91f7006400f891c91f325e420e897a81a303444bb837306da34c414d88f911e323c415382a5105d23e64bb837306da0a6c1b388451f5a083c1e648f39aa2195a478c829055220f23f9c5ef1e3e1962054cda5015103464bb80030c7223ec4a68a090bde01dc23287f3040a034447888f911fe092c18080210e621c240758fb311e5034600186390bde1fcc10286130256399c068491593c210744e9412b803a006448a40d1833e066c00185ef00ee18e43f980d1040a11944a68977025601245058993123a092c038893f0dfe1c1c0754a0b8256012400186390bde01dc3f9820508ca282c22280710dfe34f41ef85ed132d282e00189cd8bde369a095c0030bde01dc23286391ade184c4a689cf123e27343c183df0bda2654102812a939b1c0c4e68ee71f562502504c04f1301281620c841d1d02278a47dc04f11f62602480c6d7140923ee001836706e6099c10286390fe7184c095c37306da067c0cd866b01a20a52027c00306e606741b3819f009e23ec09587f31af6099c4a647f388323a043f98421083e27023f9c901083623fa095c90306ce0dcc0cf819d009e281c6bd826711f610644bb819b083e27ac4908aa3167a277c1258eef1dc61fcc39687351286144c38088190112010c4b6812b0491281e481842113a123ee503897691eb19c44eb48bb86e60db40cf819b01b2355c17b48578dfe01ba027c977033a067c027897d11ea35ec47d80191176215c4c8804900e21bfc69e89f10ce2275c2f083df08ca3bc450547458962119c3a24a078ce2261242bc8bb12ee25f442b89f0827725244b089710f92036c0b389ab02760be410049f18ce227e24f4c043008a25146b58932932319c44f248bb92fa067c0ce88f51af626444e0804f12ee23ec00c80030bf622ec21589e90c3e268c0238d3100e2250437e80d70f9127a62f08639003219ac4e686ff1a7a0f7c2328654939b006477380711282011c14989a29177000c4be88f5132227340cf819d1af6189c4f088bb1d01273631c85fb0ad60db44e689e10c3a177420b86b70dbd273621589e89383274c21589ce9323013c4be88f511f600640cf819d1af6181402480710dfa36c44ab84f91322274c0ce819b13ba1b5c4ed86c70c1a27046ea89689323013c4be88f511f6006402480710dfe34f42f083df08ca25fc778898c91f7067c0ce8d7b00061914491891d003e21e4494842b11f6247c30280491b86255a47dc01f085623ec48f48f592fa25dc02780030c8a0dcc1b382670ce223d4491891512520074215891f0c0a012403886fd1b62255c47d891d129b17e44a648fb809223ac0c880710b2a1bfc6988d3d121a125476e48f592ee19c44be804f11ea23ec0248eff12e523d64bb88f50856261247ac8f5132d242e6b0822a921310e423e84e107e9241e33889ee91f7189c2b8856b0aca) (q (ReplayFast.packedGroup 6 0x7f421589ef0ce226da0fec9b3134207f402382e500e110ae2fc8ede85cb26cc7d682e48277260c12e80091bd501de01c8001130601dc09d8009008201846ea89b70856269209dc0770072101c09d442b92863ea43e4440793060dcc1b68d7708cd04ee03b800100d604ec4db830f006a08aa187cdd5130504ee0fe8fad0276010c03882e58dfa035c3fa896883fb031409dc67105c901de00080391a1a00d40198067130601dc4aa895112ba19c424189611f6624c4021870d048a196a03bc0391a1a000401a85e100ce260c0cc856f0dfe1bf469e8d7101ae1c5420383e11d1e04ec03b8b3d1b0a091405f4077930610ac4cb89fb1b0a17dc12280768277019c68680350bc207f4019806b06e606641b68d31053635141188343061e04ec4c789b71372074c21680f910d904ee312849500ce19c44f889ef027610b427c87d48adf18940338071008612547d9887905c9125602189e912850b962b8856b0aca15bc6988d7483fb259407a81d283cb0304131822a8323264c4ac85fb04c60794172822e8073000401c8191002e007c00e89830332067c12e80c104c62cf44c988b9132d06464c18199033e07f405d8dd50172101c12282630f06064459e440788ca1cc20fec983001212540fe8465080e34f4398c7c704b9125601a8009048a101c6b88d8512e5101e20386ff00e1101e0cf819b0092011c02189d883fb066405f41918dea3612095c0091a6100e6000803903fa264404e8983032206640cf80490c0a01c437f86fd1a7a35c46d884070ce223b4398849513ae04ac2438d85048a030224ac5950bc212541ef473191da165404e8191006e00d44eb899d0bc23b4424ac4571db109f61318b3c84bb120c24389d083fb260c00b801f003a19c4095c199033e275c0fe899c807300e448c805f1a6100e61b9836d052e04ac4da89bd093200e449d41fd890e098c060412b8256011c000809d032219c447681fd0012005c01a8071133a09f46a841fd93063754483412b8e62267a000c12b000204d6001837306da017c14b803983360352000c039000600244c18001026a253473b849513c504d609589830c72000c02e805f0072010412e8135123e268c4b5801900e21bf406b87f51c3609cc30d89e6826b000c02080390256017c02e89830c72000412e8009026a07f436b892e826b031400c80710dfe1bf406b8db112c618142038595130618e432f81910c1a13ec24b87f51c7e09cc09a861b11de27f43b488b913b5125e4d686d7135d09764f18925135225bc00c86110f8a01c450186fd1b6a186a000c9830c72000c095805d00be00e424b88eb0002278c4d4896f0f8a186c50140018072125c0018041001223fc3a0870100e2000447d801900360594487825d124523fe01c812b092e23ac4c186390006017402f861b11fe268c4b58e1b13cd23fe001812b00ba017c4d2896d0f8a27ca475c00300be010413988eb13c6268c47f87f491d7000c02088eb124a26a400c86111d9123ae001804111d523fe00180410e821c040388019122523ae49089a500323ea43fa449793da107c4ef41fd924a244448b892d083e1f12095c039025607f44f18941136a247c4c184951dce1bf406b8cfb1346000c4758990892b277c20c84211cbe273a0fec983025617ec01c8003008200240fe841f11fe125400c80710dfe1bf469e8db1120224ec24b86711291125e03189330cbe125a480c00300c6260c24c849712e223ae31c861f1b51125e02089830bf6183424b890111d627e44e9863908fa1952480c9ef13e61b5c4fa48eb8012260c45c89d713b61b5c4ee44978bc20f7c1f08465098623ac101849691d7260c3648926892f272449589ca892b181420f8983032223ac4868e6f0dfe1bf469e8db1080e125424b8923124222e447d8edd123923fe0018009130623fc47d8019124222e449148ff80d6000c0348605083e01042b8856b0aca15bc0cd80710dfa035c6d8840709f223fc49d89391c6238fc6ba82f902ba252c03886fd01ae37944a2817b127923fe20f86050006010403886fd1b62101c27c80d70dfe34f41b68373052a01ac03480091306066c24c88ff137a267c31c8e3f05f2186c0ae89bf1bca26e40bd89b091ff107c4c18cfb141a269431c89a7117219544d084650f8f17841ef41fd800601040048983137624944a380191d3e01c437e80d703fa25bc03189a90cb318443e341fd9306251c492800300123a7c24c89ff0082006403886fd1b6218344808a02825700e4001804113060dcc1b6812b129a01c437f8d710cb207f40fb82948cb3278c4da86591b0a26520fec00300d608ac0fe8041130600e44a68979133224dc48c8eff11fd26666e3898292f3000c035822b03fa018c020812b130600e44a680710dfa36c437f8d7113762664492894712de0c0478084990c1a27542f589ff1406389c500494d9ba2000c0048979129a107c74fce7713d925364f1842113be273c4a689909cef107c20e89f71172275249bc9370932267248cc9b5127612644de4039800601ac0338039045507364dd8421136500e61b6800300c20dcc033829500ca01040358983045e39dc23381cd007226f44d9899f127626ec48c84211d9500e601c8e9f129219c44a34e9f9cde1bf406b89690f923b4c4ff496993521cc633889aa839b10a472f40399306) (ReplayFast.packedGroup 6 0x24bc0d94931806a3822497c033017924b60d983bd006637ea495cd13069d249e2d0891e924b0b041ba49238baa1744360492191f20bd248fc0631ac524760e28ce71237017406949198026057a48bcd71039d186e30d8e3c922b12a45c9491380aa070a488c3e50a7a13ca487c5a507621b8a486c6690bb9242e35c85dc8c1b162c306490984763b32483c7790775240e1d4837492030cdc1dc4829871a20a247fc1390b2e06ea47ec38b023202dc0da48fb83be08c247cc36f04dd23d61c683bc91df009477b48ed808e3692475c1991f2123062c78d04827717ac09d48bb87563d7a45cc4b51ee50b4e00d82d291270e0479147ad87163cca36ac04d1c7118de36a86368f571b543d646d38daa1eaa33fc6d30cfd1f1615687c490f30e0c398486d80523b4241fc0531e0520a62c58f1a90470e8c3f347f59bba1b0c3638c408f63066c3d847d5871206c2131c5fd04c5019e03387d48fbf00f470547c987463e0a3e2c3af0cd207e469647698af216b2398c5811f391c562cf853b0b891a962bd83810b561e547c746259ae61214133460d877a06cc0478d5483f707ec02a822a8ae3045c0da456f83ea3802294c59d1c1914761c78f4089d704b466744978dce030a24ac58f0af616aa093c1270375112e1c681b08883165c09781ba88570e9c7844407828a0ea418b430b86de0d8c0eb826886130c2c1ab8308861f011c3fa427d9a7a35c473f4263807613aa12ec0290bda0f820fec05701ba05c40af4077833a067c03b41e58bee14a209dc2d503a503462fc8908807300242094001800225fa00cc5ed005200e2000c0d10002016c00c4017810e060c1144001800223dc00b897c826b208c41f4017827604d400b898306e60db444a8dd50006016402a829503fa07944bb41fd80aa24d20f2c0590d4a25d413a883e826b005c0688441088e04ec09a89ec827700240158002826b04d44c18199033e04ec13180b8826b04d409dc07d000504d620c8199033e02ec23280b9048a27442f08b3d005204ea01cce8f05aa3ac200bc039002d04ae308805301ae378201cc001089623da00bc9830bde398c4c185ef1b4e00041b9836d052e005c01c80d100aa3eb4095813506e60d9c414821d04cd04d61b3836d048a0894504412b807200240cc819f0256091405c412b930600e400480411baa12144c18199033e02e41318b3d13a20304203872c81a3000447b40c1805217b40e840398002260c0018fa1005609f4481401791fa005c00cc00300563e8200bc9b5137a015424c893a8003260c00c8001002e186406840179306000400c8419139a260c00b8019007203041b9836d052e04ac0cd80d5128612644ef412b9306005c00c8039000204ac47c40c193ca10744eb89ef117227e201cc0190832260c00086170fe100664c180010bde030400c8617007103060608019803225ea060c0171f42030400089831c9a005c686837306da01040308295026a185c6e3413593a22a8c00f8fa8818300644bb8017000601044ef8d0d1b5d006600081350032006c06088fb121e38ec49140c1826a00744b98983002e04d400f8199033e098c12e80c0826b005c4c181351baa079409a81fd061e250c24c89ee861f066c123c05f1bd107f621589a483cb04d44c180010bde18e432a8657090609141318b3d1306121c24180490e1a274209ac0031306000409a81e500ba017c3098639009201c437e8db101ae19ac1398f0312ce183424b41e58c2618e41b9836d1b56184c31c8da9000504d60f28001026a07f44f7844513f107f624c8943088a25120f2c9830002273402480710dfa035c4bb85ef03ca398c1ff8a0d1f5a3c0a0f2c04900e21bf406b800300be2614718897482770f7c69981d0825710ec48d40d18bde399a00bc9770012000c01a8033006e005c0008983027603440f281fd0256083c1238049061e125428e82e5126d14764eb8499127d125600480030066258424c8930861f272424c893c85cb07340b587df0e69091e4e7895b132a270c2f6824683fb18640048003006e245444982e483cb0004004800303fa260a068c30f027600240018983000217bc0f28009134626ac0688a0a861f04ec0048003006e00044c181e7008e0c3c48a849501a23eb428e86fd01ae38c40f7861113c9147600b8070892b00240fe8002861f04ec0048003130600042f7830f04fa079400b842b808e079c03886fd080f035c551427d8012000c222827c861f00240018037083209f4172c9d1083a277a13ec483094d07f62f781e58c72195405a8656827700040048d6f000204ec4f541cd8bda3af20c8c1910ffe03cc408419181f203d43fb413b80123902035c6170bde00e62178632800301ac4c1800100721064242813b083e108450389cf061e002401a890a827700e40008983083212140e6806b0332067c4ea841d13c627b4241813b1a1a079209dc9f713da10744f1801f08320dcc1b68009006628144af89ff1176251c14d8043027601bc28e86fd13521c5431287d51a8a35ac27c82f91c4625ba09dc16502ce23044b74077806a005201cc981000201ac4c18199033e00e403b8017003e007400d8d0d04ba0644060842b04f901de01c800100ee04ec0fe840702760ffc6868037138227420fec001007201dc0fe8d0d006e23d44d941fd800200e403b813b1306)))) (q (q (ReplayFast.packedGroup 6 0xdd27bac57b102d3dce25c81629edf108462949038336240a7afc03707f53d3e1be81a698c33d3c630841d18fd3d4e20d8a6c9e9f107c2108c4e9d6b12f475a4ab3849a092c5594f038be60fea3b6c76d0eed00f601e8f029e8f1bdc3674ccd8692044c6664f41857a0eac18b4eb5857e3ad2421c83b11fe210a799c9a101752d865c48b8f0d922d8244fc57b0af2227a26ec57910c1033e0058009019d134e26e84d2914315ec2bb88a08aeb15d46184f238e3a21e278fcc71192a107c53a4f1b87561b8a78ac5f907e90b161d586b905891bee2c986fb0375251e1cb89469d330af474c4f098a2a0712781c38b006e00ec49049a999ba26a277fc1470a6e148a77bc57911c53b9e66e8d9a9dbf24cc1ba4be784f209d45f34edd84fe305a34fc5d90ba21a7a5d8caab04a22ec24f4c593072e3dfa4aac2f10d0227a44aa4ed986f620da769c32f10a1246600789188ecf00440048124836f0e740ca81b68e6321e468989ee860b0294327873084f704bc3928440836f33743ad8767036e09ec1824e65874a3992768c6690d813b362ff86a09173162c45c4ecb80f2052c0c242e5803e0b9275ec33f068a0b2273fc05d02b5038e071837482b339fc0ac4ea58bde08a24d8c1d913613a7e058810903593a461a68b6886270c441a640e38626038a5acc39316b127e600589f89d1f05dc0e24e7f802600440674e7788a212aa737c5a11edd038e0718df8835f163408481ae9b4b04fc6d24e65868a39924a2c5a3128902de1c780b69b6b04b46da45718b160e3c058857080c7018c6af4e678b4638a2731c37905b106be05981ae928315a44a04e6181ea341a72fc44702fd01662e885fb00b1395e1a583d49c9b002c00981229c830cc449588929c4734c47ca83089c1b07647064ccd8a7a33326a8c333069d2d661928d5096af16242488e23091d266e133863913352d565ab8b590cda2d5271cc6b30d99389e009801101a5388e1f284aa9ba30e941578dd08d0b1a143504e1b8d7e38aa70ac0330239383605a82668d171a2c25e82c8858b0b1418c4e0b855a07d41d38d2c9c0312ac5c942c7858e0dd26fdc013001a02ea6f0c39f1e9d377619889d31125375601580ba9ba30e1c7a7431b85860c6a0d0c0f1034126ae061828d1d251a561d589aa8d271a4c34a85ce93b703e434b82d88e930ea44ed47319ea61d243984daf83ea10ac14c828f86de0a3a4a6cdaf085506e60dc81291eea15bc36b894c9b6b0e6c3ad8cdd060a06dc0f380c5052936be1b7856e93db27b438f4dab8c1e07ba6d4c33307713696161856e9aef0a3415a463f852218fa479c2b107a90b362fb88f284a70b341294d758bea09aa6a8c7bb1f2a0ed2699c3810afe03e40d24d3187260ee247fc39b11fd34362e886a09a13038c1644cff8e3a0692670c5f10d412436333890c880f0d242034ccf8012047a14dc4b70ae5091e14d8247052d2d7600780090179046e1f9811b1a9d2a8e2c484910ada13d2507ce21010d2836241865a94170a5c14c823d19c1176e2ed85d70d81282629784b5140f0f946a74a058eca1fb2147c6d7051d280e2d086e2940301546f4428f851e0c624ffc4b50a5e16241f284ec82a7175c32b414f82a6053c00a4407857a101a4d0c033134126b615a89ac93fb16246bc49fb8762257a4fcc00901a518fe04a863e92cb04a44b249f59226021a4f9c6b31e2927c625e857293df0dec1dd47258e4a27b638b816c93d30bb42ff82f092070af4481472984661ca202cc22904620164100424384860dd212ac74904a9279e2fd8d2e933f043c4cf415980ba05624f2c6190401277e24f85570a0127761d18ce68913162424449db8b46055c0e447298cca1ca24ecc6b3096204e428049d7874633624eac613141d274e68983b8824f165c09349d1846e0ab413449cd8afe27324e7c57f06fa273607981a49397015402c829483ff05240ff49c986d20f424e1c41b14d5270615e83169227015c48949bf838a017467341158716045405881ac937b00ac04348fd8b1623f24ddc531031126e65cb8b990cda2e5216fc2df06e926de1c581e1022a0bb24dac2b319b526ce60b8c130cda3052160c3af058126c60588266935f0e4c19583b8935b1b9c5ae405f8b4a0ec402f49ab8d7e1b8a4d4c76f069d269e08982f291f30e2c47c82ec934b19a46c449a389562b02160c6690cce0b024d0c1dd05d9267e0ee82f28c470ebc33482970c46243a4cec36b04dd26660948184880f07d420349978cbe1aac4874995806e13ba4c9c3b10b4a25824c8c17b0389263e316867a92f7052c205852692f31dd41da49738ac215b4248496f82260afc4b7457588d23082138c57519f906d611d83748287050c13840b7816e06d24b8c3b1018a3a424b7c13d1e7525b629884b51c2925ae0ce82bf19fd25a60668d0892cf1b9c71e47498e921c824b2c0c5038525867ad895f99ce023c48e495d82163d1a4adc5a519e1256667380951239255634f82f092a316646cd494d86de0a5a4a5cd13077525261cb8337138a11024a3ccdf037925160aa81c4928718e4134494188be247202fcd6300be3a4249fc5d11cad24f6098816c927700cc730493981ae07b249bc36f06ca0bba499c2bf00290b0667f82c10bb91ca66cc839d0e5106d62c681b492171af4485424388ba117c121492f877a) (q (ReplayFast.packedGroup 6 0xfe41fd847b88f611cc6e24e1b801a00240af47959f1e1e5424a4d0b86663602554c5a11c35092e1258aa8851f0eac1474cdf8b4a342a245c58d091515fe1bc8cde834715fc0d1501581f240527f2c0271fc91ca615287289c37053470d5017808e38c27f8c52d1fe112f62d184bc9e030e7c814472b8b061caa741c5f11c0d24263288908886310c4741403d9e2a00f25acc37916b101662f7805893e70cbc4f9493d865e24f2010c0211e01241e2d0904d0dbd1e5e3738d9c8a9f12e4277454b872a152c2a7849f0ea21e5c1a989069b03405c2d54d7b9af61eca054c021015207425f3c58117cd261619282b91cc525d64ba893504fe2612370c59d0dc12a6e1be858103490bb61c582ec8ad7243c14681c28acb15942b54a9986763602128c2511532093454d506985aa22f2833c5931b353cde1dc8f370d9d41962418266a0c7165c0978724a0c3289c582841d1601417e25185c09daf15f422b8ed69bbb0e046ee4077855a01da6cacd95069d251e4a3834e84a309441278b38a0bb0d8418b464386ca190a82dc07f03b2089a6c0c1f51b013f467e888368177003c00480ba99f304e419486b3073633e24e2c9c5037541661d687e6a0af04bc37d5055875a3d72829c5f11a7d41461d082b119b5208e1c485870ffa208c1de460d99ce26fc306504f8b1e364a265c697099512f625e81510a49413635d86b70bb936566ca85aa90471c2c8248822a097167437283a50dbd1b762d086dc9ebb167c3f38ce903891c961cb8725037535ee66e8d9893a70df419b89d313991e162c38f5c84b700740238d7b03e104ce12d826106e9020630889570f0a04ca03dc08100f60052824c08f006633a2823c0610821342e1d88d0a89170fa4059848a9fe3166c74246098c123fc2822ce990d81410e022816900dd410620985d708c525e61ca874d12f12d7e5bf8b810d922d7a7e5c03107ed09f606e8171005a09f246dc65d1c0a13ba45ec8db0c9e22f26c2c0471f9535f600e830f1b0a09cc6be503f8d2e074a81ec02d00ae05c40434cdf8662337a395c4b50a5a13b20d1c0f3034515be1368269011e1caa03bc23708560e9c1ba856f00020174322807704d1280e1d28a02a0770dbc1b282ec80ef01dc0014e1f801a387a81cc2c5121940de1538d96a06b13fc5be503386fa1cf2818c59d0db940be1d586e0a05b1684798502b8b421482389c39f0e2540a619c8d80a04f2d345d5827f158d40961c38d208e270ce43895023830605dc2934ea387123a8a125c2510496302a69ac3a11a691e8e3d18d04a04340347c74fc1872e3f0280fc34b203525de3738b928143000405089769f3b2db47ce8b8a8cef19dc2d7501d8706093c0d3430587060c126dfc2af1b7d406e1c483cc99bf318466f8fa4a033107c53250179b2a0ee2791cf230f6940562bf8d078d2e341a809c4a9171540462548b8e9f070ec47c1500f883a28f277fc5a31dfd40363ca85aea0172e6c5b182d1167d15ae2b585c4823f0e9408f50098dca3d72803c59b0a453bd61d18ef48557092c15583009b7f0e846df50058b0e1712801c24d018140061268fd89fff157c1de47538c163aea155c753055536be1d58dae956b092c55a4ffd990a10746334ffb8b4215ca0eac02903a93fe65b78b7d083a28ea5b2c34516c93fde39c8ece938710844e14499893219d27fac3370fc93fce2b684889fcb131c1f145e18bc210847f28e44918717444614ff185fa09dc0f64fef808a3fba746c0d71b623a340f84fef803a05a40394fed80621f027f5c4ef1e7e13c27ebc5e71fad3fa62c185c29fcf16742554fe58efe04ca764c0471d9107f617c84f903f93f8e024801b02d601ca0f9c67d0606173c3a181f29fc317842108e448a1f143c6ed47dd8fba1cfa7efc5351a493f76289845a9fb718042518eec9fb3184436a873901813f5e12681d09fab003c2314aa5849a2a927e9c5b90a0d047e08f8f6302493f4632788609f9f184c30f822a9c3b17ec1308d2e876b162470e84f4836f0e5c1bc82b9076a06dc3b74fcd872a0a9c1dd835305051ca606387288e7b0cb4698470b8b3e0e8c0e24709825a366c19387248b9b007c2f283e083ab17b40ea40eb8042092c07587090e16173439a8ebe8e131b5407587090e793f2e00e80709bb718446ed4fc985a2316a7e3c5850b8932be2c484ec83ab07541f14c39967a32bc1688c38999f00446674fc5870a3e841e84945874625127e1c12d1f2f0e6c37d4ce58b0614b467249218716075c4904e739f2e39cc32a4fc1855227ba7dfc3ad0b4a3a4c7dec1c5027a25a233bc6771f771f4c3dc4fb987723ede6ca85ae9f6b0c941db4fb38c2e103a6d4c3791b513ebe2c785aa9f5b0e040d249d98b2e27626d2c3431b49267e1a4899e8e2b160c38a413b804a04ea7c7c3811f1d3d7e1b980010c8a0d9c1364edd803a2cf2046c0530119032602580c897cf0df47af42c7833a0b1a20ac51308290bbe1778d2905d92b2e5f38acb15be09dc5664be797ce3b745e34fab8706069a7afc9d3034d3ad60808eb49ea717cc7af4c61872e1102421c84310351056032841484830904321403d807a0fda541cc6114ce3d4c5414fa98ada158c2784fa3870606927d0c36906c20bba7cfc5af1b2a0d3a009c013001a02f27cec46915393e46070811e9bc70e146f14f7f812a) (ReplayFast.packedGroup 6 0x5c5ad80c9147e00845d181c10efa1e0c06b86f5175e01cc07d8b6680e7032451f8081170601240f38b77003e0564039816500422e8c30281c10efa36c44ab84f9011a114409984a30a863f8c3648af509ca2eb20e0c0211746032451f81e716ee007c3e384650267032404081e700420234099845082b300845d1808103ce0324046845116ee28fc00f86ff1a7a1f1c23281339de22eba040c081011903ee109820707962d046be8b4c81a33ffc0e24017802e2d340108ba30ce22eac30f80d1175218e407d82930cd503ee0108ba3173a2e445d785bf03ce2ddc0648a3f003e2b1c77286ff1a7a1f1c23284a881a300840684017811a2e4400b8b83010310b45ce401780422e8c4c482a1019228fc0f38b77003e2e4400b8b410ce22eac04683ff08a219cc5d48baf01f62eb43648b670b7e178404084c3098e13e457a81810a8503ee70e85bf0bf61b6c4f386e702660f3416e8684819302345c88447173901c60108ba30c0e03ea010c071147e00841878b4c80e301c45b38021169a03245a0801704422d6a064c0c900e300845a6804703ce2ddc00f8987131607045a0815900e21cec3a08d3d0e021e240398b9d02ca05ac0b48af51632037421982eb17062eb46ed85e90b2a0f7c72284570afa13143d1415983822d040f38b77003e00845a6841d17062e745c884331d8e085c0fe8b1880e300845a6804703ce2ddc00f815900e21e0a0acc1591706081458c80651ade2e42102c159170607045a08021169a079c5bb801f1722085c76381fd96b623b4563415980422d3402381e716ee007c6e181fc80e31c0c03840db80ba036c0ac41fd80422d3471f82f9107e09cc27b8b191bb613e40fe8ba91d36409c4878e6883fb16540f38b77003e261c4c585e50b9a0f7c258857d08ae157469d8500838300845a6804703ce2ddc0e082e515ea007c5ce8b9103ce2ddc2f6844503fa074c76782cb175a33b42728f8683fb1cd43c0873310d9070620c808d973a07045c8402183ce2ddc30c8211040a083c51f8b4116ce007c0108419083a2e0c5ce8b9108663b1c58c8ac702d2092437f8d711d9e09f2010c08d15ea079c5bb8205168217b41088a3f041e2d9c1058b5b03fa2e0c0248021153e0c0437f8d7108ce2e42180c1e716ee007c7728fef0601119e0f38b77040a2d042f6820b16b6084451f81fd170601240108a9f003e3f5c0608ba9048a28320fec1e716ee084451f801f041e2d9c1058b5b040a2d040fe86ff1a7a35c412e8fd701823b3c2618ba9048a373a0fec1e716ee084451f801f1dca07f2046c1e716ee084451f801f041e2d9c1028b4102d6073439a870104922b1c046841d1fc50c3e111821d16b6005c5a043019632412456342519fba2c620f3cb9d172210e40e0ceb9175d03ee7168b4c81b7034c0e08f7e81a319cc5d140c984362d9a046c1e7170501ae06d80fa802f005c5c1806b147e016c5c88431175635bc3388ba280d7005c5c1801d01922ddc0688ba30c2e2e745c88d6b1d8e2c64563806b011a2a7a0fecac703cf3b1c5c840d181922ddc00b8b830ce603443388ba904e6119c5d540c9808e005c5c180c91746079c7188cfb17562b1c77184291721079e00e873b01ae35c47608eef1fae106454f84851751032600b8e47170501ae13a8017170603247eb8ba901a22e8c0358b9081a3011c210830f01ae3b02035c01700d62e0a064c275008e2624396873501ae1c0471881ef1dca2eac3018419173a2e446c7840f0a0e3f4c24084a4811b00a413a830101120324396401780a6005c04681e7147e10745c88b77173a3b6c54f8953175638c4337873b175235c40688ed51759079e0468419002e184402981e716ee00a42f68b91173a08945b381fd0e7635c475f8fd701823b3c54f8ba9048a2eb424188c319d907f60f786d51d7609cc5638b1900aa39f476141e79722005c2f9808d0832014c44a8edb17522a7c6ff872d01ae38c46d38baa811b005c15081cb011a28fc5c8844903ce2ddc44a8edb175209ac128883083cf005c0468a3f172211241ff84fb03fa08945b3408d802e1844029801d1722023454f80211d92179c6c2827317523a6c5d5408d803a005c76d8b770bda0234396877d1fae07444368ba9048a119432d408d8c22014c06b81ef0daa09cc563808f01aa394402e8e36802f014c5d185e3002e079c51f8021011a2e420f3cba3002e19c44c3898b172213f4777872d0e6a19cc06b8db10f022ea467d8ddb112a16545bb89290e8a097200bcba30c220a840e581e70832107c20d8a3f17222ddc5ce84fd0062005c77780550e5a2b1c06b86d489fb2e8c15081cb03ce2a7c0468419083e106c51f8b77173a00ac23f801701762d74779858b071e138c1de408d953e178c3088053130e262c27e8a3f003a3b0406b8659061e2b1c139808f01a6017458c8e8d011a01ca760c01d0dfa01c227ec5e309fa1cb43be8673175222545bb8029018209740e9824509861a5c6e7ce2f175913f606b8ec119f62b1a13ecced175907f60fe8af5039a1cb439a8b9d1b621e046ed825d09f2130c0bc854483fb1844029827d0e761e1c0f881fd1bb513ee5c18225163217b44c3898b16ce13dc17d873b0a1e34f46b884fb09fa097443690031d7e3b5a6c2cd851b9e405a6c7c09308ee363a23cc1990b4212d423c88b89b8b))) (q (ReplayFast.packedGroup 6 0x119c16b84bd0f6a1efc38e87791f1e18ec72183331f4a2aa43fc42d788ce213c6cb880b072e36a43bb879b05ad119e233884f039612d46cb8f7512ee334c3d987b50f7e350438e877919a23e3c31d8e9301d23a640628a091dfe0ffc430859108ae1272233c84f12ee072c2978d9705ae1efc3bc863b08ce204a0e5c9771b2e164442681cb094212f43da87bf0e3a1de46998824897b365c16b44a19b2e25dc2c8884d0396168c5768537028e0b5c3d987b50f7e350438e87791a66214c74980c509410b5e7ba8cd283970de47ba88151cc60ccc6c98d810f6a1edc1ab839707260e543aa86f7175a202c409880f05ae1b443fb85a51d261a5435f81570ad6032c14981cb0c4e14dc25e807b045521366cb85911eea20441be884d103a0e5c4f486a91b021bec06280c705420c8c196812910722534423484d9b2e204442689770b22168c5768537028e364c3d987bf1a821de481988471d2603142c884a09d3f34cc2c9871d0f6a364a250c6bf0d2a12842934e9ba01a34ca250c65f07fe128274ccf891001385e20d8b84898b051c2d184c51c2d3a462fa863292ef169c25589769d1b145471b4aed824206447c4834d04a22bb2698c5a70a9234c273ecb7b1712106c20f8b6d006228e2734c3ed08a1399e01887ee9cc71a5c408482590b2213470e88249b63169c6d8485390b2205481988529cb30df440b4e519ca2396420d900e9cb32dfc2108a369ca32dac5b8841f146927c60ce89f09c8f00c401d81869a6304840c88af0900b34c405780148323064440a880501e22132722c5910b561ecc66e88271b32211241ecd99107901d611b80749c872144423881f1c3b0e5c6d44dff8dce2e7a444c8891005373e19b8ed29b8716447954db1895a2e1a6d3c60f0bda09f2392c12d0e49234e31e8881812e118a128c88104a2234a440c2511101368e2d386e71b3a3a426cbccd71afb169c6be4d858b4e1e5a440c33706662202469c887066a234a472c8e511b135f63738914831701ec0c54d6b9ad622e26b7c5611d6d0b767c58e0505b935ae79f896c8ca3194c32885dc9a6334c400a4a778aee218a01fc447087200fa4e1ca7713864064626425d875a09726b2d0410ae535767c989089aa30fc46574d319bce345a4d8c237055a26c2696ce2d1dc634b2346c4bb0d1926c61c789b0853b0d2415681d700f20a72058c14b1a6102ae05580b09a770dac4df8de699cf168c1d68ce7038a05444b4497b8a6e25ea698c141002934560a080ff0311273e0558ecb002924ae29b892a92bb379c1ba492b802a01ec7b846f3871e2572357cf111c511a460088009024511d623a84a88cff0cdc49589ce86631a5c36841c9866203d40e441fd86fa07f2058c0b1002912ce07786f30b9e1a4425986af0cfd33ee07a816c8d0f1a1c07284c0975f1efc3bc8d50975b1a5c07a8e6281a304f407f80d097570e040d34ba396ce3efa5cec5850b6e15ca5c8c53f060101de1c5833d057a01da5c1c32d0fc92dde4cb867896cf0e3c74f4b5b835e3efa5a6c3a50566407a5a0c10b031112162c38484920324041fd4b198c5a1b3a57ac43b09d92b1e32f8f2a928f0acc4a34ab396f216fc5b74a9f92d634040af4a3f87ca151c7d44a0d924a41124c5c2af13130d146f141b983ea06e24c3c1f5067e06e66d780c50371135678b8f070b0e06642ce8d9120961b943a787851b1e13547ac857292a702147cd494b875a3ef482c4947873e0cfc80d49298b3219940638d991aca3caa480c00d098123b62a18b9e91870cdc7cf48bb854e0e546cb4133854e04ca436c2a7069d1da6791876890630fcc55147a387d23e123b6c6210ed91e262fe83f48edb105c6c5874580c2070a3a0c37d1a611c0e1be81390b2e2712370c599018e0a9c4a345e7921e12d42d281c30bce1492342c665073a3d822f1c3a30b46178c77a465980fe369403c80148c770de439e45e1815a02cc00a42dd8b1612d42f041c986f21a5c16e83b882ab168425a83b102aa243c0e48e670bcf14ac2978ee28bc741240e245e18a5e13c22e6cd551cb115761c483a30c1915360188f448a9703c483044d58b66161c73a8f07033236446c784d485bb1db416e44fd93aa18ca27dc5851a2a170a039c59b00e5133e6a9801507e613ba266c40f0822174400483f8898b148c252c62105ed12161c78cd501560ef405890548903161c1c78cd501560ef405883b11eb9119e0ab86bf1ccd10b615e833d117510ae29c85c487bf1de47e0430f8b0a417a180c5851ab90bae2d18f3085cb0e146eb42dd899a1534267427d8606096a12ec96903910946196832f0652220a125cab304950926156842a840b167c0a781c482ff00a40bf41fd9296069a0f3c275009a07aa0e0c5f70c7617720bfc25d0bda3ac2035c0511c850096012806a82d31de448041598c1e005a099c665018e152c4f440a98af23e5a044c089015103ee1c58e98819313cc23f8e02811b0ebc37040818c5a2e82039c4b50a5a1492038c1db13a100860b48a3a802f00845d181e716ee005c2108a3f1722106c5c18431175601c45a0821500e501c60408b67002e10640f38b7700422e8c20d8b8300e2108451f805b173a38b45a6817f15ea368c39680d71d760942040c0211746079c5bb8017084228fc5c8841b170610c45d5821f00e719c45ad40179722) (q (ReplayFast.packedGroup 6 0xb9e15388c285930cb443642ab91c63bdc155426d8b461a543a4865f04d90aae2c885a70dce030c2d6865f05550b1e07988d485571ecc6a089711b8509b60628dc28483230c44740a188c20902031c0af0142018c78c42038b421a5435f8d8080c702bc050902500c506761f48ffa80c7018c057898b0141018e03180af1ba202820abc52f1c5105560ab86bf0bcd018e0318155033a02bc05083a1055e08dc1c385a70b42348c66b82031c1a37046cb82e7095634b44be8f8d1abe01d2031c155033a02bc05085a7095212d41d082af070e1684691897d00ea018c6e08d5f0d6e0b1c71440638f8a168425a84711b7e1b5c0fb80631c5214ac297841282ab067405780a104da16240cd84b5055e08dc1c38ffb08be365c706815484db168c0cd80a1015e0e1c03a8ce70f6200341644001800235847af419d815e0284157898902a3169c32e8dcb0b22054466b901082a329dc2d587b50e3a06441368816826b185c29040cf8fea32d205acdf912b902a6022816711dd028605785cb014202bc05482b3070e02d2054c0a9015e028406783c301aa02bc1a2834b19ae168c0e2815113f20aaa067c0a1015e0acc1c380b50152028466b80af0b4e0d2c1a28d310b1227e406a84ab0a162e1a05ac3cd07460352050c0af05660e1c6f080cf0142020c054807d100a067404280af05660e1c2d38cd70b420e941e68cdb0432089409a865d141214bc4fe86a3016a11d46b440a18152033c0508cd7015e0acc1c385a1074a358c1e68d4b19b6004400482ab826a0b9c32e40a1815e0acc1c383a5079a02bc1c382b301420d141a580a9019e168409a865d096a16246ae82ab045618bc741866b14050aae1a281db1d9a0b5c4a1413599ae27fc0c881210555033e05782b3070e378406780af068a0d2c0548cd71a6204d4107820d078635142d385a1123e3e3416b83f1095609e64e1885e826b02bc15983871bc202bc1598387026a3d2a136cfad109d04d605480af0566169c1a5834519ae3bd42c884ab15822d445a382ff04ea139440780f1107102861b980010c8a09a410d80a0815302bc15983871bc202a206dcd730c4a09a2054c0a9019f3d3405740a981b602bc1598387019e086405480551b4102a6067820d015e0d2c06d82b30b4e12a45608b51168e0bfc13a881b107604b405440cf81b6035406780af068a0d2c1e180db05660e1c2d3813504da16442548ac114722d4458a82ff02ce2e1c577852f0246194c11d84e504f209d45c68ddf168d139641c881b0e1220ea155cdcb15e509b605783c301b60acc2d3812909522b045a880a904ea249c5a340a99082206c054883a826b033c057834b01b609142d384ad1b622b0451c854904da2c5409a82ff02ce2bbc27284e3171e2db42f48421083a2e245bd820f043614445a38b3d002e09f6307827c84db2b042898b7b026a107c20e8b891d162db2067c0af01b60acc1d985a7019e07641368083041a00ac01884ad168e2a745b68b51167a2b0413a82aa84db02bc1a580db1c42076406782450b4e09b420c84a9167a2b0458a8a3900860bfc386816716da00ec577426d815e0d2c06d80cf068a169c2568db10b5e2b042a487b30f6a15c466e871d05fe20547c7884b107224a440e40db9f1202bc1d182b3070e036c1e6405f83b2017c5d6822681b7242405783a30b46066c1598387038a26fc0a880db0ade257c13683751e163af206dc5a3015e0e8c0e287c912120dbc1c3819b01b5250e1678a02858f14ac2978d2c84070e1c15782371c1a1dec1d084711b7e36a430f8203058e250c2ee42e793fe2824173811c9b4336846fe8266879f0e7c1a083ce928708ec4a14ddb82521bea6dbc2371c1a08dc3bd81f7121a0b1c4024da99b7e07dc4024d978ef60b5a6c0c29306391ade35b8ebc9abf01746af4d7b80322db2164cef5055e08dc1c382c91e5215ba6b0c6451ac102d636b82cf01691c4e4aa871288eb12a423a847704d535d62f78d748abf15842af85229adf168434a4caf92e632ba6b4cb51171219c45c64d5183ae40ec6874d03896a344468180869a2300c401684ee9a07015c02d8f30975b00ac00481d91ac609ac75285fa845f08bc4ea8bac99a301647384bad845e3a441134aed845e3c14113420184563f3c10048db91b613c2554c47f04d525de36b8526928b0dd41f48df90a49098e0c7826308a1245e6b685208a170e8c2d1819b038a251404b850a82c3058451d49099dea02ba429c55f0ad21242426c5d11d3920964b985208f0f2bc45cd84c716dd1a2e1b782391e65194e0ce8d688bf73c3c135426d84da17ec13343e98d160dd2160c57911a10a2e1c0889c8513385c5d241e38b46051c12e41cb9af6334a057cdb707d239bc1f48db7039626346be87f7058208dc1c582450bbe078c3298269104a09bc0578b430832263416584f905160a2476f8b4f08162e146ed89170f0d20961c58d02902b203c6cc880a87d30fa46cb8f751b6e39147468e3c8ff30af419d83188fef169c7004409822628221f4cdb7173d02d66b78f810a4e14944f8840b0812201432880b507d225ca3cdc393072a20ea3bbc5a7122900f61fa85fd00790b5e36b82d68c771a746a8456b896a14840328e28897b3e640428f10894334445c9449d8c2e149a233c1d713a10b5e484904c8397216c0e5884f06f2) (ReplayFast.packedGroup 6 0x38a193c66b0c3a14820b4c845109e1a9c0b4899300c621942c78809005e23f453b82a7064d05a64c98ed9072a20242c88169105229da353cf75072a205c1be8591206d12f627f8b8485d7051c2d185311c5612f417546a58b4e151c5cf415182a238da071c19b0762030c71e8e9301c638da351ccf9140a38e234ac23f052d133e2c484ce8c7f371c2e88d2e863704fc18d432186c60c82006c00d0012058a071c63f01c51a2e01d83f88d070b3c49f86a6847708ec2b942f58b02224c38d8d410b2a0bd44b28f2a8cef3664063872719ba1d343b786651f99198637587d90d310b0e1b1905c82070b0c0818f3a8c831f7434c46378d061a32312d0150eb20e02259c2bb0965186e5c18f9519f118362c08ddc8bcf0cf42f345fb83b204920fec58103f90e061c089da8bcf112c15e8cfd02160e344aa8e0e8bb71d6c3dd45cd8ef2108e1998f6c821f108c024810e85a70ccc3f2410f8dda215a080c101021e005209bc5311d09001e09b800705a508d622c86610c8e08d431b45cb865a07ca0f0c1e1002915c625a852d0b06167c3d890590196339c6aa89950b99150e2c184f08a130d9411e892e87df0fbc20744dd8d662d6226ac90b0dc5132615487fa8963005c68c8b9a87df411c1f7449790d6223407c888287df1874716829886df344c54d43558dca412c2ce8d910332161c78384d5200a1d3c6c78508867f06641c7807485eb0bd44494339833201d4161835486570cfc0824327866e3652017c02f10c1049e1cd86b3024d0c26195872485eb03c44f642c986560c2212cc37b05521aa212bc33b138100be01783b31af908e62a18dfe836b12a44be41a38b4a0ec44ac4151923a04be11c80fb1231045e26e8b8a822b04c4097881e820b0e9415881b91a6903ce2d388ec80b303a408b810502da04a412e402f86b200bc07980590af202bc4288fc31042066c1d885a51c6e26fc48c8a9f1239017e12b903a80b30e2c05783a500b2066402f85a51d26045471b89bf123233a449981ad04b2336a02fc57910ca163c2d587b319ba017c4c5884280bf163c2d587b70dee1c5c3d9875b07160fbc40f8399127a0a8c4f980e90d1e0adc0eb82f480b3262c05781b5056616941d2838b068a075c02f8df100b2195466885db121d03ce0178579015e0544079838f10ca163c2d587b70e2e214442481311f860c9c4108859076216943064151805e068c0a881b5904e15e47e18854805f169c264802f1a02263416486e6805f00bc26480af11ce0af41c583ab0b4e0ce40cd81b5092e1b9c30d43398af2233c1f788ae805f132415e838b07560ce41b7802f033226dc1ba82390a5612c4413402f89920dbc159833907160af4258882712061a2c40b85790b1e16ac3da87990e3a1ecc1c5802f10c6075c3d6869d0bf512c62bc84b086df02bc43241518b4a15740a840f381e60dba295c14f1c6d03ce2bc858f0b5603cc3da44c98346251c42d44b187de21120d1c0af10ca15e42c785ab0f6a1c744278f8f102d03ce38e84c8805f064c25889cd034603cc01744c98af2227444988d886df226c81088d6865f08f41974355936225a412442f186de0d94178402f89920d5401745139b961b32287c1310d6614021f7c39d20ad02be0578860864f0c9c67d42558c9e0aa412a426d87de020c3188450815f169c254826d015e3a4c06285a3075a07145c385af0a2a1ecc6c485911a822b1a272c32b1c450d6632d85a71fa2404a12ac37b0e620d6412a426d84da018c2d3865b09ca404a136c8270b2615e42d687b319ba366c03185a70a1e1e5c2c98851072e09b2287c5930af216b43d98cdd1b3602bc1d788551b3a0ac44c3450b83ea08b2197c3a71bad09b6416826d10a1001e00386fc860b164c35242c986720b2212ac879014a0952057c861108a02bc031865b1fa215e42858809060a0a942d785a1074a205c33b87b70cbe1bdc6b786e310aa1aac1978fc30d9a209c2ae8b651b95142e031883686b7350466e819508ae126c1ff85210a4e12bc094870506b606ea23ac47508c513ae5a88b8d04ee2d1a272c64f10f5137632788a288eb19041ba42e99e122e7a0f9c39b0e05014602881f285bf0ba416f4471868e2d021d4c3490de50b961cf82e4840b0ea4102428b86f20a2a1a9c06310c9092611b824885cf0e9c54c42c9855e378a160c5e91fc906de19281b685570e5c4e241f38c1e07ca151c32f1c710a06819886884db0dec0b4424186561d02057c241015e164c13682c10b5a1ecc66e887f09d6169c3cb88cc84db137412080af018e27a2057c241015e09b445382e710e909b605788a90482168405784f904da1a542c8865f05f215e42d687b90fa61ecc6a0874b072a115c2d8849b054e22ec31683530a1e0a02136c5910af20b9c136423b847208ec231426d8b5a1efc3bc82c910e109060578ef7048221f445285930b5a1ecc66e8d9b1b0a232a120cd851dee02bc2c885ad0f663374120826d1b3622ba136cd991155090644588730af2072a057c26d11a209b415580af118a0a8c120426d815e0aac238887f0af216442d687b30f7e35043bc826d116e23341bd89ae88e302bc15584751db211c223ac5790b2216b43df8779074221ea238c3950af216440b4c1690b590fa619b8fb887873edc7fa43a1872a0a8c4f7416982d21efa17fc37b0e79))))) (q (q (q (ReplayFast.packedGroup 6 0x213a08bc0070f922122082c4570b521ecc6a0879f093e265c46040ef800e213a057c3291c71028e15c83290c49012e0518d92800f0b2c003812f0096209a051cfbb0cf5012e011804b08963dd400381cb1089012e1658007025e008c02580a311223a9c08b88b2814729dc1658007108a02bc051858f0b561efc42d8779074220da051c023014609c445040a38596008c1a38007108a0e7402580af09f2169c37d88170252042c23880ef010a1502025c2cb000e04bc413857b0596001c057884500460e7402582bd067a20dc24a86fb0f6a1efc094871d0ef23e8c1d080e910b60e14389404b873a15ec37d813910a9001e02585af0f66337401183490b26001c2d3810501461b9c66687f6820b1ecc66e80230692164c003811310aa0e6c47f81f90375028e1c28104800f008c003810b071a0d2411f812b014622b409580a3031620647db82fe8317028c0959051115d03be6ed8184814703bc0ef80ef0766062c2c980070046169c05186e70b561ecc66e85e7117e23fc464423f857a2554173418b81de062c0efca7704b1062e07783b30b42008c21683af0b26001c2d380a30dce16ac73786df0f6e199c35586f7209a062c347834903be3de20c5c8bf065a1b32077d05110b5028e2bb88c6800f20dc003804b8256209a003c8171142164c2d587bf0ef21ed438e87b30f3e33740118fab1f4621e404e80a3013e03a4431886101de3f0442d8385068e041442a839b13b21bec7d888650252012c00380c51d6a0c9c11f885f0a6e062a11fc7b50e3a3eac051809f1f4603bc37887b90fa61e2c31682e5084a407424c423987be1efa0fcc865025226ea0f1c139055506d601b8f3e82030af40ff810102ff067c197412b9d26008c0da812b00fe05fa095c1b51226008c06581010b4e41444b381dd0b4a0eb4747840700fe248c0a18969025612fc69f86c105e60bc410a862283bb05e471b41b580460d2401181b51d2606f606580cd073106d6011895b0b4e41444b385a5075a008c4c88e93036a3efc4cf86810d8227540fc41b585d605fc0ee899f1a7e414c14388fa82ff3ad40f1412b92de050c00a80791f31008e16582430046169c0bf812b036a34020d6c017162a13fc5bd412b81e6008c1a985a7025611040bf8063035a20a411c41ad85be3ebc3d987bf19ba1de40de852f050221c20bfc0230596090c2ad84a081e70b2c2d384410dce008c0178465048a018c3fb80f307ca130c0d64023804600bc40440238ab60b8416582430fee0f945bc8419131a0ebc41484c3025609cc5cf83dd0c9a18140fa82e704ae0cec5a782c50d7a362c0bf8b85168618440ef9039047e008c14f464d8596090c3fb8419075e130c095817f1686077c30281f505ce0cec16290390d7a1a52302c86502ba181408a8b1a8c5f248c32b46058b5e1ecc66e88770a5f23fc40043e79b8239fa1eec52f0fed0ba608a880685c30b2c121855b075e03cc72585a10cce1b7c4838b9f0fee0f9c5bc80f309f211942d38511170a18c40ef8ba51686181401482e917250b7e2bd857910dd0a4667f87b482d73fcc27a4023859605fc5a18931042a084c16f8aa114822da457b802302d61f3a0d2c3830af60692095c55b0b4e245416582430ab63a4c06682e109f21194061815f0522199c3348293071a0e2c35280f3170a2d3c20c83e5098604ac5bc877d02fe0f745a1802312622a8203ec1f700fa01a22e7c62f0c621772148c3ad0336030c71e82910cd22832222c71d1eea111440b455b8b4e110437344f1936613c43378671196113c665d8673196512ce2d289dc888b3eac41b42e185c211061659051048507e60fc8ce2881301940af4327847a345a170c2cb048621942d386e705c1046e25a811a85d312ac22284390832111c5d28b7914821f1c71a895685c3168c1d682e91c79090e40480af108a04bc413839d0e4611020dec87311fe221a057c0af10c9068e38e881710f220da08bc4650cb6169c2548116815f02bc259884505c2068c44f81ca8347068c25980af108a168403185a7037a12d42c485310226102427882431a9e12ac22e89eb09cd0b860318ea706b102be05784b2848712d42d0863b209a0c9c50140af8346211409780af0b42156c1d2838500c6169c06a80c7126a27f412189a314120b844ff455b80c606f61ce8593018e06f466e87b31b261ca446344b3825e209a1e6c57b1121068e432806303450e66080818e824f04e409342e58c5a263c33c86490c9a198c259876a835b2de40ea81d71685068e2d386a6825f04bc42240d18bb2343205ac19b16ce0e3c0688cf1137e27ec69d80b5035a0dd448782cf01bd04be097884e832738fc0b4c7430b9d057e3b68e97121d04be0978f8302be21941d88cd91c6e04a4749895b068e16940cd8961123a025c0b485a7199a12ac5c384d3134e085c5b041699142163c42a86b30d5216a20afc16910b505462b68192825f04bc2d283b10336057c03181508327162451f84f482bf057c1c283b10336068c1ba82b705ca0d1441b82331d2603141c283b1079a0a8442a88170732064c1c185910cca1d442ad8efc82bf0e142d283b103363a4c3358e37137e068c71382e502bd1aa63d9879f1182218a097c5a50762066c2d38e37123a04bc353c8f1135904be031812e8cd702bc2f1c58d1cea178c0d9461d8722) (q (ReplayFast.packedGroup 6 0x1ec0259021113901ee12b880901de02d45d18f7501de02d402580630b4e259c3b686ab1746219404f833306f23ebc10187b707261bdc79786cf0c4e04ac2d2881710aa218443181451d26040c22b825d018a032c3c9840110be01ec29e8e68825703bc05a8237013e0ccc025806310ca3ebc3df8779069e0a8431185a712ce1aac3db86f70d9a1a3c79787b50e3a0de410183931746169440b885510c63eb40d3814502061ae4074809d04ba194441840b581de0ec42d282cb016a3dd40318865013e0de40fc884481df027c07785791eea335c43040ef80c621941bc8203072e209a04fc85b0097027c0b5898b0096213a04fc0ef0097068c04f83890096209c2c9816b0b5e1ecc66e90670656215204fc271009501863ca88168097095c0258b4d1011012e0308809113e012c1a98faf0f663374025838702d60abc1a9882711fe21541e78281104d018640482cb00960d4c2c7812b079a16b43da87b70e3a1bdc13d88ad015e018444888b5013e22c213dc04b02d60e1c1a0877b1c1607d481c412b82d6012c1c382af04f60d4c2c785af0f6633743e2877b069604ac02583530b5e1ecc66e88ff0f6a1c7403182cb0b4e225c2bd8e9f11be027c1f784ab11ba18cc3168db28503012c0b582af06a6163c7ba85ab0f66337447f8855068204aa13dc04b1e3205aa12cc00700961ffa0b5c16b025e068e2d28259005e09ec43281a32042205a13dc7950486205c2ae886282d709ec12c816502d6213a13dc28104b200bc03188650f2a209c4228817073a02dc19a80e904f50a0641b88270e522112138c827060a205a12cc8091a92095e02588088287186418e40c7818e2112073c0b101ce005207ac00d028503c624b82c701e203d444c42538ec21d8c37c87a713bd092e0068e468487163c6c985770d2e351c7304233804622120fcc3950405078e36b8524822304442674101867a04020e5c335066106ee1c7833883730de40f141a586f20b4a0d1c3890bc503ce0b280f282d70b2c121402f82ca00ba095c3af0371049e1498db6821f162c16e40f78872371204fc53d07ca3eb45d580e9013a03dc48885f703f1012e41b81bb00961f540b585930256027c2bd85ad0f6a068c43040f78a7a244450380ed896e1a8204fc09f00960f940b5812b0af614f42c981bb0faa001c2d687b50e3a11140d2809d01d207e41668910813f217c0b5859302560e0c2bd81bb00961f540b280070b4e213c3b4862d074a21842d682570b121ecc3da87b901d203dc0768cdd088a1e2c3e9809d013e0d2c08783d918aa1914166867b0cea13d46a182a1054a197c257856710ca211409383d703722152087c10f084d06561258b3c825706ec02587d5102d03e603d8ceb002901862c787eb0395012e41b8863000e197409580610376372c025853701f2196c0c5cfd1197903e61c4858d035e34e41de80ad01fe00540588f348097001c6e5884f0cba05ac2c981bb02560184432823f10aa3a8c1a082a10316196c7e88c47197a364c0258ca901f21ecc363844701d21e7c4cc8d04831721941c4858d077a03a407c412b800e213c74d881681f315dc2c7812a80c3217c003865d037603e403085a7104e213c6e583a5032a12b432d818a832b0e242c683bd01d234e404e837f0b2606542bb862d0b521ecc3da87b7069634843a387990dee406c42284cb06620a84119839d0ab2094a07cc061000e205c1c18827109e15dc07c8256849f09645d8824f154909665df8ab51829095e2c982910b5508fe34b83290d4508e60a68cf68407163c68541e387263ed20ddc1bb10b5077e1a1850a837720dc0b582390b5d05ae0308826828703740924103827e040a088c19f037504167a387d0819b0c940f1406186b2018471b813d0b4a0ec44df8e9312b61f2408281430336001c2d38409019a06ec2b681111f7e38245ab863f121e0efc3174111896e15b408883f309e63384166897303be1222066ce37020a16241d885a50336169c29e8175019a25044af857309a6134425583b4819b018471b81750b4a0ec44c881050a7a07743e48e9312b6162400385a71f7e12ac1f980cd077e248c703865702d503364878293051a2bb2030c105000e169c06680611d25050e7bb8b5b12bd03360a180cd0b4e0ad447886e71835050e06681050b4e14f415a88f109561b9c60840cd800e21942c781050b4e3a4c06580cd12ce354c2d781430f6507e64b98d4e82871e7c71b86ab0b1204a40a281430a02248c1f984af1c0e13d20efc02b1ced038e37380e2837716242b9845f099d01860dd8531096a168c0a38523098a018406989ff08be023c1668b56837714c425a85a3028e148c1d68d9f098a018406581ba83970ca43598b188377354c5034139986209345f741178ede04a42ed410590c6169c08b81391f06219471b81291d2603142c78577020a21820c5cfd1195104e671b813d076216944df8f83033616345ad89410bc215cc69b8f5712cd04ae2d48d471a0d045e431812b0272062c74d8116831704e40c58e9b025d062e09c812b1d260df40a3818b1a661c7c38e87570ee20ccc1dc83570701062e2bb8007105616442d587bf0ef21cf442382a9031504e609587c9113a15dc09c418b869e0c8c1014139800e203440882a9175e334a057c697015d04ae0038865209e1ed438e88171a66) (ReplayFast.packedGroup 6 0xafc7ad8b67139d01a62c388f480c73e541834035a06a005a009c00710ca3e0c01a8013007e001c43280630b0e14d425a8f771a2211e46b54063800e219401f85350b0e004c2cd85c500c606bc0348d1500f610dc111821100f2178404f80150fae1ff406a809502e20d844bb829680f719743e54069835e161c0be87d7077a01e4056836301cd018e01f800710ca161c0958035810a004e0038865007e14d400980350b36161c081865d1ece00bc6e5806309f603541d780691d8e27547088ffd151101a66e5865d0c5a32d2031c65b1fa22e9a01ac03f005e001c432859b172214d42c38f67017a04ca009c00710ca00fc29a8013035e033404f814b031a166c5c881030b0e3d9c01780350472083c11080690cba166c2c385c51b96216c60c88f100f6018c59a8be90606330201ac00710ca00fc29a80130b362e44081803509f5018e1d7858703321b5c28b829f1b1a018a01ac65d1b960202009c03f000e21942c38f67094e00fc2c3800710ca3d9c29a859b006a00bc05e801300fa083c0b983bd04420d841b2829511e2051203ec00710ca00d4009814d007e14d42cd85871ece10bc01785c5031e0424058807d0ffa0d9404d84611caa18c4826407d8cb606640d48d8d01223fec0ce84bb0db602842e74013807e161c00388651ece10bc01785350b36171432d85230a4e15b425d86d70db21afc00987fd0c86173a01ac03f006a001c43285870255004e00388650b3614d40178187021206640d48012806b00fc00388650a6a166c2c38f6700fa02f432e80350fae05cc3e540cf825e033a05ec10d096a22e408784290a4100d60cc800710ca00bc01f85350b0e3d9c2cd85c500fa00d40a6865d017a0ebc28480f3031e3da436b8b9b022e196c5868cb120d22ef2099c65d0cb6372c0c540f38b0e001c4328f67005e066408481a91b1a067205ec199000e2194017803f0a6a161c7b3859b00fa00d40a6814b056a08c40b983bd040208ac1b08df70dc500d63ef803508a2363428c8ffa80fb00fc00388650a6a166c2c385c5019a00bc0c3818d0212043405e87fd06c20d940a4807d1ed20054079856d013502f60038865007e14d40c3810d0212166c066802f033206a405e8091026625141d7814991e20ad40a2c65d0cb6372c7e88c1c826700fc00388650a6a33da097c68f0f7a1fd465b412b894e3d9a08bc6c3002d040e086896d1eee14c445c81b5035e061c72780ad0161027e2c685e1002a027c0d9410188fe3bca07fca751ede3252009c013017a02444a240f38b42078a066c0ff0282061a017cb4d005e08dc01f800710ca166c2c385350a3a335c7b3838f000e21940a5801103320ebc066894480fb052c205807c81df1b245f840cd8d7e25ec253402f807e001c4328587071e0ef4074851d0022003c7b38b6719ae06c4253897b12561afc191885b0f36213c1bc8dcb005e1dc41db80b3854e2112017c755130a2152003c007005e3dac433402f805e213a057c59f1295018e1b287fc805f008c031885b005e35640578855104e20dc35983931c6e045c21140af872e215441b8cf91f2a108a017c06310b602cc431802f10aa209c057839317461fb42e6883681670de42cb80b3019a237a059c23f10a9018e01f806310b63c9c413883706660e5c7b687730dee02cc3c285290a761aac28940b3807e018c42d8f27104e0e5c41b83331eda1dbc66e8597005e02cc1b18365074e07d41a18317063204a436b8d1d037d02ce01f8f27104e0e5c1998f6d0ee61bdc3b8875506f2167401783a70b0e06640d883bd1b96218c07482d91e5e0adc35583751b120d0c1474063807e167401783a70b0e13e40cc838f046e147466a8cd71ab20ef46c18011098206ac7758e0a805f00fc7b5802f109d016600388e88097374c0e28361125900be422804b007e00bc7938e3710aa0a9c09484dc809700bc01f882310b500be422802f007e209c153837907660b2c199861b10aa012c66a8f77056a372c32e8f5080970de430d8855075606943b986f70ede1d2c153804b1ab21a1441b404b86660ecc1658dcb10c6197479786ab0686016415a8bf2807f001c433402f90b6008e003835510cd001e01f802f000e0ebc4b580230166012c03182370716169c079819b124a03ba079c04b0b4e1b9c0178023007e001c11b838b075e0a741568d0f048e37a43bb8127052903be37389671da2030a071c9250716075c3e2865113a102ce1c5833d02fe040415e8ea103fe0782017c02f109d00fe017812f007e03cc059881c807f00bc097803f104d02d636086e2807f00bc01f85af108a09641a9884f04661ecc3df8cdd0ef223fc1ca82a7077621541be82bd0752205a059c845026600fe017812f009616bc3d98cdd007d027e1b28d1680f70aa441640618b421afc0ab405986860c6c05581491ef900fe41e8820805f00bc03d833502ca0b2c0258da2805f01ec432824310c601ec0718061013e169c025896710ca169419a86e70186199c33485af0d56163c017858d033205942d387b30f6e1e7c38b86f700b21b3405b868f02a215cc6dc84af09720fc428084f30252151c12e80b309162a8c4f3803e813f027c03d80b51089038e04f807b10ca15fc41340b586f20f0a030c04b0b4e0b2c03083530722038c025807b016a0a2c413839707d10186030807a816b))) (q (ReplayFast.packedGroup 6 0x65441a432198ea08e453c431d947208e45bd42dd85ba2a1218dd03100fa24fa18bcbbb04722932188c2a50b7e095a183c1e117290b362e882cd001e104a182cc2114be08fc61742ff83c22e2217ac23918ed0bbe4d48c6085d731e453e823918b5019e18f806685cf3a2479286e285cb29045bc82e184722e1204cc0990ae50b7e5428c6305bb08e4640415182a20a9216ccb3d1dba00a453242d38aea2ab2166c5d307e2118a163c1e117490a0e1418a38858b325c63a84151659057e204874502bd0afe5fd8c0704722972152cb7b16da07e45c4429f950208e463e429d83c21b3a14dc47309b10a5e52d823917f10a466098bf903f22ffa147c3611ca50a362648802850f0a1c0c4428b8d3e033a144c01716c61b1c5ca428799ca3dcc2a14007800e2192140cc5d18f608e453f409381260a02141cb89047e2db2117c283045d08f64918d2a845f28d451e81f9146d02e611e8237017107761d8859f0a7e07744c8822e81db14fc2c18d5307da13bc07684f285070a0c5b8823916fd0a0e11d823f16d50a0623b846284f7182c02686350e761d0c3498ea884f31dfc6e442718ba239aa02ec0d501a60174385406780ce0c72134c00907f5099631486b10d9d09865918c2909fe310a0c8cdcb03221974579425f83c219ea12ec0d70cca20fa12cc38706bd095e5ca8b7d03f22dba124c5831fd5091e0f08ca0834b158c0d2424388320f8211fc42110bd01b6036885e8477107c42f4239883a217a0fcc41b10bd049e1568126822314c408840af869202ba0bec43f03f10136026817c822f10bc08b42338a361a1a041c5f3010502462d08090840b16641ad4127875e049a101c0090f4508066928fb301fd07fe2f9868a818f031c41341fb9c5212d448b4111896a15ac7148141022100d601a8b1683f3202429d8d8683db16141358fdb091d078e23a8572830f3fe442f4133830e04ca0f0c62d10bd05be19b816e82b7056c42f40ff81fe115442f41db90be0a245bc41d98bf236f20e5c40110bd071e2cf89911bdd070e66f8014837f386c6d641bd9b9e22220ddc4531e3e217a0dcc44f04f106de541885e836b0f6c42f41b18a0a154428141af9bf638520d5c4b51ce506a63368b88834f330c65c86c3198904ce0998808834b15a42e241a38c020bba0d0c0e902a5038e11b838b01c5039e07383d4833b161c3eb83bd137a01540e3409981320dd20c5c1310f3905fe1d7890d0d2905f63058e7a82d726f475640bd8cba048405e415b9842309c20e8a5e82af075c134830b1342379a0a9c33b1e91054621a8d24829f15847594149875613520a2c3611339027e04f8d7282672bc451d8167162d04be7098e89206104ae1b9823a823b12d42cd83b10ae21f9c4df88eb01a503ee6f380fa815f02bc82c807f037901a61c687fd00d23a4c8248e36822f3b1c0e18e6d00ca3a04487410f86ba0d444bc8282821b03343f8410b991e19cc64641099b2238cc82541038b0610aa079c12d037206dc3b785551dcd03c62cc82aa81cf0ac442240cd8ba2054a056c94f11ee059c4b14083888636ea02cc3ab121a3d5201bc69f19d900b629c84f2803307d470582ad006e00b420c8059015a0334041826b045639c42fb8447087a2e6c59f8b6f00322bc2041c2ad005a03344a982491c1601640fa8037010602841b18f5f03b640e407383210d722432073c8d3062203c41f384a90b36039c2de8637121903c6065814e81cf12a42998b9e819b382c0fa82ad006e0332056ce0b03ea0ab401b80ad019b35d46ab826b043640e2056c2491c160ab401b80a103ea00b40418059015a0e3c11b8d0f12a6370408e40ad8196081425440599c1600dc15681f5005a020c1248059019614aa02cc037055a07d413982f9019a0164112821917122a7459e8b51168e3bbc303873903d90166066834303ea382c156803701420e1c11b8d0f049202b40ed83630cce24346e0890b064201740ad87971c320162041c1d9010602b2066c1f5006e382c15680cd1aea40e2066c1f5055a382c11481db207100b615680371c16039c01b8e0b055a0284016824903ea033413081fb045608a41a18086819b00dc70582ad03ea09ac0ed80cd055a00dc1358d731c16129c016823704920e9c07889cb010d03c67718e511f3a2172016c4a70492382c01b82ad03b209ac0fa8e710bde17e42fb8ee3045600b45778e7d167a35ec5c740ad815a09aa073c6131aea18ca05ecdcb017903361a19038817b0644589409f8a723bb202cc65d0d1900de01b83a7071e08dc0cc8d83055a382c124890d037637a40ed80710bde07ea01bc2450492382c05e83870716099412f82ad03ea03cc1158227006e0d0c40483230c4e0ddc04e88171c16033438f871d0dee1dc47d3865f10c2213c41381cb10c60bd40aa8864806f227402c8ded006600dc1a180f306ce234c0fa80e705f21674333890d1216027c2c1829a813f03c4472865d013e2bfc5878a2d15f62c442f2860f04b5039e6f68033006e0d0c40480f30c623b8c25380e681e7023c6ea40e791b2152c47040cd8342213a05ec2ad1c1609240fa8237011e02ec6fd8ded1baa15bc0ec80ad9ce217bc11540a1846e266c68f40138b0e33f4009409f8242239432e8b0281231aec4d240818a66166c180407d875e3bea03dc02f000e0d241d4810b10ca) (q (ReplayFast.packedGroup 6 0x3c2e88413008601ac0548bbf15f2384c0e381810d222ea419d8303107501ae39680d700d6045e5d48e13172d02a600f85df207d010e5248a3115222a140148e13175201ac39d8d3d1ae240fc1f140338086003c2fa8033168601be2df803e8067059c022804320061cb406b8027004a003c0b3820f00de2d3c2df803280df17442ea86d503ce183c17c8737002d010e013804502ce083c2fa8043167e2d24801872d0cde035c0918b988087010c1128a8c808717d45e0802702ce18c4022820f17d6010c00780251d8e08842f79003049a02a439680d70cde079c65f893f1ada045c0388b37025a2062013c00f004a3b1c561800f004a01bc7638167041e009c55e406f9d8e17bc56240278cde00943188d6d004e01140078ec702ce17d470981c7127e2b2455d8ae7049a369a013c045001e00947638167041e08942fa85ef0be218c42e88a17142a286c50e90030e5a1cd406b87810826004402082c11c62284c01381c71431011600780251d8e17cc55f806f008a059c10785f50be617bc5b98b3b168a00747eb866f0e5a2dd406b81238dae056436a40a9803a20cc7eb406f844a17cc51a40458be62de2012c0450be600945b540458be60894012804500de18c40078eb914cd011602280250be617bc5b940458c6201bc2f985f502ce003c0128045007e16fc5da801d0cde3f5c0398c6480df009411285f314d231442f785f3004a01bc63540738e5a035c091406f804a17d42f98bb70c6217cc0b3800f004a011400e8fd70e5a035c41f901704e624fc6364045841e2f4c1078eb917a1009601280450c6208e40078eb91709011631880250472059c10782250bea17bc16e8bd71772400c023872d01ae405c6418c89127e1b5c1398dab190d0096112802514da0894012800f006616fc5394033852e003a012c00f041e08943188025008a294c2558225041e003c2df8a56804b1df43968025001e059c11285f50bde18c42e985df002201bc014900303a63afc1f18a850596284426181810d2204847268033012615142a48587002a16cc4f8406f844a291c25585bf149d01162fa822502ce014c01280d7107e38c4139893f1496009e014800f02ce08942f786310bbe24fc5438a8f0302400c39a878100220f8c26185490b7e2a52012c167041e08942fa85ef0be218c40228027004a0c5c5388a5515223f5c6ec872d01ae20fc7188273127e2a4a022ca2514462884514805300523f5c39680d7107e38c4139893f1455009601284c7001e059c11285f50bde18c45228a6f05aa093439981d4804b131c0138167041e08942fa85df00220f8c3be878301ae1bd409d8a4300a620fc7188273127e292a008c6310e66003e0b3820f044a17d42f985ef0c622cf416c802505ea3f5c39680d7051a18c42f98225041e059c2fa8b3d0642004401285f105d60b642f782f51fae1cb406b80450e6a1e0411c8b05001e0b02022ca65179e313480b883f00e63162012c321002217d459e82250be617c4219802514ca316c58080a91651009619083ff002217d459e85ef0be218c42e88329008a32a4162802516110116107832108660ca402280110bea08942f982d9167a059c2f886310bbe3f5c12687350e021e040378165001e0f8c26185450a2209f4263819484fb2bf4574827d16150116023804516390ca619080110bea089459e81670bde17c453c8a7d144e093416a84c703aa003e007803e864317d411285f305b22cf40b3820f0bde18c453a806d17b2325c7eb872d01ae405c64c8ee315aa1b543078c9d0dae327a036cc5314ea08e46384011830200442fa8b3d02ce08942f982d90c6217bc17a8fd70e5a035c036880885eb0c8462b406d82ce083c11285f30c620a3431882250be6059c107806d0612405c15f893f04e607bc30782f505010c265e7823917a90bd680b82bf127e1b5c139883f18f90afe17a8c58851b29945358a510652048e41f807384e624fa008c631057e10cc0c085f50be62cf40b385ef0c621744195848d05ee3ecc2098e13002200fc0398123199e24ec1aa828c82470044019818101d201cc49d81231ba60cec1a28b8b049a2064417882d0b320c22195c97d0c62174c2e8832e857f060426f85490b762e4a0b3c20f044208942fa85f30bde17c431885df16720afc5fb8c0d18122f1452c832508662c7c6058bf71c26303c33e860f1b4e01ac3248168804b131c0b38024857f0afc1108b52857f18c415f8fb31c2614340e3893f065616fc249432b8c620afc0e3893f1c261b747d941c7838e12aa15fc221044a17cc31882970b7e0afa14bc63109550a3e14b8bfe838f16fc709807c80e30a3c038419582ce2cba007c465041e088411285f50bde18c42538b3d032a09140008d7501821cb406b832b0662003c194893f075e01c400c838707160e3c147834d0176071c6f4400f8ba617447d984130b36003c23185070b850cc62e985d11812296411c8bfd065f3ecc2098fd50a0d0cae3188225044206546ba8465094e17442c385830176104c192863108ca129c2f885f3044a17441108d750176104c17585f5167a0914060872d01ae083c2f78329127e01c41c58dca86530ca45358a511d5e29ea194c23905ea405c5ea41958bea119425381b50be617bc2f885d1032a11947e8432594b208e45fe419586423ecc209872b16ba) (ReplayFast.packedGroup 6 0x3c14086d70cde009a015c31d16d9009e15f8a7a801f00442f885f30c620094716821105d6003c362815a804b00842fa8011167a003c2f985ef0be218c42e880251862315c6548bdb00523b3c39680d7004e39ac17b8a7915ae392402686d71751009e00780110bde009461885f1195217d459e85f318ae00a4767872d01ae2f6c31882f518ea088c029883f012638c402a40258042004400785f50be617c43188071005624fc36b8273008200940138032804b2fbc6108c2704460092013c0510112088c01382810e5a0bf4307893881131b146074051981a088c1754041805624fc13980210dae17d40088b3d001e17cc2f886310ba2177c7358fb3082635b416c84f900820234028873b0e7e35c43d781d3011e30d45908c370c1e19f418186b480a307ac0f7860f186e0bec598402b80e217d40088b3d001e17cc2f886310ba2177c0158e6b05ee35b416c8051011201345678ad90ea62ae2044cbc917be2f647098088809b013453d8c331c9232ac7098c9880a31cec6b881d3011e30d45e48c33159e2c8431a827f00a230b47098c36811f0b445c7402b8bea2cf400785f30bde17c4318808f0e7635c4013822300562fda047c00f0be618c40498223012e023c0ad409786122942047c06d012e29ac63b80471c92182c0f882811d760be40478b2a812f01b402984f71c7e379417c82811246145451782391651024e5f78bc517fa014c27b8e3f1812379458f82f9181e023e28a8922811b2f245ef80898d8a2f82038c5df0be217bc2f9800f002217d459e82a1049a01c439680d70ba218c41138e6b00420224275866f18ee20fc5ee4089927e1b5c1398b47107e31ec61386c518f101c601581cf1f92308202ac273127e329a010c0110be618c401f8021042238b402a406b864a2fda02ac29f18bd0086008800f0c620082019cbc50612088c528402b8052030409c8ecf181a09346544027967a0b641758ecf02b5009611c8a5e804317d459e85f30be2177c62f8be3187200a40e9872d01ae0c6c010893f04e620fc63e8e13193d008604680c3195a03540268ada80230084108803f0022009c2e886311cd6088c00785f50be617bc2f8859d00660c6c01580251d26045c29a8d9d037a01aa015c011007e16743188fc7094d004601588370c6217bc2f9802104460844253803f0b7e01542e980930b0a0044038893f15962112039c3611cb900ae2e98055012600fc3188021001e17cc2f786e5005600fc2df84a70b0a084411180111d26216c1548bf1159a023c0634055807e16fc01082230bea17bc1278631094e00fc2c285f30bde124422f85bf0be232bc01082231aea16dc0138211001e20d403980551ace034c1d681c5207a1e1a039c223094e17cc01f85bf0be211942e88e6b0bea177c039866f012e022459f409795a22b8456f86c50dae2b8a044c089155e2ac47ec8aa680e72ce45668aab17f211a4044406b97ea30946158bcd1766400456940278bde17c401f8027197a16fc6644027801e0084111803f0fc217bc007803f004e30f42df8c48804f18c42f785f30bea003c010822304221744735803f0ba601cc049806b004e2fb460f827304ee24fc663406b8056129c2c285bf0022023c60a88f1048a01aa047c3af1b5e0a540de801301710046015808f00aa0042039c6310be217bc2f985f5001e008401f84a70b0a214c248845f00e601546b380d304e60eb401385bf195e07146e5903d05e5009e31885ef0be617d401082110ba239ac5f68c6b19222f0c013883e80e718c425384650be217bc2f985f5001e00841118211007e01cc5f68c1f17862b940758ab680e7129c42989730ba239ac2ea85bf195e372c17989371f4240f414a90071e8224fc05a406b98c62efc6408add1fb22f92010c03f0c6200842f9806b0b7e02a2035c631004238b40914021801e17d42f985ef0be218c42e884ab00d616fc09d8ec7082635b4020809716c62e6c59f8b17004201ca04bca1914a6025c544413b8c6212ac03585bf024717cc0ac4073803a20cc767406b8ba2003c31884ab094e16142fa85f30bde17c403982f7011e048c0358a6914e6298c5278a5700523b3c39680d709ee20fc0b38a3280e7003c31884ab0bea17cc2f8816b00e6048e09d8a9680e701ac5348a7314c6293c50f8a5700523b3c039812282d717c40078631095617cc6b685f502d6384c18d416b98d22a346228cc317822cdc00f8ecf0e5e410a054ce2d0151059e139891a82b328ec559823916f9025e2ef8a6114ce291c54286c500522a2c13d86d7150d023e04b808f092104ee63782391925048e5318a95152e29a4527804d004f00a47fb40258956129c2c28fe70b8a01540128e5f03ba27d41798026822f003c3188923205e24fc4a681791c3e3b0a054ca4100d70b84559404584723222021cc67190a08e45444033801e3644479893e804f05ac0ce861c804b37a46b384908023070c6f4400f804e059c0088275001d00462f78033041e2d2a007c5f10bde00cc5d380450bbe18c42f885ef0bea089401280331ada00440b380270086007c00783e30efa035c36a860f022d003e31885ef001e009402280331f6635b42e884131306174c26184c700d62ccc57581810d22333c2a482e31fa6024c3fe406b808a131c26185df0c6217c42f785f5044a00940198d6d0022)))) (q (q (ReplayFast.packedGroup 6 0x19bc641814f18c902b6113807d059d027e11f8b7880b7016c0e38fdd013e016c0e38ec30fde01bc79081b8813f016c0e38fdd038e01bc02d809f1cce3c84152409f96f602b451c831d04762db45c4809f1e2a13843f980250c322cf409d8b8f048a180c5a385eb1c360be412d40ad827205e478a828316da10cc18e405b80b6071c0ac80b500de07b479080ad0372202409c8f1483db399c02d8f21053d02b60dc86ef1e2a1fbc05684d100160b5202dc05b109a103a02dc1c700de04ec78a81ed00b61034012828283db213420941c79e42071c0f2829304a2129c07f8f1103d9071e14984a7038d0a4e12884a705810946253825084e3304c52d823b17fd094678a8249822a06ca11cce1f1b59042e0858c28842302dc03780a91ce5080673582568143028460941f9947608ec5be41ed848e32743618c94807300e426684b502ce04544f58573059a0fe43458009049100e66c383f51f960fdc2e88039037507360b381151a05071e0ce84cd040103d630986150bae17440a380f50446088410b81c703da21940fa81cd030d07b60c6818f01ba004c25384f9044e02a4487805502920db47d0800d024a0a6c0c3414f84722a1a07ac615029e40ac07a41cd9e06020c01d818e81eb001c30986150bae17440d982210446085c04c890f00aa052408a818d031e071c7d080f4838f349c679869e828f18540fb40b1801e0ffc0918167014a094403f84b51a2240b405881f48203048c224827680ff040406d807e821730ec0fc8c228203048c17180d280ff048c080821105a204d401280570282051c0a7861300fe088c2538b530216024406a41018246040400783ff04ad042e402829911e1040600783ff02ce048c01880831f963d1405281c701860404239810b039a408c106821f0dae07b436c8f830453282c4788b54839b048c01887c101061f2a058c1670162146c0cf410b9f960294091828c801f059c091800f014a030c06d810a801f003c042807f02460fe41fb8271057d042e03c800f01b2021403f8123036e020c3e0810b043e1f2a085c16702463e0c03f8079001e021406c81b701063f2c7a283fb0ba239ac05281c7020211cc4f882e901aa030c300810b0dae0a4c81182288217042c0e642e9802a201419382b511e224fc0e641b7833a06dc25a84a704eb11cc13a410b821619c43378c8a839b3014600866d1805003e0078085039a3c4409182e9010a39ac14484b106923e1a17ac085094d0ba6042812302ce12d414a81710d5d073600780850246095a007c00f010a048c3198617189e021400786330c2e01ac309812305a205c41088225043a088c5ff8bd718522ee45838c83190e073439c860885c709ec05284a685c334f412142dd8c2e0092124c115049227ac0058d64833f02940cf8d1a8357059c0d5413582ce0094035813485b312d414a42d59ef615ca168c02500d612720d5c11503550b1609182768587059c273428b8c420a2a160cc5318e207e464a42bfa05a12d40b88248807f120401f4041808200fa14fc311007d0a5e7ef803e81db03b401f4249849200fa14ace95007d0a36804803e80bb017401f4287850e00fa009c013007d05f60be803e8103020401f41ed83da00fa0d2c1a5007d09fe2b2803e84fb0c3c01f409f813e00fa097c12f007d047608e803e829f053c01f4103820600fa13dcf2d007d0426084803e80d301a401f40af815e00fa016c02d007d0326064803e84ef37d401f407d80fa00fa13acb9d007d09465c8803e849b2acc01f4227a06200fa104c301007d07de825803e83eb3fc401f41f18e5600fa0f7c3d3007d079e7f4803e83c7339401f41dd8e1600fa0eacfdb007d074e38a803e839f33bc01f41c79ece00fa0e2cf65007d070e3a7803e836f3c4c01f41b39c0600fa0cece19007d06566f9803e830337bc01f416b9b2200fa0b3c59b007d05662da803e828716cc01f413b8a5a00fa09cc53b007d049e29c803e824714d401f41178a6600fa08ac583007d03ae29f803e81b71b9401f40d7894600fa069c5c9007d031e2e3803e8187171401f40c18b8600fa05cc5c1007d02de2de803e816b16ec01f40ab8b7200fa054c5b7007d02962c2803e81432fe411f8a5a8133167401f4097807e1674049c3af00a9023611d8a7e80eb338457a402f807e0e3c2c383bd007e02340cc838f00ea0ebc2ce802f03ee0ab40fa82370ca61a2405580a11b11023601f8199071e01d42ce802f03ea049c05b86891b1100be01f802f011a008c1a6825116c600fc049802f101202340118485012e00fc0ae8865069a09442df8115164d025e01f802f011a008c1a68251012616fc296865d1b96312a049c03f005e0234011834d04a2121404985330a72219432e815d1b960ba45924093807e00bc0468023069a09441568093071e08dc66b80db060a009c72d4093855a00fc1c78237090a161c0d98a011e79023e22881b6805300a4755408d99ae0062044c35f07aa082416140718686003c03581430c6501ae0078d2a80ab003c27e405390c2205c0528836805f3dac0174051839631fa022cc69008a2a32026c09903c5012e1c28345136a075c7d081e5002101062c3859f009500ce239803b09b23c0a013c613004b003c3194021803a3722008c2b31e39003e00885f30c62009471682110bde0bd4105806b0042) (q (ReplayFast.packedGroup 6 0xbfa00bc179002d00565d2823b1709003e042801507fe003c6924015802a005c71b8007007602a405b84a70162219402e8035053e1b5c44a847f12fe014c0c48219041a087c13586d90451017601d84a70162219400b805980d600d2029c4730ae60a6c7ac403b970e005e07581231a4a00540378017054a01ac015c123035a219200bc12301d600540378183027238940ec8b151a4a020c4328b8b0056005c36b81a9171900ae27f8b5e802b02145c98015005600ec02980590272050c0338dbd00ba248a033c02b00d634940ed405d8cb236947ab819e80b300ec052827480a701f400a403b894e2e4a00ac0150057048c007827b07fe157a00ac08500560d0c033802b010a01c400a83430312095c69487ca805700544328079010a02640618115014a3f2c015823d063e095a015c2271d0200d200ac085052e219412d8085002204e40158923002900ae0428b930022050c09c902f03b624fc6de40159b7a076a008c06b004e089a003c011002a03ac02980db07aa001c01d802b0446054201dc00700a6036c1ea801501d600ec11181db007610c40b5403b802a001c06d80eb002200ec097822e8077005400380db01d6009430b82e4800f014c06d83d5000e0054075813902ca01640558143010200ec012802702fa3c0c71d820b0bb20174239818513f237344ba85728077005409c80eb00b2014c06d803b011219740408601012a0d9c03a4095802a04e4075805900a6036c01d80890cba020430083d106da01d607081851fba01d2044c385034501d603a8fc51b95020600a80db00a6001c00881790112042202cc01501d6059402c8080805700ac16e8282810305f417f4053800e0d040088108800f00440038273002a014c037805c80eb2e845c0823b148101761a580e680a7014c02cc0a50385014e02982af03dd014e05f805900a62a7202cc01501d6129a00ac01504ed012e05280c080770d8c4e44015802a0a3405282f4802b01d40258015079600ec069404b802a012c008818d08b606ec01dc4a7014a0a3200ac0db009601640dd80d7011e00ec00a83471ec63bb41318fa0807709fc01d895b03ba12cc1d181d3027a017404089ab13f1020602580590376035c0478011000e0ff409285d5031e3424774403b834a012c02c81bb01ae023c008800701020d0412c835f031e063405f8365007604fc07c809b05620352040c04b00b2023c00881f712460a34125819480b30044003808101a610a406e809500b207dc1a380111a9a02640818766812b0f041e38341068e09fc008804b02e601946c584170bb234241ba805d0966058c07282951f0e069a02ec095050a017206ec081002213a4025818f031a03740328d8b082e037c0b181d30515037e1cf831906c60d7a040c01109d2001c02583cb031e063406e80651b16020405280d7030203fc101816307ca3c04092408180220f2c0c68065082e175c2ec8d8b031e03741e483c509d2012c04080ff015202dc0778163033612cc4408573098200546a980df1efd03be0258f0101a2033a040c3cb031a362c02584291afd012e02581f680f703d4012404b809601d606d8e568097012c1a0827700d6035c15882b3042e196c04c80db02d6071408186830226372c65e404b80220ac4084401181de00440a38024802303bc0918011022a00540ce84b5085e10ec03a902b0d0207c2008c34b024603bc080818d028205340a5818f0102004432d807b0096348c159812513ca416a008c12301de04040c68141031e020408f807b070e012c2fd8010823f048c08f85610519047e0778123058a10bc815905301de048c04080db038a0f5410b81131b963322089d00b117903be0778113001e0ffc0918167022a005425a8137205a05c446d411381de021403f80ef8696048c0c680ef011e147c0fb40ef824606340c780dd01de045414640ef8076036c011811e80b302140994015999a0b040d982ab03fe0fcc1f881390226045415f83490312015c06c8299015211cc23f847d0ae6139c25b84b9134e0bc44908015042a345c16180591f7e23c460980ef1831016609c828700b20352161d05113ae03520fcc1f917290b0609c8b9e836704e408a8349036609d604c80c2836707fc1558113027204546798189043a015c17980d909ae09d40d941ff822604e414a84f303fe0b642b3869d057e0d240c480570582009c319806b0bae243c0a4816285830afc089813905b2349408a82950ace0a7c06142bf827233d2155c4a70533045409c81b2839b04ec0e6403981fe00e40dd4293814a030a08dc4b5026a046a127c26b049e20da100c201029d09a616c902d207a023a12dc017097a2c6a08dc13b01fe035c08d4251856a23c4050411b8276053a083c1f10d3612d409d8115020e044c31d811b02ce035c6818135011e09444bf857284a3117422f85dd081a00520ffc115020e153a0dcca5f184e08ec617408d811a328a07bcfdd03710086397802081c302ac0a186ef0076138c23f847301ee15cc2ea825101c2048c2604033806607fa128c03b01c21f347c8423f8bfa1e241fc800b0012133482082c283db10440f6840e839f048c09c81cf082207b62e88268811b023463d40b5814a06ca02dc37d05550116147804500b602d20e3c167022a35e20a7ca3b172a08fc5b7409f974a027c52040b585be) (ReplayFast.packedGroup 6 0x3184432820510c1003e00780090006202419b88610afa0a8415480b3106e0ebc11b833f003200bc15b830b10aa343c3228db5013a1e3423740098012209a008c24d16d9003e0048809102e01c44134009800620240048837001e205c4e9867f072602cc00c8854801f002401f88368013000c40483370766218412282a90c9e0024020865b00d23a4c32e8dcb183a311c6bb831300a60d32004c00310c2095440b40038132021400883b300fa0054001800f0096002425a81f1026a02dc06882008013005c004400f8006003c01381b70022005441b82a9076601f401883af0db60ad460b8665108900c603e805110c9009e04c836d00aa07844c0400f813201f41494009801e3ecc04b8008801f02640478251075e0b9a001c07d0006003c16881e101be3252001c07d10ca000c1d78050800700441d9807d002a000c00b803107f6153404182b5127e13c200bc0991a4a017402a83af076223c415a801700b1000e04c801500fa00441d98003004e0b9c1d781ed04a1009e00883b300fa00540fc800381323ecc001400f8132005403e8011076600cc22d800f004e000e01a80030126002647882b5051d000e04c80a50be63c0c7a980971202002447882b500063b8460440358bb20092013c07d0066116c0fc800f8066116c03e800f0466009c035805c804f026402b80a501b215cc23980c0801f015c019845b00fa009c02e8fed0062003c0434027802a004441b80270552088c0298017037d00ce04c801500fa00441d98837055200cc01a807f00ae021c4de8031006e20940868011002a20dc154807d0522087c71780ce806f004400a8837055201f41d9806b0d7e0a440de821f021500d604c8011076601f400a8837055200cc052803500d6146c07081ba806b01f401a802703f100d604c8011002a20dc154807d0766362415a8271051e00943008f53019a093a019c099014a362c0328d6d0a32104c74080911ade1b8c48782b506da00cc604857308e60282019c07f141d005600a80c705ba02c200ac099002a031c03e8033006a015401b836906c20dac3d68dcb0076326c0218223043a4194039403b813202943008f53028a11f40604035818e01f40fc8015018e00d403e8fed00661f2a01ac0c700b900ce00a80c700fa00cc02e80c700fa005401980b503aa01e410f81f88067026402a8225043608841b0836b04ce01cc7a984830075005604c80c700fa01b401a81fb1f6601541b0836b002a089410d822104ce01cc24184870075005604c80c7006a01541b6836b06c201b4013890f00a6009403e81fb1f66029403380c1036601ec068804f006600540c3404f8132029406084f30112013a033c86500fa00441d981bd02ba098201ac06d006a019a007c00f019d02c603e830680cf01f4258403580fa031c03680b110ca026405880a50182019c692805d08e6139c06c80570069019e04c80a50182032412b80670185032604c80a501820b9c0a7836d0187135c77040b1813207d4088856b039a3a0408d86e306da06da036c09901921afc00880c700da01ac34786ab00fa02940618cd70db21b5c16b8e5907e217fc0588e2d094a3c44116822b03c2356c19182a10d961e6c79c40c98132031c035807d014a3c9406180c9018101b6063806d00d6035a036c0c71e4a07c403683f105ad035e04c804b018e01f405280c301931b5c03e805d08fa26e2025c09900fa012a063c099010b082403ec07d0276219404283b1018d01f604280d7106e335c008819b001a01f44048863102e19fc06480b280fb003403e40d780220034042880905520cdc1a787750ee61f4c37b80d7066e0d3c3b9871710c619fc40b8e3700d204a467d884e81af049c0f08b770539021600880d7075e021441b837b001a209c404894910ca045c04c81e100aa01bc5d240d781ae0042042c82701c6004406b839701ca205c1be89d31292021443140e58332032401740e3801a202206bc00d10120cdc41386e1108901be0378b8880a302640f0805505ce0142063c099024e078402a82e7039601744f1847b18e5004642d8099014a036c00880d7018d038604780671dc1004606d801081bf035c0f082d1172901b6036801081bb002407640d5827606aa069c429047d03261d780e2816f041c05440b1827609a2057c00d015d02ae06d8e64815304ec16c409f822a13b204dc38b02ad02562ca8252811b0d5c0874089822a0322042c13b10c9020621782dc80fb04840c8407988fa2aa201cc4a7007101d622b849a80e30e5c4e940118022189c163401180222e92036c167022e09f202cc05d04720164432406793ee278411d890480bb095c152806f03b5014e04c8f1a80771134036402b8dae026408184a6801f05dc0074017801a2d4a00ac171001d003601580eb0272048c02980150076009c0358f03121e003200ac02b01d60054037801702f604e402e806b05ba00dc140815b0d8a0baa02ec02b01d60054037801701ed014e00a806f02b2005c07583ab00aa0a0c0038139005605ec075801502b20eac02a801700de05d43008fdd03be08b411881b9062a0ad404681530d8a1974123401580a6005c075801501d60042029c02b01d63f72015c03b01d60b74035801100de00aa01dc01701d600ec0378053013e03ac0e74053807601bc00b80eb002b0054520403b81d6))) (q (ReplayFast.packedGroup 6 0x440098015001e092470880810022004c1078225043608842f780250986005c04f84b70b9e18e400d82a914b630645fc8bc7182e007c2f4825d0efa090a00dc17f01662fe40148b38802f32145dc8bff14da2f5c2f5801d0552011c01081d0802b00140018f0d06762152009c011001e00344048337188a09244e380250986000c0408e11089230a4611821114c2058400f84db0092372462086ff0bd20b82008c003001a20240058865001e0094261833710c2004461e864b0492020470884491852308c530801f080a004a008c09903ce000c0068809066e002c432800f004a130c43080811c22112400a801104ca1f8c6a085950806198c03a401599022a146318049003e086c5df85ed002709e412140118006218432788370c8e192c00780251c22003440483370016219431384c300221b44367868f0d5a00b437580e904361f648318699104e0b2c01f8221035e093a008c0050006218442a864f106e1fa43e985b100322112007c00b10ca180c2ec85d10bae003c30a86170c26186412480110026089400185cf0442086c0228e87049d004e001800d1012001419b88611852310c5e58c3d0d5a192c32381928023000c426400f8132175c2e8800f0d7a05241d5861f09621fe4068400b92fe002c007c00510a9002e001800d001e035425a811510120cdc6b786bf038e01841d581551dd618f40fa846300160044144800310c2020476282d2802302640948003001a202419b830d009a0ddc0788826801f12d400181cd026a00e2002c005001300244314005800a219400188610026003c41b8255023a205a007c013007e0014432800f0726000c006880910c2205c2c08ddd0482213c3b880110f1e02a41ec8f4280270014432800f00060034404833710c2005441b80131cb226bc3b8871d0f1e209c40b812d00b6160454d855301d211ac1ec80a8802b0e4c0068809066e3db43b78015104d004e001800510ca066406a800d1012209c0098ccb0ede005666e895080270e3c0598467005d003e007800310c2193c41b8009000a21941c9800d1012218c427860d102e00bc08e80b3108a03cc41340118012218c001800d101221840748119102e0dbc120400f80062184004800510ca0e4c0068809066e218c08a84b5001e205c5f3809d0132000c430864f106e0e2c32281d7025609ba007c0091052218a002c00f0726001415380090d66000c006880902622d6419b886113e60b241a882bb03d22e0c3b78773046a1bdc15186cf0c561982007c005054e0034404875f0ee6332a002c00d101204c4359800516b20024002800d101204c43598393066e003c1db876f0ee61d6c3cf86f713e60b240d882a30d9e0aec41f862b0c81003e00488631cb220a442740058006003440481310d660e4c19b886105520044007835106f20df44f980090eba1d8c3ad878f0f4e1c643f181b102da05bc14e86cf003601246e486ff1a7a1c1c3888fe101fa11b400280a6801f1acc001800d10120e4c19b8861001e154c2ab84590a1e1ea43cf87650fc6062c4f982a30d9e099415d862b0cc200260068008801f003440480110d660e4c19b800f0ce23cda008c003001a202409886b307260cdc430864b0c8e19cc36787e30eb61e7c4f982c903620aec3088169107d003e006880902621acc272800d1012252409886b307260cdc00789f30eba1d8c3ad87a70fc6099404a85950e1e14040cb808b0ab21ba2007c00d101204c4359833706ba0aec15c800f03621e843cf86d30fc60a8c36782650c561bac3ec86990013130c004400f85720aec1ae800d101204c435983370c2220fc39d87db001e18ac3e185950f561e943f48d050d320a8a007c1050ce90036006839300210036007895b001a2152008c011001d0036196801306fa003c0068e371d263e0c09488650d66005442787bb01461d7c3ad88630ee61f8c3f2829d108a057c7df80cb04da037200ac00f1f0621943598e93018a38dc094832d00260df40578845002a018c5c14015865a211405986650119004e1d98013102d003e1d98013102e000c4308255106e00544138017004e2194216885520661dc438e8a9b01d20d240eb8d5111f20bb4179800f1e5221340e08371038d009e1cb800310c2095441b837d0b96215403b80b307761dc438e81a11535005e41380170cee211200bc84f104e38743b8871d1a66218c0018861153603a412a8837109e0ccc006800300320ab442a800103e621940f180a9038e067470280d31ca90056001809d10c200c400b8027002a2f9a013c3b30026202c4ad80268063000c1d98013017e00c41c58dfb017600cc15e833d134237ac07d403380660e5c1d98013013a009e409832d004d00ce1cb80030766004c05f80311bf602ec04e88610b0207f45f38f4f05420c8c390879101361914237403180060ecc00980bf013a21840188397006607f45f382a7065a0ccc4238019107100ce01883970766004c04e88110666009a018c09d002e0ecc0098027002b0cb400a4027800621845f38816802f0e4c00ac8270023256c42a400f87160d240eb82f300be0794137400980062184404833700120e5c007834f0eea1f4c00a81b504be07247e8884f007a004200ac003101200240078337069e1dbc66e8c6110ca21842be811712a2215435f8d6f0cbe0264001880919ba) (q (ReplayFast.packedGroup 3 0x15403784a7194900060068809066e002c432800105420bbc00880050766003c0018fd1056a09cc32d8c3d1962081c10f821303c22f945428bbf008e07ac00e8ef8801f003c01f8826801f0a8440b800500060034404833710c216041a78e410ee21c7454d885501d2054c42740018006218400082450552193c32d8c1480032d4c0088001172a19cc5cb4001800620dc0008011001e003400981e10ce2005400b86d71731005e04c8115017200ac65f401590120cdc00a8017034e32fc05685f70c72177200bc3b3173218e46e386db046e195473c801907d60d3416d802c802b311461f86d71cf2033a009cb950023) (ReplayFast.packedGroup 1 0x18001000a02ac000802301b6001c05e40058132036c08a8103094e070a000c85b0012026400280030002049c0f088550756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23220 : (runProg 6 (evenMask 217) (s23220,get4 s23220 0) p23220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h44 h56 h60 h62 h64 h72 h80 h84 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u39 := (R (R (R (R (R Z4881 u8 8) u62 62) u72 72) u103 103) u126 126)
  have good : Claims4 f s23220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4739 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),Z6662,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u39 Z1770 39),Z7654,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2558 113)⟩,⟨⟨Z182,Z4979,Z182,Z182⟩,⟨Z1170,(R (R Z6862 u40 40) u64 64),Z1170,Z1170⟩,⟨Z1965,(R Z7777 u44 44),Z1965,Z1965⟩,(R u113 Z2921 113)⟩,⟨⟨Z488,Z5994,Z488,Z488⟩,⟨Z1377,(R Z7249 u40 40),Z1377,Z1377⟩,(R Z2212 u44 44),Z3357⟩,⟨⟨Z607,(R (R Z6326 u16 16) u80 80),Z607,Z607⟩,⟨(R u29 Z1506 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2338 45),Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4773 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1033 84),Z6750,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1834,(R Z7689 u40 40),Z1834,Z1834⟩,(R u113 Z2615 113)⟩,⟨⟨Z256,(R (R Z5176 u62 62) u126 126),Z256,Z256⟩,⟨Z1201,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1201,Z1201⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7805 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z508,(R Z6070 u40 40),Z508,Z508⟩,⟨Z1412,(R Z7345 u40 40),Z1412,Z1412⟩,Z2236,Z3455⟩,⟨⟨(R Z692 u16 16),Z6410,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7476 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4817 u8 8) u72 72),Z88,Z88⟩,⟨(R u93 Z1088 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,(R Z7715 u44 44),Z1859,Z1859⟩,(R u113 Z2726 113)⟩,⟨⟨Z298,Z5464,Z298,Z298⟩,⟨(R u93 Z1287 93),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),(R Z7830 u44 44),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3049 u124 124)⟩,⟨⟨Z542,Z6134,Z542,Z542⟩,⟨Z1445,(R (R Z7409 u16 16) u80 80),Z1445,Z1445⟩,(R Z2289 u124 124),Z3505⟩,⟨⟨Z767,Z6494,Z767,Z767⟩,⟨Z1637,(R (R Z7551 u44 44) u64 64),Z1637,Z1637⟩,Z2482,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R Z6832 u44 44),Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z7748 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2791 56)⟩,⟨⟨(R u65 Z441 65),(R (R Z5715 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z7155 u44 44),Z1343,Z1343⟩,Z2176,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z563,Z6218,Z563,Z563⟩,⟨(R u93 Z1484 93),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2314 109),Z3577⟩,⟨⟨Z926,(R Z6574 u44 44),Z926,Z926⟩,⟨(R Z1736 u33 33),(R Z7610 u40 40),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2525 49),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1021 84),Z6694,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,(R (R Z7660 u40 40) u44 44),Z1799,Z1799⟩,(R u49 Z2586 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z5000 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R Z6866 u44 44),Z1181,Z1181⟩,⟨Z1971,(R (R Z7781 u44 44) u64 64),Z1971,Z1971⟩,(R u113 Z2934 113)⟩,⟨⟨Z496,Z6022,Z496,Z496⟩,⟨Z1384,(R Z7267 u40 40),Z1384,Z1384⟩,Z2218,Z3375⟩,⟨⟨(R Z614 u80 80),(R (R Z6342 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2360 109),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4799 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1037 84),Z6759,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1845,(R Z7698 u44 44),Z1845,Z1845⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z270 u8 8),(R (R Z5233 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 Z1216 56),(R Z6974 u40 40),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7809 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z512,Z6086,Z512,Z512⟩,⟨(R u60 Z1417 60),(R Z7354 u40 40),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2240,Z3465⟩,⟨⟨Z714,Z6426,Z714,Z714⟩,⟨(R u93 Z1591 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4827 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,Z6801,Z1106,Z1106⟩,⟨Z1863,(R Z7726 u64 64),Z1863,Z1863⟩,(R u56 Z2738 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z5497 u62 62) u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1304 u81 81),Z7091,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2158 u44 44),(R Z7847 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u60 Z3067 60)⟩,⟨⟨Z546,Z6154,Z546,Z546⟩,⟨(R u84 Z1453 84),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R Z2294 u124 124),Z3531⟩,⟨⟨Z776,Z6518,Z776,Z776⟩,⟨Z1647,(R Z7580 u40 40),Z1647,Z1647⟩,(R Z2486 u80 80),Z3801⟩⟩,⟨⟨⟨Z139,Z4904,Z139,Z139⟩,⟨Z1143,(R Z6847 u64 64),Z1143,Z1143⟩,⟨Z1943,(R (R Z7753 u44 44) u64 64),Z1943,Z1943⟩,(R u127 Z2831 127)⟩,⟨⟨Z459,(R (R Z5745 u62 62) u126 126),Z459,Z459⟩,⟨Z1350,(R Z7180 u40 40),Z1350,Z1350⟩,Z2180,Z3317⟩,⟨⟨Z573,Z6254,Z573,Z573⟩,⟨(R u93 Z1489 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2319 109),Z3591⟩,⟨⟨Z954,(R Z6598 u64 64),Z954,Z954⟩,⟨Z1751,(R Z7615 u44 44),Z1751,Z1751⟩,(R u49 Z2530 49),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4755 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1025 84),Z6726,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7666 u40 40) u64 64),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z5071 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,Z6875,Z1190,Z1190⟩,⟨Z1975,(R Z7790 u64 64),Z1975,Z1975⟩,(R u60 Z2949 60)⟩,⟨⟨Z500,Z6038,Z500,Z500⟩,⟨Z1396,Z7290,Z1396,Z1396⟩,Z2223,Z3413⟩,⟨⟨Z618,Z6358,Z618,Z618⟩,⟨(R Z1552 u126 126),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u45 (R u39 Z2384 39) 45),Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1041 84),Z6774,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1851,(R Z7707 u40 40),Z1851,Z1851⟩,(R u84 Z2670 84)⟩,⟨⟨Z290,(R (R Z5275 u62 62) u126 126),Z290,Z290⟩,⟨(R u84 Z1232 84),(R Z7002 u44 44),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2084 45),(R Z7818 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3007 60)⟩,⟨⟨Z522,Z6102,Z522,Z522⟩,⟨Z1425,(R Z7375 u40 40),Z1425,Z1425⟩,Z2272,Z3491⟩,⟨⟨(R Z720 u80 80),Z6450,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7505 u44 44),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4838 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R Z6810 u40 40),Z1114,Z1114⟩,⟨Z1868,(R Z7740 u64 64),Z1868,Z1868⟩,Z2770⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5557 u62 62) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1322,(R Z7121 u44 44),Z1322,Z1322⟩,Z2164,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z551,Z6178,Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2302 45),Z3543⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6538 u40 40),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R Z7590 u44 44),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2506 113),Z3828⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4925,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1147,Z6853,Z1147,Z1147⟩,⟨(R Z1950 u40 40),(R (R Z7769 u40 40) u44 44),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u56 Z2847 56)⟩,⟨⟨Z471,Z5954,Z471,Z471⟩,⟨Z1356,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1356,Z1356⟩,Z2185,Z3325⟩,⟨⟨Z593,Z6278,Z593,Z593⟩,⟨(R u93 Z1494 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2326 109),Z3615⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6618 u40 40),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1755,(R Z7636 u44 44),Z1755,Z1755⟩,(R u113 Z2550 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4769 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),(R Z6741 u44 44),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z7670 u44 44),Z1818,Z1818⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z239 65),Z5141,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1197,(R (R Z6932 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u39 Z1996 39),(R (R Z7799 u40 40) u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2971 u62 62)⟩,⟨⟨Z504,Z6054,Z504,Z504⟩,⟨Z1408,(R (R Z7305 u16 16) u80 80),Z1408,Z1408⟩,Z2230,Z3437⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6378,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4813 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,(R (R Z7711 u40 40) u64 64),Z1855,Z1855⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z294 u72 72),Z5434,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z7060 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R Z7822 u44 44) u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z531,Z6118,Z531,Z531⟩,⟨Z1440,(R (R Z7399 u16 16) u80 80),Z1440,Z1440⟩,Z2279,Z3498⟩,⟨⟨(R Z746 u16 16),(R Z6466 u44 44),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7532 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2472,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4852 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R Z6821 u40 40),Z1124,Z1124⟩,⟨(R u45 Z1879 45),(R Z7744 u40 40),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z352 u103 103),(R (R Z5606 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,(R Z7148 u40 40),Z1330,Z1330⟩,Z2171,(R u127 Z3244 127)⟩,⟨⟨Z559,Z6194,Z559,Z559⟩,⟨(R u29 Z1474 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2307 45),Z3570⟩,⟨⟨(R u84 Z921 84),Z6558,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,(R (R Z7605 u40 40) u44 44),Z1712,Z1712⟩,(R u113 Z2512 113),Z3842⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4957,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1158,(R Z6858 u40 40),Z1158,Z1158⟩,⟨Z1957,(R Z7773 u40 40),Z1957,Z1957⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z478,Z5974,Z478,Z478⟩,⟨Z1360,Z7210,Z1360,Z1360⟩,Z2189,Z3335⟩,⟨⟨Z600,(R (R Z6310 u16 16) u80 80),Z600,Z600⟩,⟨(R u29 Z1501 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2331 45),Z3619⟩,⟨⟨(R u84 Z969 84),(R Z6638 u44 44),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1761 u97 97),(R Z7645 u44 44),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2554 113),(R (R Z4734 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4740 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),Z6666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z1782 39),Z7655,(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2575⟩,⟨⟨(R u84 Z183 84),Z4980,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1172,(R Z6863 u44 44),Z1172,Z1172⟩,⟨Z1966,(R Z7778 u44 44),Z1966,Z1966⟩,(R u113 Z2927 113)⟩,⟨⟨Z489,(R Z5998 u40 40),Z489,Z489⟩,⟨Z1380,Z7254,Z1380,Z1380⟩,(R Z2213 u44 44),Z3359⟩,⟨⟨Z611,(R (R Z6330 u16 16) u80 80),Z611,Z611⟩,⟨(R u29 Z1508 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2356 109),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4774 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1034 84),Z6751,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7690 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R u113 Z2616 113)⟩,⟨⟨Z264,(R (R Z5220 u62 62) u126 126),Z264,Z264⟩,⟨Z1203,(R Z6951 u40 40),Z1203,Z1203⟩,⟨Z2067,(R Z7806 u40 40),Z2067,Z2067⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z509,(R Z6074 u44 44),Z509,Z509⟩,⟨Z1413,(R Z7346 u44 44),Z1413,Z1413⟩,Z2237,Z3460⟩,⟨⟨(R Z693 u16 16),Z6414,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u109 Z2421 109),Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4820 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),Z6793,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1860,(R Z7716 u44 44),Z1860,Z1860⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z299 u72 72),Z5474,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z7831 u44 44) u64 64),Z2136,Z2136⟩,(R u60 Z3054 60)⟩,⟨⟨Z543,(R Z6138 u40 40),Z543,Z543⟩,⟨(R u84 Z1447 84),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R Z2291 u124 124),Z3506⟩,⟨⟨(R Z772 u80 80),Z6498,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1639,(R Z7560 u64 64),Z1639,Z1639⟩,(R Z2483 u80 80),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R Z6838 u64 64),Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7749 u44 44),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 (R u39 Z2793 39) 56)⟩,⟨⟨(R u65 Z446 65),(R (R Z5723 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,(R Z7156 u44 44),Z1345,Z1345⟩,Z2177,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z564,(R (R Z6234 u16 16) u80 80),Z564,Z564⟩,⟨(R u93 Z1485 93),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2315 109),Z3578⟩,⟨⟨Z927,Z6578,Z927,Z927⟩,⟨(R Z1737 u33 33),(R (R Z7611 u40 40) u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2526 49),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4751 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),(R Z6698 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,(R Z7662 u40 40),Z1800,Z1800⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z206 1),Z5003,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1183,(R Z6867 u44 44),Z1183,Z1183⟩,⟨Z1972,Z7782,Z1972,Z1972⟩,(R u113 Z2939 113)⟩,⟨⟨Z497,(R Z6026 u64 64),Z497,Z497⟩,⟨Z1385,(R Z7270 u40 40),Z1385,Z1385⟩,Z2219,Z3378⟩,⟨⟨Z615,(R (R Z6343 u16 16) u80 80),Z615,Z615⟩,⟨(R u93 Z1531 93),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2362 109),Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4800 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1038 84),Z6760,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1847,(R Z7704 u64 64),Z1847,Z1847⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z281,Z5247,Z281,Z281⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z6975 u44 44),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7813 u40 40),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2999⟩,⟨⟨Z513,Z6090,Z513,Z513⟩,⟨Z1419,(R Z7362 u40 40),Z1419,Z1419⟩,Z2241,Z3467⟩,⟨⟨Z715,Z6434,Z715,Z715⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7484 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4829 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,Z6802,Z1107,Z1107⟩,⟨Z1864,(R Z7731 u64 64),Z1864,Z1864⟩,(R u56 Z2746 56)⟩,⟨⟨Z340,Z5521,Z340,Z340⟩,⟨Z1307,(R Z7100 u44 44),Z1307,Z1307⟩,(R Z2159 u44 44),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z547,Z6162,Z547,Z547⟩,⟨(R u84 Z1456 84),(R (R Z7418 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2297 45),Z3536⟩,⟨⟨Z883,Z6526,Z883,Z883⟩,⟨Z1650,(R Z7581 u44 44),Z1650,Z1650⟩,(R Z2487 u80 80),Z3803⟩⟩,⟨⟨⟨Z141,Z4910,Z141,Z141⟩,⟨Z1144,(R Z6848 u40 40),Z1144,Z1144⟩,⟨(R Z1945 u40 40),(R Z7762 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z460,Z5879,Z460,Z460⟩,⟨Z1353,Z7183,Z1353,Z1353⟩,Z2182,Z3318⟩,⟨⟨Z579,Z6258,Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2321 109),Z3594⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6602 u40 40) u44 44),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1752,(R (R Z7617 u44 44) u64 64),Z1752,Z1752⟩,(R u49 Z2531 49),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4756 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1026 84),Z6731,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7667 u44 44),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z227 65),Z5089,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,Z6878,Z1193,Z1193⟩,⟨Z1976,(R Z7795 u64 64),Z1976,Z1976⟩,(R u60 Z2950 60)⟩,⟨⟨Z501,(R (R Z6042 u16 16) u80 80),Z501,Z501⟩,⟨Z1402,(R Z7291 u64 64),Z1402,Z1402⟩,Z2224,Z3417⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6362,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2386 45),Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4804 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z6778 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z7708 u40 40),Z1852,Z1852⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z291,(R (R Z5283 u62 62) u126 126),Z291,Z291⟩,⟨(R u84 Z1238 84),(R Z7011 u40 40),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2089 45),(R Z7819 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3009 60)⟩,⟨⟨Z524,Z6106,Z524,Z524⟩,⟨(R u60 Z1426 60),(R Z7378 u44 44),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2273,Z3493⟩,⟨⟨(R Z721 u80 80),Z6454,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R Z7521 u64 64),Z1606,Z1606⟩,Z2466,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4842 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,(R Z6811 u44 44),Z1116,Z1116⟩,⟨Z1869,(R (R Z7741 u40 40) u44 44),Z1869,Z1869⟩,Z2779⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5587,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1323,(R Z7127 u64 64),Z1323,Z1323⟩,Z2165,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z555,Z6182,Z555,Z555⟩,⟨(R u29 Z1470 29),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2303 45),Z3546⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6542 u44 44),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),(R Z7596 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2507 113),Z3829⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4926,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,(R Z6855 u64 64),Z1148,Z1148⟩,⟨Z1951,(R Z7770 u40 40),Z1951,Z1951⟩,(R u56 Z2853 56)⟩,⟨⟨Z472,Z5958,Z472,Z472⟩,⟨Z1357,(R (R Z7199 u16 16) u80 80),Z1357,Z1357⟩,Z2186,Z3327⟩,⟨⟨Z594,(R (R Z6294 u16 16) u80 80),Z594,Z594⟩,⟨(R u93 Z1496 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R u109 Z2328 109) u125 125),Z3616⟩,⟨⟨(R Z962 u17 17),(R Z6622 u40 40),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1756,Z7640,Z1756,Z1756⟩,(R u113 Z2551 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4770 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),Z6743,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R (R Z7672 u44 44) u64 64),Z1821,Z1821⟩,(R u113 Z2612 113)⟩,⟨⟨Z244,Z5142,Z244,Z244⟩,⟨Z1198,(R (R Z6934 u16 16) u80 80),Z1198,Z1198⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z7800 u40 40) u44 44),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2982⟩,⟨⟨Z505,Z6058,Z505,Z505⟩,⟨Z1409,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1409,Z1409⟩,Z2231,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6382,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2409 109),Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4814 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z7712 u44 44),Z1856,Z1856⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z295 u72 72),Z5436,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1267 29),Z7064,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R Z7823 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z536,Z6122,Z536,Z536⟩,⟨(R u84 Z1441 84),(R (R Z7401 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2281,Z3500⟩,⟨⟨(R Z747 u16 16),Z6470,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z7536,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2473,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z6822 u44 44),Z1128,Z1128⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7745 u40 40),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z5623 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z7151 u40 40) u64 64),Z1336,Z1336⟩,Z2172,(R u127 Z3246 127)⟩,⟨⟨Z560,Z6198,Z560,Z560⟩,⟨(R u29 Z1476 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2309 45),Z3572⟩,⟨⟨(R u84 Z922 84),Z6562,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,(R Z7607 u40 40),Z1723,Z1723⟩,(R u113 Z2515 113),Z3843⟩⟩,⟨⟨⟨Z176,(R (R Z4964 u62 62) u126 126),Z176,Z176⟩,⟨Z1160,(R Z6859 u40 40),Z1160,Z1160⟩,⟨Z1961,(R Z7774 u40 40),Z1961,Z1961⟩,(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨⟨Z483,Z5978,Z483,Z483⟩,⟨Z1368,Z7212,Z1368,Z1368⟩,Z2204,Z3339⟩,⟨⟨Z601,(R (R Z6314 u16 16) u80 80),Z601,Z601⟩,⟨(R u29 Z1502 29),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2333 45),Z3620⟩,⟨⟨(R u84 Z970 84),(R Z6642 u44 44),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1762 u97 97),(R Z7651 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2555 113),(R (R Z4736 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4744 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),(R Z6670 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u39 Z1783 39),Z7656,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u84 Z187 84),(R (R Z4989 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1177,(R Z6864 u44 44),Z1177,Z1177⟩,⟨Z1968,(R Z7779 u44 44),Z1968,Z1968⟩,(R u113 Z2928 113)⟩,⟨⟨Z492,(R Z6002 u44 44),Z492,Z492⟩,⟨Z1381,(R Z7257 u40 40),Z1381,Z1381⟩,(R Z2214 u44 44),Z3366⟩,⟨⟨(R Z612 u80 80),(R (R Z6334 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2357 109),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4777 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),Z6755,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z7696 u64 64),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u113 Z2617 113)⟩,⟨⟨Z267,Z5224,Z267,Z267⟩,⟨(R u56 Z1205 56),(R Z6952 u44 44),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7807 u40 40) u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z2996 u124 124)⟩,⟨⟨Z510,Z6078,Z510,Z510⟩,⟨Z1414,Z7350,Z1414,Z1414⟩,Z2238,Z3463⟩,⟨⟨(R Z694 u16 16),(R Z6418 u40 40),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u127 (R u109 Z2424 109) 127),Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z6797,Z1095,Z1095⟩,⟨Z1861,(R (R Z7717 u44 44) u64 64),Z1861,Z1861⟩,Z2734⟩,⟨⟨Z300,(R (R Z5479 u62 62) u126 126),Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,(R (R Z7832 u44 44) u64 64),Z2144,Z2144⟩,(R u60 Z3056 60)⟩,⟨⟨Z544,(R Z6142 u44 44),Z544,Z544⟩,⟨(R u84 Z1450 84),(R (R Z7413 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R Z2292 u124 124),Z3527⟩,⟨⟨(R Z773 u80 80),(R Z6502 u40 40),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1641,(R Z7570 u40 40),Z1641,Z1641⟩,(R Z2484 u80 80),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R Z6840 u40 40),Z1141,Z1141⟩,⟨Z1924,(R Z7750 u44 44),Z1924,Z1924⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z5736 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R Z7166 u64 64),Z1347,Z1347⟩,Z2178,(R u127 Z3300 127)⟩,⟨⟨Z565,Z6238,Z565,Z565⟩,⟨(R u93 Z1486 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2317 109),Z3579⟩,⟨⟨(R Z934 u81 81),Z6586,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,(R Z7613 u44 44),Z1749,Z1749⟩,(R u49 Z2528 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4753 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1023 84),Z6702,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,(R Z7664 u40 40),Z1811,Z1811⟩,(R u49 Z2589 49)⟩,⟨⟨Z218,Z5005,Z218,Z218⟩,⟨Z1184,(R (R Z6868 u44 44) u64 64),Z1184,Z1184⟩,⟨Z1973,Z7783,Z1973,Z1973⟩,(R Z2942 u125 125)⟩,⟨⟨Z498,Z6030,Z498,Z498⟩,⟨Z1389,(R Z7272 u44 44),Z1389,Z1389⟩,Z2220,Z3382⟩,⟨⟨(R Z616 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2364 109),Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4801 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1039 84),Z6761,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1849,(R (R Z7705 u40 40) u44 44),Z1849,Z1849⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z282,(R (R Z5256 u62 62) u126 126),Z282,Z282⟩,⟨(R u84 Z1228 84),(R Z6984 u40 40),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7814 u40 40) u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u60 Z3002 60)⟩,⟨⟨Z518,Z6094,Z518,Z518⟩,⟨(R u60 Z1420 60),(R Z7372 u40 40),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2269,Z3488⟩,⟨⟨(R Z718 u80 80),Z6442,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4831 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,Z6803,Z1108,Z1108⟩,⟨Z1866,(R Z7733 u40 40),Z1866,Z1866⟩,(R u56 Z2747 56)⟩,⟨⟨Z343,(R (R Z5530 u62 62) u126 126),Z343,Z343⟩,⟨Z1309,(R Z7111 u44 44),Z1309,Z1309⟩,(R Z2160 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z548,(R Z6166 u64 64),Z548,Z548⟩,⟨(R Z1462 u124 124),(R (R Z7421 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2298 45),Z3540⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R Z6530 u64 64),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),(R Z7587 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2490 49),Z3806⟩⟩,⟨⟨⟨Z150,Z4911,Z150,Z150⟩,⟨Z1145,(R Z6849 u44 44),Z1145,Z1145⟩,⟨(R Z1947 u40 40),(R Z7765 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u56 Z2841 56)⟩,⟨⟨Z465,Z5939,Z465,Z465⟩,⟨Z1354,(R (R Z7191 u16 16) u80 80),Z1354,Z1354⟩,Z2183,Z3319⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z6262 u40 40),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1491 93),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2322 109),Z3613⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6606 u40 40),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1753,(R Z7626 u64 64),Z1753,Z1753⟩,(R u49 Z2532 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4761 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1027 84),Z6734,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1815 u97 97),(R Z7668 u44 44),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z232 65),Z5093,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,(R Z6880 u64 64),Z1195,Z1195⟩,⟨(R u39 Z1990 39),(R (R Z7797 u40 40) u44 44),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u60 Z2961 60)⟩,⟨⟨Z502,Z6046,Z502,Z502⟩,⟨Z1406,(R (R (R Z7299 u16 16) u40 40) u80 80),Z1406,Z1406⟩,Z2225,Z3422⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6366,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4806 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,(R Z7709 u40 40),Z1853,Z1853⟩,(R u49 Z2682 49)⟩,⟨⟨Z292,(R (R Z5296 u62 62) u126 126),Z292,Z292⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7017 u44 44),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),(R Z7820 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3025 u63 63)⟩,⟨⟨Z528,(R (R Z6110 u16 16) u80 80),Z528,Z528⟩,⟨(R u60 Z1429 60),(R Z7380 u44 44),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2275,Z3495⟩,⟨⟨Z722,Z6458,Z722,Z722⟩,⟨(R Z1627 u16 16),(R Z7524 u44 44),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2467,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1119,Z6815,Z1119,Z1119⟩,⟨Z1870,(R Z7742 u40 40),Z1870,Z1870⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5601,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1327,(R (R Z7145 u40 40) u44 44),Z1327,Z1327⟩,Z2166,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z556,Z6186,Z556,Z556⟩,⟨(R u29 Z1472 29),(R (R Z7428 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2304 45),Z3564⟩,⟨⟨(R Z908 u17 17),Z6546,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1657 u80 80),(R Z7597 u40 40),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2508 113),Z3830⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4928,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1154,(R (R Z6856 u40 40) u44 44),Z1154,Z1154⟩,⟨Z1953,(R Z7771 u40 40),Z1953,Z1953⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z475,Z5966,Z475,Z475⟩,⟨Z1358,(R (R Z7200 u16 16) u80 80),Z1358,Z1358⟩,Z2187,Z3328⟩,⟨⟨Z595,(R (R Z6298 u16 16) u80 80),Z595,Z595⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7449 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2329,Z3617⟩,⟨⟨(R u84 Z967 84),(R (R Z6626 u40 40) u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1759 u97 97),(R Z7642 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2552 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4771 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1031 84),Z6745,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,Z7679,Z1822,Z1822⟩,(R u113 Z2613 113)⟩,⟨⟨Z247,(R (R Z5146 u62 62) u126 126),Z247,Z247⟩,⟨Z1199,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1199,Z1199⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7801 u40 40) u44 44),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2992⟩,⟨⟨Z506,Z6062,Z506,Z506⟩,⟨Z1410,(R Z7324 u40 40),Z1410,Z1410⟩,Z2232,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6386,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4815 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R Z7713 u44 44),Z1857,Z1857⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z296 u72 72),(R (R Z5441 u62 62) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z7824 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z539,Z6126,Z539,Z539⟩,⟨Z1442,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1442,Z1442⟩,Z2283,Z3501⟩,⟨⟨(R Z748 u16 16),Z6478,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7546 u44 44),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2475,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4859 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R Z6828 u64 64),Z1135,Z1135⟩,⟨(R u109 Z1905 109),(R Z7746 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z5670 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z7153 u44 44),Z1337,Z1337⟩,Z2174,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z561,(R Z6202 u40 40),Z561,Z561⟩,⟨(R u29 Z1477 29),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2312 45),Z3574⟩,⟨⟨(R u84 Z923 84),(R Z6566 u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1734 u33 33),(R Z7608 u40 40),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3847⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4968,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1165,(R Z6860 u40 40),Z1165,Z1165⟩,⟨Z1962,(R (R Z7775 u40 40) u64 64),Z1962,Z1962⟩,(R u49 Z2895 49)⟩,⟨⟨Z484,Z5982,Z484,Z484⟩,⟨Z1369,(R Z7219 u40 40),Z1369,Z1369⟩,Z2207,Z3351⟩,⟨⟨Z605,(R (R (R Z6318 u16 16) u40 40) u80 80),Z605,Z605⟩,⟨(R u29 Z1503 29),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2334 45),Z3632⟩,⟨⟨(R u84 Z972 84),(R Z6646 u44 44),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1763 u97 97),(R Z7652 u40 40),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2556 113),(R (R Z4737 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4745 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1020 84),Z6690,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1789 u33 33),(R Z7659 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z189 u72 72),Z4991,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R Z6865 u44 44),Z1180,Z1180⟩,⟨Z1969,(R Z7780 u44 44),Z1969,Z1969⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,Z6014,Z495,Z495⟩,⟨Z1383,(R Z7258 u44 44),Z1383,Z1383⟩,Z2217,Z3373⟩,⟨⟨(R Z613 u80 80),(R (R Z6341 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2359 109),Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1036 84),(R Z6756 u40 40),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z7697 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2628⟩,⟨⟨(R Z268 u8 8),Z5226,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 Z1210 56),(R Z6964 u44 44),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7808 u40 40),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z2997 u126 126)⟩,⟨⟨Z511,Z6082,Z511,Z511⟩,⟨Z1416,(R Z7352 u64 64),Z1416,Z1416⟩,Z2239,Z3464⟩,⟨⟨(R Z695 u16 16),(R Z6422 u44 44),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2435,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4826 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R Z6799 u44 44),Z1096,Z1096⟩,⟨Z1862,Z7724,Z1862,Z1862⟩,(R u56 Z2737 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z5492 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1299 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R Z7845 u64 64),Z2156,Z2156⟩,(R u60 Z3061 60)⟩,⟨⟨Z545,Z6146,Z545,Z545⟩,⟨Z1451,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1451,Z1451⟩,(R Z2293 u124 124),Z3528⟩,⟨⟨(R Z774 u80 80),(R Z6506 u44 44),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1643,(R Z7571 u44 44),Z1643,Z1643⟩,(R Z2485 u80 80),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z6841 u44 44),Z1142,Z1142⟩,⟨Z1931,(R Z7751 u44 44),Z1931,Z1931⟩,(R u127 Z2828 127)⟩,⟨⟨Z455,(R (R Z5741 u62 62) u126 126),Z455,Z455⟩,⟨Z1349,Z7168,Z1349,Z1349⟩,Z2179,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z567,Z6242,Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2318 109),Z3589⟩,⟨⟨Z936,Z6594,Z936,Z936⟩,⟨Z1750,(R Z7614 u44 44),Z1750,Z1750⟩,(R u49 Z2529 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4754 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1024 84),(R Z6706 u64 64),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7665 u40 40),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z5027 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z6874,Z1187,Z1187⟩,⟨Z1974,Z7787,Z1974,Z1974⟩,Z2946⟩,⟨⟨Z499,Z6034,Z499,Z499⟩,⟨Z1394,Z7284,Z1394,Z1394⟩,Z2222,Z3385⟩,⟨⟨(R Z617 u80 80),Z6354,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2383 45),Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4802 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1040 84),(R Z6771 u40 40),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1850,(R Z7706 u40 40),Z1850,Z1850⟩,(R u84 Z2664 84)⟩,⟨⟨Z283,(R (R Z5266 u62 62) u126 126),Z283,Z283⟩,⟨Z1229,(R Z6994 u44 44),Z1229,Z1229⟩,⟨Z2083,(R (R Z7816 u40 40) u64 64),Z2083,Z2083⟩,(R u60 Z3003 60)⟩,⟨⟨Z519,(R Z6098 u64 64),Z519,Z519⟩,⟨(R u60 Z1423 60),(R Z7374 u40 40),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2270,Z3489⟩,⟨⟨(R Z719 u80 80),(R Z6446 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3738⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R Z6805 u64 64),Z1111,Z1111⟩,⟨Z1867,(R Z7734 u44 44),Z1867,Z1867⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z347 u72 72),(R (R Z5540 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,(R Z7120 u40 40),Z1321,Z1321⟩,(R Z2162 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z550,(R (R Z6174 u16 16) u80 80),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2299 45),Z3542⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6534,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1654,(R Z7589 u40 40),Z1654,Z1654⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3823⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4912,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1146,Z6851,Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z7767 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u56 Z2844 56)⟩,⟨⟨Z466,Z5947,Z466,Z466⟩,⟨Z1355,(R (R (R Z7194 u16 16) u40 40) u80 80),Z1355,Z1355⟩,Z2184,Z3320⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6270,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2324 109),Z3614⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6614 u40 40),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1754,(R Z7635 u40 40),Z1754,Z1754⟩,(R u113 Z2549 113),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126),Z35,Z35⟩,⟨(R u84 Z1028 84),Z6735,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7669 u44 44),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5136 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,(R Z6882 u64 64),Z1196,Z1196⟩,⟨(R u39 Z1995 39),(R (R Z7798 u40 40) u44 44),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u60 Z2962 60)⟩,⟨⟨Z503,Z6050,Z503,Z503⟩,⟨Z1407,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1407,Z1407⟩,Z2229,Z3434⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6374 u44 44),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2395 45),Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z7710 u40 40),Z1854,Z1854⟩,Z2705⟩,⟨⟨Z293,(R (R Z5429 u62 62) u126 126),Z293,Z293⟩,⟨Z1254,(R Z7030 u64 64),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z7821 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z529,Z6114,Z529,Z529⟩,⟨(R u60 Z1432 60),(R (R Z7382 u44 44) u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2277,Z3496⟩,⟨⟨(R Z745 u16 16),(R Z6462 u40 40),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1628 u64 64),(R Z7530 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2469,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4849 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R Z6817 u64 64),Z1122,Z1122⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7743 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5602,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1329,(R Z7147 u40 40),Z1329,Z1329⟩,Z2170,(R u127 Z3242 127)⟩,⟨⟨Z557,Z6190,Z557,Z557⟩,⟨(R u29 Z1473 29),(R (R Z7429 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2306 45),Z3566⟩,⟨⟨(R u84 Z920 84),Z6554,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1658 u80 80),(R Z7598 u44 44),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2511 113),Z3835⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4935 u62 62) u126 126),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1155,(R Z6857 u40 40),Z1155,Z1155⟩,⟨Z1954,(R Z7772 u40 40),Z1954,Z1954⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z476,(R (R Z5970 u16 16) u80 80),Z476,Z476⟩,⟨Z1359,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1359,Z1359⟩,Z2188,Z3333⟩,⟨⟨Z599,(R (R Z6302 u16 16) u80 80),Z599,Z599⟩,⟨Z1500,(R (R Z7451 u16 16) u80 80),Z1500,Z1500⟩,(R u45 Z2330 45),Z3618⟩,⟨⟨(R u84 Z968 84),(R Z6630 u44 44),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1760 u97 97),(R Z7644 u40 40),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2553 113),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4772 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1032 84),(R Z6747 u64 64),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1828,(R Z7681 u64 64),Z1828,Z1828⟩,(R u113 Z2614 113)⟩,⟨⟨Z255,(R (R Z5163 u62 62) u126 126),Z255,Z255⟩,⟨Z1200,(R (R Z6944 u16 16) u80 80),Z1200,Z1200⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R (R Z7802 u40 40) u44 44) u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z507,Z6066,Z507,Z507⟩,⟨Z1411,(R Z7335 u40 40),Z1411,Z1411⟩,Z2235,Z3454⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6402,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2412 109),Z3716⟩⟩,⟨⟨⟨Z87,(R (R Z4816 u8 8) u72 72),Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R Z7714 u44 44),Z1858,Z1858⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z5452 u62 62) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R (R Z7829 u44 44) u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z541,Z6130,Z541,Z541⟩,⟨(R u84 Z1444 84),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2286,Z3503⟩,⟨⟨Z750,Z6486,Z750,Z750⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z7547 u44 44),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2478,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,(R Z6831 u40 40),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z7747 u40 40) u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787⟩,⟨⟨(R u65 Z440 65),(R (R Z5691 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z7154 u44 44),Z1341,Z1341⟩,Z2175,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z562,Z6210,Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨(R u84 Z924 84),(R Z6570 u40 40),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1735 u33 33),(R Z7609 u40 40),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2522,Z3854⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4977 u62 62) u126 126),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1167,(R Z6861 u40 40),Z1167,Z1167⟩,⟨Z1963,(R Z7776 u44 44),Z1963,Z1963⟩,Z2916⟩,⟨⟨Z486,Z5990,Z486,Z486⟩,⟨Z1374,Z7224,Z1374,Z1374⟩,Z2209,Z3352⟩,⟨⟨Z606,(R (R (R Z6322 u16 16) u44 44) u80 80),Z606,Z606⟩,⟨(R u29 Z1505 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2336 45),Z3633⟩,⟨⟨Z979,Z6658,Z979,Z979⟩,⟨Z1765,(R Z7653 u44 44),Z1765,Z1765⟩,(R u113 Z2557 113),(R (R Z4738 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23220 ok23220)
