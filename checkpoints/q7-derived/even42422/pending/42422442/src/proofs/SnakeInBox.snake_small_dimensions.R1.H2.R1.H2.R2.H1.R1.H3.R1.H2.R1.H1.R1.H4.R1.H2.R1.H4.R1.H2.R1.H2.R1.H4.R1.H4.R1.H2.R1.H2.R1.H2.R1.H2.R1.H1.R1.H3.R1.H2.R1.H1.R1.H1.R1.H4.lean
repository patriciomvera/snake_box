import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752043212816) (lf 57349) (lf 57349)) (node (lf 3825606693) (lf 139651667968076) (lf 3825606693) (lf 3825606693)) (node (lf 127556637982856) (lf 1071957876786708536) (lf 127556637982856) (lf 127556637982856)) (node (lf 140203773452463) (lf 972859988790345750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1122313) (lf 810743601377476654) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 864790092823658548) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 9002650693891923230728) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 9003056033251550101540) (lf 7986815065) (lf 7986815065))) (node (node (lf 44531361898505) (lf 7084324422609508073488) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 1071941932593037320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 738667307924226060) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 134148203872304) (lf 3162383) (lf 3162383))) (node (node (lf 14564139157) (lf 819740902410338332) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 1130512369127571492) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1107963581577953294) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 140753058463824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 783715955829489692) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 7084333445201925619756) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1107993270875504708) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 1153012775078117412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7453250302387237781643) (lf 864791194952532022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9372026953419035902006) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1071947978161651750) (lf 2056427) (lf 2056427))) (node (node (lf 79724123619464) (lf 8264952072126085890064) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 882790748511567884) (lf 12953526453) (lf 12953526453)) (node (lf 6510338137) (lf 1062926485121531916) (lf 6510338137) (lf 6510338137)) (node (lf 3277089) (lf 1108015258624950320) (lf 3277089) (lf 3277089))) (node (node (lf 846763051944411276) (lf 100067101294636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 1130504672680280102) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 1153055654555844622) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 1153055659521900632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 7896125292435443646508) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 134150821412944) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 8560118002699601379364) (lf 16577880243) (lf 16577880243))) (node (node (lf 112709673787525) (lf 10939760724) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 1008918475039309900) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843417) (lf 7231952413996934955016) (lf 1843417) (lf 1843417)) (node (lf 9445881521099734106334) (lf 1071947978161913894) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10182836931262867980292) (lf 1008885487811330064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2056381) (lf 85221681004558) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 1071933684510752780) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 1098979471933440056) (lf 3359035) (lf 3359035))) (node (node (lf 1466531) (lf 131953073193006) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1130538757541249062) (lf 1613893) (lf 1613893)) (node (lf 62129722712109) (lf 81369229557780) (lf 62129722712109) (lf 62129722712109)) (lf 3375481))) (node (node (node (lf 2617368583) (lf 16107724912) (lf 2617368583) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 918829987132964910) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 1130534363923857512) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 1153030367264423972) (lf 7986798679) (lf 7986798679))) (node (node (lf 1215980696489771014) (lf 702640715028725776) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339772698647) (lf 85221278351368) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 9076897037348888281096) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 1044936275599491120) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 117658213859356) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 1130522263658627092) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 738668407435853838) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 9076861041537218084932) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630343) (lf 138004682096688) (lf 1630343) (lf 1630343)) (node (lf 1080994218401956012) (lf 7231862349700968775702) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 89619862028304) (lf 155655) (lf 155655)) (node (lf 7046897701) (lf 1015892) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 1130512371275055172) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 9076861016248450646038) (lf 1974385) (lf 1974385))) (node (node (lf 1122439) (lf 1008901984982138926) (lf 1122439) (lf 1122439)) (node (lf 4362477613) (lf 963869282075836468) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726246480931749908) (lf 6789140484234552836104) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 9076861023945032040484) (lf 7852597305) (lf 7852597305))) (node (node (lf 1140957193) (lf 8264916043329066860560) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 1130538755527983112) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 9002749775282748817420) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 1062968266563715120) (lf 3195157) (lf 3195157))) (node (node (lf 118759605059732) (lf 918820091528314908) (lf 118759605059732) (lf 118759605059732)) (node (lf 8523341871) (lf 1044925283906158628) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 8560117990604973473806) (lf 7449927751) (lf 7449927751)) (node (lf 3211609) (lf 140753326932048) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 11544059948) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7084360466799689891884) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1044943975603830854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363565) (lf 90165322580004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217707533) (lf 1144021519950659638) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 8265105220901695832128) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 9076545756577952743432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050138345532) (lf 7231952430489609371686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9731932296) (lf 819734302656217104) (lf 9731932296) (lf 9731932296)) (node (lf 499755) (lf 972862741059141644) (lf 499755) (lf 499755)) (node (lf 141302345490649) (lf 7969822179145682452492) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424553) (lf 140753461166128) (lf 3424553) (lf 3424553))) (node (node (lf 8117414155484147122316) (lf 117659287601196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 91269867634726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 925801) (lf 6789140490831622602772) (lf 925801) (lf 925801)) (node (lf 3244397) (lf 9076897090125446414440) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074117765) (lf 13691805772) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 9371864818334892130348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681615) (lf 17181139024) (lf 16040681615) (lf 16040681615)) (node (lf 8389566549) (lf 9076626836764408348708) (lf 8389566549) (lf 8389566549))) (node (node (lf 95118293049477) (lf 1144031966183538774) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 131949717749844) (lf 101716973625493) (lf 101716973625493)) (node (lf 778267) (lf 9002839845076273135624) (lf 778267) (lf 778267)) (node (lf 9408965512754617893054) (lf 1153040263003439142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99516339626131) (lf 8265105194513416765456) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 1044920335231418382) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 8707836057283482812428) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 9002983986652628320312) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 107762541953072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792233005) (lf 140747420860436) (lf 68726792233005) (lf 68726792233005)) (lf 3473785))) (node (node (node (lf 4765048839) (lf 17046986878) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 95665833803822) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755344) (lf 1071986464089030764) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140204310421687) (lf 1071946878650286116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9731956875) (lf 98965710602256) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 882790748243132424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 639588118269378572) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 140749836845104) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 139648446742556) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1071941933398343700) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 7969732108252646506510) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 140750776565830) (lf 3391821) (lf 3391821))) (node (node (lf 1035927981061849222) (lf 112163071557696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253893) (lf 138005219033136) (lf 14564253893) (lf 14564253893)) (node (lf 69826572574767) (lf 8781388851895389683734) (lf 69826572574767) (lf 69826572574767)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 14362312790) (lf 7046832137) (lf 7046832137)) (node (lf 1925323) (lf 1044942876092203076) (lf 1925323) (lf 1925323)) (node (lf 62129856913489) (lf 7231871364596804927524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187977) (lf 819754099167117364) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 7896071254737473241142) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 8707601867903835865096) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825528) (lf 1153056755543883812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5435957261) (lf 7084333429808762830864) (lf 5435957261) (lf 5435957261)) (node (lf 466999) (lf 698139315498287116) (lf 466999) (lf 466999)) (node (lf 8523604055) (lf 7969741114352389636108) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 140751984590896) (lf 3375389) (lf 3375389))) (node (node (lf 221203) (lf 9371864809538799108124) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 1130534359360454692) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 8560262105793049591822) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 140753998102608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 13087653934) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 8855247897879028072492) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1130537660177088582) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541484) (lf 1071946878650023972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 1080969474624847936) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 1008911877969543232) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 74772159791112) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 9002839861568947552294) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 1062934733606715404) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 9002839847275296391180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 7305793459875714990136) (lf 3359023) (lf 3359023))) (node (node (lf 6510092305) (lf 139649520484396) (lf 6510092305) (lf 6510092305)) (node (lf 565315) (lf 1044926383417786406) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8707601874500905631764) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 9076870070726705397868) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 8855446056262632734764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059348295822) (lf 1130533263338471512) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443654372) (lf 7969876235535350530084) (lf 16443654372) (lf 16443654372))) (node (node (lf 6346382602072256233604) (lf 131952335093872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936804533563976614036) (lf 1144037459111149664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1098953083654373384) (lf 1827037) (lf 1827037)) (node (lf 141303419248833) (lf 9076861025044543668262) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 99516339626117) (lf 1143993478646038544) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 738675560972320788) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 9003056020057410568204) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 123157382692916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 10402529328) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 1098959680724140052) (lf 130307900154029) (lf 130307900154029)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 878297596391964716) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 9371954891426951331886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1130538762238869612) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365782) (lf 8560262117887677497380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11745222795) (lf 9664364560) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 85221278613512) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 7969660049559096819724) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 1098986069003108400) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 774704906136551452) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 1044920335768289302) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 9002749776382260445198) (lf 15638241477) (lf 15638241477)) (node (lf 3178833) (lf 9076897071433748742214) (lf 3178833) (lf 3178833))) (node (node (lf 2617548809) (lf 131954281152576) (lf 2617548809) (lf 2617548809)) (node (lf 14564253833) (lf 1130511270958104632) (lf 14564253833) (lf 14564253833)) (node (lf 132507192090799) (lf 891795194289455126) (lf 132507192090799) (lf 132507192090799)) (lf 9663963152)))) (node (node (node (node (lf 1138823) (lf 1144021517400522768) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 139653010145376) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 1071964473856475204) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 1080962877555081268) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 8265105215404137693238) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 747672308155727880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 91264834207782) (lf 1024123) (lf 1024123))) (node (node (lf 44533509398537) (lf 9371729694952907980816) (lf 44533509398537) (lf 44533509398537)) (node (lf 532537) (lf 1130494775330652172) (lf 532537) (lf 532537)) (node (lf 1827031) (lf 891789696731316236) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 1108013059601662000) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 8855401011470265925660) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 140754334023716) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9076842997451894620174) (lf 15638257831) (lf 15638257831)) (node (lf 3408225) (lf 9003074076237361938520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 7896071249239915102252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 127553751547984) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 7231952429390097743908) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 1008918473160097859) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1008918473160163404) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977364) (lf 1071931485487235080) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 141304358953183) (lf 8560172046994641551398) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 46731190509587) (lf 8855355968876922372112) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 1130538755796418572) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 9076689873965052117004) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 9002902921859335503928) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 112161863598126) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1071947981182058534) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1153011674492731412) (lf 16040943819) (lf 16040943819)) (lf 3408241))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 8264961095818015064110) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770662473870) (lf 1130538760896692312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443539636) (lf 7969885242734605287460) (lf 16443539636) (lf 16443539636))) (node (node (lf 7527046286980775231620) (lf 6715317483540607893520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 698140414741495816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 9003056017858387312648) (lf 1810587) (lf 1810587)) (node (lf 1157564758318907584) (lf 1153056755678101542) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1252047976952643590) (lf 100066027552796) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1548349) (lf 137998641790996) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1153051256375050252) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 1153055657374416952) (lf 3227973) (lf 3227973))) (node (node (lf 3691372583) (lf 105565330604086) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504384708614) (lf 127553751547952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497500845) (lf 9076861015148939018260) (lf 130307497500845) (lf 130307497500845)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 7527136372163099492404) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 140754334679156) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050110474928310) (lf 9076770951952484466724) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1140973581) (lf 9664692240) (lf 1140973581) (lf 1140973581)) (node (lf 135802505322663) (lf 1044920334828765192) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 7231799293808627335180) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 140750776483888) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 7895990175650529263644) (lf 14563860617) (lf 14563860617)) (node (lf 12684992669) (lf 90170355744804) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 1153012773601722382) (lf 15906676901) (lf 15906676901)) (node (lf 3375445) (lf 1062977062656868432) (lf 3375445) (lf 3375445))) (node (node (lf 7046832167) (lf 117661435084876) (lf 7046832167) (lf 7046832167)) (node (lf 15637979273) (lf 1130522266074546232) (lf 15637979273) (lf 15637979273)) (node (lf 140203907735727) (lf 1107967979624464406) (lf 140203907735727) (lf 140203907735727)) (lf 774708755769425936))))) (node (node (node (node (node (lf 90117) (lf 878301992559493136) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 14362001492) (lf 3288637449) (lf 3288637449)) (node (lf 1044953874094915720) (lf 1130537659237564472) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040911023) (lf 1107967979624726550) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188959098322862084) (lf 819750800632234030) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622097) (lf 8855355988668131672116) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 6124994647185017716744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 9076843009546522525732) (lf 7986815033) (lf 7986815033))) (node (node (lf 3288473615) (lf 7527046280379342618640) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 1130534357481406472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 7231862344203410636812) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 135247849717808) (lf 3244303) (lf 3244303))) (node (node (lf 14564139145) (lf 864776895999770652) (lf 14564139145) (lf 14564139145)) (node (lf 8523358271) (lf 90170356006948) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 140747018207246) (lf 7047274567) (lf 7047274567)) (node (lf 3408215) (lf 1071986461069115472) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 864780749122306076) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7527055302971760164908) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1130538759554515012) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488242360368) (lf 828752495148138532) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 8265060184905422045248) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 8560036922513145774088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347548) (lf 1098969576328527910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 79724123619464) (lf 810727106085814288) (lf 79724123619464) (lf 79724123619464)) (node (lf 105565532897460) (lf 1130511268005314572) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338129) (lf 1098955282677366796) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 140753326932016) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 105564659515436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728441) (lf 882796796832153638) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 6051207677487115059220) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 8781713156148537688168) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 8265060173910305767468) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 138005084799056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 8707691955289546227748) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293082253) (lf 13087244372) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025331) (lf 9371954907919625748556) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 828737103596027912) (lf 761939) (lf 761939)) (node (lf 9445881521099734106302) (lf 1098969576328790054) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182981059645083369476) (lf 1080943082922999824) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 137998239137806) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1098955282677628940) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 1107986671322398776) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 11677958190) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 140754334040102) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930637) (lf 972858889278455828) (lf 68727060930637) (lf 68727060930637)) (lf 3408249))) (node (node (node (lf 4764852231) (lf 1335420) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 8265060175009817395246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271053890756684) (lf 1130537662458789992) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986667575) (lf 972867685371740196) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448974183116652550) (lf 9371648630159615164432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 137997836484616) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1153055654153191432) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 1062950674377408560) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 123155772080156) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 1044920335634071572) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 6789140487533087719438) (lf 7852630117) (lf 7852630117)) (node (lf 3227975) (lf 1153051260133146692) (lf 3227975) (lf 3227975))) (node (node (lf 819750800901554310) (lf 131953610063926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503909063) (lf 134150821412912) (lf 15503909063) (lf 15503909063)) (node (lf 1067481769849749676) (lf 738672807629848598) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 107212048072720) (lf 155659) (lf 155659)) (node (lf 7046733833) (lf 17046683732) (lf 7046733833) (lf 7046733833)) (node (lf 1679563) (lf 107762542051396) (lf 1679563) (lf 1679563)) (node (lf 62129856946281) (lf 9076897045045469675542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731907717) (lf 1080959579020197934) (lf 9731907717) (lf 9731907717)) (node (lf 3288702993) (lf 1008905279020630068) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400518164) (lf 738665111048454152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 1153051257985663012) (lf 7852466233) (lf 7852466233))) (node (node (lf 26939175837705) (lf 8855211853688846254096) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655861) (lf 140747891343368) (lf 3825655861) (lf 3825655861)) (node (lf 123160135041180) (lf 747674507178983436) (lf 123160135041180) (lf 123160135041180)) (node (lf 3162391) (lf 1071975465952673840) (lf 3162391) (lf 3162391))) (node (node (lf 118759605059720) (lf 7896125283639350624284) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953575607) (lf 1130531060825522212) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 1108016358136594512) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 11543273516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1130531063107223622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363561) (lf 972867685371478052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 42334217805837) (lf 918839888039215168) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 8855401031261475225664) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 1153012773199069192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 828753596270444582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1204243) (lf 8264961079325340647440) (lf 1204243) (lf 1204243)) (node (lf 499739) (lf 1130522263121756172) (lf 499739) (lf 499739)) (node (lf 141302345474265) (lf 8560117989505461846028) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391789) (lf 1108019656671526960) (lf 3391789) (lf 3391789))) (node (node (lf 4362313745) (lf 123156845821996) (lf 4362313745) (lf 4362313745)) (node (lf 140750441922748) (lf 137999850012710) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145191) (lf 7231862348601457147924) (lf 16175145191) (lf 16175145191)) (node (lf 3309933) (lf 1153055660595642472) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221601413) (lf 1335380) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 963864884029325356) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966907023) (lf 17181925456) (lf 14966907023) (lf 14966907023)) (node (lf 8389566517) (lf 1153022670682914852) (lf 8389566517) (lf 8389566517))) (node (node (lf 112710479093893) (lf 1080987063388209219) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 9371954913417183887446) (lf 134702591025317) (lf 134702591025317)) (node (lf 679963) (lf 1153022668803866632) (lf 679963) (lf 679963)) (node (lf 141304358904033) (lf 9003056034351061729318) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10537312389) (lf 8855401004873196158992) (lf 10537312389) (lf 10537312389)) (node (lf 1466539) (lf 1130531059349127182) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 9002983962463372509196) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 9076770962947600744504) (lf 3408193) (lf 3408193))) (node (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 138001863180336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 7969876226739257507860) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 17046683715) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 8265105211006091182126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756624) (lf 1099008059235991579) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140204310323415) (lf 1098968476817162276) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 1130511267736879112) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 6051198665889813790732) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 107757508788272) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 6715389547731715719196) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 1107970730417373204) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549)) (node (lf 3440973) (lf 8560262136579375169606) (lf 3440973) (lf 3440973))) (node (node (lf 8486322024707295297670) (lf 12885590080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995717) (lf 17181138992) (lf 15637995717) (lf 15637995717)) (node (lf 13503584177088541573222) (lf 9002749780780306956310) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 89619862355984) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 139652339056726) (lf 7046897673) (lf 7046897673)) (node (lf 1663115) (lf 1130531062973005892) (lf 1663115) (lf 1663115)) (node (lf 62129856913457) (lf 7305658340891777351716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1138699) (lf 864790095440904244) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 8265006136212335362102) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 9002749773083725561864) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 828753594659766310) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 44533509398541) (lf 7527055287578597376016) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543157) (lf 698140415009931276) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 9076545758776975998988) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 1062977062656868400) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 963856087936303132) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 1130537657895387172) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 9002983963562884136974) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 8707908156658962727000) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 810742499248603180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 1130538759688732742) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663541480) (lf 1098968476816900132) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95117487743115) (lf 105564056027200) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 9371954901322555981888) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401685) (lf 972852292208689160) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544902398014) (lf 9076626837863919976486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 1071941932861472780) (lf 417835) (lf 417835)) (node (lf 140752589668572) (lf 9076626823570268815372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327))) (node (node (lf 158333969596432) (lf 98967723868206) (lf 158333969596432) (lf 158333969596432)) (node (lf 581699) (lf 1130531060959739942) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 8781388850795878055956) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 9076897092324469669996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 1008900882853265452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130855441318030) (lf 1130534362850115672) (lf 130855441318030) (lf 130855441318030)) (node (lf 134706416615604) (lf 8560172045895129923620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7526974222789667537028) (lf 139648916504700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759972) (lf 698134917183275016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1107960283043332104) (lf 1810643) (lf 1810643)) (node (lf 141304291786976) (lf 1153051258119880742) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 810733704834072708) (lf 94568469331996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 747682760227078164) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 9076842996352382992396) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 131953475846196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1468229559387742274) (lf 16844980272) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 132507057823949) (lf 9003056024455457079316) (lf 132507057823949) (lf 132507057823949)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1080959576402952238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1108016360619688046) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365750) (lf 8707836070477622345764) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11745222791) (lf 117657408552976) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 137997836746760) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 8559955859918876213260) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 140750642249776) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 9371720694350722990108) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 1107970730551590934) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 9076536752677232869390) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 1044953867785797712) (lf 3211601) (lf 3211601))) (node (node (lf 7046750245) (lf 12885917760) (lf 7046750245) (lf 7046750245)) (node (lf 15637995657) (lf 1130512370469748792) (lf 15637995657) (lf 15637995657)) (node (lf 16175194343) (lf 972859988790083606) (lf 16175194343) (lf 16175194343)) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 16107143280) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 1130534361507938372) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722499121) (lf 8707610890496253411364) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624254603) (lf 98966986260532) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 8855401025763917086774) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415303) (lf 6789149491433807593480) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 972868784883105830) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 7084360451406527102992) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719541) (lf 85221546786828) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 76971183046668) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 140753058463792) (lf 3522845) (lf 3522845))) (node (node (lf 1946329101) (lf 963856090486456348) (lf 1946329101) (lf 1946329101)) (node (lf 4362575921) (lf 91269867372582) (lf 4362575921) (lf 4362575921)) (node (lf 16577847527) (lf 9076861011850404134926) (lf 16577847527) (lf 16577847527)) (node (lf 3440993) (lf 9076861052532334362712) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 8265006130714777223212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464516) (lf 138004279394384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 7305739405685070168100) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 1080976073842098252) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 1080976068271833164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 1098953083654111240) (lf 15101272279) (lf 15101272279)) (node (lf 141304358953151) (lf 8560181054193896308774) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 46731190509573) (lf 918813497142902800) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548467) (lf 140747891376140) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 972854491232206860) (lf 876647) (lf 876647)) (node (lf 3522869) (lf 972878680488017976) (lf 3522869) (lf 3522869))) (node (node (lf 1351843) (lf 11677630510) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1130534359494672422) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 7896071250339426730030) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 1062977065811017832) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582788) (lf 7084252365015470014480) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424645268) (lf 738675560167014408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 1153049057083326472) (lf 1827027) (lf 1827027)) (node (lf 1157564758318907584) (lf 882806686598234160) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1252047979033059346) (lf 105563585773596) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4362575925) (lf 828747553519894548) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 9076897039547911536652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 1153056756886061112) (lf 3293509) (lf 3293509))) (node (node (lf 3691307015) (lf 112162400469046) (lf 3691307015) (lf 3691307015)) (node (lf 12027736550504384708614) (lf 138004279394352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080994218402152652) (lf 6125057705276382412822) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 918841537910636588) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688749) (lf 864790090139303988) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 630578717843881992) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 1153040262869221412) (lf 7986913385) (lf 7986913385))) (node (node (lf 26939175854093) (lf 139647641436176) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 1130531058946473992) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 675616915288408076) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 127550328799280) (lf 3293449) (lf 3293449))) (node (node (lf 14564139159) (lf 7084360458003596869660) (lf 14564139159) (lf 14564139159)) (node (lf 864795044384964764) (lf 137999715532836) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443547845) (lf 828740400520232974) (lf 16443547845) (lf 16443547845)) (node (lf 3391829) (lf 1071984262045827152) (lf 3391829) (lf 3391829))) (node (node (lf 3825524745) (lf 123158993305676) (lf 3825524745) (lf 3825524745)) (node (lf 15638143113) (lf 1044936279022436408) (lf 15638143113) (lf 15638143113)) (node (lf 16175194287) (lf 140747555078166) (lf 16175194287) (lf 16175194287)) (lf 774698305241579536))))) (node (node (node (node (node (lf 155653) (lf 864780748316999696) (lf 155653) (lf 155653)) (node (lf 7046832165) (lf 15033172052) (lf 7046832165) (lf 7046832165)) (node (lf 127557845958792) (lf 140749837656120) (lf 127557845958792) (lf 127557845958792)) (node (lf 17114718383) (lf 140747555340310) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731907719) (lf 878301994572759086) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446959) (lf 918833288352202804) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 6125057697579801018376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 1153049058962374692) (lf 7986683961) (lf 7986683961))) (node (node (lf 5435957263) (lf 774698306382430224) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1130537656016338952) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 738667310071709708) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 17180524592) (lf 3260687) (lf 3260687))) (node (node (lf 101165137297544) (lf 7896071240443822080028) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 137999715794980) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 828740402130911246) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 1099008059235991632) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 107212853379100) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 8264925065921484406828) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 140750642962500) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312604388730732592) (lf 882795691481890852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 24740957921293) (lf 100066497888310) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 1008911876090396736) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 8707610875103090622472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 1107976775717486630) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9731948684) (lf 9371756716550672252944) (lf 9731948684) (lf 9731948684)) (node (lf 516157) (lf 891797947766325260) (lf 516157) (lf 516157)) (node (lf 6510288977) (lf 1107962482066325516) (lf 6510288977) (lf 6510288977)) (node (lf 3326245) (lf 1099009158747635760) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873428) (lf 112161729380396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 1130511269750145062) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 6125057704176870785044) (lf 15503777959) (lf 15503777959)) (node (lf 3178861) (lf 9003074085033454960744) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221568645) (lf 13691543628) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 135250333057104) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056519836713138) (lf 8781478931584518651940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479126669) (lf 139648916504660) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573477) (lf 1080981565829988436) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 8560117987306438590472) (lf 778323) (lf 778323)) (node (lf 9445881521099733975230) (lf 140748629082150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10537312403) (lf 79173159387152) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 828747553117241358) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 1107962482066587660) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 8560262128882793775160) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 139649654702126) (lf 3557138469) (lf 3557138469)) (node (lf 11953940565911115702338) (lf 101165472088112) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68727060930605) (lf 1044916484390125588) (lf 68727060930605) (lf 68727060930605)) (lf 3424633))) (node (node (node (lf 2617434119) (lf 1015875) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 8855355985369596788782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791060496) (lf 1130538761970434152) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826975031351) (lf 1044925280483409956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1215997189231337478) (lf 94567664025616) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93694038668630720082395158) (lf 828747552714588168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 1153056753664835592) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 1098979471933243440) (lf 3227907) (lf 3227907))) (node (node (lf 12282159239) (lf 131951865233436) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 7305649321597894688782) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 972886377069412422) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531652258) (lf 12214829110) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 138005084799024) (lf 14430036103) (lf 14430036103)) (node (lf 1080994217999302828) (lf 7969732112650693017622) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606665) (lf 123159664394326) (lf 3825606665) (lf 3825606665)) (node (lf 15772262603) (lf 972885282054144068) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946257) (lf 747687701318516772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731907717) (lf 95668451377198) (lf 9731907717) (lf 9731907717)) (node (lf 7583703085) (lf 1008905280899776564) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 7969732104954111623176) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 9076897052742051069988) (lf 7047159865) (lf 7047159865))) (node (node (lf 44531361882121) (lf 774698309066784784) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 140754333794312) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 7231871351402665394188) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 1098997064119550000) (lf 3211543) (lf 3211543))) (node (node (lf 118759605043336) (lf 8265060165114212745244) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575599) (lf 1062939682415673380) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 9002839848374808018958) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 1108019656671526992) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 13087637548) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 7896017206044386557996) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 1130533262130511942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419347177) (lf 1044925280483147812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 81000833945388945089052676) (lf 105564055699520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308920467) (lf 9371909865326282195008) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 828737101985349640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 8560118003799113007142) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 819734305340571664) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 1044920335097200652) (lf 516147) (lf 516147)) (node (lf 1153045214564942040) (lf 8707691942095406694412) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 140753863868464) (lf 3457325) (lf 3457325))) (node (node (lf 6509797393) (lf 131952938975276) (lf 6509797393) (lf 6509797393)) (node (lf 140750441922744) (lf 972868789379727398) (lf 140750441922744) (lf 140750441922744)) (node (lf 16175145189) (lf 738671708118220820) (lf 16175145189) (lf 16175145189)) (node (lf 3342701) (lf 1153056760107286632) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074183301) (lf 688195) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1008900880974118956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040648847) (lf 1044953871208480856) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 7305793448880598712356) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552835717) (lf 123156242071648) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 9372026971011221946454) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 1044909887320621064) (lf 614427) (lf 614427)) (node (lf 141304358904001) (lf 9076843010646034153510) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12147990677) (lf 1008885489690476560) (lf 12147990677) (lf 12147990677)) (node (lf 1466523) (lf 1062934733740933134) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 9076770938758344933388) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 9003056044246666379320) (lf 3473729) (lf 3473729))) (node (node (lf 810742502000967812) (lf 12080283700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758931077) (lf 108862053597232) (lf 13758931077) (lf 13758931077)) (node (lf 132507057873101) (lf 9002893894868871446548) (lf 132507057873101) (lf 132507057873101)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 8855446057362144362542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755344) (lf 1130537662727225452) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140204310323383) (lf 1107975676206120996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091751) (lf 891797947497889800) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 6124985642184786214924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 972885277557686320) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145159) (lf 7527046286976412385308) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 85222217875478) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 8707601871202370748430) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 9002983994349209714758) (lf 3457357) (lf 3457357))) (node (node (lf 3288653861) (lf 117660629778496) (lf 3288653861) (lf 3288653861)) (node (lf 13356277897) (lf 17181925424) (lf 13356277897) (lf 13356277897)) (node (lf 13503521126143666995246) (lf 9076536757075279380502) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 107212048400400) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848202760) (lf 131956428636256) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15772246155) (lf 1062957274601717828) (lf 15772246155) (lf 15772246155)) (node (lf 62129856716849) (lf 747687703466000420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1006739467) (lf 98966985932852) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 9371810780636921724982) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 9076536749378697986056) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 882796790993518630) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3288473609) (lf 8264925050528321617936) (lf 3288473609) (lf 3288473609)) (node (lf 4362543157) (lf 738675560435449868) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 828739301008605196) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 1071984262045827120) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 1008892084881096732) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 1130538757407031332) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 9076770939857856561166) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 9003056061838852423768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 7527091331768779194412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 140754334302278) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525096) (lf 1107975676205858852) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112709673787531) (lf 1144019869408149568) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 1080969472007602240) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 1044909887320358920) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544365527102) (lf 1153022670817132582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7748434236364146507923) (lf 918813494458548240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 352283) (lf 1130537656284774412) (lf 352283) (lf 352283)) (node (lf 140752589668568) (lf 7969876222341210996748) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 8560181064089500958776) (lf 3244337) (lf 3244337))) (node (node (lf 158336117374992) (lf 100067235512366) (lf 158336117374992) (lf 158336117374992)) (node (lf 614467) (lf 1062940781927301158) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235)) (node (lf 3309935) (lf 1153055660864077932) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 1130537661385048152) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443654324) (lf 9002893903664964468772) (lf 16443654324) (lf 16443654324))) (node (node (lf 7527046280383705464964) (lf 85771570872336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 698136016694919176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 140746615816200) (lf 1810635) (lf 1810635)) (node (lf 141304291786944) (lf 1153052357631524902) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 1130494775867523092) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 9003074034455920082956) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 1153052358839484472) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 12080611380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468220762288046086) (lf 118757658394672) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507057823917) (lf 9076843000750429503508) (lf 132507057823917) (lf 132507057823917)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 7527091336166825705524) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 1130538762775740532) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280234678) (lf 8781623046772594769956) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 783705509597364358) (lf 123154966773776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 972862740790706184) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 9002677717688710758412) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 972886377069330480) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 6715398554930970476572) (lf 14563860629) (lf 14563860629)) (node (lf 12685058221) (lf 747687708499165220) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1153011674090078222) (lf 16443613413) (lf 16443613413)) (node (lf 3244369) (lf 1098997064119550032) (lf 3244369) (lf 3244369))) (node (node (lf 3825606695) (lf 139650862661696) (lf 3825606695) (lf 3825606695)) (node (lf 15638143173) (lf 101165472284728) (lf 15638143173) (lf 15638143173)) (node (lf 132507192058031) (lf 1044917583901753366) (lf 132507192058031) (lf 132507192058031)) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 139654083887216) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1098986071620747332) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 9002758795676143108132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 107214464319540) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491191824) (lf 1008906380411404342) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415255) (lf 7231871349203642138632) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 1044926379994775590) (lf 2089211) (lf 2089211))) (node (node (lf 79724190736521) (lf 7527082309176361648144) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 137998104920076) (lf 12416639157) (lf 12416639157)) (node (lf 2089183) (lf 972854491231944716) (lf 2089183) (lf 2089183)) (node (lf 3178785) (lf 1071986461069115440) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663780156267462668) (lf 95669054717996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543153) (lf 137999849750566) (lf 4362543153) (lf 4362543153)) (node (lf 16040911047) (lf 1153052356020912142) (lf 16040911047) (lf 16040911047)) (node (lf 3473761) (lf 1153051261475323992) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630814725) (lf 12885426211) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 8855301941074556616748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990904631520952460) (lf 129752774836304) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 828752496758816804) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 123156241842260) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 112158508220492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 1107960283043069960) (lf 15101272279) (lf 15101272279)) (node (lf 141304358887647) (lf 8707755006783841157158) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 46732801187861) (lf 9371864802941729341456) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 738675560569667598) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1044912086343876620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1044936275599687736) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 117659421818926) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1098969578946330662) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 9002758786880050085908) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 8265006131814288850990) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1130533264412213352) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800663) (lf 9002902910864219226148) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 7526974222785304559632) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 747682759421771784) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 8781713103371979554824) (lf 1827019) (lf 1827019)) (node (lf 141303352131776) (lf 101160438923312) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10256777044238822162438) (lf 112160655638556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 882790749048438804) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 6051207674188580175886) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 1044942872669454404) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952352403462) (lf 12214501430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761479) (lf 129752774836272) (lf 1761479) (lf 1761479)) (node (lf 1080994218402152620) (lf 738672805482364950) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1008900880973979692) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 8265006135112823734324) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 630578719991365640) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 8707908128071660404772) (lf 7986913369) (lf 7986913369))) (node (node (lf 1140973577) (lf 6420241635954756255760) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 1062934733338279944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 7969669056758351577100) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 129749620490288) (lf 3326217) (lf 3326217))) (node (node (lf 12416360585) (lf 7896017197248293535772) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 882795697320525860) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 78070694674446) (lf 16443547813) (lf 16443547813)) (node (lf 3424597) (lf 1099005860212703312) (lf 3424597) (lf 3424597))) (node (node (lf 7046897703) (lf 131955086458956) (lf 7046897703) (lf 7046897703)) (node (lf 127557845958852) (lf 1130531062167699512) (lf 127557845958852) (lf 127557845958852)) (node (lf 17114718443) (lf 891795194960723990) (lf 17114718443) (lf 17114718443)) (lf 783715955024183312))))) (node (node (node (node (node (lf 90119) (lf 918841536031588368) (lf 90119) (lf 90119)) (node (lf 3825508361) (lf 16107044948) (lf 3825508361) (lf 3825508361)) (node (lf 127557845942408) (lf 891820488761327684) (lf 127557845942408) (lf 127557845942408)) (node (lf 9372026984762366017710) (lf 9002983967960930648086) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731907719) (lf 864786796906020910) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 9371864822732938641460) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974708232082422267924) (lf 738665108900970504) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852597337) (lf 9003074047650059616292) (lf 7852597337) (lf 7852597337))) (node (node (lf 44533509398543) (lf 7895981161854204739600) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558581) (lf 1107970729612066824) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 7969732107153134878732) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 1044953867785797680) (lf 3326223) (lf 3326223))) (node (node (lf 118757323341960) (lf 8265006121918684200988) (lf 118757323341960) (lf 118757323341960)) (node (lf 8523341879) (lf 972867689868099620) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 7969822180245194080270) (lf 7986864231) (lf 7986864231)) (node (lf 3490135) (lf 1108015258624950352) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 107212853706780) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8855220876281263800364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 138001997496390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107241) (lf 891802890870849572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143965709) (lf 1144014371850010678) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 105561438453824) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 9002758780282980319240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675216444) (lf 140748628820006) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9731948680) (lf 7527091316375616405520) (lf 9731948680) (lf 9731948680)) (node (lf 499763) (lf 85221547048972) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 140746883989516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1108016358136594480) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873420) (lf 11543412780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 1130512369261789222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 738671705970737172) (lf 1908841) (lf 1908841)) (node (lf 3195245) (lf 9076861061328427384936) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000375941) (lf 13690830915) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 918828890305691692) (lf 130304812884109) (lf 130304812884109)) (node (lf 13624729743) (lf 138005219033168) (lf 13624729743) (lf 13624729743)) (node (lf 2007157) (lf 9002839860469435924516) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 1144031964036055126) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447589) (lf 123153624596564) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 8707691939896383438856) (lf 778315) (lf 778315)) (node (lf 9445881521099197104318) (lf 9002983976757023670310) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12147925139) (lf 1143993478645710864) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 882790748645785614) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 8560262104693537964044) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8707836081472738623544) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 100067638165556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 138001057775664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722466349) (lf 1098959680723877908) (lf 62129722466349) (lf 62129722466349)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 1597564) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 1080959575597416494) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884082704) (lf 140753058881640) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 140204310421719) (lf 1062939679261327396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96216999387275) (lf 95667175669776) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 1130504670667014152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 639588116121894924) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 1107986671322202160) (lf 3260675) (lf 3260675))) (node (node (lf 14429642887) (lf 10469998620) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1062934734143586324) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 738668409583337486) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 1107994367903793222) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583015338118) (lf 139650191573046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 135250333057072) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 7046897713) (lf 131955757547606) (lf 7046897713) (lf 7046897713)) (node (lf 13758980235) (lf 1130522266879852612) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 6789149506826970382372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1122437) (lf 1144021519413788718) (lf 1122437) (lf 1122437)) (node (lf 35737416605713) (lf 1080962874937835572) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254343) (lf 8560027915313891016712) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825560) (lf 1153055656032239652) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3288473613) (lf 9371720687753653223440) (lf 3288473613) (lf 3288473613)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 747674509326467084) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 1108004263508508720) (lf 3277079) (lf 3277079))) (node (node (lf 237595) (lf 918820094212669468) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 1071946881670430756) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 9076626824669780443150) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 140753863868496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 11678277678) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 8264952087519248678956) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1130534361642156102) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990184) (lf 1062939679261065252) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000834017446539126980612) (lf 1008911876090257472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 8855446067257749012544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 882780298319101960) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 8707691956389057855526) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 9371765723749927010320) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 1130531059214909452) (lf 516139) (lf 516139)) (node (lf 123709958095064) (lf 8781478918390379118604) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506477) (lf 140753998102576) (lf 3506477) (lf 3506477))) (node (node (lf 6510092317) (lf 11543740460) (lf 6510092317) (lf 6510092317)) (node (lf 140750441906360) (lf 1130522264866586662) (lf 140750441906360) (lf 140750441906360)) (node (lf 131957033582820) (lf 8560027921910960783380) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162479) (lf 9003083094431732973676) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221666949) (lf 1597524) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 8265105209906579554348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528134) (lf 1130531064315183192) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727329169461) (lf 882795692287361060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 1144037459110920259) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 1080987064193646688) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1062924286098538504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358772929) (lf 1153049059096592422) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12147925125) (lf 1080943083728535568) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 140754333843470) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1153040261258608652) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 9076843020541638803512) (lf 3506497) (lf 3506497))) (node (node (lf 1026919682631049378) (lf 117659824472116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 138001997414448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057873069) (lf 9002902902068126203924) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 1071952929991475342) (lf 1008901982364893230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1108015261108060268) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 140748494864420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745239183) (lf 112159850332176) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1130512367248523272) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1044942872669356080) (lf 3514795) (lf 3514795))) (node (node (lf 963870385950048390) (lf 7895981168451274506268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 882790749182656534) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 9076861042636729712710) (lf 3490125) (lf 3490125))) (node (node (lf 3825524773) (lf 123158187999296) (lf 3825524773) (lf 3825524773)) (node (lf 15638143175) (lf 882806692436803640) (lf 15638143175) (lf 15638143175)) (node (lf 16175194347) (lf 1153011674626949142) (lf 16175194347) (lf 16175194347)) (lf 734172510832263184)))) (node (node (node (node (lf 1597573) (lf 1144003925214478352) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 15033401440) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130533261996294212) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 7969741127546529169444) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 107214463991860) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 8265060179407863906358) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151174) (lf 1153011673687425032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 891803990382477350) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5435957257) (lf 8855220860888101011472) (lf 5435957257) (lf 5435957257)) (node (lf 466997) (lf 747682759690207244) (lf 466997) (lf 466997)) (node (lf 17114603743) (lf 882782497342357516) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 1099005860212703280) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 85770229153820) (lf 1269899) (lf 1269899)) (node (lf 1144019871287656622) (lf 140748495478820) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638257863) (lf 9003056021156922195982) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 9076843038133824847960) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 1409392645) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 8264961094718503436332) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 138003205521488) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 140748494602276) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 112163272949836) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140480991253) (lf 963882476215369804) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 1062924286098276360) (lf 6510288981) (lf 6510288981)) (node (lf 141304358953199) (lf 7305793449980110340134) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220629) (lf 7896125277042280857616) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 1107970729880502284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589652184) (lf 9002893890470824935436) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391797) (lf 8707755016679445807160) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 105564793733166) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1130533259983028262) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 9076536755975767752724) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 1153056760375722092) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 8264952088618760306734) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783495310) (lf 1108004265991782488) (lf 130856783495310) (lf 130856783495310)) (node (lf 134706416615604) (lf 891802891542118436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7527046286980976582794) (lf 6346382602065745772560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002839869819446395028) (lf 698139315229851656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1153040260990173192) (lf 2056413) (lf 2056413)) (node (lf 141304291655872) (lf 1153055656166457382) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1252030384766599174) (lf 98966515908636) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9224227824150015983770) (lf 85222083657748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 9076861010750892507148) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 9076897063737167347768) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 1468229558381068294) (lf 138003205521456) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057627309) (lf 9003074038853966594068) (lf 132507057627309) (lf 132507057627309)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 8264961099116549947444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1089988771729391762) (lf 140753863868443) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 9002983975657512042532) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 1130522262853320712) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 675616913140924428) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1107994367903711280) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 7527055294175667142684) (lf 12416376969) (lf 12416376969)) (node (lf 12685058205) (lf 1130494776941264932) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 747675608838094862) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 1108004263508508752) (lf 3342673) (lf 3342673))) (node (node (lf 3288653833) (lf 13690896460) (lf 3288653833) (lf 3288653833)) (node (lf 14564237449) (lf 138001057972280) (lf 14564237449) (lf 14564237449)) (node (lf 17114734831) (lf 1098960780235505686) (lf 17114734831) (lf 17114734831)) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 17046683772) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1130537660042870852) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992432) (lf 9076545771971115532324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624270987) (lf 1144013272338382900) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 747672310303211528) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1062940778772693030) (lf 2056435) (lf 2056435))) (node (node (lf 79724123619464) (lf 810727103401459728) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 828747552983023628) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1044912086343614476) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 1099008059235991600) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 98967589650476) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568176) (lf 828753601303609382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 9076897040647423164430) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 9076897081329353392216) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 918828887621337132) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 130852286480464) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 7969822192339821985828) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743109) (lf 123151745450051) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 8855446073854818779212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777879) (lf 140746615554056) (lf 1777879) (lf 1777879)) (node (lf 141304358887615) (lf 1044926379995037734) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801122309) (lf 963849490866536464) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548443) (lf 1130494775464869902) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1062926485121794060) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 1071957873766563896) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 123156980039726) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1130537658029604902) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 9076545763175022510100) (lf 68727060930667) (lf 68727060930667)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 16107044931) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 8855301942174068244526) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 1071984265065775208) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800631) (lf 9076689887159191650340) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961448974183116652550) (lf 702640712344371216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772796951) (lf 1130494775062216712) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 9076861008551869251592) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 972878680487821360) (lf 3187075) (lf 3187075))) (node (node (lf 1252047979033059334) (lf 10469670940) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4362575901) (lf 85222083919892) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 6125057700878335901710) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 140750642348100) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 117659958689846) (lf 100617059360903) (lf 100617059360903)) (node (lf 1892551) (lf 138004547862576) (lf 1892551) (lf 1892551)) (node (lf 8855504637150434525356) (lf 6789140491931134230550) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 94568939749420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719377) (lf 8855301945472603127860) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610133) (lf 639585919246123016) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 8781695104366632828964) (lf 7986913337) (lf 7986913337))) (node (node (lf 26939175854089) (lf 6641602564839673528336) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 1130533257969762312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 9076473701182937939980) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 130849266335792) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 7527091322972686172188) (lf 14563844233) (lf 14563844233)) (node (lf 4362592311) (lf 891802896575283236) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1098956382188994574) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 1108013059601662032) (lf 3539285) (lf 3539285))) (node (node (lf 7046750217) (lf 13691224140) (lf 7046750217) (lf 7046750217)) (node (lf 118760544960648) (lf 1062950677531951160) (lf 118760544960648) (lf 118760544960648)) (node (lf 17114718439) (lf 9002902903167637831702) (lf 17114718439) (lf 17114718439)) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p30844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361c6c486871b1936466c8868d0d12364a6c8cd910d16365a6bec4df08a13546132869b1fa9351e6a88d4b0d12351a6a8c68d0d163542698c6871a6133a66748f7d1ee61a2c79e4ce999d23dd43448f3a99d31a343438f4099cf339c8418ce9021e35f284ac09701e9424e04b80d4a1231a7436b46798c72195a33ac6750a9619e277fcefd1dfe182c77d508f8a0a415a80ec38d2039422e268908aa11b1454297908b89aa113a29bc3b90a0a0f3a29ac53709a214d2844c50720ad0ba617487e70e7f1f1c39f50878b361adc3395085877215ec1e741a78326069a841c10301f2346a840c09701a541160cb819301a514a62948efa99cf0414088811b19cd3c1e8228f06a0ff06fc10e802aa0fb0e341d2507b803a156a83cc59107af0ecc1eb4f579eae1a243438f4a9eaf3d5c3468f9ea0ef0ee402283cea0eb0a8c1ab4f458cfe19f47a25073837a167c2ad50718a2a1142837c59f00de079a836d06d1246192448f506d8c9619344a2506b8fa21bd239ac7bf0e69350e08d810f1a854176830877099a71d7c3e786f28fc3046c1618cd28ef31f843f18778a0b307e41088ca897d319ec5f450518cf6311a7e5c21b04d51df624186bf8fb21af63e3877c8c7b1a647e545299e0219ec78144338c0a03d4228442f8ab61a7c31f84ec819b15d431485db019a10cc21784370bba1afc29486d50d7a130429745298d9e416429486590ca2091c1a383510c791afe21b85750c521b74369838f06e21a748288351074a092435f81bb00a2074a82ac5930b5d1afe1b890548c7b0dc482a8ff8848718f432840cd8aea18a42ed80cd04861afc82e4723836e1c8c0e3506987020e7a3e2c7d90d261bae37587c4a0cf0a040ec8e9ca0cb13d4351506387620f1a1e9c3b307a541863e7875ea09f1364275843c8d4b043c6a244318d321a92161c109022e045468d40cd84861af42ba86290bb617740668431017610e416186bd032a19442a585570ab200ac2d7904f20bf01ac0388450a0b72e240f68bb0a09f0f8420046a38d321a8a31dc075204914ae34c83670d49090e12186290aea17742ed86d30a5214ac31d8195032e0d1c1a884eb087a0334328854b0aae1564303802b01e609ac812c07d08a118ee31486d30a5614a4812857508620b0e32882478d3e413a121c6290aea176c12186d30a0a4162121c5750c521af435f824309b214bc82d42438d7e1af434e86290aea17742ed905f086210e412182470a5e13b41ab86dd0c760e941618652a0bf1afc2ba86290bb64176811850520b71b747e18658a0a70ec42b083c6a0a315d4314842f0866414c82c86bd20a1416636990578a2a14ba82ac2cb0491414e31490530a521af436950538aea10bc21990518ca2413e31d84ec81b7086c04e80f481af035c00880daa09b1a7428d866f0d89412e34d865d0d5d41261b585c90d511b8e28b86e2a08f13fc2e18fca8dc71a74367838f0d8d0ebe0dd80430afa0b2c0e943ad875e0ce41d646e1801a1b8c370502d9f8e1e5a6c7c5a70b4a40b46c78d951b0e128417d86770d1218e46c94d8f8b4a1a343438d8f1b1a40ee250903a9e0f3c1c77086851e3141168228edf0d063c3a822c68d0d023b9a821c3950d911be63c586f8a08306f417781e8a07f0c041518152a04f1b8c813503d837a16640f3503b85f61c9281cc09d04ce03d281bc56f0b5d40d631c82f30ced40ce1558356a0630a8c17f502fa05e3cec79e86811e8540be8178f730d0a3dfa817c68d0d063dda6ccd02d1b3236543468d8ea05b40b46c886831b0d40b634286811b111b2634e86c8a0570ee40dd8051005540a62bb8433079d1c263e887088f5f1f3c3d750278e1205023adc7950eb51c9631c86768dd31ba439240a1832e02823c5c7b30f1540962829023881610f2810c02102dd407e2d181e883d706f40f547198a0e1c6280ec21b04e1402e0c9900aa0371a7428e86050d8d40660de85a503d5405e1b983aaa02b1d6437fc7bf0dfd40260c990088f531efc3d4473b8c721942378c6f10e75404e3e88756a02316940f447818fc61e02395c7d70e55403e3ea8798a01b1e043f187d28f0f1e843c347858dd61e12805c50920130dcc0d347238eb61e54391500786e23fca3c4c7570fa21e227dec5091f791c5639c87c70e291b0e34e86c2a00b192c1b386a6a00716a40e28e2c8f6f1edc31050018e721f1c3ec4fff843609b27fec53f0ce51eee37787dc8f6f1f843f187b68ddb1bb43dd4fe186d23f827fdcfc70fa53fe61b883a49fdf0d947f74fc386423f0a7fbc0cb034d3fd60df81c106ad3fce10d824e9fe316a431147a38d321e8a7f7c6990a06192c35347138fae1c4a7f6cfd9073d1cde3a587d70e6d3fae1de83bf09d93fa6259846f09093f9e23784989fcb0b047ee4fc99f9218927f1c5c504713f8628185c50d513f7e1518fdd84360dd41ab4fdb8d320c54325839f0d4a3f663ea874a9faf0ddc3f6c14d03491e8e28186a68ea31fb41cf86df8de21d4229ec6df0f4614f27eacfd10d693f4e0b2818a9fa31fa4399c7bd0e653f3e13287b70e631f8c3984fcd825e00aa7e5c6210d523f263dc87d58fae1f527e3c7e30fc13f1619d82fe9f870dbc1d24fc186ea092a7dfc7e10fc61d227dec193019e1c661bc81a68ddf1bbc38c41a5832606927ddc5bb06a213b27dcc411089d) (ReplayFast.packedGroup 6 0x437e1c68ff8a0530ee4814503980ea40e238cc1930e3104d60ca81348c8b1a7c3224227837e089a360c69d0d811b1634e86c48d8f1a7436341e7837a079a0f2c1bd03c906860c981a08347064c0d141a9832606a20eac1bb03a9074e0dd81d2839f06ec0e741d1837607420f1c1bd03c50f3e1dc83ce8b771a842dd42af83820aba23bc3bf08ed07360dd81cc8f470db43d1501f80f2407a3e8c51d0fa142de03c90b6a09b0e4c826501980fa4062129c02b0a9a079a126c24d067a094a86ec4d508a91c3e38787b30e09158601d8560a1b7008406850d981de049286bc5b50bb542ce16685e09fbf1344736c4d508a1398e1c88fde9c7b01bc73247278e8e1c9a70ac6b70ce90bae1758356815b066c05647cf88161102002c7cf000a3852714c59b2165001600281f91c511f3e71e80050f9e01bc7328e6d1cc638f40c187cea1ab4264072501f837a0bec80f4e3d9c7a00141078e28a1a7138c25650d1837a0bc42d181e49cc71a0473150a58816113a732c1bd1cc91dee3eb877a8ac30ec42b090a487b30ecc1ec50c98b460bc439243c987620f22859c6b70ce11f3e3e78e28a15b15d439d50118b060f5a177c1bd05dd39be078802a87b312441ec4e69837a0bc48084c8b837a0bec80842ef85de40423e7c7cf1915399e31c857b21ad39962d190c88fa3181482147cf842200123d3c44b09d9115e3e887a688a7114c26e84568e031f3c38047b18f7e1ec272bc22f0aca10945c24de38d96359e28b85328e83095c072415d8fc61d0419b400582ba00140388c8b00fa4352002c15d1cca395c002806f1c2a01ac6b38e2904ae16440368de302060fec06f8e6297070e3c36683aa800b3994002815c8e170dd416c46f38c7219c2002c0051c2a434c64540058de6015400e807900ea359c6f185991916395c3858b8301fa378c6458d670e16398c2cc8127000a0b740f282551cce037a002cde3000a39b417888ea8e17166485980fd01061bf43858747091a12543b38e6d0ebe0bc473486770cea07942a185f90b5d1bce379806f1cdd429e2b685b50c4e177a3cac2dd02ad14e629c83d68e171bf43a3876707ab0ecc1ea46f38de601e470a8e3d03f6322a379cc8b0f2a062c02a8e3d1916378c0fd8e1500ea359c2cc801d2166020c37987cf0e021c2c85680751ace015416e90a702ad42b60f290a184aa03923cace3d0f2a07ec70a479580ea1e520f4c5490bb505760ae8c8b1cca0fcc0f44e6b837a40426d6c371049107a6732815d191639ac1fd817702ba322c72b8de303d2164403390ac83d3395c7318de30922019c732815d19160ecc70a81bd0b3207a40be82dd05e236b4736812d2141433e2b787038c56415206fc063076612441ec90a30ec6002c3df870301bd432e1eb80e321321d8a861c56f217716542d74e6f9c2a39bc71e4e6b9c7a0fec731868b0d0a39ac73690b18ade1cea820c5af0ab6088c2f882709cdf07d471447578eae1f4403490d09ccf16248588e68878f1f3c385415d878e0572727c4e3094534162058454970b16cc2e54b838b5e15c41ff47b58a9a153c015479581fa359a3afc58907ad0f1e08a8e2882bb39940ae83c721a91bee2a58650878f15740de859903d216bc16e83c71cda433c71e90411bc61bec72785651cde399a37dc3f507d6398c0028e56878f16641e342f980ba42ba17ac2f505f20d5a2f5c6fb0f2a17aa0aec15d1cc900162c6800482bb0574861859921a9057686a875f0f6a2e0c73683eb1c9e398c2cb83bb1cce06f40f481e721960b741c88e3d20820bac6f1849302b92e0e1f58e4f006a398c5c18e1500b607ec71e906b21752e0e2cb83c7837a43640f4415d80b22e145c183b1006a020c37a86f30fa21f3c3ab870b09560f1c1e4815d1cd6109423e812b1a0a36b402382cd0056054c04c819f06ad436617890d8a0d741ac04150d9a19e38f23dac3ef0ebd1e563ca87b48ebf395c867875f1c79435e16686568ebf1d7c86ace1521a707dc714400580ba0ecc248800507b143463b090788ebf01741d981bd0b3241040f48de305ba0bc4736909f092a00163af87650f9e1ecc379870f010600140ae50cf841a38a2866c56d0b5d430e2b690c2a1971a1473650c985e207a2863c62d0b5d43162b485daa18716bc737c62d1cdd42ee1d88035079212ac23e90bb1cd60b346d650c181de049a835d06b0ead42fe0cf8152a17b00d425550bb806a12ac73586798ade19e285cc56f0cad42de2cc9040a16b06f40f450b3806a0fd472750b18c5639ba857c3b30b1a123c1ec50ad830605f47318dad092204b485150ab89ba10ea2b4c5510ca112ae1d8856908f60f22254c4a909b612aa854c6390af6156a853c00b01c1429623e83c8a143427c850815ca1470ecc1ec815921430b6c3b2509f8b1a12541ec509d807e0474849509b80be056284cc7bf0e050b6e3d9870e85af0b6c19d82d6a12f14641ee84a2a02301f480850838a2a14ca80dc51d0bee1b027eac3952035196626b84d107261b1232ac1bb009207322f2c40b08a1178632c85430ca915062f285410bc13dce34c84ff015241242e482391e771f6c396c7bd0e592a9e325864d154d027e22b844f013e03d2132c21904c9365e2bf81d49b23025c0684d8787220bf26a3c559005534c66c88d869a53351c6948d311a55364e2a086069b0f)) (q (ReplayFast.packedGroup 6 0x377a2d8c063000a0f440de83fd1c7e39c471586830d12160c30e8e791cee39ec1eb85a30f7a44343b185b11cea1ec4390478ba1e21e2a6b7c4e109d61142390c25b0bd906d66f38d6d036a1c843824d5f87a2114a645c48f0a4a447249fc93f191636dc6af83c10b4e35bc1fe81830b4e438204cc099044d35be002861d020e002c03783f10b4a083c71f82ef1c7a379473581e71cf20bb412a867b1ada39dc73d87010ee2119c20b841f1ce603342ba82710446086c2f14c8b991624fc00285251ade12bc71d4d6f800a041c1f983ed1ca602446b7817d1b6935be2578db89917002c2d38c8b1b4a1a0471e8e5e9917001449f861d020e002c292846b0ee21c0403785a503ce09542d3868d0d0235b464582ef1c7a37b2645d0e91916377a6b6c05f01c9357e6af8e5b07f639626afc3f107e639c249fc93f1c4e0fc4715493f8016389c1f98e2d0f171a343408e231c7a38d23b2d0eb084243e23a0c68d1c45002e0028f730016357c3b28d691ac20fec3a04765800a002c6af8d610eca35943c5852521dd1e2e30e861b0c2a35ac6b685851add1d966b083f30e8307e46b540e18aee435a030c565012a00e411780af202a418a005c091000a0414005806107f60fcc70b8e130a4a4474248848f1bb6387c0bb8e0f0d16445470e4061801600140828e1900c2018c2c183d70ec61dd48858fe301c101860058e131e8a0fb46d98e1080170014082809100c236c40c1817702fa002c1f983f91bde41e43b190990e8241e43b2878b05b61d8c3ba8761202624fc6f04def800a04148768de88b0b164c2b686270b5d002e6d8817d02ee00146f78585001537be6d88183220236cc7308e5303f238926d8c005020a024480283fb07e60fe487a90791b621d8c3ba8def0a4a38ac0fa8e3e9bdf001488d911d08d6107c3048def03ea18547218e450ada41526f7d0491bde38ba3a0c7411c5536c671281f51c71368e28491069ae31a0c3448d731ae244346ba493f800a24fc88d846b083e18246d184b908a611f482a856d1b61368e24891031b46165488285ae927f12d425b893ea23b39b44a44de19bc236ac248812d2135430e30490c29c77001408290ed012237a673688f49b5337a46f64da59cb61a3471d40e180c6002c70c8e171bb6160c0bf818307ae36947078765025a0b6c18881568017018c83c87630eca426416d800b02fe060c0708de71b5e390409682e102ad038608280e103fa36a4072812d223903860fe8dde8017379408280e101ca002c88ec1d902ad445e82990f9a1f2119a7a2ce1307e2385a6dbcdb707e2445a6dbce5907da39426d9c005095e02446d98e190d021a1c08285251c3e38746db8e209b67024425780051b6604142928db502fa36e68748e410d163a047428db7a21a411c47a4db59b5e11f44784db3800a041434386810d1a018400285250b5211ac3b9877120261c042b08db302fa43a47238e4b221a039412f8e449b6701846da8db91b6e4434072825f1b65161600290790ec61dd41e885851e8a0414885c005223a442a7a2cde71b5e12440968f44a23b14940024e6187da396c34086871cc2397a88dd07920ba119201dc03b020a025421080ac9bdf16548664deb87260d5a236c77508d937a66f48def221a37aa88cc577079d445688a8e20a22f0fdc7264e619cba398488ad10d08a5444e31f8676a223141421d510fa0ba119a875c03921d5443631c8e28a21716a423547779c56124c71a470786720c0a2c2c5850b22396a234c61b01ca11a43838776a21317ec0f3510786e60692882c5710ade37846f584ab807612aa881cde5091e37b2880d1011ce1026e04d80d2a20307e471550ff837a00aa87ec2a9026940168028e411c1e07e471150fb8a12068a26ec4dd0a5d43e63ba8758a1db149472c50e9a1d243b25c0cb7f170213b287bc311062e271a29cc53920c543d67098e3b03ea389a870d0e11c753f8e0bb81791fc638fa879c41308a943be8779078a1e3160c30e83d721df41742354e7f8c3a185473f50ed9c921a0472050eb8842414a874c6850d1a3a0a873c61d0c3639f2872c4db09c61142871c413005541268248e2aa1c3389c1078e5aa15302c401550a38da20eb284fc50706ee069a825c507034541262478e34a00b40140fe820f1c19411e82b851521b9401671681f51c313fde2cf81e69fc7385c0fe8e709fc31a0c71a4fbb8a2a17927b9c10502363582736d0570a2a39b27a2c0672145395e34c90468fc70dac7b940cd8b6a03323ebc6a11f751f1e1b58fe28f7f183c72b47bd877242a23d9c3b3213d1e8633d8f448f3f1a6482447938a22412a3c8c5091fed1aae34c86aa838f06dc0e3419d831e06721e2c3b107890f2e1d883ca83bb06e40ee46b18d361ac2359c69b0d651abe34d86ae8f1f1a647f047538d324012353c6990d4d0f6e1d983da8d531a6435446b58d361ad238dc7530e351d163d087448edf1e843cf47478f421dba383c7470e0d1bf63a386fc8edb1ef43b647398f8e1ce2394c7c70e511d0e3eb87428dcf1f5c37347698fae1da23c6c7e30f191cf63f1873c8e431ecc39047758f7e1dd2267c791099d1e363c684ce8e8b1e4c26747438f1e133a19bc745066d1b9e3a18336801b1b9c00646e58dca00323afc0630ebd365e0dd8d96a0df06f4837501b8d3a406a83cc06920f1) (ReplayFast.packedGroup 6 0x92a704c38f0d9e0eaa6f7c4fb0c921a9a6f6c6490f4537a63498de78dd61f9a6f2c6bd090537861c683aa9bbf0e341384ddb8a0e441a6ecc6650d65372e1c3865f0d6513e61b184f9015636e609e819c9b6f16640f24db58d221bac3ec47878f0e1faa6d9c7470fb936c62be81ce9b5f1f6c3b6842a9b53030c0d34da58336372a6cdc04d0399363e2b981ce9ae7141c8044d71839e073429f800f03cd35b61c5831f075135ae02181d09ad301cc7e6446d80ea11b26aec46f090531be22f8c6e87b301d41ec4cdf8afe01440e84cd380920742637c75720c51c360268cd2806f31bc7d38d5d006e337c790870d1ad2080c7444d698ae641526b2c047217d252e1ee894a9ac715fc02883ce9abf0e2c7e14d5d9e421c346ae8fa70c563eda6aec0370422337a167c04d059e1c123d3c4470f4d355e3ba86f699a715cc645c2c903a531c62b59062881b10342dd475f85460c02386cfb1006e337c3868c711aae01243af4c7198de3e9c016803719be3c840fb820d0406042c7688f531d1242dc0288e091ec2016404186f70eea3e1c01b8cdf02161854210846698df00dc66f82111e41250e2d281e68f63162402e802f021a1e5603283d68e1b00dc66f870d0ebf3a241018f208e1b00dc66f875f1ea61c3476881f71e411d7e01b8cdf041a3c82386cfb11e423e1c01b8cdf18e231bc08c82111f4e15cc38681d300aa01f403a82c91ede366c6ec80310ebe01966698082806f00dc03281831ea50196790806504023a22032c7951e4231c4637806503ea3b423cacfa7041e3c82382c57d03a51b8626884a68957031c21f412d82c604d2032c04300de1c3202fc57303a100de048803700da3c846388c6f00be3a2402181771ea6083c0fa86e080bf08140f682011f4e3b4485b8f52806f00dc7b7805f07e63e9a02fc12d1f3500de01b8f9b1b361ec47c340379c123e6c79080371da2019402f8f6f092216441ed8761202607d47a9817d1bb207b40968e891f4e0ebc1fc8fb309563d8202fcf2107e607e47d3403780d600dc6ab803f012e3e6c79081bd07b23ec402f8f6f07760fb41f985a51cd600ac7b08fa71f0e18bc0f383910552184c180817d1bb2046c23e894280bf01ac1ec8fb1006e355c01f80971c123e6c6388c6f00ce12442c483db0ec2404c0968fa707f21c342cc8f611d12079c2b5803d20c6099c20b80d521020de41254037806e366c03580a31e42017c3828f6f07da0fcc7b08fa71f0e10fc30e8421127218bc0fc83d91da11c167cd8e0900be0f4424884a90e0a04b47d3470581460fe47b08f87087e108449b412d9e42083c102870480bf043c79040379c123e6c04780890f2a3764096803700bd1e567908c7118de05f47a98201041e07d474486e19f4e1c34768405f81123c8407d809500be028c3708dd903361fc43fa88d5001a412c16d88f511e212c484d470d8b3215cc85a81e703a6398c0e846e180be3c840be8f530fe21fd410781f50dc23e9c768870d0b321e5485a49498afe074a49fc371074a0d1412746e58dfe1b923dec04303991ec62928105095e0f446f4478b829a0ddc390c50903491c3e08e90948e0b3a247a983af0d0e3eca222c6dd0da60e84364443f887e135422246618b4a03bc0f345b18bae18ba29cd02308161344227446d84d2167c0f543d984d23fda1eac4750c8204d2005c00b1ee60012066c06707b1002e06683d5001635a41fd81831ad6358c6b88452801703340058d5d01220f546b28005095e1494248911c88d30c7c1d2400b819a02441ea8d65001600140bc901f1ad2322c6b943d5801601bc2d281e7012203341f98d6b07e235a400283d51aba11b42fd8d610c3a252c249820f08d235ca236c0051ad214948238949092635cc34684699cca358a1eac1771b1d0e9e12a906e873b0e2c1d343378e5a0cda111c4670ee61dc480990610a7106d630e86111c61055e15182d081cb168c0f340df8446156a066c00b019a38f449f8063000a037c1fd90b701ca1d8c1eb83d50cc2440c2488e7881cb01bc2cc81e704aa041486a40df819a060c0028105019a24fc031800b01be39c4715858307ae1d8c84c80e504aa096c8378e7481cb35b40bb8de481bf0014082800b019a38f449f806307a214943c58e83091e024488e40cd800a24fc005806f020a03341fd859907f2079c85a825505ba037c32d901f1abe179c2c280e51ca238ac6f28e731ada107c30d87010ee2119a072c10500c614940728e231c72390c20f846881cb018c3458da9092235b4387815e81bf002c49f80cd07f60fe42cc8005020a018c1ce858501be394473c8e2b1ce6163420f861b221e0f5a06fc5850a4a037c7248e231c72390c857841f0c3611b43b140df8d161a147468e910ade18ac2d740cd800a041449f8063001601bc06f81b51c8238b40668e830b46407c0f390b51bce095416e80e50e0a0b6c0ab812d02fe36ba066c3f71ca60014082893f00c6163433f83d71d023a143b18775073a03348738e7d083e119a1cecd5f127d06d6005806f127e037c1fb8005020a018c1e8858307ae1d8c3ba839d036a187410784671c9238e4725841f0cf6390c72380cd08a50e76031858307ae1d8c84c81050b4642840f341b59fc2388a06fc005020a16c487485250b46407c0f3825501be3904716839d0369037e2c1868d01be))) (q (q (ReplayFast.packedGroup 6 0x1c0c021802d10de2b4c0fb8b1703ce16641088b2c90df21bc21285650f7f1efc3d5875b20c521c60f385990c5d21be57481f71746079c2cc821118211c0e19f8351049e21ec381833f06a2093c0ca8347032e478c8f491d710f221bc13681bd00560ee48ee83b9166221c460a4c3f84062bf2437d1d710f206540cb886f23ce30fc6348259176a094e0de8252987f21bc43c84eb032a13840cb8423187e113c12c83bb21fe2ea28f3c86f032a065c5988b3304b22c5c0de802b077247728ebd1e723ae2cc28f4c4eb09b211028f3c22b045e2e328f1c33f06a2093c27584d917ba479c58d4703867e0d4412784eb09b21c0c5ee8b1b23c6479e2208b79046221e42118bd0a3cb07c457051e3867e0d44127887aa3c313848eac3bb08a121ee0ca819710f51c0e8ea833f06a2093c38184eb09b211048f08b1703da07e458a805f165947860ca8197045e21e48ee842320562ea48efc1ed000921ee0e881bb0a8a00aa43cc195032e21e443d802aa3bb4774211841f164147765938425181547668ec81ed04062b728eccb7503ee2b6a82dd05b040a07e45ba51d5867e0d441278703032a065c5da91d5005606ec8ec51d5867e0d441278703176a47548ecc1ed17191c0e275819509b2065c0de802b077215142218703166247640e88b8ca3b30ee460a822b10f621c62108c3c8e07136427583b9088621c4116887b23b21c0c8edc20516591c0e26c84eb0772110c116887b23b215143818b3aa3b30ee42128423181521c62a283b910e208bc43d842503a22df2438c1d1162921be0ca819710e221bc01551d7845a2c528eac54503a1471e0d891c6839f0b2c0e745cd8b9a174c2ad45b98d4216e427651d3844209c28e8c3b9077a10ea8e7c54b0a7e195a11ec5ab07c60ff211bc23d065208da869c51921a611628e6c50f13e9472e47691c7835a256a6d7c4ff1b5e455a121c24305a140061ae8277238d0afe80082be84e714641f3845884df09cc1a2826ea31f0ddc8c751c981de17ec138479f89e639d43cf51c7843208e28e2c6cb237717e48dd4dc58cde37128e1c4bd211147060b3818a9edf1acc6f383151edd46fe1c98676a37b197424c51bb872a1b1a8dcc5f90cb6410a8dbc7830faa37b28dac5071fad46ce27e813d0c9a12cc23784850efe1bc48c951b1818a068a8d7c38f0d9e466a8d6c6d10a6946ae2f381d7071a09b28d4c5a303c9469e27a87528fc7086413c87e2a34b05148d1c4730269467e1b1828d233d468628c83e70bc9467e0e2823ca33b1bac348519b86de0c841d4519980ea078a8cbce6b08a5452e324846f2007452c3ec4dc582d20c0268fc5a9051a400c0e68655009a347c0cd8dc4a2db0c5c8b651958fb21ce48c9c363038a0c5c15f5191882602828c7c14d0341458628185c522c146361c68fc2a3170da427c864f0e361f7c8ab518989fe1aa2801c28d2005461e31f84769acf141c6b34e8984f63a228c2c65d23071f143d14d678d9e359a8b3c0a322cd460671b8f2322ff15e40e7517d83b20982841c505210545ee15b819ca2f3400415d51778bee1b8a8bad1570f7606728b9c5051bc545c62e2836b0c9610c43ec87db0e721cb48b6516f8856131c293516d851a071411a916b86660aea8b4c37322cf04dc0d05161a2c21aa28b2c5e90d61458e150830b0575458610c87d30fb61cc439686ed04c608d40f9861ea2bf13c425b8526a2bb0314805515b896e12128acc21904f608e28abc5c909fe1aaa8aac4ff0f3d454e1cf832d057945462fd80ef08a9453e25986490d25126623784b30931453628985328f9b1bc43e6514b8d7a121288fc413223d45260ef8d86a28f19a433685cf8baa173c2ad5145811604a28a1c3832047144481151418c8e1e8a89fc65d227b0e0c3594469871611a289dc21b01de09aa89cc7df1bd944de32590e68ed31edc31084c70ed21ee2312c5a90c4944d62f48e56a267143c6e55131898a149a897c379018606840a2814b010a41fc7f1477988de12cc32e84850ef21aca896c5f70c6144ae282852ea24302fc8905129843603bc302839504e1449e1898297073d449618c839ea24717a435a5121816600aa88fc0e90141447629a852f0a2e1b5288dc78d0d7a445620c8482a21f3fb4353510b8de21dfa882c2a12207193c7db51018b8643d61cf8fd90d5136ce6d98426a1e316a434a47198a0e1c62876c6cb0a6943a60aa81868e331c640d28047016e051401550e785423ede1b38fb6a1c3079480c85ff08a543562cf81e4a17f17e41ca826d00ea09c2857c0eb024d40561bc9014a14317ec136509b83e23a7283cc71b0efd412636f87cca047197435950158a0e36a27f1c0c31fc53fde3e987529fc70684127824902963f327f0c2491f9b15e40e94fb7857a1ce47d9c7d90d4d3ec62d482990c493e9e7e486a29f37053416a4f878da60eb27b9c3711bc13dbe32686929ec307641734f538542197c0ec82e70e7e1f9c6e54f4589a6415a790c4bd20ad3b462d486909d1b01d40154e898bd21eda73ec3e702ce12a273dc5150a6139e622f8e569c8b141c7224e758fba1dbc2934e719b9619243f287d520c939862eb80c7049d397e27d87529ca31f64724c6eb0b521a5a3dbc7b70d691da63b4842a9c8b1b448414e3fa0020af271dc7e50faa1d4a71cc2d91c270d2c1254e11868a) (ReplayFast.packedGroup 6 0x2b4c3eb8007021a13ac1a88195068e13640cb81f523b22b94815870d07de10f45748ad715ea108423e858504da2c0412c8a60926b1f5c08684eb032a13640cb810b03ee08348ec8b1717522e7c815870d07de10f45d18b53175a108423e812912691f5e3d7810d0fae2be24b6c20d17f524ce81585ec91fb23f4483890104f624ca483c277050a242a47ec8fd122e0a4448848718b3216ba3ebc1f717611ece04a90ca8f5f043410887ae821704640858b268f5f1f5c580810d0c261ebc5748ad30f662bc2437c4eb09c2113a3ebc007161618a43d78ae915a6169c08684eb09b22bc421e861d0842044c49c8401089a048a3d9d0eb0842044c87c47af821a06540cb902b0dd3081456d41c78b6a41ca086c10d038e2f64003868117ce1a1c3d7410d838e2f6458d8bd50dd204345e687b315c2010c5bc820903062f123d9c02d042607fc02e8bc5173639945f3817b16da0424032c0650f650436374802d038e2f6458d87d7021a2b823ebc3f117a904360ca81970416084c5bc8bc520561eb45e48bd121d6043483547b5839209223d7d0ad17c51eb602e805b00b22f345cd82ef16d91e960ca81970aae351a374c1c717b206540cb86e9005606ec0de870396f207cc5cd46e997a22c6c27584d907722f2421e858788422122220c62d0bb5073e0ca81970f69071e00381c70ada018603085ae838f13ac27080ad8b26165c22740618c5a2faa003c351067e093c381806117ba2c6c0038bc900a201145bc8ae1015a082c1fa8bd8815b0114570804f16ae2f540288b790462064c27084e70416081c0f88bd9178a2e6c73290b70b322f9c2538b6d216a124c4b78a4b027a0c74516400780c22c6c5ee87030aca10940e3823116f201345ab804315c200b483187590eba1bfc37e81090106001c05641c789b213ac1e0844300c22c6c5ee84250aca1c0c016833f06a2093c0e38043009a2b840e78bc504262f64831875d0dfa11041f78bcd17a20174086808288832d5c3748bd4839f11045ab82cb039e28aa220cb570f5a2f8a0e3c4d909d60f04221806116362f742128703005a0cfc1a8824f038e2b84029844115c22de41038bc4888310942b2817316da0164084906b20c5071e0c9896d0082066c5ab40fb82261084481406180c20cfc1a8824f0e0603ec60a81c715fa010c0208b6723ae13642758443166230f42108c68838f018419f8351049e1c0c00a8017038e084462d41c784062e342b984eb06a20d1c0fb820d176a2ffc2cc81e70b0e156c2dd83d9208103ee0288045187e2e32057c09501f602ba030c33f06a2093c38181c700c21e9411784eb09b21f5c2208af10846044c3d747d78f4a08bc0c9804500821f5c5ae810f0336022c46b47d789b213ac02284430082010c117842518d22d445af861b148a07b45a9859f22111e9627584d915a6011402180410886475c58a8205165a47741fd8b1116422ca4374c47d147d018603081c70fae08445968593165a1c0c00a8017067e0d44127834703ee080c1068b17162a1e940f385730dd11f5e0fb83d9162d17b61018b8880c313ac26c844100c2042c1178081067e0d4412785ed0f5f04a448145ed8846084461c4061840601820e7c19312da04f451f406180c202048ec822f0e060cfc1a8824f09d6065426c8197205601342b98443041a17b40e781f717462d4c5de84250f5b120451f45ed83ee2e7a030c20d038e164c085822f0e06005400b833f06a2093c1a383d903ce17b42b980610dd3154482045ed87b2020419f8351049e13ac26c844102460014211890280c30f6400b8195032e40ac2b990730b0e2d145f7842500c1161e1a684e71cca17b20e3c703002a005c19f8351049e13ac270834709b20d3427387d710de09b40e38203042208343d28587171e317c3748c008f4b0d342738b15165a2c7c374c5730b323994374458789b213ac3818351068e21bc0e382030422161c2218271067e093c08591dd045e03bc48146e98ab617b60e786448b0f014458a8b8907d62dfc3d88004838f13842758703038e161c1e08871040a2be41f5844e8b0f071c569822f067e0d44127834710de09c427584d908862ba421280ef10f2240a0e3c351068e21bc13880ef0e06010c8eb84d909d60114221833f06a2093c1a3886f04da288c0c984e109ce071c4388b21040a08046088bef1c7a42dc1fd8c2116de3034253849312de29040538906838f0d441a3886f0e06010c8eb84d909d60114221804104da0954016833f049e071c58a84251206044c00241c78c1e08048ee85650b66064c4b685cb0f4a1eac3d687af0eb61ba42f683cb038e16042c3813d216a2d6c1788b6a944713ac0c984d916662c0411780450082110c60c8b69084a2ee243ccad302262bc2438c87100a2011456d487195d2010c5be486f90de21c443c8adb23b208440f38599171121e6438886f23b2080c10281e70b322be2438c86f10e22c5410281ed165a40f458b487189b213ac381804508860cfc1a8824f10de21e48eb80450c1e43fc5be84251446291412c887116e943fe022820503da43fc2128c11207a2e8a87fca2304fe022c4814879971e08140f6887898d3064c5dc486f8e060cfc1a8824f09d606540c984d9032e40ac026844310de30645998b69084a08bc5dcc19b12d921e65dc903d18bd21be0cb81952056)) (q (ReplayFast.packedGroup 6 0x216c01541cf8e06177c0de81950326065c048808f039e00ac85a831f0fee1d9642181ab103d00ee0c991c70075177e2ef83f30e06177c1dd81830f5e1ecc0ca84e109b2065c297808f0056215c29287648bbf1c0c0ca81970bbe21e481586fe90f3060c2ef83fc8f671ecc5c3486f823a00b2057c245015d1fee29289fa8ecb1d9400247b3989a07cc5d64765975207cc61c470389d6138482f46ffa0b61c0c5ec463b86a20cfc0c9819701a6035c024824a800f13ac27086ff08a21d941f6863b09b213ac21d800716621ecc3b2c76515f91ece1a8833f0326065c01f824b01b11d9631d8b8d04062f7237fcbdd0c762e340038b3106a20cfc12586ff023a30fa37fc4eb032613640cb80d701a2012c21d463b800e2cc4275819509b2065c024863b176a1bfc815843b208a2f743d9811d0ec91ece0038b31032e012427581950dfe06ec8f0802a8dff1bfc27584e108a22f740358afd0c7607dc5da476583ee2bf237fc07115fa1ecc31dc4eb09c218ec0038b31009206ec275819509c2065c01583bb08a2001c5988197009213ac0ca81bb00560eec27083d9089d001e0518007169a1fec37f876515f920962cb85ae8287192c0a147fb976a01d401646ff800e2d3405186fe8f5f06540cb87ae800f13ac05187fb15fa138406e845100e2001a3fdc0dd09d6028c27087b3204a00b23ebc04f02a51ece5da876583ee2f7237fc06b000d042e0f980048077064c08581930075161e281836d0d51043603e8942821723540d788f4821304245cd8211176104260fb81ff17b103ee016800f01f62b5403a810b067e0d44086824f02122b82086c10b005a03ec56a80770bbd042e01680fb15aa01d456e8ae103f22be2084c05f23b103ee016810915da2b8403e8add04ae0d1c06e835104d603ea084c3d101ba35ba07dc0dd00ae047c4734057805a015c58d810901f22b840358b4080af0454087810315a601ac587403ba39624c2016c007005a00ec02b85851871015e02b85870076043407d820f17ea39941d78c450cf6310207dc03b01f6043201dc03b0ff6161c016859f03ce095408687d70226179c02b81bd104a075c37f8c070216160c03187b28dff065c0ca8587037a1bfc015810d005a0f643eb811309d6136402b8825087a108409288068dff04343fd861d000e161c02b81bd104a00b42c287d702261d94437403b821a1fec003858700ae06f4412802d0b0a0f643eb8195032e0eec0158043008221bc87587590dfe081459e803b16a121be02188788ff7001c2c384eb09b2015c0de8825087a00b42c283d9021a1f5c1a88195067e065c60884211ade0eec0158043008209245c48b63045631a23ebc02d000e1f5c0868587005a0f6402b81bd09d6065427081970ff6010c8ea802a8ff7081458a402d91ae015c2c381bd021a06540cb802d187221bc1dd802b008603ee1028004805b015c2c381bd09d606542708197005a010c3fd402d821a015c2c388d7005a13ac26c81bd104a10f41a8833f068e0924437894304e2237443c80ef01f521e6608820516f91fee01586e58776113a016c229015e00b443c40af808621ea016c1bd104a1b940ca8197015e1fec1dd802b005a2374089822b08422e2473f911691bb476c58a48d789d6015c27083f3089d21e6593822b00091b963728b208ff713ac27084d909ce2c941158b808b0f161c086905b0ff6043402b858720b60fcc4374825832a065c1dc804500551fee003833f06a2161c1248057214e0fe482746e584562df22c3c6e5032e065481584eb09b210f402b810d000e161c58b8197032a06ec021802b077613ac270844f03f21f5e2c28b2c8b0f065c0ca81bb008600ac81585790b0e2e8c02181930fae0ebc60e81d305922d740cd882503f211fc60883fb18191f5e0fa8bee8f5f06ec021802a8dcb2ea45938057021a06540c9819703f207b40fa8c39000a2fd40dd902b00861c341d7802b18162d7c620848103362092057c3d110dd015e08687af00ae02bc2ef8006821730640858b468bbf13ac2708585089d042e1ec8ba2815f2be40ca819704062e24815840080af1ebc0868195032e21e457c8933021a1ebc43c8c3900ae317c30a8af902162cb40cb819507761f5c0de802b005a304421080af145a2dc2057c2ef12d9015e08687af10f22be40858c39165a065c0ca83bb0fae06f401584eb0326136402b843d182210841018b89009a2d8c1ec81230336237202bc0070b6a1ebc43c8b2d032e06541dd87d7037a00ac0868351067e15dc8158249171206dc11580570bbe18a46334057809e2d8c57c810b165a00b40c98417089a048c5a4890511ae1fec02b8095015e04e43724879800e1614003856d032e06541dd87d7037a00ac01685a5021a13ac1a8834709b20fac21e893505de250c1f78e6504e2198443c810b126e16bc3168c48926f24dc60c8c0d18422dbc30a8493129618b4612493789c2139c25383470d92288c5948c57084224da511c34709c21b245118b3718e62dcc2108615145b01642338d570105288e49b842116662c4c30a8493129618b459d4937926e197449e487989c2139c25384eb09b210f45698af115d22b6443c8af5160e10842498936926b04340038935144618b41068c0494471f5c2d290cd000d24d6003856d0fae16942d7862d16151f5e49a8add15e2) (ReplayFast.packedGroup 6 0xa0c13c8a3a84bb0e147e3873d04ba05727bec38f1ef93f961c786cd23352bb620f8a2c94470dac5118f3b15d93f761c28389153d2e5e0ec8b969fb7082474e4f9b87122862642cc9b190a08246514f7d8d9a2eb27abc72d0465316e2c98c5a8ed3117c14383890bd21da2746d095001e4202744c29505322aba6e2cdc51c5a426c65a4dc59b8a07fc1058e0c9cff43547534e718c0642d41354e6f82ca4522162c34b058a092a709c29504fe29726ecc24503512f761c28bdc858332fc75381f11c6d09061ba82c10481371664381f3193136de28e86c70d8a17f45834c398b2a30e43394da9841a08440fb8eac993b07d464e4d978b9e2d742ad4d7b881631326abc65d1531351e30287d10b462d4266dccab197e07e466d4c7385460bf2638c45f085509061208356815f02bc124415186ea054406481a095cf31bc573820f15f531be5718bc704262f6a634c6631dcd319e205845898bf41542d78c5b8b2a1b2206dc0db212a093a62bc1d906223a4a626c3dd0a32113a624c65105b12fee5fd8caa96a714645a94c458b4601d40f34c418e3644e25eac5e717a930fe1c49022987b165433b8c398a8616ba614ceb51956081c7104c2586ea07240a882d09843072c3d94b9786222e5a361d0d523521b0a60ec06f01c93066138826b0b3e305603790b4982315ac01e8c6e94c7298c0ec8a96981b17dc3194c0b8a320e4c3378be697ff43545ff4c0780f2434a602c5090f9d30068d4901903c601e42544bffa03246642294bfb992e07cc66d4bf58cbe1ac2537ca6f15392fbe1b086a697d719bc3644be78bee1b225f1c4c90d652f7632f916484bb09743584bd98bae09325a9cb5309490986194826097ab196c3644411882217f42dd4bd187ba0ffa5d6c5f7175929be0ec8a6e979b14742fb85ec979301ac0398186978b0f742294b498bf22d225dec1c116b519861a1866097731a8410f8356976b171410c82349763012406a4b898e7a1cc40ec830d17112eb628e86c684bb0ccc12e82e6975303cc7374ba3832a0a947ee4b9f897e062a5cdc1c9029e0b5a5cbcd7b23323a4a5c7c1c305a12e368cc90e097133d841998260970f07248404b81a12a003c8494b7f8ca20b4a5bec07903cd2dd632882d496e705240a8802a9693064c28e840b0a122d242274b718afa19425b7c5ad0c5d2db61c089be96d70fc42284b69861e278206fc34b067a0d4406f4b6786960cf41694b63828e00aa322c2a70c892d7e16982d5009a0742521c5c51485263627f850313192d7620885ba96b70a940154b57839e0b62583c66d160d2d4e271844e96a309b459d8270969b168433b4b498d3a410c27685a10c7e127c33b4b478096101a59bc1a5166e069a06fcff501be0d5a5a2c37f13c12d06141828f14492cf6024805e967701d485a4b37808e0352599c5f70a3a0e4c8a386c896630a9c1ab4b2d8a8614fc33b4b2986ae3fd410f855a8dcb0ef43724b0f86ea2c3a085cec302163df2593c04b079d2c9631f855a964314743604b1f80de078a58dc21b06ea015c7f28248962f0ccc1314b15813a089a589c29b051e2942588cf1b1b6e3a9a587c24b16170b041ab4b078cd2156a576c5c915d9103610f840c96030de4067824e95fb1cb48004af98b86117c7e48af58b864622578ccdf03a2010c2034aed815208e22f9c5ef0be6156a574c37703492b9628c845495c30f7425445f18be217d42ad4add87123a2256dc8dd225d2b66278915a95af143c7384ad58712448a43cc50d10f1241e141890695a70e4c6e24a61862e45c2330c3771f3501f603e866092670e1c4994a4b8a0a1f3a01dc51f007528b601e8c7094470dac8ab496d86f236a24a5c3611fb5250e7ab867b0d061a047a4479183261e422dac57b0b6924de0288d96926b45ac11949338a223762482c51707261b1238cc3790e312376061918e91af1b747ea452d8a0a14b243dc28520d121e62588fe690df09b413880971d191ece1ba8e1305a51eb61b08dee8bdb17b422a46e98a12069a2f6d09500ee113a2dac04f079d02560ca819701290f862ba90c48213404c82940ff80e605ba07dc0c70bb502be2eb80d2815b007c83d40958376012401540618aee012c21b83ce80af001c017c06100ae042404a81cf005a01f40308057012a073c016810900ea00ba04ac09517b2082c5bc4095842217b2017c05709d61384017845880af018405780fb15c22be40e786e8805f16d4030834d09ce042405680570422080c6148b491712017407f8579039e00b4596801f001e00bc04a907303a60b2c32290d104aa038c84c86f70105015e03080ad179a2f643d6820b0b062de41eb81cf0ece015c58d86fd005e020a056c0ad042608445e240ad92da2f62030c4eb09c202b43d98061039e00b4007805f0ada02bc2d785d71ac60f841ff47b389d613842c283ef089d073e02481ce80c302bc381859900c21d945854061815e1c0c0308599172e1d962b690c680c316642b6820300c11c0e8ec8b9b23ca2de237dc6fb0b5d1bfe0b481888bbf0c3447540af8e0602ba0e7c579048a0742057c02d007e02bc1a381cf067e0e940ca81970eca00ac0de86ff07f6177a3b2c347039e0cfc1d284eb09c20eec3b287b30fed1d960c987648f6721bc22847af9086207c0d7885a8bbf065427084d9032e0244297803b10ae)))) (q (q (q (ReplayFast.packedGroup 6 0x239a31ccd1d046238aa2a8cfd506ee064c2fb851d0d3a3fd436485510c712ec60a6918f213a061a2a8c0ef01da03a4372855116e62ba426a8b4c969312dc47846398a3a17dc7ea83770d3a064c7fa86c9204a2d2407980f10c712cde4d1828b11d918e61bb8b3709aa2d3437282a70c722dcc16c8bb1034140961bb85f7204a463a2a8c3770326154458a8b30a40f0c444ec5181909220b48aa8866a2c3455447c513b8fc6268a5a6cc4d169a113a7b0c3851ec12af627a84f309e22af281cc4b513d93f561c985f70a3a3f543644ff7818604a27eac2a306ee053418e8dae9f9f07446244fcd84fa0a244ce4e8989c611626d7c2d50c722c425bac27d172d2c468158b74953f17241b58dae920309fc13a890094e3403443c4a6f8036003c0a9475187061d4481146578aae151432b4a63870628620ebc9d103ae0e3c86d8fce84c709d41314769838a26aa363c24f009a3f320ebc1d713a1098e10c826283af29bc3618a150ed22a7c36381d71ee629c414085a91621075e0eb81d914e20e3489d4769942a29bc5318f7313c226fc14085e90ed1298e5318a1494df29bc4e84db78bd20da48b04d9399be45fc32a843e96af0c7c1d64a6f942a35b41b88a63935607141468e372302337c8bf8655087e290a363d20d14a91b0e07c88f485ef41542c98d9281f348447fb837720721fb4268814d231e1e2c42d8a151d12064c07c8fd51b6e481c17b83430d863a9c5378a630b863c8c1f08b568d87434486a86c085ef1b1c36185e71d4e0bdc5378a6303b239e41b08a5ca40f03e47fb819324220ddc81c885b029a36dc7ea8e891ea6483c18c8ea7240e2a4a6dbc69d07260a8c18e8ff5205636da908d0391d122b1a907d0391d123ba2900c3191dd147f632a8d9b034140e607c838f202e3fda563c5e115163cb254ec57d0ca52a2e5458ac715192a2e3258a8a926f40e417a40ada3f202b42ad41d5926e07542bc843a81ff47fc07f4a978192052c0d042f795262a748fe8a9682630bdc0984ff79fee1c4263ec2c318fa043c6584ff79fee03e41c790daa3ff008400d80f4964b3fac59284ec815b02b401280f4a3c711341fe413182620aba7fbcff70e210abe32082ae9fef03e41c7919b13a23f3e50b920f135503e607c8a189b730d9427e8db8962f07641888b171ec13d4e0f18b1f00f2061273fc18f12c51da679481d91cfd13262648ff681f3285c50a80f90ed21c447de8f5306c20a6c90489fa9ea703e44f74b13862e29f23b4c0f9142a1c445898769070626ac2e28f5313561e2c90089d09eab14240a591fe8ed32c4c51d85c50ed23d4e2a08f228ed32c4c51d85c50e221e2c53e81c523011c464f781ab12c50ca67ec906881f3285c7aa8f531ee6285418f871123c63ef44df89fb0bd20a1c22f84ff0b861da473c862101f20ca47e751e3860a26fc4f0832113a2478c4b14de79bce1a527aacf53142a0dc41d4838b1ee626fc4f0831103b23d5486a8eb49ea728541d68321142e3d4c4d5520f94c2285211bcf3b046d3d4e53089d099a70c241c48f52856b0d0c66942b3831e0acc15a819ca41b2984568520b86ce48262d48af8a40f076452e520583fe3a9a8f1d1e309921f4a560c5c51581097e12f8ea6a4070d6c15e52018b8a252a8ffc0cb034547f61b08e789603397c526407f87ce01fa567c3610d5113261b3815b9f8e056c2648dca885f168421746938cb61a4a560c64b08612afe2eb8b008d570d9c3554a4394862b0452985c7159d290e55f85c314852afe55f8a50a3f715e42ed51f98046007407a51f78cc612cc3494ac78c9a2b1a545c649151547d628e855b160e17fc36446438c8611cc15751f385420aea156c4d121b9097634f82ad06ad057e010801301a5056e150825c8013057c004815aa3e30f7420247bb8f76397a38ac13d0e2947be01f80d2a3db170c3b451eb85520c0286dc3710755097634d865f04b93f767e390229acb1f948114beb87262faa19bc13d0c9a0af215cc5970ab50ad615c82b5066e08ca52cc04721b63592159c36305651c5e31c91cf0ce51c467ee8a59070e29c2159c7110e2e05743968333056608ca174c3870cca0ba449951e984363fcc12591e7809247962b981d2a3c73fbc4e851e18fa63fba7aac5e91ea947767f791db9ff6408a8ecc6ed1fe1475e2cc8b3aa207140c09e9102a3ab086c6a386051ffd25268d490d50d91014602889488e6f1cdc15d4a77a3aa29dc1898a92a3ab0c241868a7c8e2b1c5415e4705849e092c0248704a397011c16c51978092011c1684d579596355c54f4acb8cbe198c56551898cbe37a28b8c35d0471459600c800f01a9456e012801701a1455e1bb9146a293431402182d0a28f0534669918e8df715bc37d51398a9616ba55fc5c9157d44be2b9856f05ad2c4e5898a3b05262aba891d19704dd445e2a885490ced44262d18676a1ff08848c850e1837e06f413650939752424a869cf3b0861432e28d86c8a18b0b4481581d0a14f3cec11d509b8ada16bc84cc5490bb9424e13791d303be00aa598c69f166141ee023804905ad39c67388270a04b147481285ed09aa104c59b505f8c723ff4328505b8f0e125a827cffb187d334e8158cd305a1410e3ea8deea0831f4c6f7502b85a215f416a50258a3a17dc20585eca0030dac11c8fe79e761aaa5a0cb4114ba) (ReplayFast.packedGroup 6 0x4b25b7cb6f19692d7e0b48c72932f458447245b1996207ec74c45698aea15a42f1444b8ade15cc16944478cbe277206dc447132e112c06d84010c5e16c488c40db971a112c1ba8997088e422c3168b5f1f860d141d0838d049e036c04b80d300e6102c21d83f503152e5e25a84b714052e36123851f0dad0b161ba82c4916f13cc27888b68897111c123851f0896100466f86d71abe0c847e1838d23323212225c99716be3644223908b048e18b42d687cf079e0ffc16190dd1abe12bc2254b75a18a0614152816e96bf111c8458fd6932f147c1238011231a1b5a225c8fb0a1e23bc4cb88e50f3e23e2223c44b088e03745af836f06422dd431684691f860e342f68b8d058731f41618111023631ea5c6ce6b16de2e5a5bac3dd00ee18bc1f7832106de11a423b4b6f9b522dbc0fc820f19352dbe6d48ca303ea33125afcb5f21b92d8e5948b6e96bf01dc123851f06ee05340d086d71f860e3484a4b5d86ee2ef416a82d303762dca594cb29194207b46464b29840607dc70b4b0f8a1210ea4cbd20f11e223ac47d88ef11f2172456b47b3814e254a2f5d117165a178a2e9d19701b10306060802a8b17151c2aa85e2825b0a940964551a07206bc25a896089d713d427b84f3131d138e4728289166d127e03a84e2887313d4279893a8023004400780f4886b0dd459442478a3a17dc1238d05243e102c22783dd00fa03b42e980910252030406381d1086a10e423b83ef190911de0c6818b028e05ba21cc4350bee487c12385d30d5a1b342a880f70a3a102c2278d0507ba01f40488129018e030407480ed22a21b9434e84770b7a18b421c843700ae127c20387a70d9206041a183391b863f3c23a802a88ef182431783ef07d613ac81c8fcd08ed13ae2c58fcd09d510d62fb921f048e174c30486ad0d9a154407b851d0816113c68283dd00fa024409480c70182074407480ed22a21b9434e82a307261b2439d831d0bd631cc0b08b5f00560b5c19f81750f4e10e421a87b3207225c60d7881a8f67162c7e6887704ea221a3d2c4f509ee13c44cb4247a43e091c322c091024d18fe0238b6289c714745c680e507261b2223bc1af08ee0e044aa4477835e25c45a6895f12ce25644b0839f0c9241248fb434d93d206bc4ae4247848e16f402b862d0d9a154490f80ef0a3e142c2fb851d0d3a024409481cf1dda10042038447021a0f743d384af0bd61b241c984eb035e255413e8dc4868f0dd471c425d9c9e113a123d21f0bee18bc366855101de037428f850b0a3a1b942d585ad048e113c7dc84e3068e12bc1fd8129014609743648339068a0e4c25f834d049611dc275434d8376156c32282cb069a13ae5a689ed13b2198c31f434d835e25545ba895884bb487c2fb862f0d9a15442d585ad0a3e142c123834707f604a405184af0a3a113c2758fb901de03b407486e50d3a196c35d873b069a12fc33b825d0f660c149108b0f08ee18fe4f989eb2436256a23bcabd1f9a06bc4a9895f12ba255490a896684bb156402480d900560dd411f825c869b2c1c0dd831d0f650d1e0488d96848f17dc31785ad0b5603a4076851d0dca1a7422383dd07e604a431f824706720cf419f83750d922d74592801501b1091e223851d0d3a0d343648343068a0d1c12587a701b2004c0238477048e0b621a6c73b0f660c7424f8677069a472c3d2449f8f4e168424f91129ddb15dc593424386ea090a3d9d07b0f6603626cbc129164e0ffa5a6c319240d18fe2d685ab0bee1a740dd8095009200ac3d3805f08ea08fc6cb45eb8bee147435d863f169a11dc18e816118e5014e0a780528b173c2c7848e9b1dda32cc2d9858b006a016c2f5808292e30d7c1ae836112e1488619e834b03020c7439282d8a43f154436690dca43b02a4052895c96172c1c36442c7858e2c2a6f5c69d054637aa720cb2d0e75323e0c382c903153216647921d1c8207cc1058c84a43b323c10981fd1909390664481ff1c1d323e6478e4103de081c6424e419d5a07c46624c8f9c8238640fd8c8e996b32d47498e9d0426326265ad21d196a07f4656521d83fe07ec7704b6f9d3632cc0f88e2a8ba7174c5b7520d854a483290dc6492305127e24f87a6a41b051c09a50dda38e23b40d788d496b713d45f74901a41a2402488c37703261fb67fa8b5b06ad154628e85f70aa20ddc86e87ec92032404510828b122148662a5853f0ca1485e0dd8b7f83822dfa813c377242d3f5626a8bcc8aa315447ea902506ee154481392178fda13545e6918ea3ab16b41e7502782a20ddc2fb851d018603b407486e5034205245b9907f03760922812c39523a9370625b8a089763370414a8bb09b83239c13e88ec976309fc4db4b9791ce2e5c4754a3993722e5c4ed45519faa0ddc36685f70a3a15441a18395204a28e4374c0c50dd12dfe2ac854716fd28e637280e901da03dc1bb8199056205348c787ed213a02f426984d5089e40648a38dc3005604d40bd8163176214946e08fcd096a28e26e0cdc11962409c74c4bb1976248467e692109b8706ec2ac854718912ec61bb87ed09aa463c84e814d03320ac45d88dc31d3632cc813c05b00623134041816f0dea04ac813521584321924909c5c9200128e652d8275147148464db8275134540962a883952049483e472845d13494836906899d05062392906c277051e)) (q (ReplayFast.packedGroup 6 0x18c2b985930ab6005c02f81d301c6415400b83530682135c304862b049e115c20f8bed00062d3c1ec921f04462c3222bc01709ae2f7c61183d9176e07dc57f8223823a3f5c84040e38d42189c2ed40639afa0f445a18bf117b60f645d981f703ea2bec9158bfc80071594031810708ce088c3b987710006115c80990610e02400c071853b04ea172a5a1cd7d07a213a426f845107a20f645a18b9d0422083c56f922b17412d0e1e881ff03f207f4571922b178d2cfe5a58b3f1685305e27484df245111b635091fa80df486c1e886a100de304c2b9846d244a305a236c46d1afb0f44659446d984616f40378c130ae61a841a9869f068206ec2c9855b002e0744127806f182615cc0dd869f0d42164c2ad801703a607441ec8ba524360d4c26b8bcb03ee2bac08e8fd708d9308e1e88bf189d235f2037cbcb041e08440fc8bf115d62e940378e65184548ae0c183fca4530f642284c23983e308a913c593196541ce8398cb2a44b176c3138cb298071a1c3468c02a447123c5e04c8b84222e72026c04d191522a633d88a918a948860f382fea43f2f0c0fb8beca43713a426b843d039e10ea907c2b907da304a903c2b9037615fc6ec91cb976607dc5ed4c1f8d0619ec5f88a9d183d182e2d9860b0b9545b633d8b04a2c32b7c0fc8ae2a27b2f5c0fc8bae857306ec2b982b89bb31a8434f83bb1bb144662c683d696e31a7c5b851138d3e1a742d1867089371a7c34e85a1093619c2607cc1f0d0e303a54ec69f05962a7215cc6a10d3e0eec15c50ff8d4213a41aa84df09ae308c60490e3877610ba454c69f0ca1228e454865d11454246623868317ed412686e871111e9341e29790908ac71a8434f81bb077215fc2ad43c58ac611ec20f83c4967f07e459f494f845a341a49cd049129e172449c50498b8e171449d503d86e60682801c41f0aca0f5c000906296170e4458543cb8ad60f2a614cc2903f607bc64b47bf83de3a9a01cc42500721efa7f1c0f912993e767fd913c9b2f06b44b24cc79b2e3ed2391c7231922331c0f78ca48e471c8c10381fb1c351c8e72181f11d5d0f2e39183ca9ec701bc0f34d979f3a11ec7b143a986de365c1d44fcf8a06149c80787a29f7316a418886969edf0c84785cfc3075a0e3c3694eed8f8a2fba20dc4b70c9213fc34c846f0a1a457c3cb87990ef61f5424186a70d460cac20d878c9db70dc42344e3985220e7a70bc1c50009370e18a87509b53397c3279002998301d481e42418326090426b8da8931b13d44c6435181e243fa19fc35100ae16f419f824e90df4384437493586c624d23bcc5110ef132d61b1916c99630de47f14c2187063dba5c3c3b9077610025bac56f184128e61c4883084bb146412e497186d61a9a174c4f509ee209a06dc2470a3e370c1748b8701b518fe4ac893312d117564ec893313e907264b8883e81b7049c06d40538392014a2a5c019001e0362174c2470a3e0ba436b4479896e257a096c147025911de65881f11d31111e42181af103d10de4b4835d0ea10ba606d836f064204a46af8127012e03b4174818d08ee485c63e863e85d30dbc06d812906420e941a19197024e03b41a280971abe0ba47309217097e111c316843708022dd41dd863e888f102c31783f507de422c21d42e986de036c0948321074a0d0c8cb82e9029a237486242e986de036c0948321074a0d0c8cb812701da03741be80971abe463412380d9242e0ba412285d51b2e0b4432885570c7d0ba62a581eb088e485c257862f07ea12fc1744447a42e191c16a863f109e192443342e99c9e13ac05182e902aa061409b863f10da213c3bc885485d319d42758e170a4e28e417489ff088e330401b444793ca198c50842e98cea1a6417487d30fba3f1c3778cb5031e0db40ce8c9d1c72107c20c80370f1a11e42238a0a85d31e8c353896112b225a4193831105d1330620f8c9d993a3aa40fb8cc0993b083464e4a39962228e420f8e899d3e3b8c0fd8cb6962332bc74a81fb1db5152e90b854b0a9a18fc5884e4f8a1e14345094e399402408c4fc4e178f2e1e647e387d5196a1e8c50f9023142132d64b0902312d1036e123851f01b61b5a1dfc50f11f5036e19080db0bf618ac6af90d516dd036e123851f1b86091c28f86d7077e036c6468453021a2dba1dfc3bf01b60fbc31584528827146425243bf996a06340a3814f0316036c1238e17082617ec71c836f08d2485c7278e890a32059c1df90e308a13a260c5847700f22dba727d01916dd104e65a818d028e053c0c580db08a60eec03d84131c7332d40c6814d21b9385e65a818d029a051c0a7818b01b618ac22983bb00f64374209c36f08d2485c209847689b7136c7444dd98b4a156a572ca1109622822209c02b08262b922ddd01f0945089611285ba9b870c8436b4da986ea0b246ec4d9786860ce41694cc58042004c06a4b8d83da080c64f4b878c560f645b74b3783762cda236c37504962e1c12740db996a036c3158b8d1abe11b45b74cb586422e32637cdc5058e2f6c57181ff17392b9e5738c6e9967137c274844e994307843384c8d86de41f263ec5190dc92e6e5948c7c95cf2b9c106821117f90efe1df85570a9a19cc2514b7396e60692162c37503922e6c16282d0966f06fc12544e3966e0a542714c7d9dbe32cc1038e2a98f715e42f1412d88e6) (ReplayFast.packedGroup 6 0x3b72031cf3d04023bea026c75715d900e601e83c88007013401c8c370006158c028806f17ee0b2c62186870cfa018a037c6850d1a018e623859518750136026803900dd01361fa80028073018c001857f07721a8434f83ed20e6000c03183ed1966000c03183f7037244f4001857f037200e412082b9059e0134601403989be000c2bf806307da0fdc27285630b36128c6b181b90072337c1dc869f0376088c1d781fd0be6083a120c0030afe06e434f847f0ca209020fecbc703fa2e7215ccb5903f22d52120cbe503f22efa111c68718da2f942eb820f8c3a2b140fc9223174d06e603180390006158c028857f19be0ee426f834909ca06e41fc83f718ba30ac62781cf165e083c1d7804d0482318c5b28d6308fe175c11182b90b363194251848f0336264a15ccbb317b60d4c1a4826d18c2185412c8a6684471a8434f9072841f018c00183f917b606e42bf83b90d421a7c5fe81f520e62eca0dcc0030782483a031c0030372083c03192070006158c6158599179e07dc5d34063841e06e422b800300a2083c0dd857f1bb2169c031420f8006014410782cb03722bbc58282b904462bea107c1b9000615fc0dd820f15de0ae4217420f8372000c29d9207179e08345f941b987a21a8400183b90d3e15fc83980390006158c107835503722f7c5ed81cf0b262c743d88be08373000c2b1820f06aa119c2c981b888cf00e40fb8bb71776073c3d88b1886ab0f449138afa841f45842d3800300c6014201cc0030ac615fc27484df037600e4107835515f62b8c217844f0b3e119a217cae315f6376423343558006337c2de83530682093c21783550006158c27484df08a2180c035870e885f32cc1aac3ed0005083e00185630572489a071c4df09ae341a01cc0390102000c2b180e3240e489c20240e38b4e00e404080030ac60f7c20240398006158c01c859f07ea014403180030ac600e42cf83f52395018e040835306aa0d24573821118dd00e600183e91965000e0dd8003041e37642ae80e3057200e4031842f18262f6c01a841f20c6046430d90f8885f06ec001820f1bb215f473582b9007202041088be515ce0bc45f4420f8072000c15c91cb03fe322a0dcc1f71765038e0718003057200e40dd8bdb17be07fc2bc8dd91739038e00182b9077600e490d869f037608440fb8c5d176611b407185a50b9d000e01c80030372115c61541b98072000c604803500c6486c0dd8573085e30b42b2841f20c61d643d481b90452083c617849b0c124152107c60d170906e60018c0900c610bc616841f007200d42b290630eaa15cc1d886a10d3e06ec6c7805f002e156c2cc81b9174e30c40fd82cb17e500e6031921b000606ec01c857305723024107842f185a107c659849b8d421a7c2c9855b117618ac61a442f80060ae490d846d0c5a30d2107c00300720ae45e780632436182430d846d185900e601c800318562f3c1078c171965083e0fc8ba6807306ec01c820f085e2bfc2bc8dd922c1119e0fc8ade885f0fc41dd921b0d3e06ec5b8842f0d0e1a046368c7508da038c2d085ce885f0eec35084e906aa137c26b81bb18a231542bc867b085e3162107c0390776018c90d86a106a61a7c1a481bb18ba304c57d81cf0af22cbc6ec855b17b610845d9859d0226318413682590122244a01cc3bb00c6486c350869f037600e4233820f1826318420f859d0ab615f463183f1189e11ec62784df09ae14bc2928ab8841f083c60d83f103761a7c35083bb0b3a156c2be8c0e841f0fc424d8063083e083c0dd8dd90afa3154031921b09be135c29787fa841f126c031841f0c2e16f490d820f0c5e16cc629420f8abe120423d8b6102fa083a2afc10d0bf62aea107cbd7041e2fe224dc3bb0d421a7c0dd849b0b3a156c2be855f177e0fc43438bae8abf07e45f2868707e22f5a24dcbbb03f22f82233c03907761a8434f81bb15f62c0c2ce855b0afa2c14111c67b0d0e2c2424d8af6807300e4571806300722bac20f8afb0c1a179c2de921b06a60d24233862f14ca1d6c1368ae700ee399454e916d161100e6031860d0bce16f41dd921b0682135c0dd804300e216042af85cb0c5e182c20f803907e21d6c3808223165615f43438b348eb7179c1a9834904e20434532825b167d182e038860d0bce0eec1a983410692135c305870104e204340fc8ba48e03047404b9081005605140d2460b8b7a0d4c1a0824f1646108c1178a448b97018c90d85cb0afa18342f385bd179618bc5f2841f07e216cc5eb45cb87761a8434f81bb07be156a111c0030376088c02181d10452137c1dd81bb09ae1a842748355085e157c031841f0c161eac3ad90eb16721a041f888a88b03018c30685bd1826107c5ed8c130bce486c31783f1189e16042be8c630b6711ec55d4581a436179c1a481bb1bb22bc45d98fff04b229920dcc5810b2616542cc8c2f18662e9c2d98637037214f229dc5a715cd119e12a8259021a2b7a22bc211179d088e60f90fe80c7000c61382b91876018c0018c27057230ec1dd86a109d20d5426f84d7037615f42178a9d2121038e3508c7a80c7310c33d8687188e126c61b40038006018c037cc3b00de310c5e98211041e07e45798bf7175638f4828406f97a608441078af3075e2fda031c3d11966000c2b990550c56312a001c06f24361a8434f81bb1afa))) (q (q (ReplayFast.packedGroup 6 0x195c0e986e50f6e15342ab8673002e15140e9801f03ce1fdc3dd846d1e591fde2368ed68f77095c0f68885111e197c74847b79b0635e40f68d748dcb07443db860306e20eac1a280170a8a074c1248b570572019c1de811d189a1b923dbc1d11ee6154c2a685450aae02b4217885b057207441b88545002e35b41d683ab06420d1432b81d3049616f423687b71b42040c796475b8186092229dc53b226514e618d875e84032fec0f8820b1d9d03d680280f5040208140f68eac81eb03d40f78fda88ef44cc816915e886721b4427850f22bd0ee63a984b51ce90d66077826e85d30a346e242d99cea06e20e8c5450776005c2ab83b908ee14e48ae809107fe100425784bf0b4e10cc15c865103a20ba41b7844705b10ba6217885b05d21b94234835910ce11b435387d90dd61a5c18b88368dcb15342ab8671003e42d424e85450aae194423686e50c1510ce219853980ce0ee423b83bb0eb6456c29c475b885e216c23b850906e63f5c3ad81a48f6f206440a880b15ae200a3adc84f026e13c403383bd189a1d6652288668cf70dcc23446218b8e2b72294c42f10210826133820888ef019c1dd83bd089e3134229851d08ee03bc418886d10aa413c8c044778776019c8458017004a0354217885b2012230a0eec35303b911460028b8d08ed10f610181ed040a328a033c06710b610be260842e839f383c71181f7191103d674981f31dc1019e03385fb039e22dc2f38529087a19ec28783bb003e0ef4012862101ea1fac228876f0a321cd65cb85268e4f0e241c388848cf7073c45b80670bf614a421e850f0bce18843f5876f05db149c25782ec8c4328e435a4565863e437a294c5e7087a143c03385fb10620e2435a87e70dd614a400f8029002e00941298525057215341dd85570772024417684bf080219c442a85a70c56197434a8f2f03ea3b622afc65d0d1d14a60e782ea888f0d0c7e1443d80ce0ae4436443b89a212b21cec36f07390e9e71b8e8503f2388214ec54d003e42d47d58ed703e63a3a0e7c43b00ce0ef41dc829d11521424587843d0c523c147c08205039e001214ec0670aca18ac21d881f0abe0ee421f81af035a10ec20b8545002e111c1dc829d1eba0814775429d80ce182451687590e6a14a47bc8efb045a080c0f6829d199a0e9c75f452980c6151400f8557040a07cc74c8e650ca214a22b2c81f08763c1403381ad035e157c7c483b91ebe10fc20b86090a8a005c2b28447800a111c0e84565845a080c51681ed19aa1d64762873520de095414e455f80ce151400b85d70c52189c7828f81040a07440024447818e230a21dc3bd0772157c21d8b0f087e207c461852300ce0ae443680a30a3e179c1dd85651fbe111c4278831023a0e2435a87e50e2636e441b857d81b6180a2b2c7af231a219c42788370f7636e22afc0670bae16f415c886d10ce157c3f287d509ea1aa41b5882c8abf143c03385e70d6a0e242fd88308abb10cc2be446d8aca11b2033c067086715342a280910b5e2e1a033c43300cd115e1408ff0819f0dc4704406790c2019c2a685530c0e0eec1de855d019e1454282845708a216f413480571fd6157c08d800307760ee45e78b7b179630445ce455f80062eac8ef8bd2819f157403385e710b621b423080f70a1e230c1dc83bd0a1210f40518b0f0b7a033c2af882d0f720a4c39587b7065e0c9411c455f877a0ee458780cf0b7a20b414986208abb019c2a685530c0e157c3fb83bb077a0ee40778fdf08a210f428a80c510b6111c55d8f8680cf157c2608066893b228c32f866311910776001824a80cf157442d80670afa0eec1dc875a80cf154c2a686070abe0eec3698f691f02160c033867b1f21019e1dd8f6904aa15341de85570ce219cc2468519093a0b741e984511c0a1d9c13480670e4e0774762467b8a8a155c33d86511f1d2aee0c181269177143c43640cf877a0ee428480cf0879225e44b88429023230c42d457d8afa204422e88ba9187230c40f4a9d86e60e922bec45b0af9299e1b08af4948b21544278837096211bc6d448c3835a1fda219c51d0776007c1de80250866113a454c3bd0772189c587489d8eda1e7244bc1b10fed1eae1ca87aa80df091c5d6406380de018a403c81f10ce3fbc41b42b987760ef428e82b88ff70c3c1cf44fd89fa19347f44443877a0ee42eb84428f630ef41dc8509018a10f23d5c5f904e11ea628480c503510e7618d839c8b270dbc2c9475b812210023abc50923611c3e32485f28e030c440ec8eb28dcb3cac1018ce08c1738cc70e81f71925180e19083ac8be70d8488745cb86ce3fb472f45b3812206322b2c6490ac9164e151831b05a91606151831b07160bf22bec461100d1596325889685b30b640c082d28887142406784428ac71acc29dd02d0a4d0bb61dd83b905d910be2af853b085e14d22afc53b0abb15342a285ae8a770eec1dc83fc841f083c77a44e98a26129226fc3450749126e1c68fca87970dc45c1422b8456352201ec03d079511b6461864d1139119e8c48dca885f18ac21744578a0a4742217c5150dc90f2628a84ec86ab0c745af43498a0636cc2c342ed81220ffa175c7f708ba212215cc5f7089d090664e8b10844700fc5a3420f9e1e12546f9420985da0baa032c05900c907f61b98de083730dac2e284f50d5101be10280630412) (ReplayFast.packedGroup 6 0x6f40dd887f058208b464b81f71c411fe61d58703837e07043fc8357037606f438147f987460dbc0de8559037603d485c81bb037a10f644a860a815b015c7fa80ad087a0e8c2aa8547037a06ec07a85530e4510f61b781bd03760eb418f888d10e61fe416081bd037e07b4146843d040609d444c8ca5121622023fcc8910a9e06f40df855903761fe414682751132220413685f912e6227c3398a32911b0eb418f862910fe07142a781bd037e15640dd864b114a1fe4146827511a2223413685f912e619cc4698a338cbe32524b9c1bd037607dc1088e190c4e386a3fcc1bd03760b02314c5470ab2194c0de81bb0c17182c4b98ea303e232ea056c0571fea0dbc0568629074602443fc4a319b7a371c0fc8dd28fff06f40dd8a2b1c650e9e0de81bb074d1fe63ff87f894573a040fc8e1c8fff1ffc2a385590376194c0e28a2b1d1d18a604887ff062e0eb42aa8547037a06ec07a85531c863abc0f68ee28b1732b40f88e92815b015c7fa8373002a008c07b80d10b1628c47fa8373002a008c07b80d10aaa151c2ee86290222005401180f701a2339c2aa85470bba15542a785470ab202b40de8e99037600140df826d0c4e07cc77d462981ee15542a78547037a06fc2ac8ce70c5209b405646298c52349a2c5c0571fea0dcc2c58015004603dc06885550a8e043c08d8a390bba28cc3138d3d037a07e46874a33823606f40878d0f037e09b46a08259111206b4410458b802a008c07b80d10b1628cc51cc10f023634fa2c5c5550a8e17742c586d1210528ce00a802301ee0344518cd2102223bf2016c015003a008c0c980d1005900be0df81c106e22cdc017835691a3226432588d09457204c32587fe8393072442b4973840607b465340af86e200540df81bb004602bc59b439f8fb61f7c39686df22e20cbc1cf4939838a3a2a460c5550a8e3ef41bc85db166d226e0d5881a8e430054013850702a5035600a802301a21c8406a48959182225444d48c18c96230243fc8730c9621fa464c19311912446260908e9217189c136490382a60612460c64d11812256324889491930e2c1b98ff4918719ac36048bb8bf21b2245bc0a9014e25ca33fc67f1e8e19f47a8467f8cfe1a147cc48a99272240c48585c31219071e13881c704d51fde735843283bb000c1a981dd049218a43fb40198032003c06948a38a320f742f2489785460c7416a488f86b6370a442c27720d121be72f900f22bd21b688a878c90cf181480e48618cd6199c2ad485b87ba104a42ac21b016e03c48c8484f8a2e1b3c1c786c48d83146c36048498c960c5477645fd8bfe17f42ad4843811e0224015483ba1ca425a2b5c46320ba40422a6c097008e005a01cc56b08fa00e21a7c34f0682000c2a645338a0a14ca41bc16102ca030233bc6771bd619c200bc0171ad120c600b8b0a905b005c5b94827802e2d7221ac0170869207e00b8bbc8fdb005c3f64819802e244240ac01723e9204600b90929017005c5d440df802e037a403c017160d200e00b8b328fef005c43741c7802e071a38cc0170e31173e00b85ce8be3005c2f845cd802e17323ddc01722411ec600b8ada8f5f005c83f455b802e156a015c0170055019601a80648ef31b4c07c4759a3b61eb2393c46f060313ec6d440e581ca0c040f146e58dca1c9c51585c314611c9e2e485c515051b965428a330b8e2a3a32bc56d0aa515764ff836b134901360268bce8aaf166460a45538c5a17722a6c2d10ca514a610285288a8b20bc13a88288a7307e4001820516ed14a60f68bb2893b01ac84a404d973a2f4c5ef804d179511b60018b9d16f607c457144438a7e19c2217c09504950ef61c790ca87770db4055917485730ae44d540c1802e02d406042ed802e02f48544095802e025401642eb869a27ea15cc953035e268a14ec35b224d005e217801680cf1974610401f897e0ffa00bc017003e215200bc29d10b60ae4436838310ce005c17582ed0f62212414e80670776422c229896d1fae03bc4168837242217244a542b985d60bb43d88849109e0ae42ae841b10cd0bb600b889685d710bc00b87ae853b005c42141d18c9213ec3bc401f80ce31f200bc2ed053a0e3c0e882eb0a9a151400b801f1f8620c443081d30b5e0a040488dc485db0744217885b11760bb20e8c1d100ce007c21942ed877a0bac43082ed0f2e3f1c22143bd885e216c17581d1053a024409480c70ab90bb6217885b053a0ef4176445986da0672221c86d15aa20c21dec29d03a210bc42d84ef09ea13dc4b68826853b10bc42d81d10a523ef445b8371077a13447eb81a5026e0a7428d8758853b0ef42688fd7085e0bac32b81d106e215342a2801708da1b4c6b685af03a60a721dec06703a2007c21985530a8a019c2a683bb077a155c056845884a70e2c29c4029863640c2012c50f15a9007e0e880670a9a007c1c6821b0aca2d4200fc029003e005c012825284bf360c12f8f2888670e347ff42eb8dca10bc42d82b9093a0744393844310da0bac41d9133205a10ca393c49d0a511b9676d81d0893b07441b880670a9a11a424e838d04362d4224ec1d100ce0eec24e908b12d91276217885b057207441b8846900ce0ef41dd844f0a32127445d86e510da1c9c35987e50faa201c3dbc09101b51b9615c81d106e215342a2801f002e180c5ab8de103ce)) (q (ReplayFast.packedGroup 6 0xb0412f83a71d4e38dc1fc83fb07e63bcc7888ef9007216443aa9061019a05dc6fd489f8712354244dc6dd1e45226632588928fdf226c3f74891837e06ec6d6802c911b0534862488b86ee1ba2444c0c51809220e6148eb51c9607c4665484590ee208c05588aa905320a4431420184022fec71081ff1d0920a64229155105118f62e2863c9103064c1bc8ff490ff13d473a8e5e90d3151c2ac80d5029a1944434487586321c3a439c3751bd5214632488ac90971f643ef87390dbe454a41cc31506c2252c295832d1c7d20ce260905681ab0ddc0a680d5231d162e18a85f2839f06f40dd81cf10a2162a2ddce6b0b7520b615491a2904313d432587c50ea5205e18f8674902b259c72f895e902706543dd833e9023014421f480f826e0672031c0630009203682187988e170e24385419f833e29622a9c3910aa50e6e1c2839a90132374658434f8d3e0d3a1ddc50107752006287913e89fb04f427e42c784f60b1a3fec395117500a61c5802881bf0d1406f440d8ba210323fcc00316f50ace1b482b28e230e1458b470b84f636da2a9d0e1102110c61ca8d46873709f45c442c5829e0b121bdc37710590d4e1b18ac0860f0e4c40a42c786d62ed212bc56d16e9077600182c681f7471c38840df86a6037a069c21b157d013615481611b0d009e0268829037a06fc069802706720dc41bc90a104ad009e00a802701f620bc0df81bb04920dec0618721166e16f41bd85470ab2141c8da81a50ca6225409b886303ba0e4441c8833107e0e6c21887d90e720c1a0eecb370b7a015c00a80271fea077463c437b8e16005401380fb905e37841c681dd1095034e02688291182154c07d80d306f6222c14c87fc8aa723040de81bf06720dc412b826b01de230406942579042221c0d78007111102b60638bd8809b20a402680ad04fa09fc40240d38aa61c82056c04d037e06ec3ad870a809b0dc459b85bd00ae095c026862d037a06fc0e081bb015a1fe41ab404d837606fc1b88b370492095c2eb80d307560e2c41c81bd037607641d38e210c4e080c026811d1955034e2de805710e609540de80150046034c407827f1026205c400880923f2013431383a690131b444068ad71011203e464838b075618b4056425786e203ec13f8281101d01360268d9d04ae3b52439c1bf03821a741c7835690bb0e541ab475b86f21d6a07dc5550a8e06fc0dd824901f62cda42bc4c10a690e9e0de83a710ae3a9c0f98f1a90af07b41028ece90a306f40dd81cf03da080c64d47f9874203d2017c02f00591fbe3fc87ee860f0c1c150920288db06f40df846c90970e34017483b837a06ec6808d0b03de34523fdc295051621da3f9c4bb15c11efe1ee883a8e4320fc3f981b110ad1c2e0e48553800e20fa298c3190ea114a600388cc88db0e542364435966e1d94118437b86e206f4219838d166e00bc2c2823082170dd490b4007800e206c3df84bd06be0e642aa8547037a00540df85590376218c281837b1e4214d42828537109619444228ded0c921f7437784350bc618b429480a3033609241ba810b0e4210846e64529838206ec6dc819d106604dc3854435908a00540118435105203642e480ab1aa910d60df81bb1f82093441980a31b710dee43185130aaa151c00a85590daa217429885331096194429b85db108a170c663400790361efc25e88630a0643b442e800706fa0e4c1ca8839105e0a1418785f30c92212a003c81b0f7e12f4876869d000e217443185550a9e151c2ac81c11e421364282884b0ca210d42ed88450c9220cc39085c3027a375a003c85d10c6206c1af83990aaa151c0df81c110521774148878f0b8a1f7c00386df06ae0dec29481690aa514a629487fb10711efe43187bf0a2e21cc42884c110ba15542a385590a5e194442585050c9212cc2ed88450b863e62439c6cb0a9e156480d91bf175921a60e081bb0e151fe60d587f28f7f1efc2ac854f0ce206f40e087f9060a0c5417f8339242e20ca3fcc86310d2214432e862910951efe18c87bf11a6231c45386630c5223123dfc3830f7e408c42847bf90361f943ea88631bda212a296c5170a591c0e28b91c48caf07b41028eca8c5313ec32484b31dd9154e0de831d18e60ce490b452d8d9614b22a2c4bb0a6914e66fd82e31e5d14a61bf883888db17e4136425b8a1e1ad2016c02d071e21a42ac802d071e0e2c2a7867304b60e342a2865f037a3a940ec882e84b7096c016425f837a06ec71b87bf1dd1096e1c5883884b30714719422d8b8a3e9a026c5e704be096c12c8d78805b151c2ac802d06820134329846d075622542aa81bb17262f941168c6d0cae0814631446d837601342a38559005a194c43f8b9317ca06f40f68bbe809b00b41a083a50a520c6c016804d0d3a21a2026c5590d3a153c33985470b5e06f40dd804d08da2f0c0f68b9888db15542a381bd037e06ec315855304da11b45c88b77172a096432f888288db06f40f68bc1176e197c1168874809b151c2aa81bd03762dec2368bed07f20fcc2a9804c8a5300b4118c1bd037602b45ed8b7b03e62e72056c1bd037614e42948b8a805b18a4016837306de20a405688950a8e156432980150376008c3818230805b18a40df81c106ae0244016470381220342118c703046208bc71947039a1208b46914629815a1c0c3fc836f0c52) (q (ReplayFast.packedGroup 6 0x109c2448840884f1fd41d883b522ba211c390877d10be170c213876b0d7a133c426477d871e1b3480b47198a8e1df44208719109a133c32486bd0fb206e4832882b0b863ef442347bb8bfa21323c6c6c50d9217dc36e45478656233c2a3832b0f1a3df4465478d86561e3427d88be8f1b0cac45f832b099e192435e87d912e21a8c43e85c31f7a22e23bec32b03622162194d15504ee0ca22a3c547117d10a622e84288e8705840b281be8693028c06183b1076a20ac1a488468bfb13ec2fe44298a4e227421447218656216422d87188a8f0cac2a388ae8e333df442f46bb814604a2267c3b1076e133a2fec3b1076e397c327877c8913151c42643b38506192c18a84ff0be50cae19583990bfa1824244867110d6214c1d984b3109919c625d86538daa14d2244c5170bfa0cac1d883b7076a219442684fb0a8e1eb432484af09661f643ed912b10a6194c35e876d108e12242e1819b085917f642f88650a2a17f4195884d0a8e12bc25985350a5e214c26a83dd0122313431584048bfb17f443243b387060edc1d9865d2046144482d45fd8bfa1fd2328c2a3063a2b4a2fec5fd0ca2194e8e1881c8ca30cac429884d0966151a2fec1ab0655173e3a18d648987134c42d432b8b9e2194281884106561fd41d883b7109a19246f684c30fb212bc35e8489012204dc09e818d064220d22e7c86510820cac1d883b50fea207428390152012457441580a3108e13fc1a4d1550b921f6c3b6842c86570cac42086cf10ad0cae420886506920caa261c50307620edc6f686490ef90d2628183b1076e21346f686490fb21af424184af211e14d442386d10692217a195c86b09860cc419585cd0fa63f1c2e744c3903a141c7908853098621322f8c6d121b5173e40e85071e42408c42945cd9bde21321a4c3b1076a117c1a444c38a2213ec25984c284bb0f7412e455b8f1a41022acc0910251155662686b7212d153e33784a88a9b170c2c343498b860d222a3c3b1076e192427d877d0f5914a63678534899f192427d848289870ec41db83b50d3219246f284ce890f121c261848a88db14745f34441847e0772154c21b06760aa41258ff30092005221ec81512ad10d60a281be874f0d7471c437b89ea38ec89943418a0e378a184ccbf03f63a9a183c2971dd10c0e27d82ed86124412171c45b1f91001e003881284db001c2a64231800e210a0e7c007106d072600385fc8383001c43041bf800e0bb2060c0070181005e0038016837b001c41841bb800e0dea085c0071649035600390e281a3001c18340cd800e202a057c007100d00e60038802805f001c2e7402d800e17c2015c0070b99009e00387ba8047001c38c401d800e156a00ac02b000f005418c801d000e02440e7401d802a229c0de81bb000e03d42ac801d2172008c44a8ee480470c6400a401d803a00541ba80d4803b009c00a88a7037a06ec00380f50ab242e41d34015837a06ec00380f5007215542a38015004600740168891166e031c220401d803a008c013c1bb000e2dfa011c015037a06ec2a3855906720d0401780910ca208c4305401d912600540038091062e073a00ac1bd0376001c07a8559003a009c40288b3002a0de41bb88770ff602ba00ac01d000e00540e08023111a06f40dd800701ea007401388051166008c43b87fb0ab202be44990b9038a22647194023837a06ec00380f500462cda013c1bd0376001c07a8039005a0dc4460862d166d0076003801d037a06ec07a854f0a8e009c05785ae804f001c00e810b1166001c00e8229004e06f40dd80f50ab2224c85c8899062e033472340238072153c2a390c6803b0054011802d10ee034440288230516029441d40078072153c00a81bf0376008c21a8303003a1d947e081c904da034400383f9087e0b8c43b8805108a22ac1458d171a42107c68d42e3807200742a78765060606ec0df8fc101aa09b60488007839210d440d8547037a15640dd86510c1608c40d780070a52192445e423190a222ca0e4c3030a8e15640e081bb06ee0534624401d860606f40dd801d114e371404888690fdd035606a87ee803b10d400e88b103920a3401341c9886a0c0c18e843d0072228400e88b10b5207244438395037a06fc13686b70376371474e8f1902ee0b8c6fa41c9837a419a00ec43506060c7421e88a1046200e400a81bf003a008c365846d110e076433886530d7620640e4467184ea009a329c1bd037637147528e9d03061a0474d443d9142153c0de8559116a19cc32f843d0ca63c640f98ea48ca710f40de81ed040a3b3221ec1bd037638d474181f91c3d0c0e21a8303114e009c14688b104ea221c21e8893038a151c2ac865311261ffc32688ac887b10d401c862b06460e4487044358072153c0168371086a10f2181c303107d10f601c83a1005d0c0e2a381bd0ab206ec181865308790c0e0c1839900720c8c18186dd0daa001c28b85070a5d0c0e0bb817d07320c1401c83030d3a1b2c23683930e42218c0e4882f06c222048348fd90eae20a2181c3990072153c0de855903821b5c0038507034a0ce41818f210ce1229e1448026914b080c655425f83ee325a01cc8a5005a08a40de81bb004e097c160817d007122964528027051220fa452c25f007206f40dd817d05810e9e44a8e33019b06f475181ef1dc900e66e481bd0376) (ReplayFast.packedGroup 6 0x158c34983cb1f7a04c44e589f713fa397c32784b709130c5c72841318ac61a4c1e58131140e26ec4e68287241504c622e85630d260f2c7de8abd026226cc4e084b70ea621fc3ed84c7098a1db4244413188ba158c34983cb1f7a2af409889d30c920a1c41b4489900e122418041318ac61a4c34e838f08ba397c3ee876f10320de40c984b722be13141808137220e134c25f83dd212e104c098816702c621063d783568d273ef42b18abd0d2627fc50f8a09096e117428785270f2e3f1c899867b13c91a4e2b18fbd0d2628044e5837b0fdf19ec4ed46938bc21174360850f0d2626ec43789b28d8311744eb8a0b096e193425f8f748d27158c34989cd06f619ec4ee46938a1e11742b187ef22be1e5c33d8fc72266271a2efc015046247022b1cfbd0ac610e441f86931fae04b48c784d309a2135405b801502ce23b447888e711f20e0425b864917de1f4c7e386c107ce12b432d866f0bbe3bb2360c3bf11f6200c35a46938ac61a4c7de843911d2239c1c088f91762162a349c56311d9027e04f816716a5158e41f85631fae04b48c784d3016e00540b383e7097e104a2b1c1b113e606c44e4856313ea146c7de89e908ba0de44f589b70a3e0d9c72f864f0fb21bac42089f1050e395c2f38beb13b21b7436084b706161a4a420c1b113d6397c3ee876f08ba12dc8af84c5060204dc0d28fd50341158e7de81b113d213cc22e89eb136e0e242b189c913e61fbe1c4845d0fdd158e28c850f107e3f5c096918f09a602dc00a816707ce12b42b184128fdf143c72f887f0fa612bc7e3825c85b72294710422d805a18c2064c0c90029003616d800c8047284411688f300461fba3c6caad0cbe2a42011c78d045a23cc0118841071a17c414c8a0e908308b442088f2903b2b3432f8a9a804723cc011884513d9008e40e878d004608b4479829505322aaa40ec22d11e60a5413f8a5a8f1b23cc11687ef141a1e3440e88f2908309fc4de481d835a25823c6c841045a23cc40e878d04fe29aa3c6c67b153246343c685e1105e2b2c33a884782363e3240ec841045a19ec479811b140620748c689cf105e2e5c727887e903b19ec4ef8fbd109a20741e58b971c9e14ec509482f843620ba40ec9bd050e283a3ffc21b0d3a0e542a9c5f906ae3ffc23682f585ea19048844023804620fc00d85fb01e6154c891422d9422211c40e838d0ffe23cc1168fc30f1a1e8c4d489cf14061f7405286ef1b7101b6036816e845b211c40e822d06e2463486f85651c12205c2f0878d0f763caa40ec81d122208b2421c2a12205208e260912a903b08b442388230da2210c40e83711ada19d43dd8f2e903b20744794843904608b48bb884690471ffc423822d11e6210c507882308be27e2421c6e30bce0db44fc8e79141d208e1b68a13137a44d44fc47ff845a2444479822d108e1ffc1c68843131621444cc86d121b6208a428d18d241625f23ffc22d122208b4423885112c208b442388f31ae6028c72287fe90a3359c4b0484d89f613fc55b4847908627b4479884583562582421c22d0e33141c419422d941a23cc0d68961045a21041cc8719071a0dcc1d2867b1f860c143dd8b971042273a3c6c64b0c922a22116c841073223cc0d6871912c208b436681fc845b280c32484f5141e1e3423085a9045a26a2420ca0d13da06c4479483f86f22a5a3c6cf730da6258450784610f191c664f68719141920ee3c787c79e761f1a41bc5c310691c6647981ad0e32258241ac5a91f4d1c664798835137a26a4501836b043237bc40e87db20161e2c39680a30e32273a2b1c65b095e158a23bc50f08ed032e065900a906b13d44798fbd13f211745cb878d1c9e284c29387971f8e44cc33d89de8f1b3ef41e5878c904723cc06b88231a4d20c636691ba89db1a7420587d10a3a461c276478d8f1a283a417c605086210ca415c39500dd20a62d483170d2d1eee3dd8a129047208c05480a712dd208e52080a5131520764de89f90fc626a23c6ca0d13f2280c27a85a90b861e3240dc14d031120660a580c92079205634f9032902704d400a432b8706284a006c32b001914f6195853c90170e044de48078b8631c2402c6cf2105200e2f385ec8fff284c50789f9137a13fc8f647fb85423d823facb310ced1fbe14589a88f77197c4ef403d9d5a316c2d7856d0ade15c42b98eaf1d623aa470785c30c96192401e478d8c923e9a2c5c64b0b151dae14485ca8e8b1e3c7ec83a6855300bc1544719838a08ca2e6cdef1ff644ca267c3711bd60c6c05781cb16cd0ede36881fc876b0e4c337834886571c6419584cf09ee063c1db83b510d61a6c28785cc8e33219419584cf035e21043a28521071e3f0c38c47458ed60cac26784f7031e0edc1da85cd8e8a1f74432836d0b991dae34c88648c6b16b431a4721872619a436446b38cde1ff22fec6dd01f10d2628e878c86570cac1a48858819702e406580148a8f0f9c2094349869212dc4264429812e061c5e4803f0029109e0a6812d231e06fc0b38085030d097635986b50cb6179c12e43b18432227a1a4c81d084e133c43283490a1e13d41d883b50fea21342fe88350f16463c42380a308510d262a3875709ea1c841a481a08e430ddc38cc7bb1069151e42685fd029a20d2267c32b10b1109e40e842710c912260519168884f21ac2a3871909ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230a0eec21b03ba1b1a463c0ef1789077606181dc918b03bc2fd91229187171c312c28d0c4920c628d8830918303bc2fd8bc4917f143c45ec45b0f3d22ee10d91c88e5f0da405585c70e5d22e622d854d116f170c45ac7db0dda22ce14086248e5f116c3a3872f22b1098e1c2826291630dac2e6426383b2098a3a3c4f30ede1d1c8b748af8476028c81e475b88b6117448b46c786e6030c3ad86c720791ece05487b2915b286c8aa89ac914f0db445348ab8b3e2df2453c36712ad22962e185c7135d22862d58632913f22dc47180ab121d1fde6f789f6850f0a1c07b87f68c33186c30c481b8642206a162c0f70589077686f821b071a0cfc1b881dc873f0d741cf45b9978a16e42cd87be913b170c5674885861e44cc7df853b86ba2212194c36106511056287853a850f0a1c52f829314410a1e14382791479089620a82248fef0a6c483828f144d151e1c6821b0a8e104c3fb8e70812b086c04a42ab80ae0aac19f486f92863e52184c3091dd23ad40fb8cca86130c24106886e9083128c0b48c38855f0abc42045b987ba35bc1ee8519178a20b487285b890d308440fb8ece85530f74154447188e212a21f1c3e30b5d18ee2b18868855312fc448409583be0aa404a8356855716f431d42a98556078415448998c9a28220eec1dd0491153e0868c0102d2153a1f1c3e30b2a12a244ac4d1215504d61a581350f5d224e28d8bea912310141ff857120a9127e1ec849e905f150c7fe447188e219ca0e4c51917d619bc41781c8905b0f747ef416b82d620b242fca870cbe29d2303c753141116c642f85b1041a181a446c0452109221e10d83711fc2401a0f4c53f03d1139627384e48fef11343fb46139dfe18647bc86131f05186630786191ef52206030840690fb40648cc90d503c646a460348779e22335c0fb8ec88c0f07d464f45b98b72181a437c1f5195515e612785790491190e40a85d089cb1394321835690d7118422e8a6490d312fc42d46aba2f21aaa2ffc5ff118508f611e802e90cb146c8dd45a18b421654202486387ba2d4a21fc3c1087d1ace28d86b2813f12fc04f4861808a013c0c3485d880a0ffc2b883ce83531a7410d885c82970de406487af029606a242fccc31d5607dc76e48598bee422a04fc3dd013d05b60b6816b0029214e4dd87ad138521465538a810c9229ea370c4d30dc111de478847711d917462ec85d1003921368f28051080521163248484906f02dc2b1482f88e2425a2b1c1670ac5032605b80c88e0b059c2528071030d1b0610d82488d2712dc4f5442b8c9e27da1dec65f0e2104c628f8131209210ac1de84398aca20ba1dec2c511f20b14473851f0262412421588d5087223dc349832111d20a041de46938a3e04c4824842b09af0e3c7fc43bd8b523fbc32583170fb21f6c37586ed077a149434b442b858a04c447c88fb0a3e412446a8371085510e61b883cb11f623e4215c46911d644cc3f287d51bda23c2162c1ad0a3e04c48248371058a0e347b9918d12ae10e44b28461053216a42158966888f19344af442b8436147c27a864b1f4e1b4c2de851b08561c1478b4439826206b428f9049058a15944ac918d12ae19ac4b4837b12cd0b160d6813112ce06b409889550a3e41241628965050e1184114843912ae0c84223838f0a36135c4ae86930cde05a4129469392ca16a44aa895903b20c4401e919921aa406463344d78b5213d414384610b863e9c324895e888f25944b480250bd21a4a21cc4f50ea61f4c3ec87db1f8e1bac376802512d20ef632583170b523fc434885e70cb60ef2162c1ad12ce06b41e5896906e211a44ac91330fca1f5427a875312ae0c84096843912ba175c49f82c50176177a21cc1ad12b244cc3f5876f0a1e11748af895e885747a462d876484bb12dc2154131826209741bc8fbd11de23dc47884b7088d04c612e81310872119e7b985650a3e20bc3694439836209741bc8fbd077f27c44f589e9096e10ac4f9425d88ce23e4098825d231a1594233866b21be0c147de8439077e24bc492906d05423edc09b85fb07ba135a1dfc13104ba46342b28467077d135e8459106877f23a41bd88ea84bb119c098866b077e23b447888fb0706097423bc7ad11f109763e98fc704b9119e098866b1f7a135c86f918d0aca0c142f0846713fe28244f28a1f08ba11da233cfbd08ce1b04500446788ce27343e4c37b13b9119e2878fbd096e192423389c713b6117443f44d7836204c433589f509ae27ca335c21b0a360e542fc87fd17d619ac5a844d7836227ac25b8fbd13d2117427881930a1e21fc29389c90f2e3f5c7e384d72266398c4ec456382c60052263c0b70491111e47c842b88b613cc32485c320ca1f643ed87dd0d7a1db43b78527098e1314215916715b104c62b183791032111c2b181310f9120d618b8e48900f19343fdd1330cbe0c2c6f4425d897e09723e4c8f111d219344738fbd11de10e447c87530fa63f1c3e488f708b6170c14088348f930f2c33d83bf11f6372c475415182c605140c441318ac604c40a88379088f3f5c0a68321025a463c26984d1016e00540b3818500e212b42238dae8d2747643f445df897e177a098c5631f7a1a4c1e5851b0262270c4ff89d51412286c13f83170b5212dc326845d0d2e1f043e4873d0dda188c2f38beb077a279432d87fa8263) (ReplayFast.packedGroup 6 0x1f643ee86bd0ede1edc548819b090e12142109130960704c489d88ec9523147c82483dd097e02442028d4f17a216b459347b78a3e1edc8244a71843209d48be4a6b835e25824dcca6b13da06bc4dc896094d724a44e2c12d079b12fc1e649c1896e269a4dcc88b1251267627a84f1141116e61ee85b901220ffc07680e91ac6296416b49298f164372291c7a9133a148c0d78929141e25843c58377140627e412e8a109253148c0d78929116a2592494c523035e147c45a896706c213d4142838105520bac22d85c3226a43d44b4830f076a2562291c9f113da1a4c29148b5897e109a291c51f13e626e44ad836d1252148c15482eb0b8622d457a49299372256c1b684f50a3e0aa4175845b125126e61bb86e913d609744f443cd87ba024445183ff01da03a41e642a981220aa46bd499d8a3e008c098828721ba1e2c2a086dd16063c8c454882783621a4a3d4c2c513651e061ee84bf012215645e88405017a47523adc0c70ab1156e3ad882688330a8c1bb814d231e1d0c56043cd879a0052162c9c30832156c16246259f860d0c190836f228d156e1b7855b133a11a446e89b51f8625541c7836d138a17344dd455b93760dac190855b075a1b346af89c50b9a26d22adc55b12aa0dac6f787db0dda1f6435e87d30f0227042e287a90a4618923d4c9c10c9212dc19084f51f9e116c4dc80910f5226f47f48137030a055453891bd0cb6198c4e28a6b13691ea604883210cb2228c25f814f01d22a422adc7a913821edc30142c586de2c1c3c58b0711ce26e44dd845d04ba12dc20d89c1137a156c162879f13392c2609b865890a712d40114659897e16ca2adc50f1efa271220cc9c309ea1a644db81b1035e0d844738955231e23743c58fd70f5226ec42980a3016202f44ce89b909a6270425b86490fb21f742e486bd0e8e148c04880db0c7626f423787590906271420c901b0cb2156c596873b18ed1ea61bb814d0f5226ec12e89b8960f25540d688e6960b16f4057c2a30a3a22ac32d868f0c8e0b4c10f81cb015d2c0e098828715ff12fc78848af89ea22ba267c4cf0a9903d607a87bd16dd29c65388dec95fb0c448784afb83b22b123c6c65d0f192bde331892e95e70c3c31449299cea2bd2457c4f114d118a633186288ccb1994499878710f122764a389331251204673a889c815b031c2eb881101590ade1b18137056e22ba578c5030d320d8c0558aed22aa1f4c3ee815d0dde45ea577c0c502492b761b1916b15b92bb62e480ab214e4552575c37323f9204e045817d102508d67f3823495cf1b4c0eb42bf9cbe193c09e82be95c705848f54ae1a23e2a6c0904adf8626172c5024adda1a608d24a5c5bd12952b6e56d8c931d0207fc70e445380ea114a383c33b0e0d003e009800f02dd2b6e56d81f30416329a56dcecb03e23362557c10d093e114a541c9ab038a2742046c08d15050bf610e801481cb039417e4a6d955e0a5c13e8a6c955f29741408aae959f067409b88fd8122061203fc12d00fe0214013473f8fd21ccc3f3873f11f901fe059812d0ac621f403f8026877b2f7414083bc892f11bc2598496959b17ec1ac42639fa2098a565c0e723a52b1675391a91e5d112e25f8406863716543b2402986360a8c22585af10e216540144ac1a292061255fcee11b1e388a19bc4fd22160cda55dc51d01de18146824ab781222e7a55ac65d1bd230fa0e3c34b054e071a555ca590309202610d8808954f0c745404659863a196254dc0ed00292a5e07786449523005c0c54a8fa35242ec756433786ca0cda38ac3651b72193438a44119b7241e427e421f843e1042544c6bd09fa2a92543c3231eb12a160d0813721cd2a0e042801495030a8c8ab4a758146463a535c51d115519661518fd7029a0ddc6d7865880ff03b403f4863897e218a532c4fd140922ae1c990310ebe22ac36443a78dbe0c541d34a2786ba289a52dc381144d21ee18a887a94b3051c0a78014843b087488f4a45897e02445e84a41947602ac4c344c98616132224cc5110cba12648068dee9473144432e91b709310ef62f483bc89f313f483c84f8946b0f748458f208293234c0a4484588de21122adc46f0ab51d661c18758946709f429841a78d96378c87685f7034d26662e4899922a9289e1449124944317248aa80ab13332bf43ed498b89760ff24becf210976134c26a85550a6925ce18c887a92df17847a845cf81ba049a1dec7e90e661f9c39f83bc834f18cc1f7908a82930ddc5748149037e069a0acc69b08de173a006c00d02b125ae25d8bd0924f358c1264913880e165c1ff48fd85021c42435c19306f206a2410c6631041209e43589128fdb028c2e281b91e76467a0fec6d303f91bc649380a514690af637882bc8f571f4c88d87d8850f0a1c47e44cf88b639d21abc69d072a2e8c10d83750f5642fc0738007004e1ed43f6407987261a741ba82a303260d5c10e8bb906363094267882704a601e4818446d872611b248bc1e10865230e461879c824724cc48b408781da021c09148d381da234a48bcc3f1369243e826890b8d661b72483c5c71569238e14681c51c5d234e043812691a326b42e48a1a919f0e4483a48cd91aa02ac47248a191b202a44b545f58bea2282465c0e701d6005204ac003012923261b0835f12cd231e30288c691871bb431246c788b6)) (q (ReplayFast.packedGroup 6 0x1504391463d8a3e1b4c6b68bff1105168e158918d03221434162836f0a3e2c342d142e38a9a170c17145a3935a1b4c4d88d6d15aa17a432e873f1341098e1b5863c8443098c0a6903d1fae1354268878b06420ac48c68191170212343e0822110362dac0c242df935a269c12e89a484c72c3400b82b10a3e168c162819104c6235447d8c3f0fca1f546f6881084c7036c1b581ad12d230fc3f287d51bde204206dc953035a239200bc625135e0c841b782b115224634162819104321234286882b002e3f941d68967143e11a40c783690d3619741c48c3f0cea27943f287e70dce1e1450491bd02aa0b7c39a8f4b02fe036a00bca91056246340c8882b058a26bc1318a1b12ce1cbc4ff838f23360c84158918d03220b141b788650b2600a40a7838f231a0c8404881750d6e1ae400b417585460bfc3af810d02ea1012432ca1b0b5212344f28663062207645ff8eb3165a2a3a131d18d058a26bc1b78262905712345cb42638a3e1b4c50d8a1f1ada17a413189e4902323c40d6895e8bd717dc123901b0bd618c2406c36b101a149a3e2c24f179916063e28970802f341455780e9002e16022c9c2a3231a0c841b78ac10b2636bc0b292192441203e05087f701d61f2e060914500291f061908a808b470c842d183ac8f6b2aec1a6476d8b8e116c46185268e6b0c8447e46678f2e1e647e387d50cce45544ed89f912662802333c9e5143e24cc5084419863a1062266c40b22a100ae328851b0ffa199c2d0802b0a361ff443285f90c5e16b4266471394b240aa388c9eb1bda256a378c7b3243a269231ac5fb189917d68998a0a8bbb39ac85a85990809168e64686d6881f39ac2d190b4849f147c41588d68443463c3c58cc522ca05ba0ffcea3197607fc78b41c7814e1bc205ac69d072a2e8c1ba80c7016a0cfc0d440b586ea086c06380a10776093c2bc81c70029028611080e7081e02d405041c781d6071a2a4c5af18be15242ee88948b47168c25444cd872a1adc33384cc8a4710142038e6b19be2d8a266c0df16a1132e66d8869240a3c6a116c5f5005618d411644719c0212547b2442d88e212921ddc21b06ea1ed21d8c45b10210c9e27a85a9050212d4286866306221a543e087c30f961cc439e87d50ede1c447b085270c1a0c9c3544355960a22ca17eca070372269a0c8c2fd00fe05041aa83cb1abe008c46e8a1112c2284c4ef836d03210d567f28d5f1352284450989df06d606462e68a02828301fc17e87a9141e05044fc84f308b63f0c1c78e4f142600943f5876f0e69050650780230eb626a413d802322ba2584508878f0b8a1f4c3ec87db1f8e1bac376802514260e3c28e8a03172e16a4324861f17aa1a3a03fc2fd07622c3c7f2832106de1ea40a086031abe0e941be807f064216e41b7825306aa064458889ae83231a6c0c7832109e60dbc10c80ab06d20eec0c8915487770da4055871313c90d560c78a1f1362282c34c82190156192429181370775094e4dc896882833f9419084f306de1ea4098814115222c5c34c838906aa063c0d6836d11ca265c10c80ab0323203c3ee414182623f9427987a91632050447289c108ba105412989a082831ea47f2813116320e2434d918f014605340cc832109e60dbc1cc8219163a45543f185c90a461f643ed88f10366133426581910d7a1db4324871f085a2b6438483c302812c767f28131163213cc47c8dc108ba105412989e49633287c47d87e313612c2622e8414901f1bbc40785228e2713cc89987e50e262c240ce4523a2aa0dac2e48522962f25a40d688fa80ff04b406d808b010a01fa588c36d14b726842e689a69373254c4b3895f116225621aac8d512a61f8c4b3425386de0e2c0b48d6d06aa094c60e80da807b16a401e47f7824e049404280c08cb312dc4a245b9825a05348c780b1017a06fc2b180850309099613c826487630bf43d483b1137216e47f289ff1abe28044ed91330fca1f5432c88dd12ba37b44fb465993fe15743fb45b9961a0c8432c84bf0122296c2dc49b9864204b41b789b9161d098e1c4826304b50ec6098832106de0ec447789a5035a09e410c895d029a463c4ff855d13ee028c6f785ff0fb627f43968fe5046628040e185cd02ae276a1d8c78b161e2a447f285190262027c45185e701ba0ec40d6836d11f623c46f783891ff6096a1d8c96911aa254c287827907612c3e190851f1e152c361c78fc29617365c47b4a9191f206b44b34a5b8b6a2f424dcc603074a0d1406d808b010a0054060911e90c709b40c547c7896e281a3dbc649140d17fe10c827b0f8e06e2291c7d30fb60574396829f171e08ea17ec4850f52148c2ff8023035e258446e918f13520bf450845ff890a27b2291c485137227e217ec0a3133101fe03f82fc890b12144dc85230f5206c40d787b706c22af41c0851f1522257c3d687d30fbe3f1c36f8a5b057217fc4b485cd04b625642f3816910c5296e1b08a5a95230ddc0a681a115222c2c061813096170ddc0a681a101460e040968b0b037e02140b38185060a0ca4908870f134d2c2e48088f1242a2392548c377029a068409689f711de1eb446e81bf0fbe269404281670dbe0614182853a8bff091c2fb901b0bfe18c4333802e8f6f06bc0d88967116a23e2242c9b913d2148c3d489f3160622d44ad89e909e627ac34986491bda) (ReplayFast.packedGroup 6 0x5c28f8abd0dae17845cb863f0a4e199c35a842b0fa61f643ef8fc70d7a1b7c35c8a0b1002280a35cc6990c9231dc436846f0656289a35aca1f142227540338a088ccf27dc4e589f900ce280231fc7970f323f1c3ea842b143e2004508442ba2aa2d6c21589ca8bff07144ea432f9bde27520eac5ff03aa08044d141d5865e27ac1978017046a17fc4f989c90a123d5420581d50c9e397c3ec87db0e721cb447684e3038a0014088831712690cbe0d885ff002e08d447c88e906ba138c0e283130c7e028c478835d1cbe172c3ed832f1ead18fe87d88f1026e193c4258e5e8bff10fc11a448b8c9e397c35f848a887f1ba419e8757028a3d54062911f04622b8217ec01703721a9c17e864f13a508d611a86e7002e147c15c85ed0cce0d3211ad0dd0a3e0ae435a80ef0d721b9c4db821906d2005c2f684f7086e04f42148e5f0c9e1f643ee86bd0dde18fc05185ff242207142928235091616f421f46e792b61ae60d786b88db721ec3a7876f0b46149a35cd0dd0a3e0ae41ae80170bda1ad4077895504ee0c54834874b0faa10f235ac64521b9199e21b918b085118fe4ad8db9086d17fe2f6851f0572364c70b429d8dbe0a722f6c9c9035e255a2f5c89f1279164e7018f7709223d9a2aec2190aa3063c578448594d222bc1dc42df826e0c02162c4b505890b6623082d8858b0c2c41040cd85420332127c4b10e4d03ae258887e819b0c2c19b4017802e13bc7eb87a480371b7c513401780360334075801708321e2c45a85ea802f033400d918f05be03ac20c878b0a82028c1bb8017009a093c4f489ff0aba276c4fb89fd052237bc18785c5073d093e28f86dd014612148aa85c90fba1d1c22d824f13e22664162448594360a1c2e38f8881d71214075801b231e028c7eb84d509a2033420c878b002e15441b585931402276c2e689f68b27005c15891550fa63f1c8a882c5032226642ea4551943e27944f9888522a20b12242c0cd0036106400b89a3135e0d840ba40eb8036033407582df895e109c5cb40eb802e006c06684190f160ddc45a8e4f009a199c29380eb050e0b7c4f48a010eb227da16fc45b0b92278c5038ad714390a1e50d845b13fd03ae4f68a0f13f20ec4508404d85be26ba00dc04d01d60e4c03780170a3e0ae400d82c5019a152c21485ff045b028c2ac40eb802e0ac400d819101ce147c15c8523085210dc331864906221602026c01708ea013418e84370562006c1628191187e1f9c3c2865d019a02441c4801710f205540c2813703a210a2073c48d0aa10136158801b0322005c02687e50faa094c015c429035e1c4200dc0cd090a006c18e82868037121400d851f002e0ae406680910b26049c07580e7045a00ac2a845938b26231c2a845938f6a152c46382c70a1a1db2242c01b072a01bc242452393b206bc4ac44858036147c00b82b9019a152c25784bf058e14343b687b4850f0244857828688eb17b44fa443792be06bc4f5404d8baa06bc31f401b819a1214050804d00360a8c18e8e6f14b206240b0880e8037013424280cd002e203c00d812d0aa208b604885590bba148c59e8b62809b1214066851f002e0ae40268305063a05ec21b880f241a11d436b822c886f12bc2a585a9051a10dc25f82c6886f164c0d784368b2727d44ec865d1bce24ca026c0cd090a02842c982a3072239bc52c880f025a2b8c0b0804d07aa32822c9c485019a147c00b82b9101e04b41638675169a1b5c7ad8ee90cba0a244fa4485819a005c28f82b9090a0c742c980e78122049c09480eb01ce177406c804916c61a4e29284508b27164c1a6463d8a1e47342f6c1af12d1164e25784bf1c9e1db4462854a890b03342c98485054639bc143c091031a0a1c09344858bda121406645ed819a164c09680910242177c07381268b4711e40d786928b27005c1a680cd0a3e0ae425784bf1c9e1db42a580910252049c07380d920f6012436b8569110609a4318454b92ca15260d789f0890b0244093812901d6039c5558455801e152c81080d8885327cc0d78966858f29ac4f6428781ce2962132c9e9036223ba100c1b111c904860a7808f0319033614381211fae463c26a80cd002e1f12066c0170242147c36b8fd709aa13448c782870b260b1c2878549090a033416285ed0712179c35a87e50fd21f5439984770362041413289a2819b1e2c8c79165198a3f5c26a84d1029a17ec845845507be033484e8049154e05bc85a842907de0802242c2b1091a18d42424287802e0ac428f85a303220a1c86e8929091a14348c78b810a822e5c36e8d831e46152408288a88b47005c12781210a3e005c36d82c70b26168c011865d09c63cbc55386748b47138c57f4593904e2d222a4c5270f321f5423b81b113e6268c40689ea858f27d40d888fa8243437400bc625056246340c8848d058a005c190836f02423f94234867504a60db40ba82750442279c4ee8c3f1ff637b2110c31118d105d652d89b082430c84158918d032220ac00b836f0a3e04844b28175071e08844f18593140e04dc8a58dec84430c4433187b7230505d624686d3143a35b432e867513c60c447ad4121802e08842d18321056246340c8882b058a0dbc2e281b90bfe1f6c051872d01220b1c0e181210c7a0e3c2a48c45233233040ba81568a931ae46428b9b0e460fd42b685488d73))) (q (q (ReplayFast.packedGroup 6 0x8c5cb850d05b10a4e47b85c51969098e27889d311d21184149825d04c6457c4e585e70a1a35ec4e745b3802e17840df842b027e23e450d89d5052619341b991fd0bfe38ca2afc23913cd10ae09f801705762c2c5308a9085c7005c15d42df90fe142426282df034908be450897e845708ac31c822f129d08ae739822b1e110aee47481ad12ad04fe0df813f095e005c0488645025208d418f82b70caa1a4a154c863031908d604888630b6506e619e81b883fb2984504413f83fa06fc7be8235037e04fc0fe82a922ba0aec8d387d90e720a7a15dc36b09ea005c37286a90fb61bb44e986c713950a7e325836b038a0c5c53082390576278c14f831f15a50aa600b813f046a0aa42158235002e04fc15482e3234e1f6439c864b05db04f48c942e394c22592154c9d312ae0a342d482e30552272a11ac1bf03fa3df40df813f002e275450d8a09046a1c7c4f242b780ea17720fec1bf03fa0bb433d915d002e1a5c373855f22aa17243ec87db0e721cb43258363118a071487b8239232626d415d8219056d0bb60df813f05da1c7e18f862182d22ada176c7a5002e094c34b82ed06d21b9c0e290f7057e1f220fec1bf002e147c391915d06e607f42a086d31ada2bac28f86d30e3e157c31085c9127118864ff8a1f0a1e1882391c1bf0a3e1b4c5ab87228e4f29bc0c247238f4a005c129869706d21b9c17e81c521ee1f4c15f8fc70beb17d44ee42ed943e25a450589e7027a0bb238fc9d513a6272c45f89d68e23197c0ec8275158908d632682390f9a3ee20dcc0ef1bbd04fe0df81b9027e005c11a877d0cf6191434b86e722aa1f4c0778fc70e22284c1bd89de8e230b1409189e68dcf287c504880713c91a5e4ea89cd13ae22c44e342358d2e1b9c35c8f7d04691ae635c895e846b393c8aa87d31f8e462c4b0896908de408c19882348dcf259c50484f9142110260e28e86837306e409f86e70a1a1022373c0170bc2105c2a084f30dce22b450d8a0f0fa61f642e4879f0d7a281c34c864908de31ac43641b9827e005c0dc4621882e287c1438a1b0c42270a0dcc9cf0a1a275445e89d2827f06fc00b813f22ba06e43be867b0d8b272c2afc9ff14020dec4ed41b9837e04fc8ae8017139627f44fb89ff13f2093c09b87ed207904fe0df801703721a5c09f855f0d73280c504864b058a27745ab86cd14160c5c8c2455f827a19342af8a11232a469a2afc22d082104fe4af8961002e06fc0dc869708de19343d280f7037e0e6400b843d12ce1f6412782c503661af4375813f12b21c7c2418b5720261b34829855f12d11a5e3d2895706d2273c4e689d5065e1f643ee86bd0dd61bbc422819b0d2e271c18f8b57159e1b340aa8a3913ad1a5e32485cd23ee275c182823b8d9a0eb20dcc017047606e2271c60d1e3d08ee11d8a0908572984503423b847646cc204ca1114c2283a1bec13d06fa284417689de86fb04f4066824f13c908ee4b28a6112cd06e63d289d313aa255c4e789cd0b8a06e445380910fb21f6c35e872d108a066c8ac90c10f51080609e824e837f08040df89a2846b19342798699234e1eac43f41d5862e07141458934837f08040df89f303aa27a42e480170a3e17844f588510d2e102436241bf8402075411a80170a3e1ae439185c90476024425f85e110a206fc29286c51f0a3e3c3168335910204a20dfc8510bc212fc048837d1f323e84388862d028a1914094840500ee06fa11dc2012072005c10086b90e4645543e987d90d7a138c3cf87db0e5a214427185c906d613d434c89c913da27ac215846f084221b419a81c504751c8e10081d513d11c4625f8091031a061c0b483228dcf13cc3b646b9840227ca1bec5410dba0df42f088511f6910264e488ed160626dc32780a908ba2a7c20486348d2f138c01184b10f3e18fe22e88ec89c714344f6442b939227b432784b11ab90df62e4890684730d8c0e29162840308e4100823906fa26a400b899f062a26bc32591a70fb21bac04884bf13821a5c2d391f086fb08e40ea89a509e6005c4cf851f096a26bc16288491342196c32e8667136108e611c842b002e06c4474831511f2265c2e4864b0fb21ce4271863e847310ac1be86b904711b162a086dd1f691ae68aa87d90e72172418a864b051218fe0e28adc84730df411c863f1412005c2ff8017096e19342f084bf0122061c6cd8e768d6b0aec1968a268c7f0df411c801702d227941bf82a11412193418a835d0bfe1cdc513437d885608e400b89d522aa1f7c36f851f0632289c194837d07060dfc3d489d7138e146c337890b0d8910ae00b81d513fe272c4fb842b0fb21ce4327835d0512071418982bb065a172a11cc01703aa18fc35c8b97157a08e44e7831514222124194865b0fa226f211cc1b103aa2af400b851f047223e447482c510921ad4475423983aa2af400b851f0dce1c4411c8a09058a212435a89dc8473005c2868abd06ba11bc54b87230d3210ac32485c90fa61f643ed86bd0e5a120c4368421066a3f3411c472386ba270c18a864d04ee086429d874b0e561dec241841f084208e2388c01703aa1b9c2f0850d0f3e282432682891e011b9e2868abd13aa273434c842b0c921e7c23787d30fb21f7c35e86df10da0cc451346b9939627e45cb8abd0a3e27fc162884913b61ad632d866787260d2231fce4f03aa) (ReplayFast.packedGroup 6 0x12fc1ee8bd1086e168c20283c10ae204f432681c9090e148c3bf830b05420af2059c025033210dc09e824f085100ae06687a9001200ac76d80b3069a275c50e89e702820c8403f8675050208821a6c009019a06fc0738013010e0d340c889ce869b00240158edb016603340df80e70026021c33a8559018e143c3d4802509ee12d4091865d0fd61dbc293834d0bd2116c39f89da869b3b6c4e989e306422ffc38040cd819a00241a681bf01ce284c1adc013010d0d36066800900563b6c28781bf01ce004c04389bd19a6277a066c00900563b6c012834d13ce0334505434d801200ac76d834d07120e1c4da434d801212d428680250166024427b90230fca1fac3bd876f09fa149c09480c7140e116c4fb40b380120244012802b1db602cc2be89d506da271c4eb85cd139902ce004802b1db6024409480b3017e009427b819901ce021c1be8b970d7100ae0128199069a1ea42f68475032230fc01587e4869b00240488129016602fc01281af0332039c23a8429136e021c1c48fef23b60b1a015c7d5033200aa012c009004a0b963d88ff6804b002401280910252031c17284eb079602fc05980e7010e047c322895b0bee00244aa896112ce0d344ab8247093e18c413e824505810d3625a82c51092148c32d846c85cb00240128091025202fc05980e7010e047c1a682e512ae15f44ad42e5804a0244004811f025202fc05980e7010e0d34727895512d2334c172434d869a0d844b3434d92aa25a4519896085cb256c76d8958823f086c2fd80ef23920e448914025801200941b8811f12ca0094004837105ca047e3d880c30342206408f8145037e2a6a172c34d0012009476d835b070a116c1728975130222dc8d342e5870a13cc1ad82a106160ec4172896687630d344aa43858012009476d83850eb625fa1c2c3b106b60024150830b077613d4172c64b234e3edc3e987d9026e1cf439486eb070a0a042d481d91f72085417284af010243a21ddc75b131d0ec61a680090eb625da1adc34d0f5200240128edb12ce255c4ac832703210d3600484670049021e239863a804b0094004883f01860de40d08145001206fc0438014804b00944ad40e78ab2234c0134025877600941a684f30a96116c0738961078e0ec44aa8285053e1d2c3a6877b0dda0d6c26285210832224c4af85e70c9a188c24185a7078202442254419804a0d342a5845b0776039c1e383b112aa258418a82b10a460c8c43e81d91d550d6e1ad86da87630ec41dd43c792c213cc4ab86510a46259c14b830d06fe0d8488040e78a960eec0048025069a44a44aa851d0a1a116c27980e70a4e1e743cd86ed0dd6115c18c85a90bce1a5432d86630d920e4c4ac43bb8776256a129c0b30436094c09680270ac602146478fc0877700941a6854b0c7a11e41b18966804b00247de895b00123ef42a5802508522554142838109ea21d44af4025804a0ec68948008804b00940048fbd12b5009600480c721b23ef4214836112d2152c4aa80250fca1f546f7895e80cf12cc03341c781ee071a1b1c4ff07610d2e356878c857f0d9415f432f86d62bb2014c36f00510bf627d884485eb13ec88241b9a22606e2176c64b10710b8e5858a1485bf0e1453842d98a2246f214fc35b10f5098e46e841884a702fc1dd407f891a01fa11cc0ed234108763d48a5683230ac40c841bf8166087204fc519013d06e61a582f483670d6c425417584623f4c00a413f8cfe00da026c64b22c50026004804d134d036e0dc907c809b06fc0268f7d001206fc06d8017133e26bc1b3867b02e901360048017133e06fc4d680db06e604fc4728461138226bc16f804c827f06fc00480db06e6457402640db8012036c0048017133e254c09e84f1138226bc127848b13520f045224009802e17840df813f001227344ce8a090c0e192c3ec8739036608e44ee41b3939a0dcc17e413f827e2044004c1bf002e098c2f0829f04a600240d982d90c9e397c3ec87dd0e721dbc0df84bf096e0b8c287915f02363c32171cfa10d9a0cbc2af42d9897e37043268fa10d9a0cbc37341b3897e27542f08649096e3e84366867b0d2d00260df825303320a7c25f80170bc2098c09f88e906c60b64327848d07322d247d086cd036623ec38e85cd078e23ac00481691c0d0b6600b81bf027e098c14f84bf04a623a41b985e10cb241b47d086cd12a21fec2154253853e098c09f82d905c60bb40d6864f097e005c2f081bf08f23e843668253065f0c7c18b8f4885db04fc54842d9802e04fc54882bb1cbe1f6439c864f05da235214fc263027e06fc00b80230a1a12c414f84ed0b660b641b584b10a1a13c419786490fb21f7435e876f1fd2149c09b845d220e14244e545b393aa12c47be867b0dcd13b60df829f027e008c00b88f911d20b1433d88ea885724b417ec1c5062e0c7c8fe8e46853f04fc01184b10a1a0a7c54882e305b3193c72f887f0fb21f6c08881d58e721cb40ea429f802e0aec548824f027a2352149c14509d9098e0df842b06e613c409f80170a3e17842d9836b0c920bf43ec87db0fba1ce4396876f04c60a4c16c87c70bba008c25f8fa1053e1b4a2eec50d049e21fc09b845d220e14244fe42d9837e04fc21585b3002e19241b584f105fa1f6439c87db0e5a0dcc3ee876f04c60a4c2f0846105b212fc25b8f7485b3)) (q (ReplayFast.packedGroup 6 0x56a059c7190012048c0598b6d137e23d41418ade824706440a08e45024506a632e8af68323050409180b311da26dc32581911202268c10c8a2313d245cc4fa838920461f943ea8e5f13d5064605981910283048c01d8009056202cc0d48a8b137e23d450289ab04f2086451189fb0a12050488341a9801212341e58a8b0bc219ec33a81a31e5623d4081810f022a367c6ad849d19c1068e0048d5682471c6409141918a0e0de40d289eb028304dc0984123801202cc3258a1502462812098c46f09660c02091ce5f01d712cc24440b38e32005a01dc00913dd00be00481d6804b002407c8930802f285c004c02f03620094004813111e6005c47d88f10eb223e2017c03b00120dc4234802f035a00940c8836d002e23ec47585cd11e100ee017802503324372017c191005e00ec0128009002e02cc8c68565057625a41bd89588167257c0128b07002e02cc4b4838900120dc4098802309ea12c42348649187e256455a87e9082a19942e682e10e66046c08282608167009446a403b80123ef401783710322005c059907d231a19ec182812300761174362403b801200940988b971f7a008c28684f5002e149c3cb87990f363f1c3ea86eb01d600ea091c009231a3ef40128131004612d409181a311de009400481310046143427a814111d211bc72f81a90fa60cc47ee4123804a00240988023096a0dc483e83050cf646347de850d09ea005c29387970f321e6c7e387d50dd62274075ce5f0836217c8a740b380123ef40178025032204c4011801701d602cc08d8111022e041422e8a010cf6197433a8d25197a12746c040b380123ef401281310046143427a8017016628044fb84b10a4e1e5c33d812281670024012813109ea005c0598a0b172e19ec20a89dc81d700247de8025034603ac47741a3804a23c2075c0eb005e00240c8867b0a4a0094098802309ea11bc0a081a30f5206bc3f2877b0faa06e4323906d064219847e141b98906107c35141af804a00240988c3f0045068e72f87d302473f1c0914141804a005c47d40eb80123ef40178025032204c4011850d09ea005c25a867b0a4e1e5c7e3889d01d61ea420d8c3f127902ce00480250262106c011402f804a06440d18025001204c4011850d09ea005c7de80b313d627a425881af08ba00ba059c025001204c40118fbd035e050428684f513d227ac059845d09620e24075852713921e5c8c78fd71f8e134426a880304b506be01288ec83531a6472f864f0f55068e8e388da805f03ac293802f0f2e3f1c2ea41918322068c07b8a9101ee00247de813113e619ec55e89ff15ca2c244f241a3804a23e20c8c017143d050600b89f4812b031c803403b802e17d2001c193000500be10d8379032619ec4e48003829a0c740ab8003119d00ae1bc819310aa17ec10d8391102a3ffc0f08095005e092a00bc69d005606440a0801706ea068c1ca8357043600ec098855283470504015851f03220094813904882db05b4253414783260de40a3886a832300940a080170056147c098904900463ef40c8850d0362099447c88f711e212c41b141918a3e412400b8fbd06ea0efa0a0c025028200ac4e481b111d103ae28680ea828300ac012800902620504011819105620d9c0d181b110a613d442482c50cb600ac28f866711d5068e7de80250262008c28684f52072214435387dd0ede149c31f89e8832300ac01290dc828f0e542fc8fff03721f420a0c141004a06c447c4141805627ca057c38f015e180448b40f386e21f44302807908660aac0dc81a8805700ac21c8008815f086c1b89007067e190a03cc21b06e21a7428e88670fa218140798433081a10c40de89370bb210ba015c0091efa009409880230a1a00ac7de8abd00f21ea42ad8485096221fc2938a730f36193441a40799f7a2af40128131004614347be8079032202bc5cb81410a4e1e743768fbd02820c9c0a38fb083233ef40128371032223bc12e88f08323009447b40799f7a2af41c780250262008c2868f7d14362e5c14380790a4d051e2e187ee815f281c4fe8141083501e63ce879b0b521bb437584570a3a179c364865b0d2a1a3c18b83110c8e275403c89e480570094583814709ea00940048131004614341b88f7d0a3e0b8c01581ad08c20ee425a83270b520aec293895906421e743cd86ed0dd60d52015c371004a147c7be82e300560c9c23488d88057009428f8f7d05c614341b884b5064e16a401588eb11de0c7c6b6851d03220aec15188ab0cda19a435b85d1081a02bc00e87c303961f548a082d2832308044784147804a2a420a0c46108ba27f2068c1c7045d033632a8d9b034502ce47381b1136d01fe2b191a5002901be32e8663152900e61ad83cc805713dc2674025952e02cc3d48009005606fc01283cb1db60e3c0738fc313aa004c4e989c7010e0c9c4e7402581660024015802500721ea40488199035e17b42a486450ab2031c24f89e90502116c74c85b103b20c742914039801200ac01c80b3012200940cc85ed01ce234c1ba819100fe091c0378195028e078c25a8c0d20360c241a288770b5605ec1ea8676807317dc28e80390e42087c31785ad01a102ce015802509ee002405983cb1db61d6c0df80e70026021c1be89bb140e033450888b913f103364ee82c5141102ce015802501660d940488199058e) (q (ReplayFast.packedGroup 6 0x3ac4af422d828e019c1168fef0fb21af412d422d80ce25a2045c067011600245068a0f034e284a045c0090116285c04580671436069c50f408b828e019c116826100123fbc3ec86bd14c9009e045802684c308b47f787d90d7a13f450381a7141508b6116825d8012258a116c969034e25920a3c9d5028e019c4eb899f06c227346f787df0dbe44a44b989b2828f00244e8806710ae274c36589d680cf019c0a389ce80cf019c18a8383045a264c4cd85cb04fa2a5c4bc422d9422280c7f787dd0dde08b46dc40678706408c3f287d5087a1444033838323ba282212dc4fd1415009e0138128849f00245178b0114a50896079813483831adc11281c0847b08f44e6864913a908f6325889883d707ac11e40fd997603f46bf423d90de250c7a686851f5107ae32387a112863e5c3458f4e83c33d0408d8ee4826b002454585e103c204d400f8d8f03d507860598023026a007c36e86d70c56224c6c7832303c1071e08b8f00826b002409a801f0bc22a2c0e387bd03d7054474741c7826a002454585e119c606f408b8f8e826b071c05980230dae04d425f817702fa0c8c487866f0a9e1b8438381a4826b071c18280b300461b5c25f81350dba07ac28d823d0ffa1284202423d8166008c36b86dd0bee027a105c00914762ac455187e314b907ae00480b3004612fc0c381370282285c50282f513c104d60048a8b0bc2007c09a41c7838e007c3de81e18012052c2f08a8b02a2391a0e3c0090166008c00f84bf031606340b48a770bc22a2c66481c71e9904d60598023121e04d42a781fe838f082c6cd8e468343002451d81c514f904d609a8009168105460048a828297002418c8b12826b0024498890904ee245203fd01908a607aa00fc02b103202cc0118379003e086c1c6867b09ca221c05b856303c2151a00fc0b30046470c004824f03c2068401588191f7a02cc01183790cf61c5c600882f079e074c5458259026a436c1a18345049202dc00f807e826b054440c83790742071c0a5825b028a058c1ea8135047a092a12dc3790f5e0324124415190320de40a88a9d0bbe0d14263425980122b9a127c00903c206842f08a8b0166008c337851b00560e3c4a4869d10320de40c981c7055e091e0108086847f35fc0828f00838f071c044860a845f3c3408d8f74843f04540818c80834300ac40c80b300460de40f081a1028a087c06487af20121b840b98fe1127d087e0f080b31cfa008a0f0c0b3097e008a0e4c16702fe01c40d284d30875071e1f280891099068641f8379034a068441b86e082970de4269847302961392015c02b01e7141c0598f21004500ae00481c70dae03cc0de81c9005629dc54585e1150d071e07980b3004619ac46b40f3838e00ec7de80f2838f00244908009122a24c41c0894d12820c5413e85ca803f0f9c044801e81e700245b680f282b7002456340f393a226fc50b83b313f502ce079800301660ddc190907c8007000c07991b5002e2a9c0e3400381e646d41bb80b3091a064c10d8003002e056c0e487ff034619d436b8f2f02363e420e4c0090bf9051e0f089d481e71c640a08009028e03cc2f08a8b091a087c1b98b830cea068c7958847037903ce004822f028e1784545837301e647f40e481bd05160962117c22f00121b4c7f1422f81e602cc0a3848d032608bc2848293220d08be004837323fa294c2a08a431516178420440f38166051c2468f7301e61b4a10fc67b028d0726004836714a2293425984891bdd051e00b864b016607240a3803b002e06f418a80d302ae002414783670ed228142e58e5f065a45e20a3c0170c9606f401d8017028e055c18a81e3040300244fd41e3851e1724054839f22a9055e00489aa828f00240de81c90076005c0a38a63062a078c27f81571585078e14a85f283af0c540e286b48393002436e86c28373045c0024147816612340a340258dba00920abc0090a22019c50240b38166055c8da89b302ae02cc0dc81d71bb604dc6b391b513ae0e240e889cc8373055c8da80b30372075c0e489d703c31d644e641c9a36a27220dcc157236a02cc28b81c903ae07840dc882313961f8c4cf41b98a0e46d41bc81a5026e273425981b90f5907860eb81c902ae145c8da80b303c2208c53c41e1a36a07843f18a2883c313fc8da850706f206944288a7b026e378c7f48a7f0d7a170c3ec86a283af055c8da80b313a907260ab8517236a02cc48d81c9104624720e4c157236a02cc4918361039223fc27f899922aa028c3ec904b0d7a04dc8368fe9123d07260ab91b50166248c28383791f7a069448e906d123e04dc27f86a7096606e635f82fc82af00240ab89be82b70024498815b1281055e05981b9039205040ab800906420534246867503463d4c38089e08393005c0e3c1af032200ea0dcc67b001202cc00b814106ee0534151831d112e28140048647016605040a6837702ae3e6c27d8daf03722fbc3e98fc7204628620dec00911e906e600486d7156624c432e8e131e5d06c60048a8c835f002450241578012055c50241ad80122a920abc0b302ae050400b8191161a00ea0abc1570359026604c918e835b02cc553814082af02cc00b8157032200ec1c78fc30281064600489e116d218a20adc00915e624aa0abc379032605040a6918f10e60c7411f8156828300244e841238616) (ReplayFast.packedGroup 6 0x89205fc229017e17aa16dc2db1d4d0b9623e83cc85b3244c2d742c99122422a152c4fb10e90a460868cc108090a1603388508497135426e42498982194a0b1c163204509061028e86846f0a5c14682be8423084415f828506a5084613d82910539072e8a4818c837f0d2c0378aac832f192c6da8fee82d73c9c30d8f8a82cf0fdc09441658c9213ec77641638f0e0b6209ac5130da214ca099c0150462059448140ed8e2a06ba073c5030d55034e06981570b8a005a069c157002e029411b8586819b14fc84c40bf913e02944c840b5914a26942e289fe815f23444fe4095832a13842738197002a158c03b84a480f30b24066404d84360dc403c80c70492070c8ae825d002e0db404a85bd1cc2161c3ec87391ee61b4c05a80af028201341804079817e06f403c83b0817f086c1b885d701a6092c00b81c3017e46340a040bf84ba0db43258fef0fb21ce48b185650601021e09a904880e30c6407640538632014a017c2a3005d014e182814b06220cc41519049005f02cc0a6837722ae463c7eb802302d636bc26984d102d2032425680710309009e00390488027001c0a69049000e06f46af832121be05340d9825d035e0c04188827f002e04dc3248013059e3b92009c4fb06da37b43ee86ef033a028c053824d0bae0802003c087004e0b94075837505ca0244043802f0eb606fc07b864511a6039c2ac80ef14b2001c00982a50552142c0c282d505a240ac6d7813302c242141a782450f4e2ffc20085b10482014c30483370ee2418405f82eb083e00dc0b181f506ae3cda0b1cebd194a017488c40bf881a3a22029ca5906ea0fd489780530b5e207c90c82d480a702fc02940ed86220cc2013c02f156e06fc0134087837e021c076802782ce158c0b1802681db00bc55b808786e200bc1d2838f20fa3b6c0d1867517fe06cc3808300805f1d6c01782e501da021c76d83211efa0c0400b81b303ae05044c684c8810f0b9404380eb063a00ec1808327002e2bcc0d740ed823e00be04380ed0742084486884151db600bc86a81ca874344a440486d3005e03aa108c0ed04d60244108426b843603bc24d826b07220c8a108c08701da084420a8edb074200bc20c86d30a3a1d6c1ef8445222e176c176841b8c32184c30a861d1f4510662f0838503fd105636e83bb02b50e8610880ed010e3b6c0178b2d0da60e8428e86c907bf1d6c32280e7089a004c2008051210a1052108c0ed042215bc2b983850c15084607680870b5e415485d83df211625b4075802f03971b4c28e844481db021c18e83210dba084404884cb187a191407783bb05823cbc0e580ed03450846190831d010e06fc7358211011a05dc58f8c15241a03bc2cf84da842308442cc8b3b024d084636e8bff2252068c33a8fad19ca084479740eda0aa2c82043c091037e04a409380bf01da021c00a4415870a2b6a206c41f05d510260bb881287cf00241f2c36121e90abe28184fb055d0f5604281e6879b15841e3c789067d0efe28b85370a5d00260048b6c8777002453643b980122da21d9c00914810ec60048778874f00242b540f9801203e21c2c00915150df60048e7e86f700245214363801229da1aec0091f350d6e0048b4486af0024877435580122a621a9c00914490d360048464868b0024498433f801212e219bc00908d50cc60048a92865b002455c432b8012293a193c00914190c560048aa8860300244f042ed80122852171c00915450b860048a2e85a7002453e42c7801228da162c00914a50afe0048a3a857b002452642bb8012261a157c00913290aae0048462853b002452e429380122b0a147c00915a10a1e0048a548037006c3ef428391f625a40d589f484cb1b546ed86d284b7025c08e91ee82db141c7eb822481bf19bc0b6402d805a037c138402b9fae00aa116c56d21ad007634f86a10039034607b80d0843f15cc2d741d78012286207ec21f01f906ce00489be81d7002403389871552002453e8ab11fde2a243ec408b82a20afa033c00901162834045806701d625844e781b30e06284412d8a0e8367202c0d940eb80ce022c4e7832b01d606ce50885030512162a075c32b13360c543b589928117019c04580090282097450b835d0c963fbc3ec87df0e721b7c0eb408b80ce022c0758517045a06cc411825b13fe13e4504425b862a0a441a985c505da066c1cf41b381d6145c411806701161824114895d0366257a116c5171046182411489cb139a06ce2e384b3098215042f0823d1f31051e5ea861e81d7019c045829101d60c544478147141613f419b877f065a0e9a0a3c291111e25a2075c08b00ce0a441ae853113ad022e033808b01d6051c0d38a1b0a061d4c3ec86bd09fa281a0a3c9670116259418a87030d9643b46f184af09de1d4c42487df0cb6198c36f89050a7625d2075c067011603ac50f888f04ee2a5c4e140eb80ce022c0758fef0fa61f647e386bd2286096a075c9690eb2257a045c08b13aa255c4e9870322e626cc51089ca811727544ab89d70706408c3f287d5047a1e8a033c0eb0116051c0338a110c9625847f78a1304ca0c5409e8297036503ae075808b028e08b418a8a0909fa0cdc3bf832d053909e60638a4a845b259c075c147011608b40758fef0fb21af427e82659fde1f7c36f829f134e098689489ba81d7051c045864b087a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7409688eb081e024e1188d0d001b024c0ed800c866719342f08dcc865f02c4478432b91de06ac4f443259b4a34d218bc317035641b218bc44712ad0c5617e8183211d0c2e90690fd0645069668e8cf709223462058c1ab13d5021617e816d02fa141c0d2833b2096060c0588f4501090bf6015831d063e024404342ef85120af2015c02b05cf02440de427f8cae28aa102c27f1caa081477842db9cee3b1c0f68f0c84ff3ae477781ed1ca5093e01d835b02ae005c14480c9854a06ba015c02b049e09fc0f1878b01f500ae12780f7019200aa13fc24f064500ae07b80030056009a127c301060a004c19082db05160a6413f82e105da005c1a983670c96093c3ec87390dd647cc10286910cbe198c14388310655093e009824e85b70c8400987bd05b60c842f083851c650b6e190801302a103260be818305ce0e640de834b05b602cc7eb878b0046134c26881e3025a0322173c3992091074625981d0817f227c05f40df8a36037a16ec6b7081900be131802e816f02dc07d41638706058a16dc399044900ae4b6802a845b189c116421f8b32087a16cc0f702d9056607b8224821714440ac401d803a042a15dc2d3066206b442182ba85a30a2413e8352849341243048248858323b453387d90d7a235482488ed098225f401188f1096613f4474831d06320a5c76f4123870e197c7e38be30245083e1078491091e37e215acf711eda37fc254849300450aae6f8820f09263bda0e8c1d105fa192427d83250d7a3eca0f1c2ab03c60c8454e82ab06ee463c0a681e306420ad2119c36b05aa0b4432381c30d4e3cec11941e381ee0aac0a68ae90006005c100815700a6078a155c0fb0642055c10081c90fc6005a153c127037909ce20d861304e60b6a150c5371e4109ce30986110c2e3c7205fc0bf149109c614a829904fe297a084c2d9080d000615583a70ee6000408440c587f20f3c0628128835306a447942518a2a133211acee71a66044c7a142179cbe06ba054c0a3201602a20e4cc8d0365065e29c8ea6830b1bc446688ee826732a42498c82820b1ecc4c480a5147d03e67a284a281db18bc17640bb85de42dc0bb8404816f004c0ab409d862e06c2026c5a9062e3b8201ec37123d216142b68234802702dc12e80b7002605041be837106ca00f417683cb08d2075c00b83010246478201ec007037a004c0a08317007a06cc2b2804d0602080415080a701d900f62d4801302820c5c01e8301071602742f385e903ae147436480170cb6065a04ec007016e06f40098141062e16a412a803d06020c7c1b880f9013a061408284570f721f547f78016813b06f42d48141062e47fc008809d1e7a117c08882011a5602ec099409da3ca04cc04e809704a2161469781111e7d06166c48d8b219e36343258016807b095400381bd0b520a640ec83bd03ae0e3c16e8609002614744a48e9d18b640dc1c28ea2802703e41148321231a3b6c0d9830103b2004c176818503ae0e3c28e89490079004e00381bd231a06cc13f8edb00260c020c2d18d03663b6c1de8300807b0e3c366851d05da0c4401e8016816f001c40c80f906e2007c059814d231e3f5c33d8321004602dc26a812d0ac6005440d8185039201ac6d782a7210e09ca07cc0f902bb001c0de40f981f20dc46b683cb1bc2075c0d9827f0602197c57d41238cbe0e1c34d830b05423f1c39e812302ba1ac417381b3042e46aa135c6d110ad039e07389d284d301dc52c834684370ecc1714013864232340098f5318ad02a6054820081931c14064420b8c9212cc8c14003800603ec1a2400389a2134c1a282250696000c0a68315025a082c06484bf0e09082e0018315068a142401284d50c6a082a017c31d005d02d610d80b4846b21c42194085810a10220b5c03702d6183c3068f02838b0e341d5833d016b022c1c680ef18324302056c5430885022e045831f21be02d40568d5f038907768e786f2838b0d5c85185e101ce0c5c1608e4681cf192c07340b5846a357c05681dd016a437c2d48317135e0a340e28abe816b07742d486091abe09a42a089af079202d41468d8f1e2509a613482f11abe09aa12cc5a9062e1a420eec1dd046b0e8404541dd84d2357c0ee90df05e209aa0eec0ad062e09a432d80ad03ba18242a0864b1abe02d44b741dd8c960c1405a852b0fb21bac76840e78c9a2b22056cd5f01ce274c05685a91abe039c04581dd22ba1b942a089d3079a267a056c0ad1abe255a073c0ad0116357c1db8956815b0c7c045838d1abe437c1d290a3067a02b44e940db898215640488235024d02b64ea899f0f1e17143ed86ed01de09c42f385a9051a187a045c08b1abe0502045c25901b60f7c00b8d5f01ce02b4045825c81cf080406d838d1176055c12c83df002e357c32585c906ce09740a880e706660cba12cc0db04d20e3454e82f11599036e06d8d5f04b1036e5ab82690d6e036c178835881b709a435b80da869f0d3c170440d8c561b4a1efcd5f062e05021e4c6090a8227541e489ae85b73c4c3068f148583274c0e289ac84bf0b6c16081ed04bd022e04581ae879b0a34789908907f643021e4c0b511c50e86077908f1f760fc48604357839a1954021812884d30c7c13480da869f06c42e289d285ff141420583c8815f02d40574269a0fa0e4419d82ff04d219121a5c0f7231e) (ReplayFast.packedGroup 6 0x6c47882990c1206bc1b880a70d9e282c05789bb077a11a44ee40afa31a08f42f0803d1e2d029e0d78f73014e26ec4ee81d9077a282c28b838f235e252411e85e11dad006e00d8a07015e273405a81fd134d02d600d81af016a033c4f58a09202a257c05789cd140e3fbc3ef86df053e098205ac1af202a257c00d8a0b03b627ac05a89bb140e0a042f480af047a17842d48f1705ee3c92057c0af13d60c6400d8a07023e269c14681af1412171409a89f722aa0e7c05180ab213e257a09ac14913762aec09a4149803602bc4f58a090632047c4d38a0707020ca43a289f71116257a057c135023e006c0d786e3109e1b3c402859b038a0e742a080af03ca26ec4ee81d91da504d6504814912be06bc09a89eb1416047c4d3801b140e1e3c38587d30fb226ec7e386eb0116277432f893315fa280c07784af027105260d78507029104d650581af026a46d44af41358036076a08fc01b035e40544af811f137644a405a8a0b03b627aa08fc1af202a257c50485030036281c140813513d6047c1c08a0b0a2e0c641f28a090036281c0d785bd0b8627dc063912b02ce12aa09ac01b140e06bc0678d5f14160ef44ee401b835e063c505801b134e40544af811f13d602d436885f113760e2c4ee81d90cbe2ffc76c85450ce9006e0c78a0b035e006c85181f28037063c5058135040a006c4f581c5073a26ec38889dc8037063c00d8a0a840b063c5058205035d04d60c78a0b035e04d4102c6d103e504d60c78a0b026a07ce4f5801b803607cc4fb4135860a06bc0e289bb0a6a12bc4e6818f141208645058389035e192c55a8a03026a45344fb85070aa2257a0c7c205134e063c7be89ea840b06bc38189bb0d96033c4f5827d24020c140d780cf13d61c0c4dd834104fa0e044af8a090a061b2c1f285bd2259006e0c7801b1415063e0d78703137609dc1c0834112be08a40c7917313ed006e1c18a09003645520f9c1af04a226ec10289a704ee28241c181f312be222c444894b1399047e1cc832f03b607cc08f827d137507ce1cc832f14120d841c181af03e6063c4fb85051e4214c450142058a0a031c2eb87ce83e708144dd81af1412140c1b083831466162c18c8a03139a41a425e81f30e9230044ee8c570cbe00342e7839a840b28242818361070606bc2c58319139a0f943a883750b7a280c7f984bd04a5063e5048503134e17240c741db94120e0c50381db134e006c3c741db87320cbc5038a090a060e0c0d781db13ba0c3414b83e50b7a170c13c89f683b706641cc832f140e282428183830d5a06bc0f989cd00ce144c189829703b60f942e189f683e70e6419781af063a036a0edc6d50a65074e0558999036506961008157065206ca0c7c31907c905f61b6836b12a504ee15f82e30b9204ec53a900082770afc171821b2425029e1b88d6c801b0bf4006826b0112023c190817d02ee0c7c0c180a70a5204ec2468093081e039c2f087f3105e0f8c0e9827f05b628c410282e51e2d04ee17e800d014e02441358321030623dc01180e70bc208bc2598a06814f0bf400681830a5200342d48091064205dc18f8183014e205c2d480230bc208f409d81a91f52382c7cf83f309220ad209dc299045e37dc2498f2a814f0034190823d001a060c0bb82fd0642178418f8089081e023c7a287f309d220bc1f981d304fe3c5a006c2fd02ee060c00680858986415a006c0850122003418a82fd0046029c4ae830512ce256c1b082950ea20a0c0d3920912c9042e22f85c31f61029e042800d01222352006c091062a021417e800d04b6029c05181830216008c09cc82d20ad042e19781ab13e60c14208820b1392198c18e89d8814f024418a8085001a096c19582fd03060c140538023065e04e447b8e6d208e167447c824905823054085413990ae1b2c47c82830cba082a053c183010a024418a800d02ee096c044832f014e0c74207810b91da23ac1bf88f9054a2ec414b826f0bf623da053c091065e003405188e9027236e2049c51307da04ea006c091030605dc17e8085062a00341f68f45011e05f418582310126061482b9029124d024e7a284e900460d445d881a4801b02441978093030605f4053800d0216063c678847b0bc233d20c7c09111da021418a832b02fa108418b85e11ba1042e0068091014e23b40428315065614040c78305063a23ac1bf81db084a10740c282cb0506042c011812d03e608c2165c8ed060a1a7447c870f17620e5458d41f391da0dfc47c870f06a22ec20edc8ed06be067409cc71b0fbe11da006c091014e23b43f8831506560f0c09c813d033611f4474831d11d6003457988f8814f0c54048832b0786060c0d580a7107a076c09c813d08fa12044e48d4b063a2764006848d0cc639046a6400d863a060c0bb8cfd01120244011812d081e08c40068d1083b702440be8183062a0cac053808905fa05dc678847b096633d401183af0a2633ac2f0831d081e33b40f98cf307e604ee7a284a4812705f40c18325010a0c54048832b011205dc2598023012633bc053818502760ccc474413b863a0dd4475840f1b760764473813b1b560b2c6e681c38c9223e209dc1c30d81024e048802302fa060c192808902ee04e409d813d033611fc67c8d37075e340c0db81db0356272418e812d081e024c4ec41db82ee33e4044818311d2)) (q (ReplayFast.packedGroup 6 0x14c16c807301ee00d402a87bf01e602240b78ce7211e057a02ac03500a60b6403980f700aa3d148479097001e420408d80f7004601bc352403580a603dc16c807301da02cc079800d011e00d41f980f9020e40ba07cc00d00e63662076c0f700a61fcc011805500de03b43f0800d046a03e40898cff092234e41f9868d1aa503e670184911ece0fcc3468f7e80ab1f4402a827081db03dc02987f3004601cc076810700de3dda076c0f700a61fcc011806f00e636547bb80b302263532037c29500dd02ce07b805305b203b474687d1016503b60298073211d02ce02980f701660b64039825b21020adc02480f700460a542288b29037e046409981ed192902ce3f9805280d330341f98858807b03b40298073211e46b405980f700d2096c8408e8d0552035c1118321007901a602980731e8a215c36791ad01f2046c08780f70586040400680691f860dbc646834301fe36bc84b40698bc201a46a140f981ee01cc02980b301da03e408d810f058600340b883ad0d9e04060428d3b19f619d401184931a8903e6023908f210103b608d8103022a31fc07c800d00a60eb4367810300e603b207cc11b020603cc00685571b0a07d46bb40f38236040c08a8c7e81db366482f8d308167014c058c0f701e5026e41781ea80d30a64073405380d2014a039c0f7098212fc02d9049098201a6009828b02ad016e05980228017002c4f840598f16078a00ac0f7002a1c0c48040558d96406a029c0f701f60a54001c00302b100fe058895e806b14542f2809b20e100c6331865d1541005614a8299051628f2001c0031fad002e0d589648003002c0188c870002016402d8ddd1c1a005405d8e22802b00c4643805b1c1a017471385a500b237740008e2b0d161a14719903b1c69002e01f8e2d000238ac0298e350cfa38cc3428e230016389c1f58e25000a005485980010062061a00ac031190e00d40008e2b00a638d43428e23002a05cc6d3847d022e0cfc37c8082801700c40058c8680a700c464380530016389a029c03f1c5a00540188c87000238ac1f58e2500a638cc85e847b078d014e01f90b11c5900fe01880011c56169c34686811c4638d403480011c561a0471a86871c66169c0188053080500c601883f91c5a0004715800d0e8100c60008e2b00620fcc71686871c661a3471180151c4a0b948598da68063389400a8005000238ac71383fd00620f4c3b09013007e38cc33e83c51c6a38dc18d8e2e807f00041fe803f001a388a01fc56f000238ac342873b1c6900c60008e2b0b1a16242c88e351c62383471e8e230d1638cc8678e36802b000400a8e2b1c5a1a0402a8e34802b0004715848d006200546ee84911c4e0fcc643803f00e500560008e2b002a321c0bb80739c461a2c8588e32806300047158e350eee123c342867d1bba389c7118e3302e60fcc2cb90b71b4e321c0028e0d0062045c02d80830dee1dd419b8609206d01a67348dc480ab00047158e2d091a1a1c3468e331c4643240068dc4807f002c713803f07d6389201fc0151bba01640058e270b2e00047158035007e0014719811720d642f201fc725063a19e200ac0150016389c1f58e25006a00140008e2b007e045c04186f50dee404c3ba90bd066e430c719403f825e015402d8e0d05f605ba00ac00b1c4e0fac7128035000a165c04080011c56063408b9035216e38cc70690bd00b641aa005c081000238ac02e800b1c4a00fc076848d0922377480f8e0d1b8a07ec2b885951c46001403490bb05e640d46d386751c6600c40d3811708fe06f400b80830c8a04a437a809700e6012c38480150256050a076c03f00ba0014076901f1c1a07ec2c88e2307b601a43b38da70dfa00c408b808281db0204000818b030e01a601f800b1c4a0004715804f02e6399c6ee8e33092201a43438e2d0ae242ec15083bf0a6a1b440118675018a0c741424069807e002c712808100d2388c1e880011c5610142b8868b0e7638ca034ce37007e002c712805d00a638cc03480f7070a0c8436b86dd0d6e182471880050b120f6c82e833680d306e40de40538af61cea01fc05d000238ac71a82f90ece1a1433e86fd1c4638cc002803f00a6045c0de405381ee020c2f08031059a369a01fc00b1c4a38d40008e2b0d0238b4002848f05f219f4719856f0ec61dd41e8803f004603dc2ac804b079e105c1a6403f8a2603e2005c00107a202041e083fe800313040008e2707e2321c00281491c5a1fe45bc8dc50426388c0058d6102020a9a005ce6b05e204341c8800507b208240da82ed0c660e8c1a486d6800303b4712800502920f4420084bf00160004680803f023a060c0bf8e2300a6004c84e8da31b2100060a48e2d084201a41ec81b5000101a60a48e2d21d61d5483085831c1a01a41eb40ed87ee321c1f48e2700ba05247168583000a12fc07681811b4e045c018879481db00147168e230d061a2471b8e351c66443485681b501d905260a483fb190d052600284c107de389c1fa8e25006a01740408117037a049c3ca85890b2238c41ec8e0c81871b7471b401f86f2007c4b680c309de2a1209ac5e90c3d047e1ee898a816b0e6400d88f1035e06ac16c895e814f006c47880a7035e0b64057c32f12bd029e0d780a704d6281a053c0a7134e16a400d88f1053206bc504836b15f224444fb40a78b52) (ReplayFast.packedGroup 6 0x344c0fc8d52806b37540fc8dbe80573a540f88cae804f000c0ae4025808a0262001c0270006097405b8055004a02040a080171fde192c3ec81d50fb50096001825d016e0da4013805500a60864012836f1f860c8400b83430a0608cc09b819d188206ba012c003016e086401380251efa0d7412e805503ae1a6c029814100560c7c00b85030c960acc2f081e08057005c18085030991000e01380f706e601d4001805300560e142f0907d047e32ec780806b02224254691402b804e01d4029831f070a17840158cba804b009c01282b100a600d403a83b10cf60e142f0838f197600ac54e4035804e09740098053004a0ac4176815101a5009603c80f7004a050400b82ed0026016412e8081006a055a040c321039101e61cc802781ee009a001c0f7000501d607b805b097e01d405880530026078c1c285e1038d01d680580b906e61e446d18fbd0a1202c4040878b028a158c065818b00f20e142f080fd00ea182a064c57720ed02f66b180e1049900fe16c803e815706ac15288f88017002c47b40a986562572050c0a100df1b64078806e81131b7400486d680833cd41fc8f30805f23dc47785c3010e06640de802f11ca035c2a080ab1ab21b3c4a3918b124a357c190892f062234b2017c8f711de15343ec86eb0e52021c04489470c9201044928d5f231a0c844978919005e0a0418885a903b23ee48fb8215095e23cc0408bd0808319240de8199027a04c447984bd060624bc020865b04b1022606781bc810f022447b81bd21460c8418280a911de140447588e9010e029a054c08911ee06f418f90a281130db447781bd15ea1f4c3ec8fc70dd602a405e80c901aa239c6af88e90c96298441488e5095e437c7a2808881ab23bc1b685c315ea1f6c37685a9050204d2064c8ef06da2bd43e98fc711d60e1c5fa40bd8f2623ca054c8ef06da2bd43e98fc7015202f4479893311d502f62f38a35037902a62f485e7033206f451a8d5f11e623bc2e186090d5a0c7c47388e921be197432580d70a82061401b81dd1aa901061c5831f02d22b8c37f818b008240fa04cc04b0251021e09e913680af24ec47080ab121900b60ab80ab0401009e0de8027010d007e00f8009005a016c824402d80120e3c366919b003e008c0de8b8306e609740a081af016e01542084027800603ea010c2630041002600b8007004e02f428e87fd00120b440644027802e3df400f80270bee00b431780dd0a3a316c00380a9003e064c1bb87f500ae445c462809880af098c054402d802e001c05485f70a3a3df400f85bd00ae009c1bb80d51bd600b42db8227162a43ca06ad117165a178c20590a50a120352013c021004d037600b8f7d003e0e4c01340bd9efa00ea054c0a9003e02f411d80ea817b3df40108322815302441c280070bc204a405e81cd0bee2a5c557860a811b04a405e8127030e10d403b80a8804f029c01d8191064d007e00b801f01e6009c12e80030076040406e80ff0119040600486b306b503fe89481b2811b007c013825d06ee1ba4046851b084e3f5c25784ef01fe0af419685c905120f9207fc70f02ca46e416840dd803e009c12e808d11ba09541bb86e90349023618285b8804f03cc0cc802701fe03cc080864903320084198801f025a412428182bf011a0a746f687d30e620afc10c827505be04ec06e87f6811b03fc0798649003e066409690490042140c28d85f90ffa0e54565865b011a37b43ec86eb00e2160434884af0b4e0cd4317410181e60664010850306b603041dc85f302020a240ab41018332009a07fc0f30332006c82440f39fca007a060c649014d007e7be8c0b06460d8c00f825d055e050415d80b5027a44dc180401f870a0d8c2f082251dca03cc00f87811eaa1d5c5778fbd028a232c06040f38f023d543ab8aef1f7a051446580f2803f0e142f08ee5003e1e047de8289058d007e2f083851dca007c17782f5026e1d5c3c040c1843a09dc170409b818204a201bc8a90a8200da017c1bd0982358c0de8d5f005e16d402783a9079e15c4367809a805f0b5c446818c800706f43c5802f03c6014c009801700060d6c15280b481f3083c15540f3857e0a7413a82d3034200046c78db10f7a35c40ff864f035903c611b82ec81df23dc076c8ef0b8623e2062c3391c2102ce32582c481530ffc20285710189027e1428ada812b04bc3eb403180622072044d09705e6216a039c2d1053a09d415f402d872203bc56685fb23a6077c15681ba804300ec8248007076a019c0168abb004100b6824803b076a019c1c983490cda19a400380730bee022418e82a301de39bc8e48acb005a0cf4389408984ba0ae400b81d305d501ce17688d70dba0dec2a082111e4501be2a0837b1e450086469806f004203a43fb406f94b201bc0b081cf011a04a2037c31d05462b0419c80e480d316a40a3825880ab0294054825c806b029400ec21904f620ea001c003037900562c984710926123c6fe401181ee01cc029803500aa0054138801100d2145433a882f012a027c224859b0bde007429b91e30c56215a034c05501ee0054138805305b201cc29686cb1d1a39ec03482c2802b014c0379025002901be02a803500a601cc33a80f1011201bc1614089811e091c118406f8cea0f7428985a112d610b4025856280ab014c01a807310ae04e470a9046806b))) (q (q (ReplayFast.packedGroup 6 0x4c00882430ad1004606480390042037400686ff00ca004c04880b7215a15a41f09219048a00ac0168c151e0e004446a828311d6197c01a40c981ba003401c818900ca004c064802101d20382072c03900ca004c01080e501d318b402c40e580ca178406e800d0072062400980c901c30ff425081ea81bb00e48f880830aee00e401080a100760fac31690bb0945036e027902881ab070c05740978ab2025c093403f9cd61012000c03f0001034e08f80008127024c00040cf834e0002042c0850001033613580008197215c00040c382da0002060d111000102e68468000816f470c00040b585fe0002059c0db000102c6150800081433d14000409d8496000204dc65300010266294800081170b640004089946a0002041c96b00010206419800080f31c6400040758ce20002039d12b000101c6427800080df376c000406ba36a0002032cf210001017e876800080bb44740004055a08e0002029c5370001013682b80008077144c00040398976000201bc515000100ce2608000805b1b2c000402b8da20002013c6cf0001008629a8000803f14bc000401d8a0e0002009c505000100260c4800d030d001e8478000800b06a401b4003a11200060028003037a10fc00181bd000e00242a0837b0002226c00480f10003001400480011f8605341c782650c0500060018009000a06f48ae80130a820dec1b980010bc20e1478f8fa523fa0902002c009003a3dbc00e801302ae0074002838d000606f4045825d0026000400482ed003e06c41a7878f0fb61bb414685a90c3e3c4c2f380cd22fe02440938b5104ce0ba200fc01d04ba004c00080091a3e0bb2002c25d003a007c0d98013000200241768281000a0b1c17081d90b5202cc74e8f17239e0792002c0030366004c00482ed037a000404880051a3e06c200fc01d03660974009800905da0c7c140801f0b52000c0d9801300120bb414081bd00023b8404e85c5000a03d478980cd07a9007e000800905da0134170401d803a009c127401d800606f400380090dba008418e80090dba00ec000800905da000c0de80f1060e3c6c1098091197d000600181bd003a007c0458001063a001c00486dd004303c40ad4001801200042cc801d003e16bc0ef8003037a022c015802104ae44bc0508a588057002400181bd003a000400f808b0dba087c02a814b1dd2392c1018cca803f015400e80010b32007c6af867b063e079c5be8726803f002400186dd0002087c02a801d0b3204345be85af077637ec2b880c3197e3be4779820700ca3ba41788f2e803b00042ab91d700060a9a000c0550001005e1c58fc508d1001600482ed000606f435d801c800300241768003037a00040028017005a04a422880c70c3601bc65281ed003d005e00482ed00be005c65281ed192215cc82a8cdd0c2a333a00bc00905da08042e18016800b000400482ed041a080c0fb802b0066183c30d8005001215cc82a8ec08067017c0048ed31d5e386c36e80130642363a015c00103ee080c00482ed000606f4016812908a2031c30d806f1c35000600482ed000606f401c825f0002014c20b812908a2031c037806b03e200cc74f860d1d42433c16e90550c163a942b8867d00562d8c51683ef0eba3a5c37e805d010501ae037806b196d01be004909a80d7326400081b70012097c17685670c1a32e486782dd20aa182c65e85710c6e163c0158a2d0eaa14f42df85c10589014e02f800900720004176845100de07c474f860d00a63a840358e9480df017c00482ed196e18340298cb9195e01ae1f583f51121017e004805983d24332029c41f040100e60048003037a15cc01690550b5e07a42ca8597007204a459e91e700a60c2436984d70db9014e00181bd00120bb40b5817b097e004c18e8089032e37ec77c849506a900e600180090ae616bc0de802d03d200e46c7805f06f6048479183210db900e600485730b5e000c0de802d03d20bb400986dd0402005c2e18f22805b04a40638b3c803f32440fb8e1a8013000c0de8009002e014c02c802d0402007c18081d70072000c0de87d31f8e24cc4e283268073007c00b805306da00e40eb83010282048c8f0402d803e00e4009806b0fba1bbc3e9801f002e014c281836d007200b422c813700de075c1808123028100b620b802c80df007c01c836f082e014c0cc8003037a0c847e1834303962b040bc81270252025c2e9406b802e014c02cc0c10f45014e12e81d7003e00e400b805302820c041b381230fa6085a029c0130c49007e0298d5f003e000c02981bd011606cc1ae802700b209740a0806b00de005c18f807123ba0c9a038c0030c4206f2037c35d051e0a1c2ae829280d7014c1c58003037a022c18f88d3074a0cec03580e90f960584072406b824a073c07240598cf6014e01d8053003e075a02ac00305cd014e0298017064e1d6405a405387321ab401c805300aa000c0de8169063a2ada02ac3990dae056a029c003037a230413e81b2807301540298003037a001c01c806e80ab014c00186d7037a001c462807110fa01547828ee90646024409680590472026a02cc0710dae005c01d820104be132c27f8b3d07ce108c693405380061b5c0de8007034619d4797805300ab000c0de88c500e5014e0d18003037a1b5c33a8f2f000e03c201cc8a301d200e201ac0350336) (ReplayFast.packedGroup 6 0x1b540098d63210a003400780df00fa027a007c0330002001402e8013001a0c8c059400d8066156404881270012101420382230006025c06c90851ac6018413440098066024404b81270ab20014000800f0012011c0068a5900ee2174009805c801b00cc2ac800f0012004409b8091011a028c0028067001a16f404084ef050a27cc35187dd0dde11644c1897b02622612006c033001e0024048808d0ab2011c0a981950042001407180a1001a02d4032400d802200cc048800f011a019c05980090e1a15640238021024e001400080c7018a017436a85e1050a21742688597089a1b2400682f10c15003654b8091000a00044f8807f00190046019809d0142008400280010aaa01d2007c0b3000a003c0b48010801f00cc010809d0002003c81b90cf0b2e0112007c0330166005418e806b0ab20244093826d000a000402e801300b2003c22a834710ba15cc41240158066024405980bb0ab2001419191e70e860a14305400d801a005476181f719a1005630d86151f5d003678084e31e49002e0198007012200140618033000202a400585a9002a003422f8085004602bc06a80ef09663e541f08f92801b00cc0068189002a003467482cf00c50056048800d0066032c00083f3005202842098023002e005471480b8802f000401480050186002c054845f017208b48678e2901de04fa002c033000a024400b801b001a0eb4013805b000e010a00bc007002e006c0028091001a0eb4011802700b6057c06b837108d219d401e806d01f20fcc7834017800a023c002801b001a0eb4013801d003e005c33a803d0049005e002800d0002357c2f08d29217621c400b401f80360014048800d075a008c013805b0002007c1b8893f08d203a41f0867503d5007e00f80bf020a05f40e88499026e0554020401d800a006c048800d075a008c013805b015a007401e802500560884068402b86e2137c2bc40259a4a34743428d14803b006c002800d075a009c056853f07162b8c00b817506a23d8a002c02d000a0c7c6af867b031a02540c54005804a007401f8004803b006c33a8027019500160128405005a001c01581870b6a2184012802f06420144038801b0002013400e80db000a054a015c02f02e601bc03d802d004a0c840288071003600040b7800f009a40a42f08005800a11341398031005500160658007005a006c000864500aa057c05e8004805f006c0c6818b025e01ec0b7402d804a101a014c54322710096012800105920132012c01b00020fac03c8099004a02b408440258b2e0004866801b005a062c03d8007031a04bc0598023000200d42348029002e0dc40cf821f058600bc0124035803605ba016c071013a00841f5859700360004190831f0eca1bec0848e6b018215cc016844d05ee191424d8004805b0004015860b0cfa2d8a015c16b01ce182a002c00501ae0b0a00dc001005600b400d8088805700e401d91f0800b00ac0388004803f015c00f87b3014a263a00fc0570f66291a00dd0550ae2020a000c0cf019a006c01a808b01ee00cc00f89f512b6144432e89f300961f943c186af0bce02e4024800080971f546f680ae80930f4424b401f803e033400d8035011603dc14188c90a61007e00d82950069006e00f80230166006c18e804a8037007c06680230066017c3228091056e008c0598675060a024403c8a110f76258450989ed0a060e0c00d87ad0c921c3c3ec9059233900d6019804d006600d404886450166012c18e82b70ab2025c02f80cd152e012400d84b316c5012600984d9063a01ac02480d9072e1102025c5590066191404880cd003e1784040801d00260a1454b82910c16479c6b18406806b00d406685110cba01ca01ac0cf11f50096126822b11c9007e0198053003e06341ee840507fe013c01a401f8066028401080cf011e00941e8841302d2012c00f40538066014c042407391da3e7423b406581ae011c04b80d880a70034019816923e20334008c011064500be2598945005e237a022c037089d010e47d88f9010e2352020c033031100ee066802d011e00941e880390076028404c84a502d2007e01d801f01420ff4029882f094500b601283d1007200ec050809910821292012c025008a034c01c80a1007600b402183f30082128a016c3f3007200ec0508025001a128c2528f311c9a407c0164045807200ec0128021014202dc0068091011e034c1f984a3094a42c40b8816900820b5c0258c3901320112025c62b01110116057823d1b9e11f47b64041a3ca15cc00880cd217500b60f78eb6804b0114012857f0161009601d803907da0fe40128e5b1cb201cc44686871cb9009601d803907da0f0400680251e660104039888d0d0e3ce2012c02507f200ec01c83ed012602840b485bb03de3aea012c68d007600e41f683f91ed601cc44686891ed900461ee802d016e00e401d80a100ca12942518013216200441fc8d63006a009402585bb05860354305401180720324008912f001a0ffa008c03b007202842518021025a004406e81c104620ffa06ec03b0072028425190b10b2a032401686730c820ffc00682d705aa0dd46b540c9807200ec0a780a1094a05c41ff80358ae202c2016c03902d20284209401180720084032801301d2019400880db01a5004603280130072008407480c90aea039406e800d00ca)) (q (ReplayFast.packedGroup 3 0x1f6435e800f002223a405780d50026008c32888eb06fe0032009c0011fd212cc0cd8d4b07c23522008c001000600dc47b800911de23e453387df0dbe1f6c37687d90dd603b4325829f11ce0e5414b8068801f000c1cc80c311a90036187829707c9002e0008003001623a41cc80c311aa028c47b800911de23e453387dd0dde36e4053400b8002000c0058399018623dc05788d511d60dfc14b80aa8017000c00483990186035c1ba815f00320a8c18e80af232e002c82287af02aa05a443988f302c60a0a005c0330016062a004c033000d000e0198091024e15640048405080e088c001809701420084002800100ba) (q (ReplayFast.packedGroup 2 0x14004800113d201e44ad89f300061532004c079001600344b38009119200442d4800e8023002c019800712b9000e3ed86ed0216000a007caf90005000600089f0801b00044b2400b8356000a004c29b0007001400188ed00020e64019809b0002000c0058399018600cc47b800911de23e40768a6709fe) (ReplayFast.packedGroup 0 0x33000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30844 : (runProg 6 (evenMask 217) (s30844,get4 s30844 0) p30844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h76 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1000 20),(R (R Z5284 u15 15) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6518,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2831,(R Z7370 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z141,Z4370,Z141,Z141⟩,⟨(R u20 Z1208 20),(R Z5606 u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2156,Z6745,Z2156,Z2156⟩,⟨(R u60 Z3060 60),Z7554,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨Z1409,Z6014,Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R Z6947 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R (R Z7664 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z607 76),(R Z5136 u126 126),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1555 29),Z6368,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z7116 u88 88),Z2575,Z2575⟩,⟨Z3716,(R (R Z7807 u64 64) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6562,Z1937,Z1937⟩,⟨(R Z2864 u64 64),(R Z7500 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨(R u29 Z1255 29),Z5704,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7574 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4833,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u76 Z1451 76),Z6062,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u16 Z2442 16),(R Z6977 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3472,(R Z7680 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5210 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1639,Z6408,Z1639,Z1639⟩,⟨(R u113 Z2615 113),(R Z7171 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3763,(R Z7831 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4211 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5475,Z1128,Z1128⟩,⟨(R Z1974 u104 104),(R Z6618 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),Z7516,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z286,(R (R Z4666 u106 106) u126 126),Z286,Z286⟩,⟨Z1335,(R Z5809 u126 126),Z1335,Z1335⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6829,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3258,(R Z7608 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z480 u12 12),(R Z4884 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1488 93),(R Z6122 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R Z7012 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7709 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5231 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6444,Z1712,Z1712⟩,⟨Z2738,(R (R Z7230 u88 88) u104 104),Z2738,Z2738⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4240 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1169,(R Z5552 u106 106),Z1169,Z1169⟩,⟨Z2050,Z6660,Z2050,Z2050⟩,⟨(R u60 Z3007 60),(R Z7538 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4766 u126 126),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1368,(R Z5982 u88 88),Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6881,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R Z7637 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5067 u15 15) u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z6208,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z7083 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,Z7761,Z3644,Z3644⟩⟩,⟨⟨Z980,(R (R Z5253 u15 15) u79 79),Z980,Z980⟩,⟨(R u103 (R u100 Z1798 100) 103),(R Z6480 u88 88),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R Z2784 u126 126),Z7310,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1871,Z6536,Z1871,Z1871⟩,⟨Z2840,Z7390,Z2840,Z2840⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4402,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u20 Z1212 20),(R Z5632 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2161,Z6795,Z2161,Z2161⟩,⟨(R u60 Z3067 60),Z7559,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4808,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u20 Z1415 20),Z6024,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2364 109),Z6956,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,(R Z7668 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5158 u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1568 29),Z6378,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),Z7122,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3726,(R (R Z7811 u64 64) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4194 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5432,Z1095,Z1095⟩,⟨Z1946,Z6578,Z1946,Z1946⟩,⟨Z2868,(R (R Z7504 u88 88) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z263,Z4512,Z263,Z263⟩,⟨(R u93 Z1292 93),Z5738,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,Z6816,Z2239,Z2239⟩,⟨(R Z3182 u64 64),Z7578,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4842 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1470 29),Z6074,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2467,Z6985,Z2467,Z2467⟩,⟨Z3510,(R (R Z7684 u64 64) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z722,(R (R Z5216 u15 15) u79 79),Z722,Z722⟩,⟨(R Z1655 u80 80),(R Z6418 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7204,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3813,Z7840,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4220 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z5480,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z6626 u64 64) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2958 60),Z7520,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z290,Z4692,Z290,Z290⟩,⟨Z1347,(R (R Z5848 u106 106) u126 126),Z1347,Z1347⟩,⟨(R u45 Z2305 45),Z6836,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3263,(R Z7617 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z491,Z4889,Z491,Z491⟩,⟨(R u93 Z1492 93),Z6146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z7017,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,Z7715,Z3614,Z3614⟩⟩,⟨⟨Z926,(R (R Z5236 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1736 u36 36),(R Z6454 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2754,(R (R Z7237 u64 64) u88 88),Z2754,Z2754⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4250 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R (R Z5570 u106 106) u126 126),Z1193,Z1193⟩,⟨(R Z2054 u39 39),Z6674,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3038,(R Z7542 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4771 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z6893 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7642 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5072 u15 15) u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1508 29),Z6218,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z7088,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,(R (R Z7775 u64 64) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5259 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1846 100),(R Z6488 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2796,Z7316,Z2796,Z2796⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1008 20),(R (R (R Z5301 u15 15) u79 79) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6546,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2846,Z7491,Z2846,Z2846⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4422,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1216,Z5657,Z1216,Z1216⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7566 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4815,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6034,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2394 45),Z6964,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3451,(R (R Z7672 u64 64) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5164,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z6388,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z7152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R (R Z7817 u64 64) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4200 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5439,Z1114,Z1114⟩,⟨Z1960,Z6592,Z1960,Z1960⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7508 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4538,Z275,Z275⟩,⟨Z1307,(R Z5745 u126 126),Z1307,Z1307⟩,⟨Z2243,(R (R Z6821 u88 88) u104 104),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7585,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z6082,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2484 u80 80),Z6989,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3536,Z7688,Z3536,Z3536⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z5221 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,Z7210,Z2681,Z2681⟩,⟨Z3821,Z7844,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4230 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5499,Z1146,Z1146⟩,⟨(R (R u103 Z2025 103) u104 104),Z6636,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7524,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z294,(R Z4714 u126 126),Z294,Z294⟩,⟨Z1354,(R Z5868 u126 126),Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z6860 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3310,Z7625,Z3310,Z3310⟩⟩,⟨⟨Z502,(R Z4903 u126 126),Z502,Z502⟩,⟨(R u93 Z1496 93),Z6178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7724,Z3619,Z3619⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5242 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,(R (R Z6462 u88 88) u104 104),Z1765,Z1765⟩,⟨Z2770,(R Z7269 u104 104),Z2770,Z2770⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4316,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),Z5580,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6684,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3046 u124 124),Z7546,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,(R Z5998 u104 104),Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z6910,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z7649 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z593 76),(R Z5100 u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z6270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z7092,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3689,Z7794,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5264 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1853 100),Z6496,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2817,(R Z7334 u88 88),Z2817,Z2817⟩,(R (R Z3981 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,Z6554,Z1925,Z1925⟩,⟨Z2853,Z7495,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z226 65),Z4454,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1220 20),Z5693,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2212,(R Z6806 u88 88),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7570 u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z372,Z4825,Z372,Z372⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6052,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6973 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3456,(R Z7676 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z671,Z5179,Z671,Z671⟩,⟨Z1606,(R Z6400 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3759,Z7824,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4206 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z5458,Z1119,Z1119⟩,⟨Z1970,(R Z6606 u104 104),Z1970,Z1970⟩,⟨(R u113 Z2921 113),Z7512,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z282,Z4603,Z282,Z282⟩,⟨Z1321,(R Z5797 u106 106),Z1321,Z1321⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6825 u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3243,Z7591,Z3243,Z3243⟩⟩,⟨⟨Z466,Z4872,Z466,Z466⟩,⟨(R u93 Z1484 93),Z6096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z7007,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5226 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7214 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4235 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,Z5527,Z1155,Z1155⟩,⟨(R u103 Z2029 103),Z6648,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7532,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z298,Z4756,Z298,Z298⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6871,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3314 u126 126),(R Z7632 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z5061 u15 15) u79 79),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1500,(R Z6188 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R Z7030 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R Z7731 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5247 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1789 u36 36),(R Z6470 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2779,Z7285,Z2779,Z2779⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,Z5599,Z1204,Z1204⟩,⟨Z2145,(R Z6708 u64 64),Z2145,Z2145⟩,⟨(R Z3050 u124 124),Z7550,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4782 u15 15) u79 79) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1404,Z6006,Z1404,Z1404⟩,⟨(R u45 Z2334 45),Z6922,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,(R (R Z7659 u64 64) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z600 76),Z5109,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1534 93),(R Z6354 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z7106 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3707,(R Z7803 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5279 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1860 100),Z6508,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2822,(R Z7341 u88 88),Z2822,Z2822⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4004,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1001 20),(R (R (R Z5292 u15 15) u79 79) u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1868 100),Z6524,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u103 Z2832 103),(R Z7375 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z4374,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1209,Z5621,Z1209,Z1209⟩,⟨Z2157,Z6766,Z2157,Z2157⟩,⟨(R u60 Z3061 60),Z7555,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4804,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1412,Z6016,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6949,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3385,(R (R Z7665 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z611 76),(R Z5141 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1557 29),(R Z6370 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3718,(R Z7808 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z6564,Z1940,Z1940⟩,⟨(R Z2865 u64 64),(R Z7501 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨(R u93 Z1281 93),Z5720,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z6812,Z2236,Z2236⟩,⟨(R Z3179 u64 64),(R Z7575 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4836 u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6064,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u16 Z2444 16),(R Z6979 u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3495,(R (R Z7681 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5211 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1645,Z6410,Z1645,Z1645⟩,⟨(R u113 Z2616 113),Z7174,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3765,Z7833,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4212 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5476,Z1131,Z1131⟩,⟨Z1975,(R Z6620 u104 104),Z1975,Z1975⟩,⟨(R u113 Z2939 113),Z7517,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z287,(R (R Z4668 u106 106) u126 126),Z287,Z287⟩,⟨Z1337,Z5810,Z1337,Z1337⟩,⟨(R u45 Z2298 45),(R Z6831 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3259,(R Z7609 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z483 u12 12),(R Z4885 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),(R Z6124 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R Z7013 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z7710 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z883,(R (R (R Z5233 u15 15) u79 79) u126 126),Z883,Z883⟩,⟨Z1730,(R Z6448 u64 64),Z1730,Z1730⟩,⟨Z2748,(R Z7231 u88 88),Z2748,Z2748⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4246 u15 15) u79 79) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z5554,Z1170,Z1170⟩,⟨(R (R Z2051 u36 36) u39 39),Z6664,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R u60 Z3009 60),(R Z7539 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,(R Z5984 u88 88),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R Z6882 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z7638 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5068 u15 15) u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z6210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z7084,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3645,(R Z7762 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5254 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1799 100),(R Z6482 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2785 u126 126),(R Z7312 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4024 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6538 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2841,Z7395,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z178 76),Z4406,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z1213 20),(R Z5633 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2162,(R Z6798 u104 104),Z2162,Z2162⟩,⟨(R u60 Z3068 60),(R Z7560 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z365,Z4809,Z365,Z365⟩,⟨(R u60 Z1417 60),(R Z6026 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6959 u88 88),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3422,(R Z7669 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5159,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1580 93),Z6380,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3729,(R Z7813 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4195 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5434,Z1107,Z1107⟩,⟨Z1948,Z6580,Z1948,Z1948⟩,⟨Z2871,(R Z7505 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z267,Z4518,Z267,Z267⟩,⟨(R u93 Z1293 93),Z5739,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z6817 u64 64),Z2240,Z2240⟩,⟨Z3183,(R Z7580 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z406,Z4844,Z406,Z406⟩,⟨(R u29 Z1471 29),Z6076,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2473,Z6986,Z2473,Z2473⟩,⟨Z3528,(R Z7685 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z5217 u15 15) u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6420 u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u100 Z2660 100),Z7205,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3816,(R Z7841 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R Z5488 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2959 60),(R Z7521 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z291,Z4695,Z291,Z291⟩,⟨Z1348,Z5856,Z1348,Z1348⟩,⟨(R u45 Z2308 45),(R Z6838 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3298,Z7620,Z3298,Z3298⟩⟩,⟨⟨(R u76 Z496 76),Z4890,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1493 93),Z6148,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z7019,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,Z7716,Z3615,Z3615⟩⟩,⟨⟨Z927,(R (R Z5238 u15 15) u79 79),Z927,Z927⟩,⟨Z1737,(R Z6456 u88 88),Z1737,Z1737⟩,⟨Z2757,Z7250,Z2757,Z2757⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4251 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),Z5572,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6677,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z3042,(R Z7543 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z332,(R (R Z4772 u15 15) u79 79),Z332,Z332⟩,⟨Z1388,Z5992,Z1388,Z1388⟩,⟨(R u109 Z2326 109),Z6903,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z7644 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z554,Z5090,Z554,Z554⟩,⟨(R u29 Z1509 29),Z6226,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3674,Z7776,Z3674,Z3674⟩⟩,⟨⟨Z988,(R (R (R Z5261 u15 15) u79 79) u106 106),Z988,Z988⟩,⟨(R u100 Z1847 100),(R (R Z6490 u64 64) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2808 u39 39),Z7317,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),(R (R Z5302 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6548,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2847,Z7492,Z2847,Z2847⟩⟩,⟨⟨Z194,Z4426,Z194,Z194⟩,⟨Z1217,Z5658,Z1217,Z1217⟩,⟨Z2199,Z6803,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7567 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z369,Z4817,Z369,Z369⟩,⟨(R u20 Z1424 20),Z6038,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2409 109),Z6969,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3452,(R Z7673 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5172 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z6392,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z7155,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,Z7818,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4202 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,(R Z5441 u126 126),Z1116,Z1116⟩,⟨Z1967,Z6596,Z1967,Z1967⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7509 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z276,(R Z4546 u126 126),Z276,Z276⟩,⟨Z1309,Z5746,Z1309,Z1309⟩,⟨(R u60 Z2245 60),(R Z6822 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3234 u64 64),Z7586,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z6086,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6990,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3540,Z7698,Z3540,Z3540⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),(R (R Z5222 u15 15) u79 79),(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6428,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z7211,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4231 u15 15) u79 79),Z87,Z87⟩,⟨(R Z1147 u88 88),(R Z5501 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6640,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7525,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z295,(R Z4730 u126 126),Z295,Z295⟩,⟨Z1355,Z5954,Z1355,Z1355⟩,⟨(R u109 Z2314 109),(R Z6861 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7626 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5058 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1497 93),Z6182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z7025,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7725,Z3620,Z3620⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5243 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z6464 u88 88) u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2772,Z7280,Z2772,Z2772⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R Z5582 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3047 u124 124),Z7547,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4778 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,(R Z6000 u104 104),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z6911,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R Z7651 u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z594 76),Z5101,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),Z6286,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),Z7093,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3690,(R Z7797 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1854 100),Z6500,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u103 Z2819 103),(R Z7336 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z3982 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4122 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5308 u15 15) u79 79) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z6556,Z1930,Z1930⟩,⟨Z2856,Z7496,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z227 65),(R Z4462 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1221,Z5694,Z1221,Z1221⟩,⟨Z2223,Z6807,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7571 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z373 16),Z4827,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1440,(R Z6054 u88 88),Z1440,Z1440⟩,⟨(R u109 Z2420 109),(R (R Z6974 u88 88) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,(R (R Z7677 u64 64) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z682 16),(R Z5181 u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u16 Z1620 16),(R Z6402 u88 88),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2612 113),Z7165,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3760,Z7825,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4208 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,Z5459,Z1120,Z1120⟩,⟨(R Z1971 u104 104),(R Z6608 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2927 113),Z7513,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,Z4608,Z283,Z283⟩,⟨Z1329,(R Z5798 u106 106),Z1329,Z1329⟩,⟨(R u100 Z2273 100),(R Z6826 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3244,Z7599,Z3244,Z3244⟩⟩,⟨⟨Z477,(R Z4874 u126 126),Z477,Z477⟩,⟨(R u93 Z1485 93),(R Z6098 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),(R Z7009 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3570,(R Z7705 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z7217,Z2731,Z2731⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4236 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,Z5536,Z1158,Z1158⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨Z299,Z4757,Z299,Z299⟩,⟨Z1359,Z5974,Z1359,Z1359⟩,⟨(R u109 Z2318 109),(R Z6873 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3315 u124 124),(R Z7633 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R (R Z5062 u15 15) u79 79),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u29 Z1501 29),Z6190,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z7034,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R Z7732 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z944 20),(R (R Z5249 u15 15) u79 79),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1791 u39 39),(R Z6472 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2781 u126 126),Z7307,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4336,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1205,(R Z5601 u106 106),Z1205,Z1205⟩,⟨Z2150,(R Z6719 u88 88),Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R Z7551 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z356,(R (R Z4783 u15 15) u79 79),Z356,Z356⟩,⟨Z1406,Z6008,Z1406,Z1406⟩,⟨(R u45 Z2335 45),(R Z6924 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,(R (R Z7661 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z601 76),Z5116,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1552 u126 126),(R Z6356 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2556 113),(R Z7107 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3708,(R Z7804 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5280 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1864 100),Z6510,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u103 Z2823 103),(R (R Z7342 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1002 20),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6530 u64 64),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u103 Z2833 103),(R (R Z7376 u64 64) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z172 76),Z4376,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1210,(R Z5623 u126 126),Z1210,Z1210⟩,⟨Z2159,Z6793,Z2159,Z2159⟩,⟨(R u60 Z3062 60),(R Z7556 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4806 u106 106),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1413,Z6020,Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R Z6951 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3386,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5142,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1564 29),(R Z6372 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z7120 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3719,(R Z7809 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z5426,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,(R Z6566 u64 64),Z1943,Z1943⟩,⟨(R Z2866 u64 64),(R Z7502 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z261,(R Z4506 u126 126),Z261,Z261⟩,⟨(R u93 Z1286 93),(R Z5733 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,Z6813,Z2237,Z2237⟩,⟨(R Z3180 u64 64),(R Z7576 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4837,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z6066,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u16 Z2453 16),(R Z6980 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3496,(R Z7682 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5213 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6412,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z7202,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3810,Z7834,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4218 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5477,Z1140,Z1140⟩,⟨(R Z1976 u104 104),(R Z6622 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2942,Z7518,Z2942,Z2942⟩⟩,⟨⟨Z288,(R Z4670 u106 106),Z288,Z288⟩,⟨Z1342,(R Z5839 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2302 45),Z6833,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3260,(R (R Z7611 u64 64) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4887 u106 106) u126 126),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),Z6126,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R Z7014 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,Z7712,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5234 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1733 u36 36),(R Z6450 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2749,(R Z7232 u88 88),Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4247 u15 15) u79 79) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,Z5555,Z1172,Z1172⟩,⟨(R (R Z2052 u36 36) u39 39),Z6668,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z3018,(R Z7540 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4769 u15 15) u79 79),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1381,Z5986,Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R Z6883 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R Z7640 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5069 u15 15) u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z7086,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3647,(R Z7769 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5256 u15 15) u79 79) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1800 100),(R Z6484 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2786 u126 126),Z7313,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1006 20),(R (R Z5298 u15 15) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1905 109),Z6542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2843,(R Z7489 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u100 Z180 100),(R Z4414 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1214 20),(R Z5645 u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨(R u60 Z3072 60),Z7564,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z366,(R Z4811 u126 126),Z366,Z366⟩,⟨(R u20 Z1418 20),(R Z6028 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2383 45),Z6961,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,(R Z7670 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5160,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1581 93),Z6382,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z7125,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R Z7815 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4196 u15 15) u79 79),Z35,Z35⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨Z1949,Z6584,Z1949,Z1949⟩,⟨Z2877,(R Z7506 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z269,(R Z4526 u106 106),Z269,Z269⟩,⟨(R u93 Z1299 93),Z5742,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,(R Z6818 u88 88),Z2241,Z2241⟩,⟨Z3211,Z7582,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z408 1),(R Z4847 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z6078,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u104 104),Z6987,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3531,(R (R Z7686 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z5218 u15 15) u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6422,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u100 Z2666 100),(R Z7207 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3817,(R Z7842 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R Z5489 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2022 103),Z6630,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2962 60),Z7522,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z292,(R Z4702 u126 126),Z292,Z292⟩,⟨Z1349,Z5859,Z1349,Z1349⟩,⟨(R u45 Z2310 45),(R Z6857 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3299,Z7621,Z3299,Z3299⟩⟩,⟨⟨(R u76 Z497 76),(R Z4896 u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1494 93),Z6150,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z7020,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7720,Z3617,Z3617⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5240 u15 15) u79 79) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1751 100),(R Z6458 u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2763,Z7254,Z2763,Z2763⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4252 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),Z5577,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2056 u36 36),Z6680,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3043,(R Z7544 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4773 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1391,Z5994,Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6904,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R Z7645 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z558,Z5093,Z558,Z558⟩,⟨(R u29 Z1510 29),(R Z6246 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z7090,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,Z7779,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5262 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1848 100),(R (R Z6492 u64 64) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2810 u39 39),Z7318,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1014 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 Z1917 109),Z6550,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2850,(R Z7493 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z195 1),(R Z4442 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1218 20),Z5662,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2209,Z6804,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7568 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),Z4821,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u60 Z1426 60),Z6046,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6971 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3454,(R Z7674 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5173 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z6396,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z7156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,Z7820,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4203 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,Z5445,Z1117,Z1117⟩,⟨Z1968,(R Z6600 u64 64),Z1968,Z1968⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7510 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z277,Z4550,Z277,Z277⟩,⟨Z1310,(R Z5748 u126 126),Z1310,Z1310⟩,⟨(R u60 Z2248 60),(R Z6823 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3235 u64 64),(R Z7587 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z455,(R Z4869 u106 106),Z455,Z455⟩,⟨(R u29 Z1480 29),Z6092,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6994,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3547,Z7699,Z3547,Z3547⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R (R Z5223 u15 15) u79 79),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),Z7212,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3824,(R Z7847 u64 64),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4232 u15 15) u79 79),Z88,Z88⟩,⟨Z1148,Z5502,Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),Z6644,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7528,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z296,(R (R Z4751 u15 15) u79 79),Z296,Z296⟩,⟨Z1356,Z5958,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7629 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z512,(R (R Z5059 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1498 93),Z6184,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z7028,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R Z7729 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z934,(R (R (R Z5245 u15 15) u79 79) u126 126),Z934,Z934⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6466 u88 88),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2773,Z7281,Z2773,Z2773⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z5589,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2128 109),Z6704,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3048 u124 124),Z7548,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4779 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1401,Z6002,Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z6914,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,(R Z7653 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z595 76),Z5103,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1531 93),Z6350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7094 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3691,(R Z7800 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5267 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1858 100),(R Z6502 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2820,(R Z7337 u88 88),Z2820,Z2820⟩,(R (R Z3983 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,Z6558,Z1931,Z1931⟩,⟨Z2859,Z7498,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),(R Z4464 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1225,(R Z5700 u126 126),Z1225,Z1225⟩,⟨Z2225,Z6808,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7572 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z380,Z4829,Z380,Z380⟩,⟨(R u76 Z1442 76),(R Z6056 u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6975 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3469,(R Z7678 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z696,(R (R Z5208 u15 15) u79 79),Z696,Z696⟩,⟨(R u16 Z1623 16),(R Z6404 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2613 113),(R Z7169 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3761,(R Z7826 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4209 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z5460,Z1121,Z1121⟩,⟨(R Z1972 u104 104),(R Z6610 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7514 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z284,(R Z4654 u106 106),Z284,Z284⟩,⟨Z1330,(R (R Z5800 u106 106) u126 126),Z1330,Z1330⟩,⟨(R u76 Z2275 76),(R Z6827 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3245,Z7600,Z3245,Z3245⟩⟩,⟨⟨Z478,Z4875,Z478,Z478⟩,⟨(R u93 Z1486 93),Z6114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z7010 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R Z7706 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5229 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6438,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,Z7224,Z2734,Z2734⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4238 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,Z5537,Z1161,Z1161⟩,⟨Z2045,Z6656,Z2045,Z2045⟩,⟨(R u60 Z3005 60),Z7536,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z300,Z4759,Z300,Z300⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6874,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7635 u88 88) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5064 u15 15) u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),Z6194,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z7054,Z2522,Z2522⟩,⟨Z3641,(R Z7742 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z962,(R (R (R Z5251 u15 15) u79 79) u106 106),Z962,Z962⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6474 u88 88),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R Z2782 u126 126),(R Z7308 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4351,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1206 20),Z5603,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2151,(R Z6723 u104 104),Z2151,Z2151⟩,⟨(R u60 Z3055 60),Z7552,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z358 16),Z4799,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1407,Z6010,Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z6925,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,(R (R Z7662 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z605 76),Z5121,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3710,(R Z7805 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5281 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6512,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7362 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4016,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z5294 u15 15) u79 79) u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6534,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2835,Z7380,Z2835,Z2835⟩⟩,⟨⟨(R u100 Z174 100),Z4378,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1211,Z5624,Z1211,Z1211⟩,⟨Z2160,(R Z6794 u88 88),Z2160,Z2160⟩,⟨(R u60 Z3066 60),Z7558,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z363,Z4807,Z363,Z363⟩,⟨Z1414,Z6022,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6952,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,(R Z7667 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5143,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1566 29),Z6374,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z7121,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3722,(R Z7810 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5427,Z1091,Z1091⟩,⟨Z1945,(R Z6572 u104 104),Z1945,Z1945⟩,⟨Z2867,(R Z7503 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z262,Z4510,Z262,Z262⟩,⟨(R u93 Z1287 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,Z6815,Z2238,Z2238⟩,⟨(R Z3181 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4840,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R Z6070 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2456 u64 64),(R (R Z6981 u64 64) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R Z7683 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5215 u15 15) u79 79) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1654 u88 88),Z6416,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,(R Z7203 u88 88),Z2628,Z2628⟩,⟨Z3811,Z7835,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4219 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5479 u126 126),Z1141,Z1141⟩,⟨(R u103 Z2016 103),(R Z6624 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2946,Z7519,Z2946,Z2946⟩⟩,⟨⟨Z289,Z4690,Z289,Z289⟩,⟨Z1344,(R (R Z5845 u106 106) u126 126),Z1344,Z1344⟩,⟨(R u45 Z2303 45),Z6834,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3261,Z7615,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z488 76),(R Z4888 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z6130,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z7016,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7713,Z3613,Z3613⟩⟩,⟨⟨Z908,(R (R Z5235 u15 15) u79 79),Z908,Z908⟩,⟨(R Z1735 u36 36),(R Z6452 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2750,(R Z7235 u88 88),Z2750,Z2750⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4248 u15 15) u79 79) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R Z5568 u106 106),Z1186,Z1186⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6670 u64 64),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z3037,(R Z7541 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z329,(R (R Z4770 u15 15) u79 79),Z329,Z329⟩,⟨Z1382,Z5988,Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z6889 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z7641 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5071 u15 15) u79 79) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),Z6214,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z7087 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3651,(R Z7774 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5257 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),(R Z6486 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2787,Z7314,Z2787,Z2787⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1007 20),(R (R Z5299 u15 15) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1906 109),Z6544,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2844,Z7490,Z2844,Z2844⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4420,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1215,(R Z5648 u126 126),Z1215,Z1215⟩,⟨Z2197,Z6800,Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7565 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),Z4812,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1420 60),Z6030,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2385 45),(R Z6963 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,(R Z7671 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5163 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),Z6386,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),Z7126,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R (R Z7816 u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4198 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5438,Z1111,Z1111⟩,⟨Z1956,Z6588,Z1956,Z1956⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7507 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z270,Z4535,Z270,Z270⟩,⟨Z1304,Z5743,Z1304,Z1304⟩,⟨Z2242,(R Z6819 u88 88),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7583,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z6080,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6988,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3533,(R (R Z7687 u64 64) u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z5220 u15 15) u79 79) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6424,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7209,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3818,Z7843,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z5494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6632,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2965,(R Z7523 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z293,Z4707,Z293,Z293⟩,⟨Z1353,(R Z5864 u126 126),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z6858 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3300,(R Z7622 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u76 Z499 76),(R Z4899 u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),(R Z6168 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R Z7021 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,Z7721,Z3618,Z3618⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5241 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6460 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2764,Z7262,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R Z5579 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6682,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,(R (R Z7545 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4775 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨Z2329,Z6907,Z2329,Z2329⟩,⟨Z3337,(R Z7646 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z564 u79 79),Z5096,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),Z6254,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z7091,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,Z7789,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5263 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1852 100),Z6494,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u103 Z2816 103),(R Z7319 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1042,Z1042⟩,⟨Z1924,Z6552,Z1924,Z1924⟩,⟨Z2852,Z7494,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),(R Z4444 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1219 20),Z5675,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2210,(R Z6805 u64 64),Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7569 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z4822,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6050,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2411 109),(R Z6972 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R Z7675 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5176 u106 106) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1604 u79 79),(R Z6398 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,Z7821,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4204 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5449,Z1118,Z1118⟩,⟨Z1969,(R Z6604 u104 104),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z281,(R Z4596 u106 106),Z281,Z281⟩,⟨Z1315,(R Z5796 u106 106),Z1315,Z1315⟩,⟨(R u60 Z2254 60),(R Z6824 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3242,Z7588,Z3242,Z3242⟩⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨(R u29 Z1483 29),Z6094,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6998,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3564,Z7700,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5224 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),Z7213,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3826,(R Z7848 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4234 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,Z5516,Z1154,Z1154⟩,⟨(R (R u103 Z2028 103) u104 104),Z6646,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7531 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z297,Z4753,Z297,Z297⟩,⟨Z1357,Z5962,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z6868 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7631 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z5060 u15 15) u79 79),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1499 93),(R Z6186 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7730,Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R Z5246 u15 15) u79 79),Z936,Z936⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6468 u88 88),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2776,Z7284,Z2776,Z2776⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5593,Z1203,Z1203⟩,⟨(R Z2133 u106 106),(R Z6705 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7549,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z353,(R (R Z4780 u15 15) u79 79),Z353,Z353⟩,⟨Z1402,Z6004,Z1402,Z1402⟩,⟨(R u45 Z2333 45),(R Z6920 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,(R Z7658 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z599 76),Z5106,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1532 93),Z6352,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R Z7099 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3696,(R Z7801 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z995 20),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1859 100),(R Z6504 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u103 Z2821 103),(R Z7340 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z3984 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4124 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6560,Z1936,Z1936⟩,⟨(R Z2862 u64 64),Z7499,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4466,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5701,Z1254,Z1254⟩,⟨Z2229,(R Z6810 u104 104),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7573 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4831 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1445 76),Z6058,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2435,(R Z6976 u88 88),Z2435,Z2435⟩,⟨Z3470,(R Z7679 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z714,(R (R Z5209 u15 15) u79 79),Z714,Z714⟩,⟨(R Z1628 u64 64),Z6406,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2614 113),Z7170,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3762,Z7830,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4210 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R Z5474 u106 106),Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z6614 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2933 113),Z7515,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z285,(R Z4655 u106 106),Z285,Z285⟩,⟨Z1333,Z5807,Z1333,Z1333⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6828 u64 64) u88 88),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3246,(R Z7606 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z479,(R Z4883 u106 106),Z479,Z479⟩,⟨(R u93 Z1487 93),Z6120,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z7011 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7708 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5230 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2736,Z7225,Z2736,Z2736⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4239 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5538,Z1167,Z1167⟩,⟨Z2046,Z6658,Z2046,Z2046⟩,⟨(R u60 Z3006 60),Z7537,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4761 u106 106),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1363,Z5980,Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z6876,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z7636 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R (R Z5066 u15 15) u79 79) u106 106),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1503 29),(R Z6202 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),Z7082,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R (R Z7747 u64 64) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z979,(R (R Z5252 u15 15) u79 79),Z979,Z979⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z6476 u88 88),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2783,Z7309,Z2783,Z2783⟩,Z3879⟩⟩,⟨⟨⟨Z139,(R Z4362 u126 126),Z139,Z139⟩,⟨(R u20 Z1207 20),Z5604,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2152,(R Z6740 u104 104),Z2152,Z2152⟩,⟨(R u60 Z3056 60),Z7553,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z359,Z4800,Z359,Z359⟩,⟨Z1408,Z6012,Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z6930,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R (R Z7663 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z606 76),Z5129,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1554 29),Z6366,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),(R Z7115 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3715,(R Z7806 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6514,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u103 Z2830 103),Z7367,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30844 ok30844)
