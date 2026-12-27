import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1008893184392740894) (lf 303139) (lf 303139)) (node (lf 119310502125705) (lf 1153056753933271052) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023)) (node (node (lf 40133852274697) (lf 918844288233209928) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 738675560435449868) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 1098987168514752544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711436585126035516)) (node (node (lf 6420178585566483398790) (lf 116558433779736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669463) (lf 17181138976) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353237) (lf 9076897063737167347768) (lf 16980353237) (lf 16980353237)) (lf 3522863)) (node (node (lf 711652314142883974) (lf 123156845821996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564847) (lf 16846274670) (lf 1564847) (lf 1564847)) (lf 15369543845) (lf 3178857))) (node (node (node (lf 1204363) (lf 704579) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 7379517380278345973806) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 82473304375316) (lf 1679437) (lf 1679437)) (lf 8389566579)) (node (node (lf 13490004101) (lf 6715299469142098378768) (lf 13490004101) (lf 13490004101)) (node (lf 26941189365777) (lf 1130537656284774412) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510288981) (lf 8707691955289546227748) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 26940249612297) (lf 774702704563159064) (lf 26940249612297) (lf 26940249612297)) (node (lf 1515703) (lf 1107975678689460260) (lf 1515703) (lf 1515703)) (node (lf 12986944728738600517664) (lf 1153040265150922822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359035)) (node (node (lf 31338296188949) (lf 12080300084) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 76974940848136) (lf 680003) (lf 680003)) (lf 16577847527) (lf 3449251))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 15637880999) (lf 9298167918430513791028) (lf 15637880999) (lf 15637880999)) (node (lf 61028197523471) (lf 17181081620) (lf 61028197523471) (lf 61028197523471)) (lf 2023543)) (node (node (lf 9887797105876965343236) (lf 6420178585559972954128) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 1071941932995690510) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 118758396592166) (lf 761939) (lf 761939)) (lf 3522827)) (node (node (lf 46732801155093) (lf 9297978751853001097240) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 891813891691561016) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1153056759033544792) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 101715094446217) (lf 13690847308) (lf 101715094446217) (lf 101715094446217)) (node (lf 7822338331541218279556) (lf 108860778528776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3539327))) (node (node (node (lf 4764852231) (lf 918833290969448500) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 698136016694919176) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530437) (lf 1153040261929697302) (lf 119311307530437) (lf 119311307530437)) (lf 7852597337)) (node (node (lf 1171471) (lf 7379517363785671557136) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1130511268676403222) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 16509747248) (lf 2056403) (lf 2056403)) (lf 3178785)) (node (node (lf 30238650343447) (lf 100066161770526) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 13288824902) (lf 8389107765) (lf 8389107765)) (lf 7047258181) (lf 3359067)) (node (node (lf 86441664369572614550798358) (lf 8264916051025648255006) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 90169349013516) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 89620398850072)))) (node (node (node (node (lf 90119) (lf 13423108168) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 783720898397323308) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (lf 17248936169)) (node (node (lf 9740205143286557491204) (lf 112163272900684) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 828747552983023628) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038389123694614) (lf 15972810784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872513900345000124)) (node (node (lf 783713206245908614) (lf 6346391613663047041048) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925142) (lf 891802896575283236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 129755526299716) (lf 6510338127) (lf 6510338127)) (lf 3260721)) (node (node (lf 819742003734659206) (lf 109962840309806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 16846340214) (lf 12819226783) (lf 12819226783)) (lf 7047274567) (lf 3342697))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 9298059828740921819182) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 90169885884436) (lf 112713566560397) (lf 112713566560397)) (lf 8389566517)) (node (node (lf 13490135177) (lf 86871082516496) (lf 13490135177) (lf 13490135177)) (node (lf 167129056116752) (lf 698140415144149006) (lf 167129056116752) (lf 167129056116752)) (node (lf 6510288921) (lf 118758262374436) (lf 6510288921) (lf 6510288921)) (lf 3293443)) (node (node (lf 9731948684) (lf 7527055291976643887128) (lf 9731948684) (lf 9731948684)) (node (lf 12416622745) (lf 891803996086911014) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490649) (lf 129756868477016) (lf 141302345490649) (lf 141302345490649)) (lf 3350935)) (node (node (lf 31338296188937) (lf 112162400469046) (lf 31338296188937) (lf 31338296188937)) (node (lf 1728707) (lf 675614714117668872) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 3219847))) (node (node (node (lf 10000375941) (lf 107213927071788) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 9298059833138968330294) (lf 15637717129) (lf 15637717129)) (node (lf 5839167571) (lf 10066591766) (lf 5839167571) (lf 5839167571)) (lf 7986667575)) (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 738675560972320788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778267) (lf 9076897053841562697766) (lf 778267) (lf 778267)) (lf 3244303)) (node (node (lf 117110136283283) (lf 918817892102406168) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1107986673805738040) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1153056760509939822) (lf 1990887) (lf 1990887)) (lf 3408207)) (node (node (lf 828746454143238280) (lf 138552156323916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 10939924496))) (node (node (node (lf 9597689991) (lf 954870335466537012) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 738675560167014408) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771141) (lf 11006148640) (lf 134704738771141) (lf 134704738771141)) (lf 1693418338862825560)) (node (node (lf 25840603750411) (lf 1008885487811280912) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 90170355646496) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 140753998102576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195173)) (node (node (lf 47832447049751) (lf 116558836432926) (lf 47832447049751) (lf 47832447049751)) (node (lf 2072765) (lf 1098987171132375110) (lf 2072765) (lf 2072765)) (lf 7315693605) (lf 3490139)) (node (node (lf 855771350710796430) (lf 7527082316872943042590) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745223) (lf 9395634188) (lf 57730333745223) (lf 57730333745223)) (lf 15906480301) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 13690830915) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 7379517379178834346028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044945627757707400) (lf 9076689875064563744782) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17181819112)) (node (node (lf 9731907719) (lf 1135023667417153620) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 10403020812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106603545) (lf 1098997064119549984) (lf 48934106603545) (lf 48934106603545)) (lf 210014640652350)) (node (node (lf 18143082831885) (lf 7526983234382605828120) (lf 18143082831885) (lf 18143082831885)) (node (lf 31339772813337) (lf 16845668388) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 17181474884) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 31337759301653) (lf 11677646894) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750240579768) (lf 1108004265991782488) (lf 140750240579768) (lf 140750240579768)) (lf 7449927719) (lf 3211631))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 1008901980485763118) (lf 15503515783) (lf 15503515783)) (node (lf 1062970472097464516) (lf 9932505108) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664576213)) (node (node (lf 80396297311661228071944203) (lf 100065222246416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12148170899) (lf 747682759824424974) (lf 12148170899) (lf 12148170899)) (node (lf 119311307448473) (lf 134151425392676) (lf 119311307448473) (lf 119311307448473)) (lf 3482023)) (node (node (lf 1543675923) (lf 7379508360984463310872) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 1130537658029604902) (lf 499763) (lf 499763)) (node (lf 140752589668572) (lf 134155988795496) (lf 140752589668572) (lf 140752589668572)) (lf 3227973)) (node (node (lf 84628054252200188107210772) (lf 123157516910646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926090784102505085681668) (lf 9127067656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257865) (lf 3441021))) (node (node (node (lf 13221666949) (lf 1135014320024813612) (lf 13221666949) (lf 13221666949)) (node (lf 127554490237064) (lf 1008906378532208694) (lf 127554490237064) (lf 127554490237064)) (node (lf 1744981) (lf 101165136543766) (lf 1744981) (lf 1744981)) (lf 135805928259766)) (node (node (lf 112711552868493) (lf 783705505771405328) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 891797948303196180) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1107986671322202160) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 954846693886673028) (lf 954846689524039704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466539) (lf 16845930564) (lf 1466539) (lf 1466539)) (lf 1925315) (lf 3375445)) (node (node (lf 1269787) (lf 16912449614) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1153055654153191432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13429788191944845590604) (lf 819744752043212816))) (node (node (node (lf 10134610055) (lf 1135014320561684532) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 16845438984) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834406084) (lf 1062940778772611104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693417238545760312)) (node (node (lf 81605370723237347941498886) (lf 86871619387416) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 138001863180320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 9076689898154307928120) (lf 8389402717) (lf 8389402717)) (lf 3162407)) (node (node (lf 87421443301523) (lf 95669054717996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 140750777180230) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3440993)) (node (node (lf 18144022437905) (lf 819741999371829278) (lf 18144022437905) (lf 18144022437905)) (node (lf 48933166948361) (lf 108861046964236) (lf 48933166948361) (lf 48933166948361)) (lf 9298226494919463764140) (lf 10603749406)))) (node (node (node (node (lf 1138823) (lf 14228414548) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 900814489246040108) (lf 15369347237) (lf 15369347237)) (node (lf 7181279307) (lf 134149948997646) (lf 7181279307) (lf 7181279307)) (lf 16577896691)) (node (node (lf 9731907717) (lf 5829855753602429288464) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260774) (lf 1062934733606715404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401673) (lf 91270471270436) (lf 5973401673) (lf 5973401673)) (lf 17249050849)) (node (node (lf 26940249612303) (lf 8264852997332330070040) (lf 26940249612303) (lf 26940249612303)) (node (lf 1405154423445291032) (lf 1071946881670430756) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778271) (lf 130855172161606) (lf 778271) (lf 778271)) (lf 3506487)) (node (node (lf 48930482233367) (lf 109963242962996) (lf 48930482233367) (lf 48930482233367)) (node (lf 17181409464) (lf 1108016360619688046) (lf 17181409464) (lf 17181409464)) (lf 16040927463) (lf 3252619))) (node (node (node (lf 2483134469) (lf 810742495423397932) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 7822338320538517733428) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 107762072190996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980596)) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 1130511268139532302) (lf 16308920467) (lf 16308920467)) (node (lf 119311240331416) (lf 1153055656032239652) (lf 119311240331416) (lf 119311240331416)) (lf 3227913)) (node (node (lf 1220629) (lf 7527091320773662916632) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 138004682096688) (lf 516123) (lf 516123)) (node (lf 827459) (lf 135255768875116) (lf 827459) (lf 827459)) (lf 3227975)) (node (node (lf 101715094462613) (lf 116561655005256) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747322053) (lf 9127198728) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 3408255))) (node (node (node (lf 1543577607) (lf 900827139535339566) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 1008916274136924232) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 127553416003606) (lf 64327135043605) (lf 64327135043605)) (lf 7986913337)) (node (node (lf 7527046280383705464964) (lf 810727102998806544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 738675561106538518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 14496235568) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 954862087250813060) (lf 1134990677303279640) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056347) (lf 1130537660042870852) (lf 2056347) (lf 2056347)) (lf 8929278100447367282850) (lf 3408215)) (node (node (lf 1269907) (lf 15033172054) (lf 1269907) (lf 1269907)) (node (lf 109964519030918) (lf 76969035431948) (lf 109964519030918) (lf 109964519030918)) (lf 15906726061) (lf 878296495538143256))) (node (node (node (lf 13355901063) (lf 100066497577014) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 1130484879725854732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834291348) (lf 12348489760) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2072701)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669491) (lf 127553751547936) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305045) (lf 135252279214136) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 100615582834823) (lf 112161729380396) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228243487) (lf 16846225512) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3539297)) (node (node (lf 1297054836638023696) (lf 1008893184392675358) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 119310502125765) (lf 129751768203276) (lf 119310502125765) (lf 119310502125765)) (lf 7449927727) (lf 13087637548))))) (node (node (node (node (node (lf 90117) (lf 13087703092) (lf 90117) (lf 90117)) (node (lf 319523) (lf 6641611587432091074604) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 82472901722126) (lf 128106595147913) (lf 128106595147913)) (lf 131407344877742)) (node (node (lf 9739988966106397196292) (lf 109962102161480) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941189349415) (lf 1130493675819008012) (lf 26941189349415) (lf 26941189349415)) (node (lf 103366625961301253300994070) (lf 14496235552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 14020088509751603462204)) (node (node (lf 711647915559436422) (lf 10201251864) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968320663) (lf 747687708499165220) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 108864805060676) (lf 16980353229) (lf 16980353229)) (lf 3178801)) (node (node (lf 819742003801809042) (lf 138550008840236) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564831) (lf 16375832692) (lf 1564831) (lf 1564831)) (lf 1892455) (lf 3211625))) (node (node (node (lf 1335435) (lf 1597526) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 819750794927980590) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 9002686729286012026900) (lf 59928551661581) (lf 59928551661581)) (lf 7852679253)) (node (node (lf 10268844169) (lf 7379382255796850196496) (lf 10268844169) (lf 10268844169)) (node (lf 167129056133164) (lf 1107970729880502284) (lf 167129056133164) (lf 167129056133164)) (node (lf 53332287332377) (lf 9002839860469435924516) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 79724190736521) (lf 8264916047727113371672) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 140748495478820) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348640) (lf 9076897071433748742214) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391803)) (node (node (lf 31337759285257) (lf 123157382692916) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 78074452492296) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 3506553))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 900819986267308086) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339946054) (lf 9003074038853966594068) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 974935)) (node (node (lf 9887797121270128132100) (lf 7379409277394614468624) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 1130534357884059662) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 129753513033766) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 10182981044251920580612) (lf 900803493592891416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548459) (lf 12349300792) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1153055660864077932) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 119307280490633) (lf 116561923440716) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412634141899923931268) (lf 9076689871766028861448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726059) (lf 116561319460899))) (node (node (node (lf 2617434119) (lf 918841538447507508) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 698139315229851656) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530389) (lf 9076897045045469675542) (lf 119311307530389) (lf 119311307530389)) (lf 7852597305)) (node (node (lf 25840603766799) (lf 8264961079325340647440) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796951) (lf 891797948437413910) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728667) (lf 140751984590896) (lf 1728667) (lf 1728667)) (lf 3244321)) (node (node (lf 47830836387863) (lf 109961766567966) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 16845946950) (lf 8389107757) (lf 8389107757)) (lf 7047258149) (lf 3391835)) (node (node (lf 86441664369572614550798350) (lf 783713201815928862) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 48933166964805) (lf 9002749775282748817420) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 107212584894488)))) (node (node (node (node (lf 548871) (lf 13422362691) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 7527082324569524437036) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 828740400520232974) (lf 128107668906121) (lf 128107668906121)) (lf 17248919785)) (node (node (lf 9740205143287027277830) (lf 1135019269370642508) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 882790748511567884) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 16375513120) (lf 1777753) (lf 1777753)) (lf 9445872513899808129212)) (node (node (lf 783713206178758790) (lf 6420178589958019465240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 1130512369127571492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 130855037943876) (lf 794719) (lf 794719)) (lf 3309873)) (node (node (lf 1253401) (lf 112161863598126) (lf 1253401) (lf 1253401)) (node (lf 17248542905) (lf 2097307) (lf 17248542905) (lf 17248542905)) (lf 7047274535) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 16912449571) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 95663283617838) (lf 11745419399) (lf 11745419399)) (node (lf 121509793800333) (lf 8707601874500905631764) (lf 121509793800333) (lf 121509793800333)) (lf 7852564533)) (node (node (lf 7379382255801213173892) (lf 94567664025616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 85221680873486) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 127554355527716) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 9731948680) (lf 783709903281045528) (lf 9731948680) (lf 9731948680)) (node (lf 12416622745) (lf 11141341222) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474265) (lf 134154915053656) (lf 141302345474265) (lf 141302345474265)) (lf 3547567)) (node (node (lf 48930482233353) (lf 12214452278) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412161093) (lf 82472499068936) (lf 46734412161093) (lf 46734412161093)) (lf 15503777959) (lf 3375485))) (node (node (node (lf 11074117765) (lf 94568939438124) (lf 11074117765) (lf 11074117765)) (node (lf 15637880969) (lf 918834385313693750) (lf 15637880969) (lf 15637880969)) (node (lf 16309199059) (lf 90170020102166) (lf 16309199059) (lf 16309199059)) (lf 16577872102)) (node (node (lf 112711552835723) (lf 6715398548333900709904) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 85222083657748) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765570287955020955674) (lf 1153055656166457382) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195157)) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564843) (lf 891820488761327684) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 1153056760912593012) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 972878684850667668) (lf 14227767374) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 47834058006599) (lf 135249057988616) (lf 47834058006599) (lf 47834058006599)) (lf 68726792478765) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 98966985949236) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 85221278351368) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307415701) (lf 1062939679260966944) (lf 119311307415701) (lf 119311307415701)) (lf 1693418338862825528)) (node (node (lf 43432789794827) (lf 1134986279256702992) (lf 43432789794827) (lf 43432789794827)) (node (lf 30239992635415) (lf 91269867290656) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 107764488110136) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 84022336846697872777953286) (lf 10603905054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 1130537660177088582) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3318163)) (node (node (lf 999903581552459926) (lf 810734799580200990) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964745) (lf 1098955282677366796) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590573) (lf 1134996726496591896)))) (node (node (node (node (lf 1204357) (lf 13691805772) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 7527091331768779194412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296258696) (lf 118756785979406) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 17181802728)) (node (node (lf 110510650499207) (lf 138549404860502) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943849737030778894) (lf 16845471756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348809) (lf 1099008059235991584) (lf 53332287348809) (lf 53332287348809)) (lf 210014640521278)) (node (node (lf 26939175854093) (lf 711652309242986520) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 1044925283906158628) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 118760544075846) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 48929945346069) (lf 123156980039726) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750240579768) (lf 1130537662458789992) (lf 140750240579768) (lf 140750240579768)) (lf 7986798663) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1134996726899245086) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 7379517383576880857140) (lf 100617059360903) (lf 100617059360903)) (node (lf 990904631520952460) (lf 140747420860436) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104664461525)) (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 85221681004558) (lf 16308936883) (lf 16308936883)) (node (lf 123709622395033) (lf 135250937036836) (lf 123709622395033) (lf 123709622395033)) (lf 3547567)) (node (node (lf 10134659219) (lf 810731501582188568) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 1107976778201088038) (lf 499739) (lf 499739)) (node (lf 140752589668568) (lf 135255500439656) (lf 140752589668568) (lf 140752589668568)) (lf 3293509)) (node (node (lf 84628054252200188107210760) (lf 138550679928886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681079912863791333380) (lf 90169080578056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908967) (lf 3506557))) (node (node (node (lf 13221798021) (lf 810743601377476654) (lf 13221798021) (lf 13221798021)) (node (lf 127555698213000) (lf 1008906378532274230) (lf 127555698213000) (lf 127555698213000)) (node (lf 46734814781461) (lf 9076626829067826954262) (lf 46734814781461) (lf 46734814781461)) (lf 16577773750)) (node (node (lf 112711552835717) (lf 8264925050528321617936) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 10403086356) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 13153894448) (lf 2056413) (lf 2056413)) (lf 3490073)) (node (node (lf 954862087250813074) (lf 83568655712280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466523) (lf 1071964473856475204) (lf 1466523) (lf 1466523)) (lf 1925283) (lf 3391829)) (node (node (lf 253979) (lf 14227783764) (lf 253979) (lf 253979)) (node (lf 98531217821732469624815622) (lf 78074720927756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13429720636300764741676) (lf 878301992559493136))) (node (node (node (lf 11208351879) (lf 900827140072210486) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 1071941932593037320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002018649834406036) (lf 393248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072827)) (node (node (lf 87420906365067) (lf 94568200896536) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104703966975552176150) (lf 138001997414432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 118759604551736) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 100615582834835) (lf 98967589650476) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 14496784472) (lf 4228309039) (lf 4228309039)) (lf 16443580645) (lf 3473761)) (node (node (lf 53328528793625) (lf 8264961087021922041886) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259970569) (lf 9076689873965052117004) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 8265060173910305767468) (lf 12148056197) (lf 12148056197)) (node (lf 5302214667) (lf 135249460641806) (lf 5302214667) (lf 5302214667)) (lf 16577880275)) (node (node (lf 110510650499205) (lf 6346364587667236257808) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071952929991475342) (lf 1130533258238197772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106505241) (lf 11006246948) (lf 48934106505241) (lf 48934106505241)) (lf 2105597)) (node (node (lf 18143082815497) (lf 9297870665461944008728) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416639157) (lf 1130534359360454692) (lf 12416639157) (lf 12416639157)) (node (lf 15101321375) (lf 135253218738246) (lf 15101321375) (lf 15101321375)) (lf 3522871)) (node (node (lf 31337759301641) (lf 112162266251316) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 1130538762373087342) (lf 565315) (lf 565315)) (lf 16577798375) (lf 3375481))) (node (node (node (lf 4630618117) (lf 878300894926897196) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 918833285802065972) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097415308) (lf 108861583835156) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1135041812513849524)) (node (node (lf 1155085) (lf 9664380944) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 891797947900542990) (lf 1482805) (lf 1482805)) (node (lf 123159866572952) (lf 11140464678) (lf 123159866572952) (lf 123159866572952)) (lf 3293449)) (node (node (lf 29138736029715) (lf 7822239225953552613400) (lf 29138736029715) (lf 29138736029715)) (node (lf 417835) (lf 134150821412912) (lf 417835) (lf 417835)) (node (lf 843843) (lf 17181802604) (lf 843843) (lf 843843)) (lf 3260743)) (node (node (lf 101715094462601) (lf 13422477384) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 140746615554056) (lf 125907840344261) (lf 125907840344261)) (lf 1908937) (lf 3441023))) (node (node (node (lf 2617319431) (lf 107214061289518) (lf 2617319431) (lf 2617319431)) (node (lf 3154468875) (lf 123151745466446) (lf 3154468875) (lf 3154468875)) (node (lf 102762974726248130400632852) (lf 129752439291926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815065)) (node (node (lf 918828891648401546) (lf 7822230214356251344912) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759956) (lf 747682760361295894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 15570108464) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 1237015) (lf 94568603549726) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 1107993270875504708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876069) (lf 3424599)) (node (node (lf 1269899) (lf 16912449622) (lf 1269899) (lf 1269899)) (node (lf 1035937878814244998) (lf 9395503116) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104127639725) (lf 810737553325326360))) (node (node (node (lf 13356032135) (lf 107214598225974) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 698140415009931276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 1062950674377408544) (lf 65426915254343) (lf 65426915254343)) (lf 1711436585663037532)) (node (node (lf 96217938927759) (lf 109961363914776) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015777091751) (lf 138004279394336) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 17181376568) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 100615985488019) (lf 11543363628) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 15838961772) (lf 516143) (lf 516143)) (lf 15906676901) (lf 3162467)) (node (node (lf 10625756950164884619280) (lf 1134993975838097438) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128106595147973) (lf 130851279847436) (lf 128106595147973) (lf 128106595147973)) (lf 7449731119) (lf 11678277678))))) (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 7379481350381815316524) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 9529720846) (lf 128107668906181) (lf 128107668906181)) (lf 16040960233)) (node (node (lf 79791760533807327459983364) (lf 109962102227016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189316623) (lf 747682759690207244) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151126) (lf 15570108448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 783705509597364358) (lf 123155503644696) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010591510958326464662) (lf 828752501791981604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 118760409858116) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 819738705199775878) (lf 98967723868206) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819292335) (lf 16846323828) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3260777))) (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 819750795464851502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153092) (lf 9932374036) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7852679221)) (node (node (lf 110511187435657) (lf 684626313432203280) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369121227842879504) (lf 140746883817484) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973385241) (lf 107763145932836) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 79724123619464) (lf 9297933715856727310360) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639129) (lf 91269867372582) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315872) (lf 1153056757825585222) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440955)) (node (node (lf 48929945329673) (lf 138550545711156) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 81372987424776) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 3539321))) (node (node (node (lf 11074084997) (lf 918841537910636588) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 900819986804178998) (lf 12416491657) (lf 12416491657)) (node (lf 12322848423038629232654) (lf 9076897043945958047764) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 974903)) (node (node (lf 9887797121270329483268) (lf 8264852992934283558928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337380) (lf 140747891392526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761883) (lf 135251071254566) (lf 761883) (lf 761883)) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 900803494129762328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 1071957876786708536) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 9076897093423981297774) (lf 1876131) (lf 1876131)) (lf 3490125)) (node (node (lf 119309428007061) (lf 13690912844) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670170696942895236) (lf 118756383326216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 734170311808974864))) (node (node (node (lf 4764917767) (lf 98966985883700) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 698140414741495816) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 1153056754604359702) (lf 121510599237829) (lf 121510599237829)) (lf 7852466233)) (node (node (lf 43432789811215) (lf 900799095546380304) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772698647) (lf 10403102742) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 1108019656671526960) (lf 2056395) (lf 2056395)) (lf 3277089)) (node (node (lf 47832447000599) (lf 112160789856286) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548469) (lf 1071965573368102982) (lf 1548469) (lf 1548469)) (lf 7852630117) (lf 3440987)) (node (node (lf 86441664369572064459407374) (lf 783713202352799774) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259987013) (lf 6789149493632830849036) (lf 57729259987013) (lf 57729259987013)) (lf 16980484301) (lf 954870333587488792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423370312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 810742496698466348) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 9529851918) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15973843176)) (node (node (lf 9740205143287027277828) (lf 138551552344142) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 1130511268005314572) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 16509747232) (lf 53332287348821) (lf 53332287348821)) (lf 9335178535360133824700)) (node (node (lf 1187857) (lf 6715326495137909162008) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 11006148635) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 134153572876356) (lf 6510338079) (lf 6510338079)) (lf 3375413)) (node (node (lf 18143619768341) (lf 11677581358) (lf 18143619768341) (lf 18143619768341)) (node (lf 17248526521) (lf 2097403) (lf 17248526521) (lf 17248526521)) (lf 7986864231) (lf 3195245))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 1008901980485697582) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1153011674492731412) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461)) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 137998239006734) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 129753378816036) (lf 123709622493385) (lf 123709622493385)) (lf 3416479)) (node (node (lf 9731932296) (lf 783709903817916440) (lf 9731932296) (lf 9731932296)) (node (lf 1515673) (lf 16845684774) (lf 1515673) (lf 1515673)) (node (lf 123709958095064) (lf 135254426697816) (lf 123709958095064) (lf 123709958095064)) (lf 3178821)) (node (node (lf 48932092911641) (lf 116560447045686) (lf 48932092911641) (lf 48932092911641)) (node (lf 55531042086981) (lf 8707538817509052563464) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 8265060179407863906358) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916691) (lf 91269531746326) (lf 14295916691) (lf 14295916691)) (lf 135805928259766)) (node (node (lf 95117487743109) (lf 7379481334988652527632) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 882790749048438804) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 1153056755678101542) (lf 1827037) (lf 1827037)) (lf 3162391)) (node (node (lf 117110136316053) (lf 918817892639277080) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564827) (lf 1130512371275055172) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 3490127)) (node (node (lf 972878684850667656) (lf 704590) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 56630687948871) (lf 17180983304) (lf 56630687948871) (lf 56630687948871)) (lf 68726792429613) (lf 783715955024183312))) (node (node (node (lf 11208302727) (lf 1008905283517022260) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 882790748243132424) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771093) (lf 140748494503968) (lf 134704738771093) (lf 134704738771093)) (lf 1693418338862694456)) (node (node (lf 43433863667727) (lf 9298113855443775946768) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 10402267168) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 9076680890955053170744) (lf 6510321749) (lf 6510321749)) (lf 3309861)) (node (node (lf 84023517438318590189256710) (lf 123155906297886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 1107994370387132486) (lf 16980091061) (lf 16980091061)) (lf 7852564517) (lf 3375457)) (node (node (lf 999903581552459918) (lf 810734800117071902) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259986953) (lf 140746883989516) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845) (lf 1135014318682636312)))) (node (node (node (node (lf 1335429) (lf 639043) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 8264961094718503436332) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874296242312) (lf 127552879132686) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1990771)) (node (node (lf 10268778631) (lf 1135030262339436640) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 972862741059141644) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288983) (lf 140753461166112) (lf 6510288983) (lf 6510288983)) (lf 210014103650366)) (node (node (lf 18143082831881) (lf 7822131139562495524888) (lf 18143082831881) (lf 18143082831881)) (node (lf 3825655833) (lf 1062939682415673380) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 127556637229126) (lf 778319) (lf 778319)) (lf 3408183)) (node (node (lf 18143619768329) (lf 138550143057966) (lf 18143619768329) (lf 18143619768329)) (node (lf 17181425852) (lf 1130534364192292972) (lf 17181425852) (lf 17181425852)) (lf 7986798631) (lf 3342703))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 7527091336166825705524) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 101165002326036) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104664330421)) (node (node (lf 11476787339) (lf 112159850332176) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 828747553117241358) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671304) (lf 17181212708) (lf 123159866671304) (lf 123159866671304)) (lf 3178761)) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1269808) (lf 516147) (lf 516147)) (node (lf 140752589652184) (lf 17181769832) (lf 140752589652184) (lf 140752589652184)) (lf 3342661)) (node (node (lf 84628054252200188107194376) (lf 112163608428616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97926681115941660810297348) (lf 1153011673687425032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257865) (lf 3359103))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 127555698196616) (lf 9298167919530025418806) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933972254741) (lf 108861718052886) (lf 48933972254741) (lf 48933972254741)) (lf 135805928259766)) (node (node (lf 774698310208405636) (lf 9297942718657935556624) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 16845537300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 13288128560) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 7822230218758660702340) (lf 1134990677303214104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1400987) (lf 1130534361507938372) (lf 1400987) (lf 1400987)) (lf 1990851) (lf 3424597)) (node (node (lf 221195) (lf 123159530176596) (lf 221195) (lf 221195)) (node (lf 98531217821735768159698950) (lf 8781289767206029213708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980484331) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 918841538581725238) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 698136016963354636) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 129749620228128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056435)) (node (node (lf 96216999387275) (lf 95667712540696) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 1269792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 127555697705016) (lf 8389369941) (lf 8389369941)) (lf 3227943)) (node (node (lf 87421443301511) (lf 100067101294636) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309023) (lf 16846094424) (lf 4228309023) (lf 4228309023)) (lf 15638241477) (lf 3490145)) (node (node (lf 53328528793617) (lf 900806792664645662) (lf 53328528793617) (lf 53328528793617)) (node (lf 57730333745161) (lf 118756651761676) (lf 57730333745161) (lf 57730333745161)) (lf 7449960527) (lf 11544059948)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1008900880974135340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 9076870019049658892302) (lf 15772262603) (lf 15772262603)) (lf 9224480056519836713138)) (node (node (lf 10268778629) (lf 6420151563962208682000) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664260750) (lf 1071941932861472780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401625) (lf 1098968476816900132) (lf 5973401625) (lf 5973401625)) (lf 17249050849)) (node (node (lf 26939175837705) (lf 6641602569237720039448) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 1098968479434702884) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 17181491270) (lf 1843297) (lf 1843297)) (lf 3178809)) (node (node (lf 48929945346057) (lf 12080234548) (lf 48929945346057) (lf 48929945346057)) (node (lf 581699) (lf 1108019659154571380) (lf 581699) (lf 581699)) (lf 15638257863) (lf 3408249))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 1008905279020580916) (lf 15637733541) (lf 15637733541)) (node (lf 61028197556295) (lf 134150351650836) (lf 61028197556295) (lf 61028197556295)) (lf 1103514964915290292)) (node (node (lf 24740152582155) (lf 123154966773776) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638464533) (lf 10403037198) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627771322520) (lf 107763280150566) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326217)) (node (node (lf 46732801122323) (lf 819738700836945944) (lf 46732801122323) (lf 46732801122323)) (node (lf 11584834534455200006170) (lf 138005084799024) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 106994141370981130044981282) (lf 17181868148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289221) (lf 101164197019656) (lf 117111747289221) (lf 117111747289221)) (lf 1925227) (lf 3473791))) (node (node (node (lf 4764803079) (lf 1135002774548742190) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 9298167936022699835476) (lf 11745468587) (lf 11745468587)) (node (lf 102762974708232082422267924) (lf 130851950936086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986815033)) (node (node (lf 918828891447050372) (lf 8264952072126085890064) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 85222217875478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 15838576688) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 30238247673875) (lf 95668115193886) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548349) (lf 1130538759554515012) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3473751)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 1062926485121400844) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307900154029) (lf 819744752580083736))) (node (node (node (lf 7305658333200028598407) (lf 1008906383028650038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 1130485979237498892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 13153894432) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037500)) (node (node (lf 96217938911371) (lf 112160387203096) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 130852286480416) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 9076843020541638803512) (lf 16980386013) (lf 16980386013)) (lf 3391789)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 516127) (lf 16846258284) (lf 516127) (lf 516127)) (lf 16443547845) (lf 3195235)) (node (node (lf 10625756950164884619280) (lf 954849988193189918) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 110514274869385) (lf 134149814779916) (lf 110514274869385) (lf 110514274869385)) (lf 13503516619794991923246) (lf 13087653934))))) (node (node (node (node (node (lf 548869) (lf 13087719478) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 7527055302971760164908) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 1062927584633028622) (lf 119310502109321) (lf 119310502109321)) (lf 17248936173)) (node (node (lf 9740205138888510980100) (lf 1135017070347386952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 85221546786828) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215052822) (lf 15838576672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513900345131228)) (node (node (lf 783713206245908618) (lf 138548666662936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651925158) (lf 882795697320525860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 127556503011396) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 819742003801809030) (lf 100067235512366) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819292319) (lf 16510050422) (lf 12819292319) (lf 12819292319)) (lf 7986815079) (lf 3309929))) (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8264961095818015064110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153036) (lf 140747420729364) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8389566549)) (node (node (lf 13490069641) (lf 7822104113566684741648) (lf 13490069641) (lf 13490069641)) (node (lf 167129056133136) (lf 698139315632504846) (lf 167129056133136) (lf 167129056133136)) (node (lf 6510288969) (lf 108862657576996) (lf 6510288969) (lf 6510288969)) (lf 3219847)) (node (node (lf 79724123619464) (lf 7379481339386699038744) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515701) (lf 882796796832153638) (lf 1515701) (lf 1515701)) (node (lf 1585320401323098144) (lf 127557845188696) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522875)) (node (node (lf 48932092846101) (lf 109963377180726) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 6051207670890045292552) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 3187075))) (node (node (node (lf 13221568645) (lf 94568939372588) (lf 13221568645) (lf 13221568645)) (node (lf 15637880997) (lf 8265042165009354391606) (lf 15637880997) (lf 15637880997)) (node (lf 12322920488879339945998) (lf 1153055654958497812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986667575)) (node (node (lf 95117487743115) (lf 6420241635954756255760) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 698140415546802196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 1153040263003439142) (lf 778323) (lf 778323)) (lf 3162383)) (node (node (lf 117108257235091) (lf 9298059816646293913624) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 1107986671322202139) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1153055660998295662) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 119309428007049) (lf 123158993305676) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670172895966150788) (lf 127552476479496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224444023324234301610) (lf 878285499884830736))) (node (node (node (lf 4765048839) (lf 954862087988478004) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 85221278220296) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510599237781) (lf 90163174998048) (lf 121510599237781) (lf 121510599237781)) (lf 7047159865)) (node (node (lf 43433863553039) (lf 954842291477528592) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 972862741730230294) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 140753863868464) (lf 1663131) (lf 1663131)) (lf 3178789)) (node (node (lf 30238650327059) (lf 10603839518) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548461) (lf 1130534361642156102) (lf 1548461) (lf 1548461)) (lf 7315693637) (lf 3473755)) (node (node (lf 122606218043535) (lf 8264925058224903012382) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 91268860657676) (lf 40136939708425) (lf 40136939708425)) (lf 16980484269) (lf 83568655622168)))) (node (node (node (node (lf 1106053) (lf 13690830883) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 8264952087519248678956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 972888033719779464) (lf 108861181181966) (lf 972888033719779464) (lf 972888033719779464)) (lf 17181819116)) (node (node (lf 84122371432583) (lf 1135023665269669972) (lf 84122371432583) (lf 84122371432583)) (node (lf 91276186993368266130636814) (lf 891797947766325260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973401685) (lf 2097184) (lf 5973401685) (lf 5973401685)) (lf 210014640652382)) (node (node (lf 9346855575561) (lf 7379409281792660979736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 11007123492) (lf 1515577) (lf 1515577)) (node (lf 6376054863) (lf 135253084520516) (lf 6376054863) (lf 6376054863)) (lf 3391797)) (node (node (lf 13745439023113) (lf 116559910174766) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752224440) (lf 1130534362850115672) (lf 12752224440) (lf 12752224440)) (lf 7449927751) (lf 3244397))) (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 1135002771931119662) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629901) (lf 91269397528596) (lf 130306960629901) (lf 130306960629901)) (lf 68727329169461)) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 738675560569667598) (lf 12282405043) (lf 12282405043)) (node (lf 123709622493337) (lf 130852890460196) (lf 123709622493337) (lf 123709622493337)) (lf 3449251)) (node (node (lf 1204243) (lf 9297942723055982067736) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 1071947981182058534) (lf 516157) (lf 516157)) (node (lf 1153045214564942040) (lf 17181638744) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195205)) (node (node (lf 48932092846089) (lf 12214517814) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115943860034904130) (lf 9002686722688942260232) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1621353597059760200) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 100061330128950) (lf 127555698213028) (lf 127555698213028)) (node (lf 16309182611) (lf 10066722838) (lf 16309182611) (lf 16309182611)) (lf 16577872054)) (node (node (lf 112709673787525) (lf 783705505234534416) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 1130511268542185492) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1098979471933243440) (lf 1810643) (lf 1810643)) (lf 3277079)) (node (node (lf 810731505810817156) (lf 9298077831044803428376) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056383) (lf 13154607172) (lf 2056383) (lf 2056383)) (lf 1990891) (lf 3539279)) (node (node (lf 972878684850651272) (lf 15033172046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 47834057990151) (lf 9003074032256896827400) (lf 47834057990151) (lf 47834057990151)) (lf 68726792233005) (lf 878297594512916496))) (node (node (node (lf 13355786375) (lf 1135006073083625524) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 10402988040) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 11140382752) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338057388088)) (node (node (lf 81604190059559036492267526) (lf 9298167898639304491024) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855654) (lf 107762541953056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 108863999754296) (lf 6510321741) (lf 6510321741)) (lf 3326245)) (node (node (lf 84023517546404981246148614) (lf 138549069316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091053) (lf 1130538759688732742) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 7379517371482252951582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745221) (lf 107761535320076) (lf 57730333745221) (lf 57730333745221)) (lf 139104127393965) (lf 10940039198)))) (node (node (node (node (lf 1597573) (lf 1597518) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 900814488709169196) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 129751902421006) (lf 5302231115) (lf 5302231115)) (lf 7986913395)) (node (node (lf 13490004103) (lf 83572547584016) (lf 13490004103) (lf 13490004103)) (node (lf 855780147877691534) (lf 1044920335097200652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 140753863868448) (lf 53332287348761) (lf 53332287348761)) (lf 1720439936224313406)) (node (node (lf 26939175854089) (lf 711652309779857432) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 1130533259848810532) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 129755660517446) (lf 6375989279) (lf 6375989279)) (lf 3424567)) (node (node (lf 31338296188951) (lf 100067638165556) (lf 31338296188951) (lf 31338296188951)) (node (lf 17181425848) (lf 1130537662727225452) (lf 17181425848) (lf 17181425848)) (lf 6912794663) (lf 3482023))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 819754093999734836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 8707691946493453205524) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1135041812513980628)) (node (node (lf 13624270987) (lf 9664315408) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 882790748645785614) (lf 16308953267) (lf 16308953267)) (node (lf 123159866671256) (lf 9003074047650059616292) (lf 123159866671256) (lf 123159866671256)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 7379517368183718068248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 2056240) (lf 516139) (lf 516139)) (node (lf 843877) (lf 130857722298476) (lf 843877) (lf 843877)) (lf 3162439)) (node (node (lf 84122774184073) (lf 13422411848) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 91268592222216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1908965) (lf 3383707))) (node (node (node (lf 1006706695) (lf 900815593925050414) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 9298113886230101524552) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 118757322850326) (lf 51132995510293) (lf 51132995510293)) (lf 7986913385)) (node (node (lf 918813498284261508) (lf 7379508356586416799760) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 1071941933398343700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 1107994367903711280) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 954862087049461892) (lf 1008889885857857560) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 1098986071620747332) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 3359063)) (node (node (lf 1302683) (lf 138552693194836) (lf 1302683) (lf 1302683)) (node (lf 126457260597442) (lf 9076437672385918910476) (lf 126457260597442) (lf 126457260597442)) (lf 15906726093) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 100066497511478) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 698139315498287116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 17180262432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056427)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 2056224) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 134152767569976) (lf 8389369933) (lf 8389369933)) (lf 3260711)) (node (node (lf 100615985504407) (lf 109962706092076) (lf 100615985504407) (lf 100615985504407)) (node (lf 516151) (lf 15570526312) (lf 516151) (lf 516151)) (lf 16443613413) (lf 3514795)) (node (node (lf 53328528744465) (lf 86867190595614) (lf 53328528744465) (lf 53328528744465)) (node (lf 12101460469257547055112) (lf 127552744914956) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7449927759) (lf 11543273516)))) (node (node (node (node (lf 1597575) (lf 1335382) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8264952088618760306734) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1153056754067488782) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 110511187370117) (lf 6641512492847125954576) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664227982) (lf 1098963530625744908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332425) (lf 101166076067876) (lf 53332287332425) (lf 53332287332425)) (lf 2105569)) (node (node (lf 26940249612301) (lf 7822194189957278826520) (lf 26940249612301) (lf 26940249612301)) (node (lf 101717107974297) (lf 1130537657895387172) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457348696) (lf 9076770970644182138950) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309881)) (node (node (lf 18143619751945) (lf 116560312827956) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 1130538762775740532) (lf 614467) (lf 614467)) (lf 15638257831) (lf 3424633))) (node (node (node (lf 4630814725) (lf 878301994438541356) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 8265096207105371308084) (lf 12416508041) (lf 12416508041)) (node (lf 61029271330887) (lf 135249863294996) (lf 61029271330887) (lf 61029271330887)) (lf 1135041811574325428)) (node (node (lf 42334217707533) (lf 138548129792016) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 16845488142) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 108862791794726) (lf 778333) (lf 778333)) (lf 3490059)) (node (node (lf 29138736029701) (lf 8264961083723387158552) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564861) (lf 882806692436803640) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 17181884534) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 119309428007063) (lf 138551887888456) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412670172896167502018) (lf 107761266884616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 3506559))) (node (node (node (lf 2617368583) (lf 819754099167117364) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 698134917183275016) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400518164) (lf 135249997512726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986683961)) (node (node (lf 918828891648401540) (lf 9297969740255699828752) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424645268) (lf 882790749182656534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 16375513136) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 17044108140551) (lf 98966650126366) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094074925) (lf 140750642962500) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 3490135)) (node (node (lf 18144022421519) (lf 6420241643651337650206) (lf 18144022421519) (lf 18144022421519)) (node (lf 126457193447558) (lf 140746883858444) (lf 126457193447558) (lf 126457193447558)) (lf 16980484325) (lf 918841536568459288))) (node (node (node (lf 1122313) (lf 1135007172595253302) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 85221546655756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426780905495) (lf 13288128544) (lf 65426780905495) (lf 65426780905495)) (lf 1711436585662906428)) (node (node (lf 96217938911367) (lf 10201186328) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 138005084799008) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 9003074058645175894072) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 6715326495144419672198) (lf 11543429164) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564855) (lf 15973179502) (lf 1564855) (lf 1564855)) (lf 16443547813) (lf 3309923)) (node (node (lf 1297089471455625232) (lf 9298113863140357341214) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 128107668906183) (lf 135249326424076) (lf 128107668906183) (lf 128107668906183)) (lf 16040943791) (lf 12080021539))))))
set_option maxRecDepth 524288 in
private def p23599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c00d8182984f325c63682c3184d18fe099814e8c7713e4256852c8a6b18fc2a0863a889f13f434c8530826b113c09a8407081214d26d2c58104392f4e1818301049d14d61b483650a6a184c30885790b8217c41dc842d0c7e2f4a29ac36506d20e3429a4d838166035229acdb90a6a18642be863883db146c0f6444f880e1c5c2274cf7870e0e2411b4cf3870a0c1266fc13303013036250890097fb1ca43c445358a6a34c4693866519e90846100803904de084229ac5351a56198c67945358cce198467b444f880e1024054844f08560e0c1ca8d510a6a047c6ee8bf50cc2196c5fe8bff0afa303229accdb19b214d432d857d19c2303630c869b0c712f4e29a811f1bba2fd43308bfc8ca7387c5e9811f1819113e054844f0ca51f0605981048f5b02cc0804653826a025c05080a70152194a393c0b301b1194e1c7832101aa10ac01081db1b81193e32785490ca504d620480970142029c054813506ce1c9c3e083831aa20e3c122832106ce0e0c1ca860d0b92337c13b825704ba17a434d8d8303ee264c4d889a313ba0ab41b986450c520d846ed87ad0f561ebc3db87b90e421a4c264833c9b0724146f088fd120e23dc47c84ef1b120dcc322850b1b05337e21681d701ae3874010818503d11f0639380a908551c9e20387178d3e10a22e2c3811b4914d666f8cdb0cc23362299c3a30a6504d609a85c10b8a02a41b38279048a0e3c1cb83830d3e10aa299c4f909f60f1a09ac135080e10a40548367072a113e1c1842b8d163892214c535099a14ca09ac4070812025c05080a70152181c1b38e23069635441c7824502690eee3e0833d0e561c9a12fc2f103d71eec0f3c7a10e2d04d61b3827f0746385c104835706aa0d2c12f83b908520eec21581e709d204d422781eb0ab218f405a85a11c35079e0a9825d06aa0d4426b81371c4e079c301869b0a92168431c8e1a9c4f097405a86030a92168431e8e1a9c470d9c3038407081209e41228e229c4b24140f8896c9c470d9c1c783810c0616846dc425f84f209fc12f80d69c43146c2964e1f823204445f44e1d8166035a30ec1db01ad112e225861c9c3737b408c8c151826198460c4e198166040a6f6cded19b5385e104825f005537e602e8df89c2b3544196814e85cf0b9c1124e1387020e3a708c01d0ab1383e2cb8e0d873a0f42705c39d00ce0f4a704c34506aa09da703c22511db042435a48db91da237c31388da91db18a431688ec9c0b021c374c6e91c071ea435b47078f321c1a700c5af044637fe08487809bfb1e9c3814dfb823e2ff23dacde70f6a021a6fcc39d07a237de0438df58e6e1ed63d386b48ea31ed43db87509be7195c5c44df18702097414b4def8f621d563d087549bdb337c32b8ce09bd70e8c2038047078937a62ac86750c3613a26f3c39d04061bc439b82250c8e0f4a356c7ad0d5a1dbc290479f8f6219b4357c6af0f3d37961cd83b29bc71e9c39b4de183ee23d26efc2010421377608f8bf694cb046c0908be894c73774532818d14c537760cf8195158d376e1b0867c816b097405a81009bb32f6c0898c049baf18d434440df8266054206dc0db0022037a6b3c3871acd375627f83b90865374e0e9837502c207826e8c1d306f203b40f146338c6618c42ac4dcf8c861a3a6e6c3630b9e1a026e5c1d703d537262428d910db11a2e0fb81f511e10e66281868a82b319cc344868b0c3215dc2ac415382a6004c0ac439787320cfc1cb46a7801a1a9c3524dc78a46371634a8dc39aaa1db26e0c185016607a2368c7a10da10efe2ba83be9b7f158c1084dbd823a046c6394dbb8b4e18641808650856f0adc1ad4db99b7233cc67a865b19f136e66dc8d270cbe34ca6dcc6670cba34b26dbc13303092b0e1d1820500a600aa560cac3158213a26dac58100a60f0a6d9c7a90dd136c630c86508ddf16746d446ab8d561bba05cc1db017136b61d283d89b530e941ed47798b4616ac14c46df874a36b2359c6df0a461acc3bc46d59b521b526d7c5f30539359635886da8e9735943a54dad8b560f6a6d5c207046d36a63db876c9b4f051c0a5802a9b4b097414e43df874a0f7a6d1cd950a4536861d28d9f8b560f7a6cec2070b5608da362c7990d89366e1b483948e8f1edc3a3478f8f321e3a6ccc6190c6d365e339868a8e631ea4397400b801600042b385d307661e3c3cc87308eaf1edc3ab46b18d621d2a37ec7af0df936566ad876e9b271d5c3db87aa8ebf1ddc3af4d918d5e1d6a6c7c7330ed61bb26bbc3671aed363639787a90f05362e0eb81db020519a633882e70cd1362631483610cfd1c363da87b70e19361e12e82989b0b16843264d838d2636066aa87aa9aff0d9c1c74d7d86ce35ee196838e9a9f0ca46a74d798412082c1ad4d7784ba09f26bac67306de17bc3464d73842a0dac13b470f8f5e1c3a6b8c3a7075213a26b7c449090935b647280ed118535ae15682f09ad30c940e64d6783ae05dc0f5477b8dce04263d386f0820f041c00c81088e031acc38046a38d461dec29e4d658f2e1ef26b1c69505221ef437fc7970dfd358628c86949abf04cc0154d5d83ae07b26adc7af0f5935663db86d49aaf1efc36ec7770db935563db87b49aa7130c2234d51864e353e1b2838e9a9b0dac13c45278a12148a20ec41d0861149629384bf0a49171e2e3835509d1) (q (ReplayFast.packedGroup 6 0x89437d86f70e521e4c39f86cf07a611f465481c318d230a408c811f026230245f08e8102d500ee11b8bb3195600ec1edc3a50b3a100c1ed447588ea133c23c48d780ce3a1a3e2c36704ed1ce66148c9f1962061c1608930807708dc5d98cab049600ea399cc29031a31a20fec3a3078900ee653803b03f907b63028cac8077327c1218c990076102c65481ad18d1037e72283d28077062c64f81ed0132065c01d8c4b18d206840d68c2919521ed406f41ed831602ac18a83170086235c470403b80ce062c0cb8c4b03da2f8463481a1035a30a4654813300761b2673685c385c2061201dc39d0de61ea439784b901d611ac01d8ca483db062c587812318d206840d68c29195204cc25d8cdf030a0e1c0f641fd8b8607f2078c0f10d921ce22e1c55b193e090c64c8c9b1d3216d420584090152029c6548ca50f8e1f142b3856b0cbe32b46588cb30c3215642e085c3195e0a1c44e8381053107f665381fd0e65196632c8cb08e672f8464f839d048632640338e990b6a102c20485b919523294332865f196232d465986191cc21ccc3b586f91ca1398601d83b3076a108c2288e6119593a6645980a311f5235e46b82af06ca0b5a749ccf3070a0d4414b41fd994e090c0fe8e9318953a5e11182a71bfb37f43784e93993e3a4c2da840b1952197c3328e7319653a566c28cae9d27327c74981bd1952197c3328cb31962166c7384e9399363264451812318120a144938381071e0d0c14b41fd9932165c0338c9f073a0b9473686fb0de21ca43d3873f0dc20f4c23e81fd19513a462a0864a83fb31a42058c99193e0b940ad81fd11c23a3e1bf830506820e3a0fec0a3024612ec604851d03be07f2746c7a70d9908de71c82369d170b941124e3b8746013471d4e89888217f23dac46b08da1ed46524e879c963914045c20301153a162df85d29d0704340824e8183ba386273fc54b0a9a00aa73ec2810209394e1ce82ed1c4639b4722ce450e7938f66048571822a31a21fdc3a50ae201341fd8e3b885a0f0a3e1c597073a0b841808e6d18961bec23e87290e7e0f4a181c12118d108de6558303046d1ed62b58cb08a73017472543038f8632b42b38ca507460c0c2ce8e52860714dc653805d0606167c2cd8c99196638f473387b4860701746568567194a1594658855b1cfa32a429c86bd0e521cfc7258cb30c320c0a29cce3b00010c0e29c85370d7a1aec394876b0e7e1be41e98e5108fa0c0c64c4e7d874601fc2028469078a013409688b29cf71ea43be853c9cf330a42cac19f18d10b9e01080dc811b1704657408b8b2a0b9a000c08b0002023273bc39b006a0ed273ac1b91b6d08de65587c3046d39961d18e649cdf399c6544e618c321a1431b47c38c1632d2181c6510606312a11bccab0f8608da729c3fb07b5380e701872e8f8716741ef471f8b3a0e941ff83da846f32b46558ca7073a01747308e67010e1af435d87290ed61cfc37c823705c239b464c871f193e0bfc17e8cb31c46312a38fccab0e3e163c72d471f80ba32ac73380870d7a1ca439f839d1cde312c711819b0d761dac37c823705c239b464c871f0d6e1ea4397877d196632ac2cf82e1073a32d472987c31ce732c4738c6190c951f0e18c862d058218941da8c290a7a329407587c30aea39960288e649cdf017473380870d761dac37c823705c239b464c86bd0e521cfc1ce8e691966164c32183d29ca716fc7294e6d8406165c112423780ba399c11b80869cd7388c72442378d761dac38586b50f4e193c65985931bce32642cf8207193608dc14082a681d7114423583b5194902b60b5800d03ba02b4075810b181139a6181864e9ccf00b401a80311852329423583a30aea399620283c49c0f080c0cd82e51c0e022a731c1a918d139866538ca91caa327c7308241193139866548ca71936165c101805d1c76022c72fc6bb0ed61be41118e5d850e396e6578e598c1232d272bc2850445395602e839d035e197c332808b196a32cc65886bd0d76166c30c87290ed61cfc37c8e51193219441818c4b08fa0f4c2c78e538c1232ba728c2030b2e089417086509c7b329c654805d1966392c39b87a70d6a38f2727c2810882001c6574e4d8092037a725c39d0b2611ec1e94e498c9e32ca723c00f003e15f423483c482ab11b416981549c8b1dac37c4e4389b210c2720c3e50b5d38fe30a864a8deb080c2cb83eb073a302463481ab022a022c35e86bb0e521dac39f86f91c1a0f4c111844108f60a046578cb3000f168432a854f0c05001603b8c9900f2329c2cb80711812000c0008005000e0a1437a822303ba1bec394873f07a611ec0c18301196538f60458e3b835631a271ccc690242326a71bc287044538d616081449c6719946584e3180f61b7a717c6190afa1562716c39b00ca0f9423f8e2305be05ba0cbc19718d138ae2be84691bd538a60ca8c689c4f0bb470d473b8cce198464f82d3196105b61ce83d302da0b7e16f873a9c4b067423e89449c47164c23f83d29c3f02241eec76b0d750c362d3806f07b90c2e185834906191c9e02081230e4d386e1018ddc8deb080c142822301de1bd4364c7990d91385e009800f02fd3786101822311da02226eec58b00c608926e0c3a507ad36e6101813103220b941128c9782de1bdc16fc7930d9d0b7603a83da830f0b7c1a082dc8307) (ReplayFast.packedGroup 6 0x19c23e8db9185203ae2378e328117022c65340c58aea03aa045c08d01822ecc06281bd1932326c2cb8067040600141f0808b18120a1411186f10f4e1c0c153810d022602ac0208be0811702340608bb3018a06f464c8c9b000a0f84655808b02660ec418c86f10f4e1c0c0a2431980ce1b22045c08d01822ecc06281bd1932327c64d8067000a0f846558c2906320efc659808b0de21e9c3708703028a02ac008804117c2040c0ee8c690342047c0fc43bf837a166c25c84bb09f2192c30c861b08ed0c666148c9f1c5632c40c382c118d2068447b40c5811a32640338c9f1936312c11b86f10f4e1c0c0608bb30b2e00141f080c5196611fc6dc8c290762043418c8c09050a0a9a18cc145195503160468c9900ce327c64d8c4b046e1bc43d38703018a302414281ed854e06be08c8c68818b00141f08cab011a32640338c9f1936312c11b86f10f4e1c7438182e501822ecc0a283b1185206440628ca51c5632c41608318818b312c64f808d01822ecc00283e11956326464d8067046e1bc43d38703028a0ec40624145821a048c5f082a705520a1c13681ed195d0316655859b011a32640338c9f189608dc37987a90d9630a40c8803d0262031420484ce818b312c0988c9f032211440a282c11ce5030603f824c811b32ac0608ca9011a01740d740c1800a32ac1f581ae8077302464d8cab193e00141f083e71cce045c0cd8ca501060e8c2ba86b70f521b0c365803b078a0efc026842117c202bc060408d993632ac64f808d1cd232cc06285730cb103166558c9f000a090c5d983e7194a03140d18c2901d711ac73240c5874632ac00283e104862ecc73380eb078a0efc026842117c2047404186b70f521b0c65a860b195a09b406243ff8f6e1c8419e40eb81d6327a0d7c243176503ae2348658811b326c6558243189632ac64f800517660f9c733819b194a15d418180830d6e1ea4365803b1cca00141f081c9097100ee228846b08d230a465881311c690016655803b000a01d4604806f176601e4625807b1932015400f8c9b011a32a40ce811700021aec3b586f90816164472d408d87fe16741eb4005807632ac046824b000901f63da8deb19490016655803b011a2ecc0758c99194e165c0d7807d193601c46048055022e102c37887a70d6a021c7338005195111e665785bf1959102e1018e5680fb2ecc6258e2901d6312c6538c990b2e0e7402a807d195211f41e987370f4e1ad464d8bb308070c0c00043db83ba041a03ecc691766399c02a808919361af435d81210e521dac39f86f900aa312c653839d01d632642cb83d300fa06bc73681690b76228c07b890e835f062c6538bb3011a01540d78071037e05e40dc8c0918d232a461481150062021435e87290e7e392c72441af994e03ac64c8bb3011a015462581af1c722ecc6538597073a32a423e83d30e6e1e9c35a818b000106be0c58e670112312c1ce86bd0e521cfc7118cb3032f0c9432740eb8482023206fc2ff0c9d0236653808d00da32642cb8c9f00d6312c1ce805501be0254036806900d6312c64f840b032e326464f8c4b05ca302449b8c9b050a3a4c49340df995211f406f408d993e329c02a8bb307b6023465481af01d632642018c4b00e230242b88071194e32a45d9805500021aec3b586f91cda0b8437a440388fa100a075cbb300e630242b88ca717660f6c0468ca91caa327a046cc9f00aa023403b8071193230247338e630b2e18fa046ce67193e015462580eb011a3262075c19b08f1023664f8c4b0336399c1ce8055001e006c0398c0918d2045404286b7011a1ea439781510f6a03aa267ccb1058211640a2422f8b1e1104706408d985204c40398c090b3e327c1ce8055003a007c35b86bd0f521ca439786cb0e7e388c659822f080a32942678451076a051416085370ab6159c6588e0d195a1864220808d0ab108be2cf87390c3208bc32843db994e01541ed807700e205e464c8c9f1766302466f8ca911ae32cc2cb8203031631a408a80010d7a1aec394876b0e7e1be47078e4f0445337e2cb818b1cce18fe6f082851935100e1ce840287b70f6c65345b5870607a2267cc29081232c42b58459076910262b986190c7a18dc32882af06da0b5a1edcc4b03162ecc64f839d00aa10241ed8c990b2e08dc37d86f10e521e9c39f86b507a6022423e8e6e8813312c5d98c9f00aa102464c80731766062c00086b90f321b8c6048c6903be07e223cc08911da08da204c5971c0d100e2cb80df81be08da1edc0731c7908de1728e6c807732ac11b8bb307b600ea1d8c1c3008602aa01dc03b046e2ecc655824b194e100c64f8479189604341218c9b099e02ac20584090b6a32a431f83b092630b84327463f82663264033818505c239b437887a70e3a31a40d68319057618fa1d8cca9194a30a422a803d193e326446b8cb300ce326c1ce810d0cca32c46348619023e04643288be118120b8473686f30f521cbc1d884211c39133e0208be1023e31a223cc065073a04341218c990b2e0b9473686f30df61ea439486cb0e7e0f4c23e8ca9081612e40558451005a010c61481910262050a201cca70806312c63481bd1952327c08682431932326c46b811f023232cc5f08c090b3602cc46b8cb30cca040c65881771b61100e64f806503160e7408682431932326c101859705ca))) (q (ReplayFast.packedGroup 6 0x329400285890df61ca43c486bc815b080c0028589073a050c3c187810f521e9c35286cd0de21cdc006816b044e0f440748281015a01a460443db82da0ed611f814282db05b418143198cce32a2174c50b1b8d05b664f8005194e050c0b683e5194a38ac2b8416d8916327c6148005194e16240a18b0d02da312c0de82e9194a158418c8c990406197465983b3126208921d9c03d073a1bcc37d87a90e521cbc39f83b3076a0f4c1e8845708a6143c20b84cb099e121218cc16d1896327c11bc005046e00142d68bd30b521662174c1431c56101c39c416d993e329c0a18319193201b4614813102b6327c0028ca70b12050c58785b50632326464d8c6905d2302408c81df02da11fc65985a907b6243c053889887b7081c67b81e885d3050c6148c9f0632326409880050b120e7447d8407014e0ba218cc0050b12050c30d86630df632c43948e2b0f1232942b08e4085d332942b0803d07b60ba465985a90b5e1e0c3d4872f076a116418c42e985d238b21edc0050ac20b8411486c70f261b3c1ed816a8d8f00142c487850b5d16d60a180a90146327c0028ca70b5a326c12786c70d9231a40ad8b0f181204640ef85b511851b260a180a901461b243278cb305d211fc52246c984521f02363cc6917c2047c45946c38f5e1d4a2fec39d0bf90c0e1818ca88d7b001435dc5610b5d19661cd83b48c7f080c112461b8406162c74545bd9262386a087c10f010d050e0a18c9a8b3300143318318878b001433083199b6232c2181c599000906e632d8cb28287050c1d280050b5a0c6412841a5806206940444143800a2ecc0a1848b0b5a329c20985bd04a20174002858907ea06e46148031034a022418186bd1c961ca46598789078906e600283f503723894625807705fa36da0dcc05d000a16241ce83f5031606e41818c4b0bfb11f41e945bd800a050c2ccc667193d16561018e368ae3198c65844cf8eb61e843b244798b16102a231c07507bd10262b085850b5d050e0a18ca88807047404343d799620f5432b8cb287ab0c0432743c58b520bfc6d885af0abe32c211bc65d196507ee00286630cba32c465986190b52192a0a1c0050b5a094411b8c4b00ee368400285ad04aa08dc62582511766329c0a182fd037e01dc1e2414380ba00141f682fd037e01dc0c28183025e04cc0ee8c290062022435b86b90f521e6436586e318d204840a184b70a3a07ea0a1c45102850f160c281331cf108de5d98e29000a16b41288237077f0e9418cc07b1b3d08de11b83e11766016400285ad04aa0944653839d0606388c06f8cb2854f1af45fe85ae846f2ecc00285ad04aa094411b82e106320a9a1d8cbfd0d790c6602c8005073a0fb47358303800a0fb439b87a70d6a100a11bc2a7060630a4098803100b200141ce83ed046e022419583250d6e1af451987a90e521b2c39f8e23196616a46d881430c5a32c2181c1c5046e0a9e7188ca6846f00141f68321126d05be098819302dd06be476808283231674045c3e11b5100ee23184e8800b32ac01d859d074a022c00240eb8bfa14f43c887a90ef9023627f847281170f841eb403b80762ecc045824b1955022e653808b00762ecc0368c990b2e01a4604806b189601541ce8cab193e08dc37d87290e7e03ac654808d0b32166c6578cb3088211fc1ea40eb811601b464c806b1896003c00f8ca7000a0f8465583e3194a15d415383c4811b022c01d8bb300d6312c64f8c9b00d23024655808d194a024404a8e2b018a32c46148187058206440d7889e811b022c01d8bb300da32640358c4b193e329c2cb8069181201541ce82370df61ca439f808d196611fc1ea8441195e3964655408d995616dc045803b17660154653806b189601b464c82370df61ca43ca86f30f521df40348c09050a165c101801d003e0e74655808d0c2a1864658856b0a7a32d4304860b08f102362ac85bd1d12396a01dc08b00aa329c0028cab07d60f9c6548ca51cce0314614803b0b06167c2cc859b193232bc659820319360a1c075822318961bc403887a718121ad408b83028077329c00283e7194a0fac654808b195603146148e6700aa00ec1208c9b1932165c0468cb301d6312c0388c09022e102c37887a70d6a0c0e2ca8082811b022c02a8005194e0fac65483e7194a32ac1f0803b1936090464c85971c8e32c41ce808d196903063d4878c811b080c304860b195e32b414385bf0aca088c37987a90efa38fc29e403b800a329c1f58ca901160154060807700e600ec625408b994e0014655808b011a32a41f5824b176507fe3d386c6811b32ac125808c83db09b42b384231d0903ae02e818f026203aa046cbb319360c0c64d8bb3195600141f38ca5048232642cb8203018a30a4733805d18d2067c04641a79bfa0a920a2c021021503ae176847f192e39b2046ce5f0105022e653808b1956001465483e3194a15d41f083a307d62ecc02383c5193e03ac0468c991936165c0338203028a302414282230de21e9c38181ec828b00141f08cab19520f8c6528c9f1852069c64d83eb1766011c0468c99063202ac086814518d21c243c986e5094e07fa18cc005195632a41f18ca5011a32641f58bb3008e326c2cb8067014631a418c811f17c2396c059859700ce080c14382230de21e9c38182a304ca035218ccc9b1cba080c74b42a78b2e) (q (ReplayFast.packedGroup 6 0x1d0e02b811701051d060d186d30dd2000239fc0711abd1cf62cb82228e771b8c08e8e048e7301cc233414580e205140c447378066047470287228e6736f4000472f80ea05ba395c2cf02a51a9622c86a48e07160438147298df20f841ee808685cf0b9c0ab472584ca04ac06d47238ac61b8a390c58100a609fa38ec37f1a9d1c6e2c483ed00661c4e2b182a68e2300d404447098ac6161436686e2821f00bc02b810e87f30fe436f470380a607f2153c2a7010d16562b0845688ab15bc22a44578cb23794279844907af109c22b83d68b2316442ca46fb80f21bba37bc56f1bc91bd604388ed0445021602b822f1bea0212378c37f1aa11b966f28d8d0b5d1b8e01c82691bbd1b4e01e82bd04251b3e1c08d508d9b36cc365c7830b5d1b2601f856f08aa0af439a86ab0425115622a865888770d9c1c7834b04f910d621a84d1087517f62cb8067021239f41114467852a16946d5403b88ce00ea032c0650bf91b1e191838e81e30dfc1c8406180c208bc14480f08d83190c4a946bf87020e4a35ec5a307bd1aa60a481368d4b15ac32c46a18d4227d40b08a448d4305940b189ee8afb13642984473945605a4511413183720b7c2be8472806f04c401b80af0d4d1a365848b0b09d11a2635d8561007a1e0c398865888f3017c23c46878b16088a333ce45076519762bc81b88cb71a7c1cb461b8a3635721e8c58b07a1171e33b85c68b87015c23c45bd874638ba2dac0671ca516661ce8e228ae308046df453d8ce6375a29cc5111b9d078e0e981e2841f080410742138402084a1d7c39b075d0ede1cd83b683cb074c0f241e183a60782110c20304410f4e1ce83d28447080c11140b18e5602c2294c72b0e350f1e3bb83c687831ddc1e044cf8eee1dd2265c7770e9911963bb874488c31ddc36943b58ed60ed222bc7970e85114e3cb874088971e8438843c58f5e0f121e1c7af07850f563db83d487b71edc389400d8f4e00321ecc77f0a790f5e3b384ca87ab1d8426543c78ed2132a1e2c76309950cf6392833c87871c8c19e40b18d8202c21e0c6bf01610036350800c876b1aa4006422f80c208ba1d9c0671cd90e661f5853885bb0e9416e4319840a3692186c675089508462b48210860719cc1cc42f98a2e3742176c3811afd04de0ec8136843b081410e42df87460f0213fc3a3078d09ee3398688846f19cc34341ef83ae07ba0f4c1d703d10896339868c83730e8c1e1416d80f63672074c3a31b69022e2818d7480fb0d441a58306800b0014653807d00ce05b464c406382e200aa002c14300c601ac1d28005195210041ec400580c60014333865b0cc2327c6598dbb1961018e0a1806300da312c0458065194e16ac6d480050372327c0a18c4b0116019465384010631022e0dc814300c601b403e80e90b56022a0fdc27b068609fa0dcc143047e018a0aac3fd1b51018e6258c9900c601f4002858b0406050c0dc83e107fa32942b08155044e37720aacc4b1932018c03e815519520b841768cb30b4e0f120dcc06300fa0554654814300de36a400285a703710556031807d02861004099c06f1b5903a6181814300fa001409980e91966161c0fd8caf02aa32641e88c9a83f71004037816f8b4636a20aac40100de1b7a074c401015b0e94186407d82860014653807d015a0fa41f28ca9194a38ac65886630cae114c64f40ad80fa00140568c9f01d232a432d845281d304cc0028ca70b1203a46598155193205bc6f34155815a0892074c0ad193e0f5403e40ad80fa056c0568005194e16240a18b0d0cce198c32e8315195232c40998e2b194a08dc64c80e91cda0ecc614407d815a312c39980ad0316329c002807d07c20fa41f281fb195101f66258ca7000a05b464c8e53196605542ad855f0ac201f46588ca5195211bc30c873b0c7905566538005015a16241ce83d70e521bec736816507a61cf43b5878702a908961da8c9e838715e471d4133828600142af8561196238ac65240ad994e050c00280ad19520fa4333865b193e32cc11f8c990f86193a056c0ad194e050c00281c302660f841f281fb994a11ac25c4133815a01f4653816d193204cc3d3878102ab00142c485ae826703a464f81331896394c65986f10b7a0012099c1430386010c002806b02660554658865719660c0473a40e980fa00142c480e91896089c30d40e980fa050c0e180050b1201ac09980e902df1e9c3c085ae82db050c0fd823f193d03a610186f10b86089205bc2f706b501f60a180050ab6158403e40ad800a329c614816d015a196c659864f000a0fa42c4839d05c20c04625847d02de0b7c1e940ad87b632640b68ca7000a32a405683e107ca329400281431c5632c465a86571966011c1d181c718522c4458783d5189604c432782e105f2386c37b87930d9e05ac25c84bb08ca118429484e9026e31a40ef8c0900d202dc01585570a9a192a056c16d19520f6c64c8c29194e03a462580051ca6326c65980ad1962157c1eb87290df616f21ebc0050b121e242d740ad9ca632cc09880050b12050c7158619194a158401e80ad05c23a541e8c20307a102b600285610b1202b472040e9800a03a41eb445387aa32ca1e8c2871c01089e6ff85ae81d3050c65480050b120e747158ca50ac203a41e9873d0ed61e1c2d740e981d239b417086471c9103a60a18ca91c56) (ReplayFast.packedGroup 6 0x38ec3a18a9903b6075c10886eb0e0e2bf42e3810b14c1171e1008e3b140e047454c81db03ae042c1a2835504fa049609288aa8403281c1a2835504fa38bc71d87431532135426e84e709c6171c0168a8114be15a46ef86e70212080454285d380b61642100c5bf150215a40168ddf0dd61e3c2e98db30f061b9c36f8a970b3e09047128a891502080400a8017068a0d4c028857514ee0b5c2ac82bd0c2a20e450185f90d451b7e2c285af07c20fb436f8a8e940f0d141aa827d1c5e38ec3a18a99140e2a042b480470b7e00b458a8dde940f13542738e2f008e10e41a2835504fa38ec3a185bf1532281c2b48211162b1bac3c78e250ba52bf614481130549281e02381db03ae2c1c2118a07051202640808aae8e872a6458c8a9d005a084437683dd162a011c0288a7315ae139c26e84d509c6076c0eb8afd0e86042c5604afd833e2bf258aca9d09ce135421c8b1516a538ee26a84e703b607645618439068a0d5413e8a911c46076c0ec8ac3169d388e1368b15884625e254ccb151c462a6258ac26904da2c5271cce3905120a145974e3989ce137426a84e315620a1c5604e3783b6075c0854e2f966a2dec717826d152138d60538e338b76104237ac1db03ae042c6c58281021a1bd2476c8ed010d38be1a2835504fa38ba712ce25152138be0ec81db1c5b1fd43fc802a9c53029c12846cd8d9a15c2712c423169d388e1358a809c3704346c5453d8a020db429e45d78bae17842ac4e0f84c20a72700c50b1b1a370c2904d6384b2039c6b14dff8a9214fc31e4def870e05dc0f44dcd8d621d726b1c2a106f617ec6b14dbd870e05f40f44db583ea03940f18d658daa1492655c1e319531b542904c999a0e2f1c1f38d1494af129c24c8956853f13d431786831bde1124248845a84570d0c19f822b19550a6e14f834b053529262778b0f1b9929162f28430924f144c6b2430b84520c2a03ec07d05311c66314862d14ad1c0638c89630e02249a521c4fd148928a6156831301c632ba510c4f11b111c064bb832d144230a46dd870106ca2662380c32d0d8e0e3c1a48999137a1c044df89a70a1a13c43c487b91ab61ed433f8c991371288661489bd195237741968dbb0d8e0df4286835f03a628846da83bb0f721eec12c870f03ce1abc6de8a289443292451084f11b121eac6aa8a431ac132a62868369137e13c41be8ca91b1137d61b4869d0ea5379e1b48d969bc30da434e83949baf14641be86491bad0e4e1b28329072537761968e128eab1d543d84ca98f5635546544d6186fa3582380c363137d0a461488701088d373e1c08d4e948b1a746cb43bb8c8a0ab41dd8692928b0d941c949438282311a493c9631b9e196c187869f0852122c28c837d124e0da41b28999137626fc31486430f4f19b43d38692924f258c28c837d0f320e541bf89a7124e1a844db89890c8a17ec52281eb0d2d249e28c837d12862514493864501da17ec6ebc1690d2e355c0f24dd18c8e318a6d7c0e11b5d373e47d81f31379371e0f3833c9b7f08a414c4dbd855a0ddc31483130c8a0b1433582ef041a16b410f824e9b771a6c1cb4db989da128428f4db786520e5a6dac50b0f0936c627b8dcc884f105c2134da58892123c24247558eaa116a2ecc5e30bb21562653c511194d1c6638c89628d8f0dfc3634da18ebe12126cfc321071d36763b68d551b1b142c3c447518892123c321845b0ea21a4a6bac5131aaa35961be8ca697670dbc5d94d5f819a031c0154d1f842a093267bc4d9086d337e2bc81fc996b14643c4476b89ea19b43b5867e996703440964425882e1092658c21f05dd32be1ba851302d2191c0f282f103ce1b625d9c4fd176532b62268136995703e414b4bb38d322eca654c9bb194f190c3494ca58f56362264fc51701da079264dc21518d2325e342827898d3085416c4c4b86ce1e6238cc7190eee1a6c625871918d20c8c19489a7192e26fa634c9bf18d20d9c1c7837f134e325e28c87890f72356c4de84f11b122662521c5fb148531a61b3838f06fe269c4df8367071e0d2428c87890f72356c6348c969933053430f82da992f26e40a6821505ad31a61b3838f0696189c27a867b0b92085413c4c4b8e3230a634f87769813105c2234bfd814604b25f0c14d05b52f4e039802a8e331c6447d4bb38bce365a588c62716152c3e3d98b0d899e147a585c6450f521e2238cc1f306ce1c644de49ef862a19143c48627094a1ea238cc69f072a1e641bf865b0a320df44c489a702c2291438c86dd13dd29161878327133219146b54a338bd2034413e4a23937e27d627a8d8893df079407689b6926f359422349318a36359a3d0c649055a1e82487c3690f311dfe1c4877e91af125429248a386fa1a4c6ab81e2913f145420b874a8f8717ec34a47c18f721ede6ad8d888e971a543a584468f6b13d4313867e8f5f360433f47a98cda1e9e35787ba88cb11943df43c7878e1efa3d0c3bb0d2d1e661c083948f2f126468f47958796121a3c9c6490d251e46322816505e11e3628a878986ee1e1632286928eff03ec30d477d89f214ba3bbc32d072d1dd607d829c8e031c043a7476b8d5e1ec23b4c0a302491d7e3af87be8ecf11943d9476586fa0794349876382b61904184476184520a5a3adc0791b591d4e1bf832307251d362b786e28e8b229444e80ed1131)))) (q (q (ReplayFast.packedGroup 6 0x37c5a148c9919200bc54848c980160fb402a811116f6139c26e84d509c6021c35a810911922acc55885911582181c56248c987da002c02a8111010e1ad40848b3508f22caa239c5611bc908861f68b76815f2abc1178b18810711046fc400d801601ec03a807900aa003c0888b3504422af41f0807f16f62ddc2d283f515ca2a445958cdf16e600bc057828508d6003456986b50105088602a807b021f01e403a8abd15ca2a44595810f005e02bc1428220821f0004087847290b73654340483996560a1455e45478a8e2c923e7c0d5001e386229dca630a7511ce53f819514f50a36146844108e6278a3e6c00f0082002a29dc1d70856225a110c00d0d6907fe02480d482cf07640ed820700f600aa077c56f007e38146ef400d840607fc0848223044203bc29d816700191d0e0f68da88e6f14640f14733821a041a2aec55d0b5d1c26039810a89372cd45bf85911655086e0eb812d020d069e24d816315cd046e28c8cb51aae374a089c287034e1642088c1130016086c543811b022229ac0348ab28437048408f811914be01a453a411380162bb453f8113023a2aac0348a668087110442d400b8016086c021824316ed010e005821b040e1c245a7856115222cd41aa81d9068a076c11f823b04ee1c2c00286e31b661e0c021802b074a2d841f2871b8b121aea021c00516860d141a9804315a60b5c15e89728e172a441348004853f050414f470983b2076c1d180470055171e1aa834d0b8d086e00581d903b61c245b083a504360814022802a84371c6c5488b351b162af4089821a8e132a4459a8709023e2bd2384c709001607640ed8af50e362b0c5a781d70e151c6e548800b166a0d540ec834503b609dc0028269013238b2385c249014e2ddc1f287008e13362c10dcb2b1522002c59a835503b20d141a681db052e2af414287cf0f9a00ac0228277000a09a4463400b8436002c5bb46df96e60fc45a7400b8016182c5c546b98e022bba0d7c05b035e1642027c1d9009e0b3c0e2814e8a8f2a145978b290a8e2ac22e3c2991c6d16ae017803515150fe6019802f15010e6602e8df70731086e537821b07f20f841f6816f16c10fe610d81d903b60fe456185a594de0fcc5a743f984362cd453783f507e60fb42d28b4f16e62a445bf800516c209a439186eb0e0e0a9414383f91655119e0418ad287631c0457a421b966a29bc2d28a9104360ec4233859f0009119e2d684e709ba1354271868d0e6e1c2402d805700b22d945948abb15c6119c17e82548a9f2d2c2cf8b06876316940ec81db15862d3c0178b610b1201741d8421b966a29bc54885a50b5600142d6800b166a29bc54885c70c2216941d284e703b213540ed8205158600ac219804f0d722d4c56685850dbe16bc2af8b570d0a15ec10d82170c72153c2f846df805e1e1c1ee870a8d730e9401786df0f0e0f7435c870b8e66020c0c5821115c91b7e35d858307bd171e2d285ab074a00bc0ec81db0b82181c2d185c70d6e0f743988787164608142bd8ac30d7215645af86bb0d4a161c5c18619170d1ae60ec81db040a00ac0278ad28b8f00bc399810f010e062c02d805904222b6c0288aa88b5709a439187370dd61bb402b80590e0e0f7415287330502062c1088e3715510ec61d886ba8b4b0474548459f80ba1c6a2a3c0af022601862208060887310e42d285a1166510e65cc85a9165d0bfe103820504a10b7617f864c842307640eb818084030b0c40041ed83b2076c73f41258a8e17c2005cb3500162dea041c059031e020a005c34506aa09f4717800b14de2a441368047024a2bbc08f80991155049626a84e7008e10e4711400b9522002c08e826d00fe38bc1a2835504fa07b47128b7700a6001439186eb0e0e0a941408e37024907b627384d5086e0474136807f068a0d5413e812d1191002e00586091715040e5b083eb16e50306701808680a3076c0eb82950215002e1aa834d04020a741408e2f068a09f40ed81d70016040c01680510182297c023804515162a645408567054a377c6d98704818309b41528705018236cc0f6821105ba014c0238a6885bb29b40228b0680a3139c26a8a9d14e609b4023843916a6108c04c88c880170d541a6820105320a741408e2f005a002c54c80510ad2377c3758707054a0d541a68e1b0539002e1aa834d04020a6414e8e2f068a09f427381d909aa076c0eb8ac30872002c081c10d0205002e02781db03b22b0c140802d03ae002c16e859f0b5609b415287050e1603041ee81ed01062b340c5818f03462b7c59f85bf85fa385a2d5ca8b07ce16aa2cfc1db03b22b0c2cf808685bb2a745a9826d0846086c11482391416284c1898b448017076c0ec8ac305ba002c000859f8d6e1ae43988707054a09b454585671c4a3792005c05903b6076456181d70316167c0c085bf14f62b7c13684230015167e56b81a304722d1216ec05d07c216ac2cf82dd16c916ae1f082dd151d167e13682a50e0a03040f68b4b05bb16ac16e4051805a139c26e84d509c62a645408b19023a167c15287050e1603041ee81ed160e014456486150e66020c1f0805d0b8d18560ec81d70316068c0c78b0515b20bf40bf42019c76080400245f98a1a32aa2e3c2dd0d19167e2c185ab0b3e2c24589805d0aba0fb415343b18762021a100c201140e0d141aa827d1c5e) (q (ReplayFast.packedGroup 6 0x1cc70c802b021a0e8c02e80870d6a378c35b873103a22dfc5a780050b1e1bdc2b78df907a6105c21f845680cb01741aa834d03ae0a6403d8107021a019203dcabd00f62caa030c01f1c21013e5bd80010c0a017408880870d6a378c0848b350002013c03080830a6e163c54e873b047a02ba041cdf916fe110455e40618792151c71c873c80a337946c78dde805b10841e84003966a003c005804b0092013401680010006037c0a18061032209040d2805d0226020c0d180850112014435a8de3015d02165a98ab7022e0212041c00f001601240168ad701d22a9c2c7808282272d1455a858f0225014602881a31c3e1bb20d2cb4b15a22c2455d8b410ade045c3a041918002037c00781db03ae042c12083451c25050e000860516f5037e06f800316f60004302800f001601345938b2907ce00b459785c70b1e2ac4089c1170105037e0018b7b00020184302821f005a003c2e38abd00f7016c10f811700cb021c35a810909350186007800b009a01665a783e716c1000e007800b0002000c38f8049009a2d3c569804d0dbe016c025802d00b21adc398800508aa2dca02cc1a516e501462b786d2801b22bc0a0889680070004007800b00062cac024804b001a01341208b4f15a600145a186c916e50036007871e8007003c0c8800180fe2dec006800107c2070c2d28b7680032ddc006807f16f6076c000802d006a00cc032400180060034000805100b20e940b3804d169d014602a807b00a10006001800100c20154028c075166a0144595406180020166595805b166a162c37a8051957a045c47685c28003000c1d2800d00f6059c0248001021a016408b80511b162a9a02cc10d00f6362c559811515d90146028810d074a059c025807b0ac22dfc06f85850f061e1c3448db307ba01840448d8b00b1014603d8051166a040608b8abc81d32b2c08b8aa68003000c1d28167001a01240258561000201ec03f8b7b01d21adc3988db30436037c02880050e4a15c2074c3a502ce01240258561000201ec043805900a2037e2048b7e80b3015c55e4001801e1e0c3c387311b660f7432c8087000201640c5806104222b1a030c6150282084a001c00d00fe2dec0eb8003166a01840168035006600c406f842d0225037e0ed80dd04ea2c1c5648579038609fc235841280cb019406e82750285018603f8b7b03b60404030810d01ae035410d826504ea1cd406f814280c3040405d8b7b03b62d8402e80870d6e1cc46d9821b01ba09942b880e900c1086e21082208227104435c410196f6003c024821b0226108406781010e62088623980648437012c024804d001e02ec27384dd09aa138c13280cd02021cc46d985710d1a2c1c074812115d1040608081d903ae1adc0438089022e062c6c58181154e063c554410183b6075c02e805b00ae2ca455d82950201044e0258049009a02ec0eb80db021a044c35b80870002017402d805903162d2c5688b0916522b8c2b087410b7e2d02089c54f1b661cc45bd85610cb211440748ad116121a941098b69057605042bb80010c7a0f7430c878716da161c35d40e983a201742c480871bf21ad46f1822107a5037e355857080070034001810d16c22dfc2c48b7b01be019430e80db005a01340258265160e158c36640df8b12017405d81d1006a10243c187810e62378c70683d3087e10f42ca4003801a07640eb80df040e2cd4001811316ca161407484090ac21e0c3c3873107ba1964043800108a2015402c818b15c605fc17e8b410346393456840e996f607640ed8b4b0746013401580e900aa1c4a089c0bb16f607440ed805d0b1237e404386b70d6a0f743988db31bc61e1c1e98113065608845a9821b085a15c41e8c26501b90886287856104423792195c50f01760744026804b16a62c642b086f70443105c22b411396f610242cf8061009a012c2a7406180ca076c06e82750009000e1038b7b03b2076c0168003006a00cc10d80e900c2044c039802b07462d3a074c4e709ba135427181db0d1a03a45a5421b83b62d4c0748b188227076c55b80e9155d037e06f8b3481d310b413a80dc81bf2cac0068b7f00b62dec0ed859107a2044c37c856104ca0f74043802d00ef0374032c42d169d003603b800d009f002c1aa834d00e60a6406f400d96f61704005807700e201cc00680550222181c032859916e2086c14080f90442002c02a800d00ee01cc0388b710a82013c54b8a8508721624343861902122a7c3c0855f0b5d013e005807700e6003402a811100fe00bc04386b50212094402784111165013e005807700e60384007811100fe2dec0eb804f0e02230c07488e504a6145c2f4837d043a078c18e86dd11c21efc65a404f801601dc0388073001a0154007807f16f6137426a841304a6013c2da87210bd2087419585310a762c022dac07f095a12c429d8af90d0e2baa2ccc00b00ee01cc00e801f00fe2dec2ac857b04a101962d08b61087200bc5bb858307da167c04386b507ba378c3c385af0d76157c57285830b3201945908b3317222d6c5ce8e0708d22d241688dfe88732a5c53d8a8515460fb42da421b80ee037e03f821a80ef00345b0800b00aa04445bb83ed0b122324548802f010e37e435a83dd1bc61e1c55e800b00ee11045728055003a166438d821f08722dec5a78b7f170e17042de8b830cc6) (ReplayFast.packedGroup 6 0x782112c36d0c6a140411246c986fa1cda1a6c327069a1ae61b28e12890b130424246ab82ca058450045298a521e92352c209040e0a620bec17d02f600aa346c64513611a2600781048d0f1d7c240466582b6087c182446f8a320df46ac8d5508dd0a461bd80e70bf6145420b82908cc70d8c3da461d8f7e1a5a30cc24f04aa01b46d546158c8a153e07181ec85eb0df417a43ff8a06179411243db8f7e1b74080434d93260d342a7428b86e635541ed828b07fd18060268d828bff0e0c6ae45ef89fe10c22e1c3831a9d043e289810e8b631eb40078e1c876316c4306436b8a2a1d2a1a6c5c307020c9c2e1838306960dac086821504f20e5c305825507620d3460245c7849e182c1cb43b180d20ec22d2c3e5178112ae1be85a483670abc1824081810212ac0d945c3864e170a001c00304ed02d605a87ad04f9170e1b5838e8b7f0104055449b8a260df40888169093516f61bd8ca68b6b079c03b45a584ba0a5c6c380e10be6169439b45ab870635422d2cd571ac1167e0b082f08b33020425581b48b2b14646e9455d82ca192403b454f930208444e7428b85161a422a3c5e903f514ee1b68c9a8607179418145378bd209e226ec5150f8506fe0df8dca8937355c0f0446f822e1d8c0f044679ac236bc39b4457899a33da147c2eb051d0d4e28c835280c705d4031445582e232b221fc3ed19e90bbe1e5844485170cec14582ee87f703fc1fd44398c4e12943b542e79b621d9c173442789fe0c62173c4f70b9e0b9a205c95702d22462200c35106860b621fdc0fd00550fe649f8a5302c627ca1e8c4f7138d0b5627f83b905aa11c21e0cdd918e50ec605a87ad1ae50e661d183a508190d4e07181e285e70dac179434d869a28b407289e6869b038c07389f8866b013413f432b8042061218cc3b908610bd6072851703c50bce13c82cb85960d6a173c0bf084d0b960b4851303c10b5626f8430853f097413c42898bfe18042ac42758b161572117c5091b69089e1f58398812b141c04a405583e20152110c361053d086e2558a56842314546b141ed8a32228a0edc36b18d1075602f840a83a307541e040b183aa02c208bc519022d04461bb8110834f019c39e41a5807a1a920c8c3830c3501e62bd807882cf0da4521405380a60c620a1c4ef0a45045e1be8692822708a467941118a221e4a087cdc903c1040e1a5833f04f10406289816303c103a634d8d9a81bf146c34f853081831484057cdc30d2502562468d6e81130e143b0408585320a740598bd2810717bc181407b842a095203cc04b04ea087203bc2f5066a0bca032c04905cd016602d868680ab07cc45e402d844e088a000c001005a29ba01bc32d049900b65bd8037005a015404883e10f9a002c0f681c31b522d845a783e316e5015601681d7014e0ec2016c055005a002a02ac097006e00b40058111069a01b41aa8069052e01dc03581d7119a23444608095034e2272016cb7b0f9a00b201bc059006e01bc20087cd0e85014605581c7049d00de0008a6f00ca01e45bd81d7006e002c0e183b116c20f945a7403796c201a455e807900ca2cd41a6806d06aa01a414b806b00aa1f345bd81db03ae00dc03d80910222070c06a80d701062d3c132842100a100de1ce8b7b07ca2d3c5958ae50af237ac0e1820308f211ac54886f3006e2b4a03dc0911ada2332032c06516ed01e60328059080e1f345bb807b014e01e2041c1db010501e65bd81db00f2020e13a80d480f701e41f080a703b6035c21080d504ca2d3c028c561000a00fc0284079812e002a03bc8391669019602c8345069a092c1c74059800229ba027c03f0ade377a016c1db01aa000e2f480d680032dec1aa81d9069a076c03f800100062cd401683e1009e01dc103860516fe01641d181c300560444039829d024e01941448abc80ef2dec0008605005a013c0818b2b166a2dfc1438b7b005a013c5bf8355069a0a641f0800100fe01640e180c50016044402a8065024e01c424d86f907ba01dc017803114ed01de2338ae480cb075c08388cf157a11045b0404f966a000c0008b7b074a059c027800b00f201d43028e39165601fc093834d06aa0a5c088835300ca0c144658ae505ca2d0a032c07f024e04441238e090e16231a027cb35009e043408b8abd00ea362a02bc2870ff5013e5bd80010c0a00b41f08b7b0386000402b86fb009d015e01a8b4e809f0e940018167166a2cac5bf81af15ca065457a402d809e2d84032800300022dec1d2816707f6020c02b8d8b021a01dc5a783a502ce076c0ec802b040a00b401a80870d6e1cc437a85371bca108406e826501de0012016c02d164d01de02d8b2a80af0e94001816700ee016c02b8ab080ef0e940018167166a01940008b7b07f601ea016c1db160601dc01680ee810701940008b7b07f60e940018167166a015403a807b8c0a04045a7849b006a23b203bcb03164e00cc06086f680cb013c59a80030016044402a801f16c2059c087404f800600040ec804f005e00c403285ab07f229dc0628247152a2a2403d815705aa01da03dc00100ca013c017803114ee16ac0628a9507f2091c544846f00ef199454f4065809e00cc0028b7b0006013c01a81db04ea01da027c143009e017459a80030002019403d8101010e1ad46f18abd045e2dfa03dc23d040e02ec0ec81db03ae))) (q (q (ReplayFast.packedGroup 6 0x11e42c8805997022d8c3978abe806b2a3c33a8673153e2a742af8b3715221e1c1ee8059006a05742f2812115fd016602d8a8f153a157c59b878707ba00bc3c0859108f2162c31f82e100b20a045aa8ab9151a02cc0d28e2715c201c40e88b4d0bfa043473a808700622b3a0e8c677151106965aa8677150a2d720aeca8f153a157c59b805b15221e1c1ee802f0f061cc43c08a6700b20a0c2c884790b1618fc170837304060c3c32b86610b060e6c01a84731cee069438885e50c460484351841902ba1efc348415d88c207440d8815d0d4d2a465338a698b1616ba2c1c67516ba36145aa457f8cea19cc54f455f966e016c2c88b81153a29a42c5805b0c7e2a3c33a86730b422a8c2af802f1712160c13a865705a22a4403c857f15412a4633a86730afe2e5a168c5810cee19cc1688215172e2a8421685f08b072a74547858b00b618fc53485a115462e243c08de31521157e2c586750ce61ad41ee8de30f0e160c2d786470abe2a7c5cf4aa394d216842d186750ce62dbc32b8b6b153f0b442bf4a9d951e091c5bc48738c8a21ca3a1c6770cea0e943a1471187e61c4254cc643144921ee321887a952f2dd41f78b50952b2d8c1f28b50952319242c14a8f868e0d3c1c7467b8c3e172433d4a8b869e09141a3838e9513168c3014a878a7e192a542c5a10c0529a633b8675040a0e8c2c0855894cf15842af8b588ef7165c0ea877b009d0ffe1b483fe947f019c01647a584d6377a02fc05f050a00b62c5802c8c3b14641bd82f90bf61b7430e46bb9b961c02234c51b0706372a1e4c3c91a39100e03382870b2237f415143c99a5e0f24234402f805e100a2f2c05b010d160e2cb8e0a89bf33bc1f18cea88d334441f18d1c815f142c057441d82c20dd40f043ff8d3a09ea181c2ad0f4908de157831f17c107fe1b386c681170da434d8302810729a404580830d3629a427688b914ce17940ff858309de13ac11b8d2f1a7611a42368a3f086a3444620841f0ace00f41db80d50e6201043c18bcd0b6634d41f986ba83ff125445d408394d2020c533408b94d2299c04580838d36020a045ca6714d2179427688b909d61f2c3e4808b03fe11a41dc88b3094e34a411288ab00a600141358cd883ff299c534836907fd022e51f8435083a137c20f863308ee022c0ff47558a0e1254290462f93ea18bc3aa493f86fa0792461c643090d1cde1bd80c08e4b0c8c39243c18ca60f0226ec375127d1156192873687a3051c22a435589e20f421a2c37b09b909f61aa80010b920d1413e476580660012352c5190ec9021635280848ea314443a847a186ee1e821ddc377077507660ec88c295031fcc0f987d694ff142c6e2852094f70d8c33f4a7789e220c253ac11112c1006600c800f01b929ce40e86271061279e07189e6822b2f2c08a8c1a94df006400780d4866b10b419a40af815e148a536c349067e0b62535c42317b529961028a6494d313c445f46a989e226fa02ac51d00a9113622686a894cf13bc45a4a65841209e2530c4f109da224252fc5c90001297625389b494af129c4c44a4389de13b44e140558856015428e842b1151015602a889693fb19144d740b5892a12844fe407380e602d2060c50b018106ce34481b318e528fe2818430940308145004a2d819e00aa354c2b10d51284e2a285530be1049629f81249417060c09b4a0789e213bc4e44a0389e213b44eb4a01840e09322bccd131a4e0fb45e243358af20cd24fcc4a9181907862868ca903c10b3605f896485970b3416541b397b604745d8407380e201cc0d949f38a9214fc31b41e38a461b540f149e786f217e24abc4cf0a4919be254866e928b141c240432b80320caa49fc51302d20792465c0a3025512162428d888db31404319827a88170ab447043f988160fe2355c3750db115fe2bf8638899313244658a40899318a4264457b80a608742bd843088171aac205468994ca2e8408f8bb88023004434441bb8376372a467c51501ce233a48cc1d312d923b66aa853885170a2c652473782e61cda468c32712890d4e1bd83528e3f0e1438f44c98c4e28fa145c3611aaa0a2c26487888b4f169c6f4459591a2165236cc6d903ce167a472c32d1b75234636c81e711a1238612c835f07852346322859f855a0c442cf48cf8bf630221edc37d07b6329a041c36f0105233611c82768043191c247866c8037008400d8104919718b452e48c984520e1425548c38cea0ae41ad44679ab2355423348c18be61a3a451c37f1b3d0a2e156828a907305044ea47cd840a081c12747c3870635ea3d2c1650e411e4e15a83088ed70e0c3b3c36707290a2e322828a8ec7355465342578c8a095a3b0c5bb0c25095e1bb8313055a074c28c811703da0eec3dd80e104ae079c65882968e970e046cf439186fe0c841c847438b3a15623a0c34106111cf61c180e880fb0e1411483210e7a1b743df81171ac219042f9807c8e7b0c841be85190d920784070815b01120d440894737856a044a39ac321072d1c960bb8e8e8e430ddc324825f02211c7e6ac8d5508de0d44233471b9b02329a389c70f0589119e1be846683270ab43dc87bb0e1e079c35782c705e2064c33642e586ea0b92385c53f0c7115ce2b986388df7036c5ef46f7870203a237ac56304251bb614e829900e6386236fc025002e0352369c51906fa) (ReplayFast.packedGroup 6 0x7a0c0c3570fc5035e208880c803f088c014801f004a035c0c0836718961dac1ca810b072e0dfc09581c702fe195a0c0c18109fa150c0df84fb0aa2062206bc18109f6009400b80d709fa0a342a5801f0aaa00941b38c4b072a04141bf83c10c9a1f4c3228d3e851b06fc2a88543031317c4307418187de1f940148181076e007c0c4854b0aaa192c487828c87df06041b483908303205c2a585550302192c1f787e51a7d0fbe191865a8303037c1f784e9030210e43e587d703e21fca21cc3a518fd0fbe0df80df0aa2150c014801f002e00940858c4b0f32183c1cb85f106ba0d94187814f07de1f5c418881d1046190c21c44e9837e0e5c095824b0c210606014801f03021e042748c028f0300a400f8181037e11042748c5c8caf152c2aa864b06ce312c1ca837f0fca0a3600f854b1b56009408581bf074a35246928c65183e0a34666463f9b0236c226fc4f50892050431743ef8a86155431c8656837f205c1f781bf10521a7c11183a50052007c26f84af095a13e4411880d01be0f2c274818118a9137e2a185550c6e29cc69e4475821604aa0dfc7c707de06fc3e543ef8dee0fba0dfc7c7037e17cc31f854b0aaa11d43c0864b0a860fbc1c081bf1a9e18e430487c7002e009406b83c11bda0a5439287e517fe047c646447587de0e043c087c7037e150c00b8555074600941cb839301ae18e40d981c1038e11d426f8d3c8f0315442a5860310d20e0c3e381bf0aa2150c37b87810c0e1d9c2f84781804a005c06b83a31aee1e043c387e9102521a63e381bf0be618fa3e3c1bf10d215442a58017004a21c43e38a8090e317cc0df88710cb215442a58017004a0ba41be87f30f8f180c07d812902561f1c06e487190d21a6c647873d150121a62a585510c06232c14a877701460cb4401c60904a51f7e19182ec8f4b07d41a9474d99ea33ac1f28cee81e30d9407845618746122c23a874c87df15442a58602837f0fbc0df850b0be60e9c1d1883109e20ba4291832f0ede356c33f86810b9217bc539443d86ce1f0a206c561007e1b920dfc3a7074606fc27f85ef002e0e9c1d180250bd2181c30284330fbe1fb406a41bf906213c428583a5074606fc2e485e90c0e18143fc87df06c62034340840d0f66122c58641bf903a150c1d38555074610c421a84cd087a03443d287870fae0d9c1c1838f104618dc53981bf091a34aa21ec4cd103a20c42f985510a961b7c30184730a3a1fcc2c18d611b9e1ee421e88028fdb10ac406447381f611ca2cac0fb1ab9157e2ca870089bf137c2af47e998fa29ac64347e58c8a21ea3f1c02f04f11f7e1d283a30fb3344468e83e51a691f1e6f8823f05d91ede0178357068e09e231fc7a50c7e0ba41be87f28f4b1f2c0fa87f28f0f07dc3e547818f8e1fb43ef87e305ce1f621f6c3ed177d12f61f084bd009d1dee052812a8e9b12a425087e48e2317cc22346f98a3e1a463db876e8cc31db4292465989e213bc445465787460ea427f84768c7f13bc40943ef8a060fba311c5430aaa18e431e85fd8a021a6c2f38de68bcb36046b0453d8d3614f22d3c327072d03c618d80f08b4b028c0e44595814a10422bfc0a5039d137e31384de89d31f5c41181630fe5137e314886888c31dbc21ecd5b13e9100e6e1851e87df0e9c1d18a448447118411143c98c8632321dbc4fd0ce60e9c1d481d709d10a8e1ba859484472034027c223074a013c2bf83e307de3452027c223076e0e9400b802508060f8c124800519aa137c151804f0e9a099406a8bf085470edc111840307c6092400283a519aa0e8c1218cbf0dd61c1c1e4843d0c16346468b828704d60a8a26fc24b01460e8c1d284df18fe06b41cb869f094e1fa2201c3a50746340c1d283a307920e8c3058d090c12342c1db8cd30492090c0028cbd04d6100a2bfc3a50746340c1f48d0684470e8c1118d0488f3092c1cb42238afe088c69483a308f20e9430583c8844715fc1db83a308f2090c660859700ce09240028cd9003e009413585a70b4a1b9c3758c1302121c1c11182811d060aa22d3c26b009d1696135877a89d3146c274456984de15a22c1ca81105115fe1d28d128ad3108c42244799a0a0f9469343b7876e11e22afc8910c5a21c223ccbc5074a0e8c68283e71a2511ce1c48d5c88c30e941d185bb081910f61d283a31a060fbc68a848b0c120f221dbc3b7074a0e8c21e445987e6169221ecbbf07c62f021dbc3f1076d10ae1d283a31c690ede1d283a307d6340a030c06102090bee22c83b6816f0bec05b44198ac616ba0efc1df07bb0f7464143ff8ad21e920efc3ff03be305460983e9181d0ffe62c8c5507d2315a1eecc8507d231fa1cdc03f0cb10d6627e83fe863b2d9c5cd847b171d0b7621e83d485a319d42d482dc850729c41f38b5084eb2b545968b81166e2bdc018819f024206ba0e8ca7107d62dd20d2c42b00aa22f20aeca7107da2d8a03cca9516f100be0178239151d00be0178b2c806b19dc301402f951629c4547857f153a00d4084878102ba0fb45488b37153a00d437c83dd02121e040ae83ed00b600bc13a8079153a2a3c18e82d10c9e37ca03ccb7d00f22a4a0aeca9d151e08142bf815d0746160433b84e506b2136c2698b63170a169c6f9415d951e15fc01a81090f022a745338a6907e62d4201ac05b153a00d41f083ed166e)) (q (ReplayFast.packedGroup 6 0x88c023832d0156043427284db09a60c8415487051b66075473a8183026217fc091843683ab134c26d852d07ba088c023826509ca0d3c6e581d5086e06e425e855b07f21b8c53e41d589b60d3c6e584d30a5a0f74132812303be12f44f0413189a61384098416f82de18320aec059018a00bc0ea8283000a2de40ae82d10f0636cc2b8803314e10b465b1858908310a0e0178223038600141348a9283ab03140ea422384462df20eace3103a90746017828303a22c5a141c26b04d22a6a132c02f06ae0d1c13b81c3030101660628b7900b22e3401786770ce600145a8803f0ade181c5c0858504ca0a0c204840d0f0610843988db30be20e6c109857708a21c645c2428396a22a541f9813314e10996017800516a200fc1ab834704ca09dc2b886eb1b661c1c3c18409152a2a5c1f98a71008201bc0e3823f01562cb4086828705490756017825080b32d445be81d500b2161c2c58b8905a22cb20eac0c516f101662b384d309ca10c40178357068e09e414183e507e600141118a71007e15c437386eb02121e3c02c842315261c9c55f81d5047e2cb202cc2231d0a08fc02c81d516590a0e01780050ace00fc13586cc818b090406241d184da2a0a062cb8d018a18240178357068e0d3c305829904f22cdc5c0802f000a2cb45be826b050e20d40e84275805e00120e8c5b70e8503165c681d1002e2d8c017867706ae19d41a3834f0496182430585b30b6e0a6413c855914e20314441884110ae17ec2a18b38818b0a0c062827483a32e34304850316c6092c1ab834f0532005c33b86750b6616dc0e88559110a220c42b85fb0639150e0178b1b04d62e52281c6750b36192a275c35106860b5a274c017019228b225ec95b03e623ca220c3451aae0be221cc3cb0c86346a217c0fb1bdd10ae6e188d687df190c16ec511089213b428f876d1aaa1d5c349868f09020ce416e43b78c4e13d43a843a987121dd21d3c4d309b614c21d2c7bf099e125428f410186fa040424b8d6487470e046c340259a8a33241438ce4803f0d9c6ee4017802e00941b38ddd004a0d9c00b87c3003e20a40128367002e1b1c1d188070fe636343df86dd09ba208a1d1c7fd0fe603b440b41bf8a16148a00bc017004a00a61b388a2802f005c1d3801f005220a206cc4031b1900a653b83a50fae12a47008806802f007c41483a7002e00a428587d7095229dc290876d003e20a46aa8d8d0de2201a014c017003e20a42d58a80802f007c41483a70052005c0a780250c460edc2b081bf15020e0c06c84bd0fd90366414850b150200a400b814f0ac20e8c1d48477099a165420180d8876f0e8c1d484eb08ee29820dfc01f1052142c01281bf0a421db46aa83b70fe6205c1a287fd01f617121dbc01f1052142c290876d1aaa00940df837d0bf2358407085c50ffa17ec40b43a7804a06fc2f3869b0c1d0e963c387d687330c5c338428d9b8636e211ec4f100f3362424a8b0e809f0da46ee4025809e00941d283a30b7602a42084025804a01e43eb801f0f0e20a206cc817068a1ff2012c04f004a007c41483a7074608f421984351baa13ac28185c90a16207425080d90a4108f636f80798856013e406804f003e00941d383a300f217bc25a40d78e821b1a03cc5c900022034027848b003e20a4012808b00f208f42178d710a0a20c42788b0f01ad08f6406804f0916007c414802501160e9c1d1843309d6142c28f80d98ede356c41880d78d020d8c3fc40438d5a1a02012c3a301ae0e6468483a51a2e0364146854b0aaa00941258321179219341f388731a7100961d180d70732342411e8005007e15bc1d28d1701b2005c012804304862f2466e83e700ba1cec06e8bf88087035c1cc83a31a1208f4002856f037e34dc1d28d171986019c1db8cdd050e16443798db30dc62fe43938c170536010a1dbc24d047b06fc06b83991a6e0e9468b83a31a1203641468543002e0874123823d049233741b28cc317920a1c1f38e1310b10e662a885430be236ec00f828d101a013c19684ba81af1724146801f105206fc307869b0cb2035c027848b07322144285851f0eda1dbc6aa8d5b0f12362441f86f110750e6600f88290b9206fc307869b051a035c027848b0cb20e64445850b0a3e1db43b78d551ab61e246c488750de2218a1ccc5c9037e183c2e7869b10610a362dd80d9837e15442a186110c1a1a6c2f8407981b201e40278347069e134c1d383a3086220341cc860b072906261bd85fb01ce0daa06bc8811086173c44340798916134c339801f105206fc1d283a70746036421885c917022d8c03c8abf08822234424850b09e20d8c42d851e80f30e945b1802f000a134c1d183a701b210cc03c81230506035a03cc3a516c606fc5c0858f07462d4401780050aa2150c26983a7086210841a3854b0aaa009403087990c162de403c840c81af0e8c1d384d3086610c42108347069e007c1d283a3072a182c06b81890abe160a0c4c3a507462bec5788af301df162420640d789b60d3c1d283a31aba048c06b40d98ce615442a185f101de2df400b802501b200bc1d1800516a215a454940ef8aa219cc2a185f116fa06240778845044700bc002826b166d03be086802f037e0e941d1800517022d445b18b370882108c1358abf1526048c1418a7100ba03ba0c4c88d1112173c424401f8d3e) (ReplayFast.packedGroup 6 0x18e402b8347072a01640468629071e018427883630a16041431483630ce600e400484e509a6053c2e7831910c1053e31486810f5635543c4832110bd041610382090b92181c34082990f56214c6aa85bd10d5023600483e10ce6081c1028b1f16622cf4134826b15422e5c509860b084210b45c98b590b161032030c5450aae19cc31c854d07f60c84326887d0c8a2e7a02cc001068e1a7c1ca40579aa215142ab80010ce618e41f98b8480170c9c3e6400180020054011801d0412082c1b4835b0016022c06e40018002015c02c8061071a092c2e4861280c31fd402c8057000217242a28015041200742ab820b00460d6c27184d509ce002c20c80dd08620c9c082863900c2071c052808d03f9018610281af0a8a155c31c8105003a075c0138061064205fc0a783ee835f2ba41358aec829f053c1358ac9031a2b620a7cacb031a2b72082c015004e07040a740598fea0e3c02b800106ca20b42ab87cd0ae616b400a8205004616ec32d8801104a202421184a709e2016453d80d50f62028c35783990fa9016602c826f04da327202ccbe304d62faa02bc00100b204141cb836500ad0686673826b1971015e2a28015004e155c10280371c2a18e402b83f307de0684616826b186506860d0826b18da067c5da41a198ee067c5dd4057840a339c02b8cb8820b01641ca4061840a2cec02b8b1c80b30004104820b00c20d6c030838f00b2075c00a801d004e00dc1908e1502fe298c3ea4059840a2ba4576805784d61fd201cc3570c520c7a000c0011af200e402c805700c30e345004057806e015c1cb83650aa6151400a80270aae053c030863910021f542118321020a0a0c2f88c43033e2f3a082c8050faa0074013817f0fde05845d7819f1845018617f839706ca0d742a282070aae16b431c8321104a20042118061105a2014278868309521ec466586af0cd10186103820517a2339c6a18cb9199600cc0d786051a8d01660008d7906ca00e402b8059071a1f2400a802701460c8470a8801084615142ab8639188e1f542a6801d004e155c0c68805030a207c3288dd080b31f241cb8015004e155c10280590f9a028c3058573029e33fc6508201186d01663e683970aae182c2b980a3002a009c102814f00c201644004061840a06843ed82bd058232da02bc05700c1016661b8c43057e30aa02bc3650a8a0054013855700b2081c00a82090aae081401187cd072e015c2b9860b01aa048c63a8c7b18d631c46498297180e0afc142885280c30d942a28207002a009c2ab8205049a01661c68e150c7208141ee4039800235e401c8059002a008c08680d5036500de1038205006d016602c87cd071a323a02cc0150046043406a83650496015e1cb860b0aae08145ee8c7b18d60e6c2b98837057e324a01cc05719ba0054011810d01aa007402c86890072334c03087cd026a12f201cca13084200e4030c60b08f100e610280050ade00e41038cbb021a005400e8cdb0b161b9428187cc80b304342a9854d0a8a081c104855700460f0402c829900c101663038bec80af0054011810d01aa007408f8437142610841e0868900ae181c302839717ee041414080590a070f8425ec32d015501661038be70b16081400285630a9a103451f8bef00b22fc2082c10d0209015e103811f17ce082414c805717f510de08f8bf8884718a44164419802a007401180d500151026104820b06ce299452f835a87f721b4314889480070d9c00a8209040a008c0018a6487f32e9461d83e718710f5e0e98517082e0f5a1f9c8370c52213a1f7c7db0c521faa082c01d004604121eecc2710010e6e1cd8c6b04d231d21cdc26f04da319a1abc86f0c5a223a18fc62710cd085e04e821704990c762ce8462830319144714085805e0d5c0c082770c0e0212168c3831bc10aa60b483130c8e0dd46b542a5855e0c7c16d428987961e5a141c51b02f109d61c4861a84cb058c24b81e0841f0e2407d81e883df0bd436a852683bf125c29041d5891a0fba0e8c50702f9012628584ed0d5a27d200bc0b30092005a035c5a11b2e170403541bb80ea36b20dcc5c10b46017a0bec4ed0a4105e627d853082df05cc0bc84e8802f005c39f415d802e1b62031c01700c5056600b83fa810b005c0424155802e1762098c0170511031600b8da68187005c2eb406f802e357a036c0170c6501ae00b815880bf005c2ac402b802e00aa02cc06f02a9010e278850b0085014627a862e801300245474035897a2602004cb37018a2e3402c815d008e00d40e1865d0842181c11f8a93005e2e040028b79165a1c8c37586c50dce042413480390b220024061403580b2057401a805100be011c26d834f037602ac6ae8017008e099433b84e50cea136c1a784d301f6048c079843703a2372c0dc8841140a285c0be853f0bf628443018a190caa19245cd405f806a1c0457b4051806a03140ae827509b60d3c036806b00d21aec5568b79165a158c02f403580b20574132835709b60d3c01a806d00d601a459681ef052e024455f82850446282446380e513bd00d60628b79018a0164132815d04ea08fc0988047005e0144596860d06ae0d3c2b18035052e2afc142822312e100d60868e2b008e13942698123086e07440dc82df0a7e11ac0b786eb0e0e00d414082a482df1b8c1078aa1058629e2098c27502de))))) (q (q (q (ReplayFast.packedGroup 6 0x105c173899106d625fc1c085f306ce09a412e84ab0dda2332238c69f07061d9c4e682e712fd117e07180e51455110e2fb868f0b26110a22ec5091399111617f8a5287830f044ec439d873a233a218c50912a50f0648183c113b622ec0fb84f10a1612a42188e01062226ba03dc32700f510de18b82bc8783276c45d83c1120510c6278841909521ab21e0c99109e207dc14889cc85d30f0433f40eb84020d8c1be84f10a460ba43b6876f1ab235546ad82f5022e29ec34086170b1a15942e580ea8847279414889f6883b356c20ccd8913411036386811684eb0e2413a8dcb02e20562204c0e11be10fee2fd889e87e71ed46c08d8c85f3142c20b82f901da17ec49b43ef8d56374a1eec4fb01bd0f1627883c480731ed46ca8038878b368c6d843a18eda050a17fc64f05fd0c4618d86b884030804188849510410e7e3488520873b1ac43de8344873707140f383a08717142452443118622208219cc38902b207a207bc0f71b790c46100833906210236278808d1b110d5e32183dc867313bc2788811011620ba100c201104d0cce0a0835686230c4419c838a84030804199880b10421fc41be83c484030e740c8846901c2056c410839b0eba1ac4410833310160e7c100881487bb0c5c33643a18f76045a1cec51110410c461d0839d073e144418843d589fa1a7429743578c5a0d5a1e2c4990715000e170864f00050e2e1d0839d0c86329c288868686670e2c19987f105a220ba1e0c61f0d02172416a433387160ccc27a87f10a3618ec40d4333902a0e841cf851506660f543d583c106c60f141c187f707331a7c3b343338a2a0ccc1e087ab0e8e0f140c880e107310f161c587f087830e2c3f8851b0c761ed440d439b87420e74321848887330e741cf844487170e2c38b4311878a0c421c5c48b09660e2c3f3851307420e74321839909010e2e410848b0a260e2c1cccd910f76249a1c5c3a1073a058c24143118eb20c421abc45d0982117a1a7c61f14f50d1e36a88d6867f0a442618188863f13dc0df4319898212fc188c6430901002e25189f500a21ecc26384cf00150c2e27887c11b1903ce1bf8113061608a41a8864111820a62062c1771bde072407980f701890a461bd85fb05d108262f48d76840f09641508290840b03ec14d4017933223ec0a089b88003000400b416f800205ba0dcc001037101ae000806a82fb0004274415d80020572031c00100c50566000815882ab00040aa4131800204c2062c0010189030e00080c280df0004037406d800201b202fc00100bd00ae000802a804707cc20e401d882e080200ac4f1094e142437c40098a322c2a001c647191900060048003000100261038209040a00041b382790b8e00041b3801505020c4400e802308ea00041b3800902fa0e2c00a82810aa6153412586030c210026102800104120d9c13c8207069e0e5430580088623081c102800106220e0c0be876b09b61edc2ff860b02460942188c209040a1f14000430389e2149a17fc64519190bee2788b0f13e90bbe6ac87a485b31ebc493421984320a7a165c6110b82184a160c253008a093a15fc04b1c390af627886290f3e3622141c46b0669003e009800f030909ee12e808884df1444461403d807a0bea136c311060509a61b386be849b146449f41938626064a111c5110f41082e18a87908403143c177402f805e0b2a0e2c3750b3d06861bf80e8829f235c042cd750ed9009e18981a0802b005401387fb0f320e04042814e83831a7c3b541af81a2151a004ce2900110686156872082ff12cc214417d881200020a7c381081104163218c00811b36543aa4061892a078202bc49d0c8e19b201cc4a102f900de6ad8a20804b143425484f10a41002e251817c80030094193820500020cfc012820b05ae0b6430f803707060dc42a28557001616b46dd8637029a1fbc28c86450d261eec357866b062a1f5201bc00106fe2012012c00106fe0e04012885510be20f403080570cf200e42a285570c7204141c587cd020a081434f887d011a182c3d5814f1ab20c5c3d287dd006e1f420a7cca3199e09ac67f410586c6081c1028ce71996068414385e50cf9009602b8679007200041c0837f0a9a15142ab864d0c72009442983130c8a34041c58d4a804b15142ab80570cf218e401c80010aae0dfc2a6864d040e19146a58025071618243e6408d89e229ea030c00107061fba02bc00107061fbc000805707021fea01bc0a3006d015e02b800107020dfc1c1837100c2155c2a6864d0aa6007401186030216023443b88790bf603b43218c1c811b074c15688e1108e0164425406190be219443580598bf603b46eb40578a3200041bf83710f72015c42f86450d2e17ec432405780020dfc1b8805700b2201438a87b90a32191434b859f0bf61f8202cc00106fe01643dc851900020dc43c240598a8a155c43f83590d3a18f4257842880af1ee428c81d300ae36344024057909a015c43e40398072000430f833f0d3609ec28088010c5a206202bc25906be0eea01cc00107e60e0c1bf8381007218a4400403990de20cc43f885d06be074c28c825907750006000805704463544000867300b221bc2a285570c72015c1a38395011a00e4004838f061e139426984e114263754216847708e2071419087eb11260c0c43f4059800235442a285570ce6) (q (ReplayFast.packedGroup 6 0x1562102c20f075208141a182fd1c25098e24b86f703e613bc4b78643086e257c3788546836b25ac4ed8279095227341c5897e807f13bc01f81b50e7a0e0c24b829d1aa2098a1d0c1110b7a261a14ec50709de2c3a131c50709de149c20185bc836b07cc4ae85bd0f72356c0ae895f1b1209b44b781a112c105760f986430de2193c0c1896102ca0c541938c52807f13bc4c884a90a16100c1ec4023895613bc01184730e7a09e4282820f0b22125c290876d1aaa190c29c8c8d0be639a410240238a16043427783a10046125c132852112b61dbc6ad8db10ae5008e285838109de25ac4bf802302360df425489db135e06d42fc852106d21a6c2f980e10ede1dc4078829b053a1c3c36186d10d5e268411a8263007e05744e943a1870213bc12e83a1092e0994700896106221bdc4af808d12dd0e864b584670741165632783c884f303ec3b5827905d9164e4d983c512e916464ed897f0a160f122c7ca7504cb0df413244ab89de163c39e84a90a1614843b68d5509560f6c2de895c8957142c290876d1aaa12aa2c7c58f0c9e13bc254850b1c0214843b68d55079228941a28a4e8b1f13bc28584a90a421db43b78d551ab61bc429385bd07b1163632187368b1700dc3b7458986c60fca079c32101e5161e17389128aa722c405f89748363154c455415f81ea03e4015403f862e050401f815f0361160e12086108aef01f44d945738dee25ba011c4a909de0094011876d0ede356c6d88a2112ea25cc18d871e8ae30e2c4b3456b88ce32922b4c1290256010406e45638ac623f22b3c8ab117e0e2c45b4565944235444cd456383e625922b0c1f312b9157e0fb88ac8ab714242a545598a16100c34745478a8e2582128c09904a104960928612840f23cc10388fe88170dec2054125824a0b2a2abca49132915564c18d5b144225ca2a9ca49117d137e48383171349124633f836112bd12266398c89050e31ba1fdcbdf115a02fc4b843ad83ea279a199c1f5091107be0fa81ee85e70dec1fd425f86ee097a0e8c48d03a109a633c826885bb124426f402583e6009201ec56b007909f61938534805f0bb412e838104fa0d9c01742c9891a0b72153c7b705e5015e18a805684cb07cc13241b5895229fa01fc35f062e18b40a083330cda19c416481b5007e0eb41d58587054d154632280ae8a9f13bc276894a8a9b26546d889708a970dec2fd84030d29151e25480d88a8b36742924045849e094c02280aa8a8723ac452800b11b114fe4568441116d0bde05485bb05ed02de4f9860b0c31017e12e823500be02da15bc37f056d0bde196825284ef17146f882f704ed09e612e83670b8a37c4303823904f10afe12e8367057d09de1c0825d06ce0d6c30387b6846708cc6f8402f805e09da296c4cd1c85149e4ca8d89130909fe2078413009a16e413f42bf9aee0afc13c405f8cea017c3db451789e213bc4a742cb8c220b2c30140e781c6039c4894513894e12844dc4503894e26fa22dc62d115d003600688b883c714340f1405f8bda177402f44598c4e116a1f6cc9908b20fb4681400b8282002a280c4a90942254227ecbe1117113ae18a8b0a89d318b4273cd8d0c8a0c4c3d444e586f2138e07683fa84bf191412f8d8c89c3129c28f44db89b601cc200836911760e443b3838112d626444fe854e89b710043b544d386d21b1a200c69b00e5061e2758c97030d07ee10a8d7303f61a1420044bd816e0adc251c1310531120e06d84a317bd108e2f585db00bd0ed64fc84b719c501ce4ed8483185201ca0dfc3851b7d01ce4ec88bb090601cc1da8423097a10740df44bd8702353c4d0830b135e117e1148724884725fc1508990876b276424184231b9e0d9c1da4423890622ec21e841d08be13c421186c90dba1efc255c3d9132110760fa896a81b3142c06c44198b6a1eea039c9db00e6120c34f865b0646065c4fe8ce885df12bc38b407393b20bbc1c08073090622ec27881f512d6142c6a789a108320c2c3d989af099e05dc19186c71bde147c6dc834101fe03f424589d307a200ac0a581ca85df01cc4ec88bb03ea2644177896b0706120c1b38d4f076b1b1c4d0831f861626ba039c07313b2120c0dfc4f10702353c0df841d0edd08061da820083db1a44293407389060c7c25589d9090601cc19183291176065c64681ed0979131e1858a2480e722ec039899105df25fc10889cc80e726442f4807283db13c40f68d8906161eac17789f083db27b430a8a3680e70d9c27888bb12d60de407187a503da17e436b89fd0cbe356c1bf8c0b00e61062255c8bb095628c426383230889131e1c18a5b042235fc50e44ab9176264419f89cc88bf117c4f280e713ed0c7e18f89d9117612ac4e2403986c600e225ec64515310c7e241835513b222ec18f80db09462f6218fc38306ce1b1c6a7864f191a0c7c3228a4a863f10743b7831e89570c7c3b68d5913221e944b544a3938a02fc4bf44898a1a1acc3d2448384d2276a15bc675056d11e610a8d4c88eb35541ecc3451399080610083d888e3080473d43c184021a8a1dac20107690dae10086a685eb1914527426992060f0434f88bb04d20f744b581f1139a145c1be82f50dae1b746ad87bf0d2a17cc30785c90bd225fc1b1867d023618a44d780f1134109a61e0869f11762714238896b03e20df44e680e5073a) (ReplayFast.packedGroup 6 0xd3e28484e0864b16f426d4305892a163216ac1b111e90b1e254849512050b1624a838a857f125425089d2856f125406c42b38a160e92158c50708610aa61d083d884630f6431f89c4844b13c4245848d0926240417488fa841b13c44d241fb8082360a0edc7550ec61db204ac64902221d7c04a4187858a0b1c106813904aa073c2d6848b0ce105ee11480a30eee37741a1832d0702200c14c41738c5219b43cd879d0eae356c242415186f2327a066c2a90a52008204dc5f50bee11c2049c1730f2502465e3857907d22f02037c09b012600aa003c2b70b4e0adc0bd800703160dbc10a832703f6061c0668091056201ba048c3270a760d2c6a8406f82a2089431a81fb03b601bc1598091084608c468f42b79346001c15b89b104da276215bc17b06de228a003c08b11ca001a145c1cb0392029425a410386fa09642fd80ed0786040c149427b8d3636da0bdc17b0d36169a0e2c0fb119506e61af8259037105ee472817a828f0ad40a38cac8343191420682c682f71cf40bd89e103422854507808b003200d4151417b82f6022c1b4869b0e7a268c1bb801906be1e64322899304b207144b6417b834226c207bc38701ee05ec0f441c5855a074c6e381c482f705ec0be81288327064c3494269814635a2111c4990f2905c607d8171041d085e24e820682eb12c416a417182ea05c40be8768840f190c3d485bc837317ec11140c581460c9406241079362000c22240e78e120c12035c22908aa09ec19280f901ea085c0154019920a001c00c401d86260a2a00cc8fd003213e406f801d04d21a7c03581b90732312c1bf810701cd06e6035801d04d21a7c103879906ca0adc1be8587121101ae00e82690d3e2264452806b0732312c1bf889d00b22282035c89906fa007413482bf1135007634f801909f201ac28d819108d20b4431d852f01c2056c0398955128e122c00e406b8d3e006427c89070dee0da45d9810701b60d3c10388bb114a1d1444e86430bf62f5c0358bd481cf039c3278643183d039e073892b01ca242a00cc8fd037209a400c81c106e2229c4a882e7123d0dc60e0849108d2056c165c5110c8636946c987b4803306e4134890108920b2c1cc865b06fe0c3c480848f00310b2e27b834f11e223fc47985cf07ad006628880188373241c37b8bb305a211e44808207037222ea103c20711e906e644c88a5113a074c1be8125882e17ec1e3406d8c520d8416c4007920a1a7c214800703821dfc16880df024a13e42dd84b8800f23f4482869f000e0e64625837106fe23c4327806d125a138c4a9406d8c8634fa003c905000e01b434f85a7079a241a036c6f71bc20dfc036894d08ce2442036c8f11bc20dfc327847902ce177c2ea835917661bdc34f842903a60b2c29e806d095a18c438085b30c2217cc0dc88ff082e10e44968921126624f4076840b0e92111a165c6f70b4e0b2a1e3c4f30c8611241e3869689230d8c47944798a2214544a94467929224a402c893888b30d8447b43cd91e20df448182b78e360ada137c44908b100761e5801d1b9a09ba15fc63f194d0ade27b8db11b12247213bc7ab1aaa0f320aac25d06ce075c13b82b7057e181c233815485d735441a5847882070bac1264013842a0c9c6a881030cf629b2003c9050026001c34f8c4a800f1a7c3b5876706fe12f44858913121a17ec3228c95000e323200cc8f916222402009c8fd120a006447e80130efe23c400984ab0d3e1e641b283430702241c47b84f70ad5004e47e869f0026124200cc69f0921004e26f84bd0a8e1a7c32d8125049604ac0968019016603740858013030a11a22a3c2d1121a000c48b42cb897237fc16545278c862562165c5bb0595137e190865a886f10dc6e044bd91ea110447f44ab8d3a243a248c34f0df510de0dd85a31c620a6a1e6c34511fd0d3e44b80bf11e50a7624d894084c7191c15e4201879a0f3c10040c1892e142c1bb86490102130406041df9ab60d3a087c3750c8e043a040c11102ca020201fc497007d06d6254839e836306c40da80230e7a077c4e483830de226a408887b91ab615920efc73d092e272401f899a836b06c4011856307b625920d8c0231389041628381de810319246d04023804606d40408105092e142c277851f0eda35542de86f70abd04160da84ef0a16125c290876d1aaa044414e80db04c606c42a9869b0c9e04120d8c3690706367a040c023053a06d424b808103ee159a040c023036a13bc28584970a421db46aa8111053a164c0da829d01b610dc37882810a16125c27785210eda35540d887710d5e1b443b787570aaa292405f89a509be190c0798321045219b4337815b17ca18ac0408a3f04dd10de285849709de14843b68d550b7a142c2ab8970853b06d424b82630706142c277851f0eda1dbc6aa8d5b02220a740fb80e9116222fc378843688cf08d41d14437944222ba14ec1b50b2a098c1c18367072a0e3c07481b503ae1bc414e825d04ee0afc2f18af709790a76277850b092e147c3b78d5b0eda35542de8526836b22ec0fb81b484c701540da84ef0a16015424b85210eda3554132858f09de142c02a85210ede356c1bf86f101d225bc248862912bd06d645d840109b6120a01fc643086d008e01181f3007e1bdc0da849704c603ec13c820f053a0ea61958568853b190c27782050be6))) (q (ReplayFast.packedGroup 6 0xd4032816a806b142c4c889c507b2370c0a1401b838a0f1c00880cf13221234024808b132900460088035003625f44e188b9009e05164c782111395013e37b89cb05ce275a00dc0350022290c00d82bf03c1006e02780350022290c283848d028a05ac269801b1492062645f899504222742027c035016a013c37b8262809f00445218035057e013c0fc414583aa2702028c495028900d602880111486274c4e584950a16152c28f898f0eda10bc6aa803480a3004405a805100cb05dc19180a317fa01940e4416b8a1612340b540518022290c0e284a100a1055e07088ca80a3142c06c89ab0a96261a00dc97b0a9625c2008c0b5002213b4501897d0036020c1b489d31bba0624205401b89da267c27689cb140613140b884d313a6102c0dc89ac802300444e9808b13ae125428580b50df2267a008c051016a147415f808b046e359c6f7832302ee133426c82630022006c6c181570396072425a84070865098e0bb832300e60e0c15f8e1306820c2432085070592267417d89d0846f022c0fcc23700e50786200807306d21d4c06c89ae82d7100c1d04021862600820a2c31304c504f647687aa80a304340ee818b03f21b847468051019f05c41e380b50a3a0f3415f80cf027a26b418589d6819f359c1918177099a1364051826917fa12d406785bb0af6095209ec2a90f72356c4fa89db136618b4189820680a305c41e3897106be263c4c88449091a26340a283c703ba062c045899513ea01443d5813d06160b2c321875702d60f3c24041458a0e117205ac2bb03c2004c27784f1016a0aec0a2808303ea1b3c1e38965011625ba0a2c2bb1b9e0f1c137836506521b1c0a2426f802609ec50141299b960e941da410388320442009c2bb03c20d9415d832904de004a01ac1111359004e0098dcf020619e41948365006a1b1c0a28128802700d415d8dcf002622a44ad821112cd09be70983c68207170c08142378c86036416489aa820700d413d896e81f3189c16c406f8c7e1e2201ac237016a07cc28681dd05761474081815d120e015401a86f1092223e41f9878912021ee43df8d5b099e36c447e80b911fe0d3c38080f900dd040e1b28237016a07d40ee82bb0652373c009810304de1b1c145814505b626b20a2c14d0b4a028c0a2812a85b701644e5428b8576004c081848d0a1a02542a589aa84df0de40e988bf1156329c1b182590f720f0c16c82ab0c3e189c27e409582d2025211bc27b05760786367815c821f228c4ba40b5857611fc1e3810f016a10c418240b5857611fc081849500c2043c05a84f10e3a0b9205ac2bb00c20ca405a847f00260de40a681e102b6169415d847f0206141c290876f1ab6004c1bc85f901da279c0308365016a043c27082370c3e22ac53d88ea821f14f405ac2bb08fe0f1c0818507021e09bc16d80b509961482137c2bb08fe040c24a836d057601840878a0308fe004c1bc81030a0e147429081e10ede056c0b486c3051604e438e89b304de26b21b6c10f1406105c15d847f0026043c081850713ce11c2087c2bb08fe040c1e3810f0026127c4b4410f857611fc009837906da040c45182bf03b61304276810f135913861bc81e113ce05a445844cb8eda35542de801285170ca41454305857611fc0818305002512f61bc81da85cb26cc17289da896f12844be448f89e2260a117c22f13a111fe6e7806083c703940f1446381b223e2226c3c900e503e60c1844c8173098407a841f019202e2037c06f025604b407c817c824f08ec09344578ef2118a1dac1e91b96360c22b43a588ae0134296429d800626ca030c2bb0d9e0182022ce310089057608182af078e01840ae829d0de223e41a3c05911fd0a760ae88f0850f12344a540618de201820b6c4f1120d018625e8103055e0f1c0b6828706f20a742788060850f243448d8373074905b632781830a3a14f434d84b713f20d1c1da8c611a82074423f876d1a4235540b68cc7050e14e21a3c48f1229018647c816900c10b961a382e4897b040c1e383db0de203044b044ab89de23f224fc4ed0609089611288fc891f126c49d4103855e0f1c1b2848f0206124c13d8d4f00e60d2c519896b138a13944e64103892609ec378896b12fe276c4d7836302062732249c96b03e6240a247c3c7055e25ac22089cc8907120c45d44858362240a094c95b12de25a42c48960811f04ac094808f02f911c645f88b9007222aa237c44113a1119e24f854a88ab00040e64445867e259a21cc4411381040e0e983450f721ef43df86ff0dba040a218c4f112dd103627889da85b713c427689fe855f004c4c241df83de2632009c2af078e10341b284f112ba077c3638987196a1ee46ad801283bf2574194836509e210c40a689710e3a353c4c38349196a0b6c0ef87b888631c744c789710b12261a211c4db010b02143aa4417892a01ca206c2af04f62652205c4ed131d043e0b4810e87d3022c0d842af855e261218dc403124d0abe1e388f50ac2257425483e906fe0abc18d846f0cc10fa608d8986878f0f1c2d5898487af152438543cd86d21f0a1e3c73d0b5626744d089a50bf6125432184f10ab109160d7824519650e9627881da873329ec4b9438b91ee07dc4574387864e0b6a1b8c4930a3d0dbe26784cb1aa6147a0c4c5bd0f7e133c28384950a3e130c27681891395) (q (ReplayFast.packedGroup 6 0x4401a808b1306000c4ad80b512e6024c0248977002a25ea024c08f0ef500d60298003016a0254024803509e2143406480cf078a203c03740cf8a1a0f1445a40c989e219e4067806d00e500d6008803500920d8c25884f105d21eac6aa80950cf2014c493807280930254029800301ce012406b80c88093025402980b501d603e437b804909de0ccc0ef40f98d360da4457853f06be0e0412b8753116103ae0fa86f7116a22dc27288ac81cf025402980030116035c04580c9829e01ca04ac011019a00d2047c0a509620ee4207831d082900d600180b5012a00d4380808f133100d604a84f10cf200d4029850d000602d406485230ede356c6c480ea819307d40a280ce812b00d40018095116626fc04589b509de03e204ac03500a6000c04a88e5117e140c292876d1ab235543d289951b1a15da04ac1f501ae020c1b4869b0ea6129c06c88b0806b000c05a87770d3600d43808999137e023e04689ba806b028c1968053006a0d7c0478629002a28843d587b11ab2355422586af012a232c07089ab06fe228c1a086a4811f00d41af87770d360cb4029850d03a6000c281808f132a09641dd89b306fe228c1a080c9140e156c4e840c991962ff4064816f01cd023e3bb869b02f6232c4d980e106260ab465789da806b1ddc34d80b5134a00d4278899d0ab60364157817b132d014e008808f096202d419685bb015209540298414821f17cc1a18dbe819b029425880cc811f000c4b1800311ca051a008c01112fa043c0478011016a25cc4c189f50f5635541be8ca712fd043e00880af06d2004425b862d09ce043a057c0b512e5024e0fa88aa811f000c008895a8043143424a831a8023004400180b512d200840fa808f1406267c4eb81ed139500e65018038811f022c521869b06d207d41be80af0c8a1d4c4d6403983de272a010c08f11720046008808f00e6123428380b50006008401c82fb0a0e02d4067814a807301cc24684ed01ae26944b781d113ce024c3b640218a0e13b400180b5004222fc03688a88043033c01c88de8023023c0088021094207d404580db0d3613b44f386f707f6262a010c08f0942050a008c08f0042022c06d869b000605ac1668aa517be0d7c34d8369083a1bdc3a9895d12c20964156801106e61abc19e402189da000c05a80cf004222bc25089e70dee0aba0b5c08f000622a2049c99501260c8c38f414b816a00e44d24147816a25bc4af801512cd051600a88b681f3258c37b80f8828702d4457869b06d2116c27383911161045e3d58a2281f30ccc4c440eb934a22bc3ff806f12bd035e4b781f5117d033e4af81f5115d023e047848b019e0294066c77b025a0cb406640cf8a26023a066c0a508aa15fa04ac313055a061a049c9d709d226ca047c8e5011e024c2868a490a1a13bc18d89da8127239404780030ae225ba047c0b50006024c04a8a03011e25a44eb806d13a5023e05a800301260254066896b138a276c51087ab1ab2355418589af06460dfc3638341022e023c35240cd816a000c0498095019a141c1468926819b141c501800300f225ba04aca03134a257c4cf89a106c603e2049c003016a0da404586c7012625944d489c3019a2712049ca3513d228e404a8a3a811f03843208093011d03363168313019901be28681f5066603aa032c46103a1013e2778332809310e44c54037894e152a01ac4a71331008605a895e800700841c180030802366c0394003806a000c28380b512f225cc277838301d201e44c140358042000c28380b5070600d40748a070092044401b807902ee03cc0c44049940e0aca01ac507078e266c37b849514922692001c003016a25cc283808b1306123c03c40038006141c01080b5009208f404584950c8600d432789b301b2019435484b11a5900d6045838309fe05dc6b38323028e135c0c480350672013c74740658c86125408880d90f7613046c8894507962742024c08b070613fc1e389a509e2125406c899702ee359c39281470672135c01a823502960ef4024404f82960ef42d480499ce211da01bc50700f226ca010c021009e012401b89af085e0192010c04900de0f1c0018021018a0e82037c42f009e012401b897513560b144d4404f8092013c18583c680cb25fc1188990809f01940248037016a11cc107850502b601bc0278a0c80df013c0378a3a80cb01240e28051078d01260248003018a1cf44d9404980921cf44ed404982221ee46ad82e10c9e00dc0e283c700ca0f34024854c80cb0f344e4404f86260ab412f4037800605c41e380c500ca013c263830b006e293a027c003018a01940b883c7009e00842de404f86c2141c278804f0f721efc6ad84cf0d0219fc2e4861f02ea0dc44c44065879a276c0b883cd132a0f1c327804993a2260c4d98643062606e41968b46806f0d14010c0370f71004631680208007012400188b912fa274c0a2850b0022235c3b68d55022226b40bb80f2809301241e384ed0006004428582bf00ca14843b78d5b13ea134c0c4898280cb0044024850b09da0afc290876d1aaa013e15483a1132101262768003057e0784008859509da142c15f852102ee1db46aa80f2806b0c8c06b401b8222265a001c01b0022000c00d8035131e37bc07089cb05e6033c4e14035803600442178003935a000c4e9401b838a13b400880b50036) (ReplayFast.packedGroup 6 0xb6008849501990046008802585fe16544d74011802200f401c850b00f200dc005805f005a00944b7405f82da0e7c483403d810a004201cc07d0015004605e8011007200f448389b3018201ca01ec0cd011a0a740664011802200e6278850b073d004608780bd00be01cc48380230c86260c18b882b117e00f44e884c30a4a00e43b687710c4a18ac6aa87470eae1abc29c8011063219bc04d83cb0d9500f6321835f062e142c29081db0eda1dbc3b98771066e355437e84530da21abc29c83570cde1614312862b13a217d404d83c10f061e2c39680950ba200f202fc907002a142c00584db023a075c02f8df1074603842f980f913a1017e1b3805f05d9047645f896f06fa08ba05ec0bd023a02bc2a288f8823b193c1e480cc81a710041c840bd86d21d2c005403d827e04ec161803d04e209cc08e80bd0b5e08041fb40cb83ae0e1412e83671aee0d6c06980cb056a0564119802a81e7056c079410f80161f7c001410188a20f841dc83af18f9025618b85990b5d00e625486430cda255c3d1400b8202025401c800b078e00944ca4101815e025207cc36f0f7e14e204ac039012a23d4066c003006e136a04ac03911ea020e0018367012900e601c80af0016020c19f80f9078d020e01c80af0106006c066840d0521033600583c7007202bc07c40838a16020c291876d1aaa033207cc02513a103361a288b6814b0c5c10b403980720cfc47f803900060d9c08684db012b1b1c2ca40398072225c032c01b1205013e27883610c5209dc33f403986f6000c01b80388017013c0058037006a257c032802501290196027800b006e019204ac04f001600dc478404f812a013c0808990812b013c052800a809f110404a800b006e00d4027810f13390256005844113a202160458078809f110401b88fe8017002c027895c80cb25bc05788f0809f002c22288a8807304f426d402589e2142c0da400b8016009401c899509e2077a01cc00b00e600e401287a50dae356c027803500ca13c41d6826508b20892032c00b08dd00964568039006a002c01240398016000c26d8039055e2654278806c807300e400184db0016019407c82ae80cb020c0a14025888223ac46c80251149002e005808509b60192042c5fd0116000c04240658d36022c24140398f4a1b743df8126801702545018145019a07bc01c82af00ca136c0018a2f001623d2066c145012a280c1bc83ad019a1404501814386f2050c0014145915a110447380950882051405a80030a85051650184bd09b5025604580948287076c26d4095802a050c44b82d5009e02544e241439486108c0014095802a02540278287075904f604181da80cb0abc4ca8065131d049e1928002821f00944b3406b89e201aa012c58b004903e604688d481d7190c4fe40d184b20f0a028c8f111f20d1c47a40499b5a1d6c03a81e8805b03ec07b401b80a203ac00d802d00920f6c4af402d80f207cc01684f1002701e401b895f002600d2016c08b01f1006e03c80eb078e034405a80fb0502014424b8507006e11cc10780f70036267426684d902b6003c4cb87bb0af619240f38d910d5e00140648487062a13ac2ae856d079e00b433740eb80a200fc0754103862e081a07cc1f312dd03ae081805101d601e405783db018203e44b7410380a203ac0578995085616f2075c05100f207cc075808b12de09b407cc0fb01ee26ca075c05103e6125c03c8507011625bc4ca826d0b7a26cc4e887bf01ee17ec070836e81a303ec1c4825d01a206bc093829680a301e401b8051011605b404788f70027004c06cc0d1005d023e01a88f680a300dc03c808b02da023c06c80eb0702141c24a8a2100a201b432182bd0f5624341878d551c26043c34740eb80f200dc07d80f700a223e206cc08f14421eac6aa85bd014b00dc47a409381a217a4122843a811f01e40458037120d01e601b8015120600dc03c809300410216049808480f3029401b801511e200dc00a8279016a23dc01b8279041e03ec1d480370dee09e424282050be6005401b807911fa00dc047813d1b61023e00a808f0a4e12542ac4079802a0ac404780791249031e03c8906814b00dc00a88f501260b1c1bd80150562147c3b68d550a961b04349406b8a0e01e201bc0eb01ce000c01b80a5025a031c3bd870905ed00de00180a301ce32cc01b89630e02040c4da837d119213bc2a889a6806f000c0518cb3006e297400f89c10a16262c07c854b0bfa281a01bc0e7006e13bc001806b094e03644b08021135d00de277850b0006050c277800303fe00dc4d584a701b100de27780368287295c0ff80d9130d040e4c489b712c61c0417c89b481f3142c521898b1386270423389b481d7007c00140e7887a000a067c649020503360fa81e28193143c11140818a220202057c18b07d102562a7801881270054255408f8a2e0062029c2af143d01260c58060806b0aec0ae40238842008a00ac18b0361004628a8442800700d400180490022256c286808f00a6260c0498094802300d400180490022256c04780150a1a0256291876f1ab636240574015806a014c4c140118022033402980030e0200d405a897312f600544c140938126256a047c4ef12f1014e01a805312f600d4024897909ca01be37b8970809300d405a89730116260c0248a210f66133c181897a8093)))) (q (q (ReplayFast.packedGroup 6 0x28c01f807b007e1ddc30582ea807f07fc0038367065a384c049801506aa007200ac015007e0212021c04f0422015a01fc8e5006900f608680c9017e01e200ac035002a1cf405740158316077405e803f034a005428c803d01ae025407c83ee807b1bdc00a808b00860a8c32280530c3a00f2021c0cb019a0d4c36d86b1119e010a00ac6f703ba039c07c8014807f030405e803f03e2039c151808c80db193c3808126809b063461f404b8d3e00961cb832d002f0e041ca83410efe041c012822b009a005c27d81790136135c0c18433026e05f200bc04d07020e541a18017014e04ac22b8e32802f00640268381072a041c115802506860e5c625877f020603d400b812d01ba385c025806d04821bbc14c860501321c043508c488133193c1fc8127031a067c02b8bad175209ac5d3406d825a040c07a80dd0096094439c8124802f0e041cb83950686041c081804d004a0d043bf824b013208fc0af82990e5e005c0c18cac802f0e0446887d90e02005a026c381072a041c11580250682312c036877f014e04ac096818301ea013401580dd026e135c0bc406d87020e54083822b004a0d043bf806d026202e40bc802b09ae282a098c06d020e0e04012839506860d041cb877f05be060c656815f020501b604c806c804b00941c088d102a611b4214402587020e541a18397004a040e14b823f02550096214838111a2054c1ca83430682041c327830d072e1dfc23584ad08ae193c09281310b6e009438080eb0205049e0758c8c824b160c14c411d8c5218b44eb403b82a600ec3be41158a822a1a087c3d71ce1041e39a83210452041c3788381071e0bb41a18dbf0b42182412782c11d220872083c321070a384c1a08229060d02fe02a80bf00c1040e68d8d3307ca343a06ccceb19de0f9c5de40c9817e015a05ec00700690246048857907ea0fac68a409b89a215f2041c3170205020604d80d9017a09b4041406f8c860bd2036c04d0259015e02b806b019201bc4ad851b07aa260c234815b00da23cc040897f02071444321849d02e50326245806f12b601ac234815b00ae25fc16880810a22190c0b9898280af25cc02b86f112e9015e035806f12b625cc4bf86430a220644234807102b60e0c1bb81110f76079c6c886af1b4a25f402b8d4f11e5015e17083650316082c02b81850556187c0a48386810301bc4ad806b062e0c4c479893112e901be0ee806d00de23ca036c06b05de01b2037c06b0d3e256c4bf806d02c610a4256897b12ee190c493875f019101b6035869f12fa01bc081895b01020e0437b839300da260a081c06b0d3e25fc234838305a2056c1c9898312e60d84165406f92fe25f403788f2810325c41bc806b0d3e25f404088f302fe25dc081898302ce022c6fa85c912f225d44bd851909e60eac32285fb084a119434b410380d601b4194865a80db25f427a897300da25fa040c06b0d3e062c08189830a320202081c97112fa022c4bc851906f2074c4bd812512fd02064be88f30cf2189c4f7897501e225cc0a98535128501be224806b0d3e1294040897501e225cc31682dd020601bc4c1410586ce14da001c0031071001e00180068033000c00c41018006041a07cc003030103de00184c881e7000c48c40e780060d3206cc0031245035e00188e2819b000c51340cb80062932063c003148d03060018a54817b000c50e40b78006296205ac00313b102be001896c8137000c507409580062372047c003126902360018a40810b000c48240838006285203cc003143501ae001898080cb000c4de40618006271a02fc00313a9015600188bc809f000c4e740438006294201fc00311dd00f60018a3c802f005c612400d91b60034623403984ba076414f8219026208e414c4037800626c201ac00313b900b61b3832d1afa07fc3bb801f06920d2c01682150a7629b416b8d4d029a02da016c43d03fe007c1968dbb000604340398023136225b451489a28047000c4c9401d8006264c4d889dd003a268a010c0031345006e08c8c18802b000c46988c50c3a23a2009c51b04e90046001868c8017045464640038022000c0098015001600b403c80d90169002e0098015001603ec03c801b01ee0c7a005c00b004200fc249402180ca0056009838109e219e4005805503ae00841c580b5062209741768073054e12542f4801508c50086010850b09e219e40638072802713c4005802303e600d401b83c7002500de011803f1322288423a87aa806b002c01180350716008633c8020804723d4027808e804300fc0394003802213c433c8003006e01cc0108dcf0fbe008c15b89968043004401080370cf201cc03583c68043000c1b380370cf201cc278800b007200dc454867900e613c4010403983ea1b1c15b8960804700dc33c806b00e500460058011021a07dc01180110016239439e868a8047241c07380d68023004445f801b13b50046045869b002a01e43bb8896801700440308dcf001500460118011005b006c4d0402380222684008802d11ee02bc4d28039041a04143b78d5b07320054005899d0eda1d5c6aa897306c6125c02185cb0b9a03044cb80230ffe142c33186430a7218844cf85f707821cb4080899901e6032201cc01100161bdc10684db005a23dc00a8265018217a44af89970f6e032a016c0830199004601682c70021) (q (ReplayFast.packedGroup 6 0x1ee46ad86290cc6029402f80c5010900a6190837f0052041c011402980f635fc02b401f86fe02bc08380230052015c12c832111460d04027837901da17ec1a287bd0f7e1bfc36e82930cca054200bc03702c202ba005c0190116241c00c808b002e01cc32180850d3e007c078800a803f0064045801700e6007c47f8479010a1a7c47b89270f7a1ac43dc8d5b0c5236246ed88970986172407287110c1d005e00f88ff08f202144818019002e022c01e892f00b2137c4a0403d8c861a7c214848b0cb60c3c00b837d00320f743d3862911ee03c4028401f803202141ee88f080271cd40c14009821a007c0048012803f043400f8013834a0e0c6a88012803f043401680db007a2fa2009c05500320694030838301d200d40298013003e0102029c011009e00dc01086290a2a0d840324041809e0e74011401f8ed605541764013809e01841738056801300b4020801f001204e400983811a9e00546ee835d004200dc15683130c520684057401f801200b419180411bba0e5c11483431d1e06fc0db88028013002408080530012007c03e8022803f004c0574009802602bc0098053023e0024086806b06461b1c0e78023068602d40548089011e007c5fa406b805a00240208037065a1b3c1ba81cb0042056c156831300d3004417881eb1969014e01680a28013122c0298069005a004c03580370542005401186cf004218a41898009015d01a6029802d06461b1c1cb806b06820d0c15080230452044c0df81bd1005014e32d80530142065c1e44053815a071c32d401f80d2014c00f87ac815b046409080130d3e04340d98ba30e6602cc62587ce815737ec64540139852004a051c2a100ad004e01680130083015c15080228027043400980410cb61bdc0cb844c8083004c22f81008027004c08f845f021a00ac008864f17fe00b406d4013823e048449880130c9e03ac5ff80411795028608684010eed027e3338096813b04cc0dd812a81330d8c02b408787c2021a04bc3e107a502561f08e0c804f0fc4013408f8932009a040c3eb004d01b61f3802680c70f8c0134053824607ea024c037015e0084008839a808f067c6184045800e01b201cc3cb004d005e34f8016805704043278003041200ac049801500aa011401380470d9e015433c8073006e04443dc8d5b01020d8c09a84350b92026433e402b8126005433c807300aa000c0228027071200b40808d4f0366194c3278011013e03f40318dcb0252133426c85e1086637541fe8deb01ee14d46958d2308fa318a005c64f1a7d000e001842d0bd2011421083dd0126009c1c480110c9e002c015804103f603541308e0f052e1814054823f0476012467e8ced000a03bc678402b8c9e0044049808f00a9002e327801114de01541df86bd053607ec0474003808a009c0498003077e002c03a8df114dd002e35e83b107bd000e022800307ba009c2dd860d0016193c024801119f1002e32780930152024412984b3052a0154008800a800700ac196864f07ba022c193827d0022054c07b8003188900ae02280270b76184c0498389084e0ee426c841f011a025c050802b0bfe0e3401c81fa808b0f741f084370089011e0088052808b011c00a8093008a19e402a8095002204040cb8073009e0f2c66b8121178502563278094813318a4010404787c210dc3278015008a024c02380958cf201cc0088094808f19e40e3801100e60a2402740458132024c023804507ba015400a8679005a0404039864f0022013c1e58cd70242047c5e181fb17e5023e0298c8c808b01141ee80498d7200dc1898315011d011e1f08436808b0f8421b8045009202641f0809d008e1d3407f80fd0056028c14a822d0c1a337c06182b907a1028e1c4824f0e06160405583d0808f011c3a6409d8092090c022809901fa03fc1f080930712027412485b7005602ac1e881fd014607ec12e810481570d4415c84a28147028c21a40458126012404c80ff07c202ac2df8047086a01143a680a38c1633ea022c6ef0089012604c80ff07c2028c05680d90dde0122056c2ed0159028e28d84fb014614c2056c09300aa18040d940a3813203fc1f0809300921bbc06c80a300aa06cc176860081471a6404980730c9e190c67c404987c20e240248bbd087e33ba04cc3e1086e024c0c880550116040403980110c9e013c1e58c110232335a04ac04f07c212ec14440918826024401340938efe041c07d864f0022232c09580a7004e12ec10d8d2c811b10441f6802680db16ac02a806d034a039a036c5c300aa039c01f832900f601b2041c03f00f70844027406d8d72008a032c3770325000e04280030041009e03d89630e02019401389bf00da37d447d83db137501b6036807b80ca009c16889be804f01ec4b18383004e35444cc402780ca01ec4b1846902b626ec04188fb1262009c4d3408380ca01ec4b1846902b6020c4dd407b93760774380807b0936269a03dc1dd0e0226ec33c806506fa249c1ed86430f721efc6aa88fb1ab61b7419186d3191a056c03d89b9095e07340e580ad029a26640878629192211f4640407b9376190c64681150cf211441db81170f6a366409c899906ba0a9203cc3bf048208fc209807905fa087c0ad830f0e2e02dc06780c680f3090411f8090807f043403581a5005b00fc016805480a72f2c0908ce0807f) (ReplayFast.packedGroup 5 0x267c31389a4802300cc1ff86e9002100f601e8c350352309201ec19f034631e201cc0290ec1004e00984b900690076481801d135d00d60148026803b05940b0896a802700d400e80e906fe193c0758012806b009c01a801d01d20dfc327804908da002c075804d191900960b2816312c1007601c89cd004e00bc01a801d001600e44b58397004a26441a287bf0dba05440b08321135d00e61cb830f004e00d40058025005e007401c805f13f6278c01e85a713d5017e01380350016058c01c83970642193c0378013804e00d4017801d0026317a01cc027005e00e404e8d1c803b00ac0138023005a12e2004c40f0011000e00e800280b730a4001403b8076000a025c04b00050096012800280b3026c001405789be000a02ac1c10005014e1ee800280a30e9c001404f88d2000a024c3590005011606f80028087196c00140418a66000a01fce21000500de2278002806b12bc001402f895a000a016c4f9000500ae28d800280531a7c00140278852000a011c531000500862958002803f13ec001401d8966002a00bc08d0506024200ac05b0e52174a008c033010d00260048d05177e020468140098012009c0368d1280132f040318bc4800f0cac00780dc8007007c01b800300460dcc014800706260c540108085008a00b42e1803500ae026407980af04b2146465a87b90f7e0f0c36e801705c601540ab824c800f001c02a8009015e0e0c00180231aa20084021801f006e00b4042826d0169001e00480af0706007c0038015009e1454008802d010a35440294011803e00dc001802300ae026412c8d510042007426283ba8013007c01b851900120ab401087890f7e1b740088003004602d43278169019e1374142832719a1005e3df86dd0f7a1bfc19d81dd06e6038c01f82a1051e0792004c1dd0006008c0148009006a001c0418054801314640e981dd003e00dc001802306e600443c487b90f76079c1788017010a00b402b809901a1000e015800300121eac6aa801f006e1e34027400380560e0400f8037065e0cc41ae8099071e00b41878085000602bc00b8068800700a4015836100420264017801f000500ae00f8014801300a4015805705da0c3c0168085003e00dc0088377008200bc00180af002e32d428c87bb0f7e079c36e807703ca087c20440038126000c00480548083007c029402b808202bc014809300aa002400f802a80830e0400f803703a601040428d4f00420ab418986291b12376c25f8cb507761ee4133871280830774367801f009100a6080801f8052007a01ec629042d00a6027832106fe00a402a8007020e00d43788d7f004602d40108057068a))) (q (q (ReplayFast.packedGroup 4 0x4c017805b014e0234002812c80030194009805b00fe002c02f8061005e04b40018001011a0016024802480030904123807f025a04ac000803d0b2e080c03880bb01c20174009805b021a1d9404380310d6e1ad417081091bc606140d38097012a04bc287836b0836096c058874f088e17cc00a80470911000e005800300ca017400b8247000a1d941208010802f000c02f8c49033e308403f812d0026005c01c406180be000c0308c5703563122030c00b00fe0244032801300c201a4016801f04fe04b2034c05b007e060a030c07905c20c0403082470ec9018608680311982089c662403180ba004c0868030807b30bc0cf8c6e8023004c0868c4f189a004400a8c5b0c0a3172005c05b0016000c03081a9007a3122030c00318a200f603f812b025a000401e40038006017c0ca819b18f100c639483b2800701fc034876500620184009802f0006065402d872b1849000e001801280d3017c0ca819d1906063c0ca8065184a004c017805d021a021c35b8db300b6054c00982bb05a60b3c00286f5042615bc2b68d31080a3432032c0631782016c0958c7f025a002c0ca819f18aa000461d4063814e004a030c2470121017e02d800a802700a402d8012809b2f2c5e2847b1781012619a802f0385009601c84b8803b009400e4033823a) (ReplayFast.packedGroup 3 0x10c193805b003e0064003827d006602ac06d8055189616c44af80098036046a003c0370007000c02b800680070004039836901a600ac0758002800f00ac3218002800b016c25c40038006017c02d801c8007193c02d818318bd0006031812b025a02cc001804b021601d4000400380a6004c053812d006a013c022805b00420e5c3b58321000d000603180010012017c00180048013000c00480630121002600980a700be000c0008bc500122eac0cc8bb08013000c004857500b6002c0c1800f008200fa005c0650002000c03c8bb700ce165c00982e10602013404f4005978a2ef40d68bb08007000c2dd80128007)) (q (ReplayFast.packedGroup 2 0x143b0802d0b9226cc4cb8221135900160018023004e00b40024009800600040148043000e008c016827d00b6014426a832700b200ec00680030002016c0148023003e00640218007005a09f402884d5064e016401d8033187a339c055800b01b6050402a8c4b0b6200244b4400b800600040148023005a) (ReplayFast.packedGroup 0 0x80030012001c03980430052015c02f83270046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23599 : (runProg 6 (evenMask 217) (s23599,get4 s23599 0) p23599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s23599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4138 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5298 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R Z7036 u64 64),Z1853,Z1853⟩,(R u120 Z2820 120)⟩,⟨⟨Z159,Z4556,Z159,Z159⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨Z2210,(R Z7458 u80 80),Z2210,Z2210⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z347,(R (R Z4914 u14 14) u78 78),Z347,Z347⟩,⟨Z1396,(R (R Z6346 u64 64) u80 80),Z1396,Z1396⟩,⟨(R u109 Z2361 109),Z7730,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3543⟩,⟨⟨(R Z560 u107 107),(R (R Z5097 u14 14) u78 78),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z6616 u40 40) u104 104),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u113 Z2558 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z5522,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1924,(R (R Z7180 u40 40) u104 104),Z1924,Z1924⟩,(R u60 Z2947 60)⟩,⟨⟨(R u84 Z183 84),Z4739,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1204,Z6092,Z1204,Z1204⟩,⟨(R u60 Z2254 60),Z7517,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3317⟩,⟨⟨Z370,(R Z4960 u107 107),Z370,Z370⟩,⟨(R u96 (R u84 Z1444 84) 96),Z6394,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R Z2458 u64 64),(R Z7781 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3589⟩,⟨⟨Z577,(R (R (R Z5121 u14 14) u78 78) u107 107),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6723 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1024 84),Z5645,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1996,(R (R (R Z7271 u40 40) u64 64) u104 104),Z1996,Z1996⟩,Z2999⟩,⟨⟨(R Z269 u14 14),Z4770,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1323,Z6154,Z1323,Z1323⟩,⟨(R u45 Z2298 45),(R (R Z7605 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3370⟩,⟨⟨Z475,Z5000,Z475,Z475⟩,⟨(R u93 Z1485 93),Z6498,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z7832 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨Z605,(R (R (R Z5157 u14 14) u78 78) u103 103),Z605,Z605⟩,⟨Z1760,(R (R Z6848 u40 40) u104 104),Z1760,Z1760⟩,(R u113 Z2708 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4434,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z5958,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2164,(R Z7382 u64 64),Z2164,Z2164⟩,(R u60 Z3066 60)⟩,⟨⟨Z300,Z4839,Z300,Z300⟩,⟨Z1360,Z6256,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3469⟩,⟨⟨Z518,(R (R Z5061 u14 14) u78 78),Z518,Z518⟩,⟨(R u29 Z1507 29),(R (R Z6570 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2525 49),Z3733⟩,⟨⟨Z747,Z5217,Z747,Z747⟩,⟨Z1818,(R (R Z6951 u40 40) u104 104),Z1818,Z1818⟩,(R u120 Z2772 120),(R Z4090 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4150 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1860,(R (R Z7087 u40 40) u104 104),Z1860,Z1860⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z165 u20 20),(R Z4592 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1158,Z6058,Z1158,Z1158⟩,⟨Z2215,(R (R (R Z7464 u40 40) u80 80) u104 104),Z2215,Z2215⟩,Z3207⟩,⟨⟨(R Z351 u103 103),Z4922,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1409,Z6366,Z1409,Z1409⟩,⟨(R u45 Z2384 45),(R (R Z7743 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3548⟩,⟨⟨(R Z564 u107 107),(R (R Z5105 u14 14) u78 78),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1593 93),(R (R Z6624 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2578 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4172 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z967 84),Z5549,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1957,(R (R Z7207 u40 40) u104 104),Z1957,Z1957⟩,(R u60 Z2959 60)⟩,⟨⟨(R u84 Z187 84),(R (R Z4751 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),Z6106,(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u60 Z2261 60),(R (R Z7539 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3325⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4970,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u96 Z1451 96),Z6414,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2467,(R (R Z7798 u40 40) u104 104),Z2467,Z2467⟩,Z3613⟩,⟨⟨Z582,(R (R Z5129 u14 14) u78 78),Z582,Z582⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6767 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4340 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),Z5670,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z7299 u40 40) u80 80) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 Z3018 63)⟩,⟨⟨Z277,Z4804,Z277,Z277⟩,⟨Z1333,Z6178,Z1333,Z1333⟩,⟨(R u45 Z2305 45),Z7630,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3385⟩,⟨⟨Z495,(R Z5021 u103 103),Z495,Z495⟩,⟨(R u93 Z1489 93),Z6526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z7851 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩,⟨⟨(R Z612 u80 80),(R (R Z5163 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,(R (R Z6858 u40 40) u104 104),Z1765,Z1765⟩,Z2734,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4444,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5974,Z1107,Z1107⟩,⟨Z2176,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2176,Z2176⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z314,(R Z4878 u103 103),Z314,Z314⟩,⟨Z1370,(R Z6294 u80 80),Z1370,Z1370⟩,⟨(R u109 Z2328 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3489⟩,⟨⟨Z531,(R (R Z5066 u14 14) u78 78),Z531,Z531⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6590,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u49 Z2529 49),Z3739⟩,⟨⟨(R Z771 u80 80),Z5238,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1826,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1826,Z1826⟩,(R u120 Z2776 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4155 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z5444,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1867 u104 104),Z7143,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨(R u84 Z173 84),Z4668,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1172,(R (R Z6070 u40 40) u104 104),Z1172,Z1172⟩,⟨Z2246,(R Z7471 u80 80),Z2246,Z2246⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z355,Z4928,Z355,Z355⟩,⟨Z1416,(R (R Z6372 u40 40) u104 104),Z1416,Z1416⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3566⟩,⟨⟨Z568,(R (R (R Z5109 u14 14) u78 78) u107 107),Z568,Z568⟩,⟨(R u96 (R Z1654 u88 88) 96),Z6646,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,(R u49 Z2588 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4184 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z972 84),(R Z5572 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1971 u104 104),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2978⟩,⟨⟨Z218,(R (R Z4756 u14 14) u78 78),Z218,Z218⟩,⟨(R u93 Z1286 93),Z6118,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2283,(R (R Z7543 u40 40) u104 104),Z2283,Z2283⟩,Z3335⟩,⟨⟨(R u1 Z408 1),Z4981,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z6440,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7805 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3635⟩,⟨⟨Z588,(R (R Z5133 u14 14) u78 78),Z588,Z588⟩,⟨Z1734,(R (R (R Z6785 u40 40) u80 80) u104 104),Z1734,Z1734⟩,(R u120 Z2660 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5682 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2136,(R (R Z7345 u40 40) u104 104),Z2136,Z2136⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨Z289,(R Z4820 u107 107),Z289,Z289⟩,⟨Z1348,Z6198,Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z7641 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨(R Z507 u78 78),(R Z5029 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z6540 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2516 113),Z3707⟩,⟨⟨Z618,(R (R (R Z5170 u14 14) u78 78) u103 103),Z618,Z618⟩,⟨Z1788,(R Z6882 u64 64),Z1788,Z1788⟩,(R Z2755 u56 56),Z4002⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4464,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,(R (R Z6000 u40 40) u104 104),Z1117,Z1117⟩,⟨Z2183,(R Z7418 u80 80),Z2183,Z2183⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z323,(R (R Z4904 u14 14) u78 78),Z323,Z323⟩,⟨Z1383,(R Z6312 u80 80),Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z7703,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3498⟩,⟨⟨Z539,(R (R Z5088 u14 14) u78 78),Z539,Z539⟩,⟨Z1553,(R Z6598 u64 64),Z1553,Z1553⟩,(R u113 Z2549 113),Z3760⟩,⟨⟨Z782,(R Z5252 u107 107),Z782,Z782⟩,⟨Z1833,(R (R Z7001 u40 40) u104 104),Z1833,Z1833⟩,Z2785,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4162 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),(R Z5467 u107 107),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1879 45),(R (R Z7149 u40 40) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z179 84),Z4734,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1196 u88 88),Z6082,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2250 60),(R (R Z7493 u40 40) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u120 Z3304 120)⟩,⟨⟨Z361,Z4932,Z361,Z361⟩,⟨(R (R Z1434 u20 20) u32 32),Z6386,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7772 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3578⟩,⟨⟨Z572,(R (R Z5117 u14 14) u78 78),Z572,Z572⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6694,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,(R u113 Z2602 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5618,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,(R (R Z7249 u40 40) u104 104),Z1975,Z1975⟩,(R Z2994 u124 124)⟩,⟨⟨Z244,(R (R Z4761 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1299 93),Z6132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7565 u64 64),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3353⟩,⟨⟨Z459,Z4993,Z459,Z459⟩,⟨(R u29 Z1475 29),(R Z6480 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),(R (R Z7810 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3645⟩,⟨⟨Z594,(R (R Z5150 u14 14) u78 78),Z594,Z594⟩,⟨Z1749,(R (R (R Z6821 u40 40) u88 88) u104 104),Z1749,Z1749⟩,(R u84 Z2670 84),Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4384,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5774 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2156,(R (R Z7371 u40 40) u104 104),Z2156,Z2156⟩,(R u60 Z3056 60)⟩,⟨⟨Z296,(R Z4830 u103 103),Z296,Z296⟩,⟨Z1355,Z6238,Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R Z511 u78 78),(R Z5045 u107 107),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1498 93),Z6560,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2521 113),Z3718⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z6934 u80 80) u88 88),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u120 Z2764 120),Z4064⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4490 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z6036,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2188,(R (R (R Z7436 u40 40) u80 80) u104 104),Z2188,Z2188⟩,Z3158⟩,⟨⟨Z332,(R (R Z4909 u14 14) u78 78),Z332,Z332⟩,⟨Z1390,(R Z6326 u80 80),Z1390,Z1390⟩,⟨(R u109 Z2356 109),(R (R Z7710 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3505⟩,⟨⟨Z546,(R (R Z5093 u14 14) u78 78),Z546,Z546⟩,⟨(R u29 Z1567 29),(R (R Z6608 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2554 113),Z3764⟩,⟨⟨(R (R Z798 u14 14) u32 32),(R Z5287 u103 103),(R (R Z798 u14 14) u32 32),(R (R Z798 u14 14) u32 32)⟩,⟨Z1846,(R (R Z7011 u40 40) u104 104),Z1846,Z1846⟩,(R u63 Z2805 63),(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4140 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1854,(R (R Z7060 u40 40) u104 104),Z1854,Z1854⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z162 u20 20),(R Z4558 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1149,Z6048,Z1149,Z1149⟩,⟨Z2211,(R (R (R Z7461 u40 40) u80 80) u104 104),Z2211,Z2211⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4915 u14 14) u78 78) u107 107),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1406,Z6350,Z1406,Z1406⟩,⟨(R u109 Z2363 109),(R (R Z7733 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3545⟩,⟨⟨(R Z561 u107 107),(R (R Z5100 u14 14) u78 78),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6618 u40 40) u104 104),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,Z2575,Z3794⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4168 u14 14) u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),(R Z5524 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,Z7185,Z1943,Z1943⟩,(R u60 Z2949 60)⟩,⟨⟨(R u84 Z184 84),Z4741,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z6094,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2255,Z7519,Z2255,Z2255⟩,Z3318⟩,⟨⟨Z380,Z4961,Z380,Z380⟩,⟨(R u96 Z1445 96),(R Z6398 u64 64),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7794,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3591⟩,⟨⟨Z579,(R (R Z5122 u14 14) u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6740 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),(R Z5664 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1998 u40 40),Z7284,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z272 u14 14),Z4774,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1327,Z6156,Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R (R Z7607 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨(R Z481 u14 14),(R Z5013 u103 103),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1486 93),(R (R Z6502 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z7847 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨Z606,(R (R Z5158 u14 14) u78 78),Z606,Z606⟩,⟨Z1761,Z6854,Z1761,Z1761⟩,(R u113 Z2714 113),Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4436,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z5962,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2166,Z7395,Z2166,Z2166⟩,(R u60 Z3067 60)⟩,⟨⟨Z308,Z4844,Z308,Z308⟩,⟨Z1363,Z6258,Z1363,Z1363⟩,⟨(R u109 Z2324 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3471⟩,⟨⟨Z519,(R (R Z5063 u14 14) u78 78),Z519,Z519⟩,⟨(R u29 Z1509 29),(R (R Z6572 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2526 49),Z3735⟩,⟨⟨Z748,(R Z5227 u103 103),Z748,Z748⟩,⟨Z1820,Z6956,Z1820,Z1820⟩,(R u120 Z2773 120),(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4151 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,(R Z7107 u88 88),Z1864,Z1864⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z166 u20 20),Z4616,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1161,Z6062,Z1161,Z1161⟩,⟨Z2242,(R (R (R Z7465 u40 40) u80 80) u104 104),Z2242,Z2242⟩,Z3208⟩,⟨⟨(R Z352 u103 103),Z4923,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1410,Z6368,Z1410,Z1410⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7744 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3550⟩,⟨⟨Z565,(R (R Z5106 u14 14) u78 78),Z565,Z565⟩,⟨(R u96 Z1639 96),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u49 Z2579 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4181 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z968 84),(R (R Z5560 u103 103) u107 107),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1968,Z7210,Z1968,Z1968⟩,(R u60 Z2961 60)⟩,⟨⟨Z189,(R (R Z4753 u14 14) u78 78),Z189,Z189⟩,⟨Z1254,(R Z6110 u80 80),Z1254,Z1254⟩,⟨(R u60 Z2262 60),(R (R Z7540 u40 40) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3328⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4971 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1453 84),(R (R Z6418 u40 40) u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2473,(R (R Z7800 u40 40) u104 104),Z2473,Z2473⟩,Z3620⟩,⟨⟨Z583,(R (R (R Z5130 u14 14) u78 78) u103 103),Z583,Z583⟩,⟨Z1723,(R (R Z6771 u40 40) u104 104),Z1723,Z1723⟩,(R u113 Z2617 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4346 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),(R Z5674 u107 107),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z2115 109),(R (R Z7312 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨⟨Z283,Z4814,Z283,Z283⟩,⟨Z1335,(R Z6186 u88 88),Z1335,Z1335⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7631 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3413⟩,⟨⟨Z500,Z5022,Z500,Z500⟩,⟨(R u93 Z1490 93),Z6534,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z7852 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1770,(R (R Z6861 u40 40) u104 104),Z1770,Z1770⟩,Z2743,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4446 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R Z5982 u88 88),Z1108,Z1108⟩,⟨Z2177,(R Z7406 u80 80),Z2177,Z2177⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z315,(R Z4881 u103 103),Z315,Z315⟩,⟨Z1374,(R Z6298 u80 80),Z1374,Z1374⟩,⟨Z2329,(R (R Z7689 u40 40) u104 104),Z2329,Z2329⟩,Z3491⟩,⟨⟨Z533,(R (R (R Z5067 u14 14) u78 78) u107 107),Z533,Z533⟩,⟨(R u93 Z1531 93),Z6592,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3756⟩,⟨⟨(R Z773 u80 80),(R Z5239 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1827,(R Z6979 u88 88),Z1827,Z1827⟩,Z2778,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4156 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z5445,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1869 u104 104),(R (R Z7145 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨Z174,(R Z4686 u107 107),Z174,Z174⟩,⟨Z1174,(R (R Z6072 u40 40) u104 104),Z1174,Z1174⟩,⟨Z2247,(R Z7480 u80 80),Z2247,Z2247⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z356,(R Z4929 u103 103),Z356,Z356⟩,⟨(R u60 Z1417 60),Z6378,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2395 45),(R (R Z7769 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3572⟩,⟨⟨Z569,(R (R Z5110 u14 14) u78 78),Z569,Z569⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6664,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R u49 Z2589 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z5588,Z979,Z979⟩,⟨(R Z1972 u104 104),(R (R Z7237 u64 64) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2989⟩,⟨⟨(R u65 Z221 65),(R (R Z4758 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z6122 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2286,(R (R Z7544 u40 40) u104 104),Z2286,Z2286⟩,Z3339⟩,⟨⟨(R u65 Z434 65),(R Z4985 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z6442,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7806 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3639⟩,⟨⟨Z590,(R (R Z5136 u14 14) u78 78),Z590,Z590⟩,⟨Z1735,(R (R Z6798 u40 40) u104 104),Z1735,Z1735⟩,(R u120 (R u84 Z2661 84) 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5693 u107 107),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2145,Z7351,Z2145,Z2145⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨Z292,Z4821,Z292,Z292⟩,⟨Z1349,(R (R Z6202 u40 40) u104 104),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3437⟩,⟨⟨(R Z508 u78 78),(R (R Z5030 u103 103) u107 107),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1494 93),Z6554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2517 113),Z3708⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,(R (R Z6893 u40 40) u104 104),Z1789,Z1789⟩,(R Z2757 u56 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4476,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,Z6014,Z1120,Z1120⟩,⟨Z2185,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2185,Z2185⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z328,(R (R Z4906 u14 14) u78 78),Z328,Z328⟩,⟨Z1384,(R Z6316 u80 80),Z1384,Z1384⟩,⟨(R u45 Z2334 45),(R (R Z7705 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩,⟨⟨Z541,(R (R Z5089 u14 14) u78 78),Z541,Z541⟩,⟨(R u29 Z1564 29),(R (R Z6602 u40 40) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2550 113),Z3761⟩,⟨⟨Z784,Z5253,Z784,Z784⟩,⟨Z1834,Z7007,Z1834,Z1834⟩,Z2787,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4163 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),Z5476,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1886 45),(R (R Z7150 u40 40) u104 104),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z180,Z4736,Z180,Z180⟩,⟨(R Z1197 u88 88),Z6084,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2251,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2251,Z2251⟩,(R u120 (R u96 Z3305 96) 120)⟩,⟨⟨Z364,Z4935,Z364,Z364⟩,⟨(R u96 Z1440 96),Z6388,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2412 109),(R (R Z7774 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3579⟩,⟨⟨Z573,(R (R Z5118 u14 14) u78 78),Z573,Z573⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2603 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),(R Z5619 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1976 u104 104),(R (R Z7257 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2995 u124 124)⟩,⟨⟨Z247,(R (R (R Z4762 u14 14) u78 78) u107 107),Z247,Z247⟩,⟨Z1307,Z6134,Z1307,Z1307⟩,⟨(R (R Z2293 u107 107) u124 124),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3357⟩,⟨⟨Z462,Z4995,Z462,Z462⟩,⟨(R u29 Z1477 29),(R Z6482 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3647⟩,⟨⟨Z599,(R (R (R Z5151 u14 14) u78 78) u107 107),Z599,Z599⟩,⟨Z1750,(R (R Z6828 u64 64) u88 88),Z1750,Z1750⟩,(R u120 (R u84 Z2673 84) 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4392 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),(R (R Z5823 u103 103) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2159,(R (R Z7372 u40 40) u104 104),Z2159,Z2159⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z297 u78 78),Z4831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1356,Z6242,Z1356,Z1356⟩,⟨(R u109 Z2320 109),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨Z512,(R (R Z5058 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1499 93),Z6562,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2522,Z3719⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1814 u103 103),(R (R (R Z6938 u40 40) u80 80) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2769,Z4070⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4492 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z6038,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,(R Z7439 u80 80),Z2197,Z2197⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z334,(R (R Z4911 u14 14) u78 78),Z334,Z334⟩,⟨Z1391,(R Z6328 u80 80),Z1391,Z1391⟩,⟨(R u109 Z2357 109),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506⟩,⟨⟨Z550,(R (R (R Z5094 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6610 u40 40) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2555 113),Z3765⟩,⟨⟨(R Z799 u14 14),(R Z5290 u103 103),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1847,(R (R Z7012 u40 40) u104 104),Z1847,Z1847⟩,(R u63 Z2807 63),(R (R Z4134 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4142 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5421,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1858,Z1858⟩,(R u120 Z2867 120)⟩,⟨⟨Z163,(R Z4566 u107 107),Z163,Z163⟩,⟨Z1154,Z6050,Z1154,Z1154⟩,⟨Z2212,(R (R (R Z7462 u40 40) u80 80) u104 104),Z2212,Z2212⟩,Z3195⟩,⟨⟨(R Z349 u103 103),(R (R Z4916 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1407,Z6358,Z1407,Z1407⟩,⟨Z2382,(R (R Z7741 u40 40) u104 104),Z2382,Z2382⟩,Z3546⟩,⟨⟨(R Z562 u107 107),(R (R Z5102 u14 14) u78 78),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u93 Z1590 93),(R (R Z6620 u40 40) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3797⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4170 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R Z5526 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1945 u40 40),(R (R (R Z7194 u40 40) u80 80) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u60 Z2950 60)⟩,⟨⟨Z185,(R Z4743 u103 103),Z185,Z185⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z6097 u64 64),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u60 Z2258 60),(R (R Z7523 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3319⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4964,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u84 Z1447 84),(R Z6402 u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z7796 u64 64),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3593⟩,⟨⟨Z580,(R (R Z5125 u14 14) u78 78),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6756 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1029 84),(R Z5666 u107 107),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1999 u40 40),Z7290,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R Z273 u14 14),Z4779,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1329,(R Z6166 u64 64),Z1329,Z1329⟩,⟨(R u45 Z2301 45),(R (R Z7610 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩,⟨⟨Z483,(R Z5015 u107 107),Z483,Z483⟩,⟨(R u93 Z1487 93),Z6518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z7849,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩,⟨⟨Z607,(R (R (R Z5159 u14 14) u78 78) u107 107),Z607,Z607⟩,⟨Z1762,(R (R Z6856 u40 40) u104 104),Z1762,Z1762⟩,(R u113 Z2720 113),Z3974⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4438 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z5966,Z1095,Z1095⟩,⟨Z2173,(R Z7397 u64 64),Z2173,Z2173⟩,(R u60 Z3068 60)⟩,⟨⟨Z309,(R Z4860 u103 103),Z309,Z309⟩,⟨Z1368,(R (R Z6262 u40 40) u104 104),Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R Z7685 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3472⟩,⟨⟨Z522,(R (R Z5064 u14 14) u78 78),Z522,Z522⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6586,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u49 Z2527 49),Z3737⟩,⟨⟨Z750,(R Z5229 u107 107),Z750,Z750⟩,⟨Z1821,Z6960,Z1821,Z1821⟩,(R u120 Z2774 120),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4152 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z5437 u107 107),Z883,Z883⟩,⟨(R Z1865 u104 104),(R (R (R Z7110 u40 40) u88 88) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨(R Z167 u20 20),(R Z4644 u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1167,Z6064,Z1167,Z1167⟩,⟨Z2243,(R (R (R Z7466 u40 40) u80 80) u104 104),Z2243,Z2243⟩,Z3209⟩,⟨⟨Z353,Z4925,Z353,Z353⟩,⟨Z1411,(R (R Z6369 u40 40) u104 104),Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R (R Z7745 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3563⟩,⟨⟨Z566,(R (R (R Z5107 u14 14) u78 78) u103 103),Z566,Z566⟩,⟨(R u96 Z1645 96),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2586 49),Z3811⟩⟩,⟨⟨⟨Z35,(R (R Z4182 u14 14) u78 78),Z35,Z35⟩,⟨(R u84 Z969 84),(R Z5561 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1969,(R Z7214 u64 64),Z1969,Z1969⟩,(R u60 Z2962 60)⟩,⟨⟨Z194,(R (R Z4754 u14 14) u78 78),Z194,Z194⟩,⟨(R u29 Z1255 29),(R Z6112 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2279,(R (R Z7541 u40 40) u104 104),Z2279,Z2279⟩,Z3331⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4973 u107 107),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u96 (R u84 Z1456 84) 96),(R (R Z6420 u40 40) u104 104),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7801 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3632⟩,⟨⟨Z584,(R (R Z5131 u14 14) u78 78),Z584,Z584⟩,⟨Z1729,Z6774,Z1729,Z1729⟩,Z2628,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5675,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7324 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z285,Z4816,Z285,Z285⟩,⟨Z1344,Z6194,Z1344,Z1344⟩,⟨(R u109 Z2313 109),(R Z7632 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422⟩,⟨⟨Z501,(R Z5023 u107 107),Z501,Z501⟩,⟨(R u93 Z1491 93),Z6536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z3686⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1782,(R (R (R Z6862 u40 40) u64 64) u104 104),Z1782,Z1782⟩,Z2752,Z3994⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4450,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z5990,Z1111,Z1111⟩,⟨Z2178,(R (R Z7410 u64 64) u80 80),Z2178,Z2178⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z320,Z4887,Z320,Z320⟩,⟨Z1380,(R (R Z6302 u80 80) u88 88),Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z7695,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3495⟩,⟨⟨Z534,(R (R Z5068 u14 14) u78 78),Z534,Z534⟩,⟨(R u93 Z1533 93),Z6594,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2531 49),Z3758⟩,⟨⟨(R Z774 u80 80),(R Z5241 u107 107),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1828,(R (R Z6981 u64 64) u88 88),Z1828,Z1828⟩,Z2779,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z920 84),Z5449,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1870 u104 104),(R (R Z7146 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2893⟩,⟨⟨(R u84 Z175 84),Z4702,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1193,Z6074,Z1193,Z1193⟩,⟨(R u60 Z2248 60),(R (R Z7485 u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z358,Z4930,Z358,Z358⟩,⟨(R u60 Z1423 60),Z6382,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7770 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3574⟩,⟨⟨Z570,(R (R Z5113 u14 14) u78 78),Z570,Z570⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z6676,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,(R u49 Z2590 49),Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z5589,Z980,Z980⟩,⟨(R Z1973 u104 104),(R (R Z7240 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2991⟩,⟨⟨(R u65 Z232 65),(R (R Z4759 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z6126,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R (R Z7545 u40 40) u64 64) u104 104),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,Z3351⟩,⟨⟨(R u65 Z447 65),Z4986,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7807 u40 40) u64 64) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3641⟩,⟨⟨Z591,(R (R Z5148 u14 14) u78 78),Z591,Z591⟩,⟨Z1736,(R Z6805 u64 64),Z1736,Z1736⟩,(R u84 Z2664 84),Z3880⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨(R (R u84 Z1041 84) u88 88),Z5700,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2151,(R (R Z7362 u40 40) u104 104),Z2151,Z2151⟩,(R (R Z3051 u107 107) u127 127)⟩,⟨⟨(R Z294 u78 78),Z4824,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,(R (R Z6204 u40 40) u104 104),Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨Z509,(R Z5034 u103 103),Z509,Z509⟩,⟨(R u93 Z1496 93),Z6556,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2518 113),Z3710⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5173 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1791,Z6897,Z1791,Z1791⟩,(R u120 Z2762 120),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4480,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z6030,Z1140,Z1140⟩,⟨Z2186,(R (R Z7429 u80 80) u88 88),Z2186,Z2186⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z329,(R (R Z4907 u14 14) u78 78),Z329,Z329⟩,⟨Z1385,(R (R (R Z6318 u40 40) u80 80) u104 104),Z1385,Z1385⟩,⟨(R u45 Z2335 45),(R (R Z7706 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3501⟩,⟨⟨Z543,(R (R Z5090 u14 14) u78 78),Z543,Z543⟩,⟨(R u29 Z1565 29),(R (R Z6604 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2551 113),Z3762⟩,⟨⟨Z786,(R Z5271 u107 107),Z786,Z786⟩,⟨Z1838,(R (R Z7009 u40 40) u104 104),Z1838,Z1838⟩,(R u63 Z2801 63),(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4164 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z5494 u107 107),Z934,Z934⟩,⟨(R u109 Z1905 109),Z7168,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2942⟩,⟨⟨(R u84 Z181 84),Z4737,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1198 u88 88),Z6086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2252 60),(R Z7509 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u96 Z3306 96)⟩,⟨⟨Z365,Z4953,Z365,Z365⟩,⟨(R u84 Z1441 84),Z6390,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2435,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2435,Z2435⟩,Z3581⟩,⟨⟨Z574,(R (R (R Z5119 u14 14) u78 78) u103 103),Z574,Z574⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2604 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),(R Z5627 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1989,(R (R Z7269 u40 40) u104 104),Z1989,Z1989⟩,(R Z2996 u124 124)⟩,⟨⟨Z250,(R (R Z4763 u14 14) u78 78),Z250,Z250⟩,⟨Z1321,(R (R Z6138 u40 40) u104 104),Z1321,Z1321⟩,⟨(R Z2294 u124 124),(R (R Z7589 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3359⟩,⟨⟨Z469,(R Z4996 u107 107),Z469,Z469⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6484 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2505 49),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩,⟨⟨Z600,(R (R Z5152 u14 14) u78 78),Z600,Z600⟩,⟨Z1756,(R (R Z6831 u40 40) u104 104),Z1756,Z1756⟩,Z2681,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4414,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z5845,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2160,(R (R Z7373 u40 40) u104 104),Z2160,Z2160⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z298 u78 78),Z4833,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1357,(R Z6246 u88 88),Z1357,Z1357⟩,⟨(R u109 Z2321 109),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨Z515,(R (R Z5059 u14 14) u78 78),Z515,Z515⟩,⟨Z1500,Z6564,Z1500,Z1500⟩,(R u49 Z2523 49),Z3721⟩,⟨⟨Z724,(R (R Z5185 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1815 u107 107),(R Z6941 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2770,Z4074⟩⟩,⟨⟨⟨Z139,Z4494,Z139,Z139⟩,⟨(R Z1145 u88 88),Z6040,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,(R (R (R Z7445 u40 40) u80 80) u104 104),Z2198,Z2198⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z340,(R (R Z4912 u14 14) u78 78),Z340,Z340⟩,⟨Z1394,(R Z6334 u80 80),Z1394,Z1394⟩,⟨(R u109 Z2358 109),Z7721,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3528⟩,⟨⟨Z555,(R (R Z5095 u14 14) u78 78),Z555,Z555⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6612 u40 40) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2556 113),Z3767⟩,⟨⟨(R Z802 u32 32),(R Z5292 u107 107),(R Z802 u32 32),(R Z802 u32 32)⟩,⟨Z1848,(R (R Z7013 u40 40) u104 104),Z1848,Z1848⟩,(R Z2810 u56 56),(R (R Z4136 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4144 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z7077 u80 80),Z1859,Z1859⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z164 u20 20),Z4584,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1155,(R Z6054 u88 88),Z1155,Z1155⟩,⟨Z2214,(R (R (R Z7463 u40 40) u80 80) u104 104),Z2214,Z2214⟩,Z3205⟩,⟨⟨(R Z350 u103 103),(R (R Z4919 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1408,Z6362,Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R (R Z7742 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨(R Z563 u107 107),(R (R Z5103 u14 14) u78 78),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1591 93),(R (R Z6622 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2577 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4171 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z5527,Z962,Z962⟩,⟨(R Z1948 u40 40),(R (R Z7201 u64 64) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u84 Z186 84),Z4744,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),Z6102,(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R u60 Z2259 60),(R (R Z7531 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3320⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4969,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z6410,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R (R Z2461 u40 40) u64 64),(R (R Z7797 u40 40) u104 104),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3596⟩,⟨⟨Z581,(R (R Z5128 u14 14) u78 78),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6765,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4338 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1030 84),Z5667,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z2001 u40 40),(R Z7291 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u60 Z3009 60)⟩,⟨⟨Z276,Z4799,Z276,Z276⟩,⟨Z1330,Z6170,Z1330,Z1330⟩,⟨(R u45 Z2302 45),(R Z7617 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3382⟩,⟨⟨Z489,Z5019,Z489,Z489⟩,⟨(R u93 Z1488 93),Z6525,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z7850 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩,⟨⟨Z611,(R (R Z5160 u14 14) u78 78),Z611,Z611⟩,⟨Z1763,(R (R Z6857 u40 40) u104 104),Z1763,Z1763⟩,Z2731,Z3976⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4442,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,(R Z5970 u80 80),Z1102,Z1102⟩,⟨Z2175,(R (R Z7399 u80 80) u88 88),Z2175,Z2175⟩,(R u60 Z3072 60)⟩,⟨⟨Z310,(R Z4876 u103 103),Z310,Z310⟩,⟨Z1369,Z6266,Z1369,Z1369⟩,⟨(R u109 Z2326 109),(R (R Z7686 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3488⟩,⟨⟨Z524,(R (R (R Z5065 u14 14) u78 78) u103 103),Z524,Z524⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6588,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2528 49),Z3738⟩,⟨⟨Z768,Z5230,Z768,Z768⟩,⟨Z1822,(R (R Z6963 u40 40) u104 104),Z1822,Z1822⟩,(R u120 Z2775 120),(R Z4099 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4153 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),Z5438,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1866 u104 104),(R (R Z7137 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨Z172,Z4666,Z172,Z172⟩,⟨Z1169,Z6066,Z1169,Z1169⟩,⟨(R u60 Z2245 60),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z354,Z4927,Z354,Z354⟩,⟨Z1413,(R (R Z6370 u40 40) u104 104),Z1413,Z1413⟩,⟨(R u45 Z2393 45),(R (R Z7746 u40 40) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3564⟩,⟨⟨Z567,(R (R Z5108 u14 14) u78 78),Z567,Z567⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6640,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,(R u49 Z2587 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4183 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z970 84),(R Z5564 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1970,(R (R Z7219 u40 40) u104 104),Z1970,Z1970⟩,Z2965⟩,⟨⟨(R u1 Z195 1),(R (R Z4755 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z6114,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2281,(R (R Z7542 u40 40) u104 104),Z2281,Z2281⟩,Z3333⟩,⟨⟨Z406,Z4977,Z406,Z406⟩,⟨(R u29 Z1468 29),Z6434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z7802 u40 40) u64 64) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3633⟩,⟨⟨Z585,(R (R (R Z5132 u14 14) u78 78) u107 107),Z585,Z585⟩,⟨Z1733,Z6776,Z1733,Z1733⟩,(R (R Z2651 u20 20) u56 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5681 u103 103) u107 107),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨⟨Z286,(R Z4818 u103 103),Z286,Z286⟩,⟨Z1347,Z6196,Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z7640 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩,⟨⟨(R Z506 u78 78),Z5027,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z6538 u40 40) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2515 113),Z3688⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1783,Z6875,Z1783,Z1783⟩,Z2754,Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5998 u40 40) u104 104),Z1114,Z1114⟩,⟨Z2182,(R (R (R Z7415 u40 40) u80 80) u104 104),Z2182,Z2182⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z321,Z4896,Z321,Z321⟩,⟨Z1382,(R Z6310 u80 80),Z1382,Z1382⟩,⟨(R u45 Z2331 45),(R (R Z7697 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3496⟩,⟨⟨Z536,(R (R Z5071 u14 14) u78 78),Z536,Z536⟩,⟨(R u93 Z1535 93),Z6596,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),Z3759⟩,⟨⟨Z776,Z5248,Z776,Z776⟩,⟨Z1832,(R (R Z6993 u40 40) u104 104),Z1832,Z1832⟩,Z2780,(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z921 84),(R Z5465 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u45 Z1873 45),(R (R Z7147 u40 40) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z177 84),(R (R Z4733 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1195 u88 88),Z6078,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2249,(R (R Z7487 u64 64) u80 80),Z2249,Z2249⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z359,(R Z4931 u107 107),Z359,Z359⟩,⟨(R u60 Z1429 60),Z6384,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2397 45),(R (R Z7771 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3575⟩,⟨⟨Z571,(R (R Z5115 u14 14) u78 78),Z571,Z571⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z6680,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,(R u49 Z2591 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R Z5592 u107 107),Z988,Z988⟩,⟨(R Z1974 u104 104),Z7243,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z6130,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7558,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3352⟩,⟨⟨Z455,Z4992,Z455,Z455⟩,⟨(R u29 Z1474 29),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R (R Z7808 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩,⟨⟨Z593,(R (R (R Z5149 u14 14) u78 78) u103 103),Z593,Z593⟩,⟨Z1737,(R (R Z6810 u40 40) u104 104),Z1737,Z1737⟩,(R u120 (R u84 Z2667 84) 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4382,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z5772,Z1042,Z1042⟩,⟨Z2154,(R (R Z7370 u40 40) u104 104),Z2154,Z2154⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z295 u78 78),Z4828,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,Z6218,Z1354,Z1354⟩,⟨(R u109 Z2318 109),(R Z7658 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R Z510 u78 78),(R Z5042 u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),Z6558,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2519 113),Z3716⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5176 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1812 u103 103) u107 107),Z6899,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,(R u120 Z2763 120),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4482 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z6034,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2187,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2187,Z2187⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z331,(R (R Z4908 u14 14) u78 78),Z331,Z331⟩,⟨Z1388,(R (R (R Z6320 u40 40) u80 80) u104 104),Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R (R Z7709 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3503⟩,⟨⟨Z544,(R (R Z5092 u14 14) u78 78),Z544,Z544⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6606 u40 40) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2553 113),Z3763⟩,⟨⟨Z795,(R (R Z5286 u103 103) u107 107),Z795,Z795⟩,⟨(R Z1840 u40 40),(R (R Z7010 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u63 Z2804 63),(R (R Z4131 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4166 u14 14) u78 78) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5516,Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z7172 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨Z182,Z4738,Z182,Z182⟩,⟨(R Z1199 u88 88),Z6090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2253,(R (R Z7514 u40 40) u104 104),Z2253,Z2253⟩,(R u120 (R u96 Z3310 96) 120)⟩,⟨⟨Z367,Z4959,Z367,Z367⟩,⟨Z1442,Z6392,Z1442,Z1442⟩,⟨(R (R Z2456 u40 40) u64 64),Z7780,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3586⟩,⟨⟨Z576,(R (R Z5120 u14 14) u78 78),Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1023 84),Z5633,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1994,(R (R Z7270 u40 40) u104 104),Z1994,Z1994⟩,(R Z2998 u124 124)⟩,⟨⟨Z263,(R (R Z4766 u14 14) u78 78),Z263,Z263⟩,⟨Z1322,(R (R Z6140 u40 40) u104 104),Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R (R Z7597 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3368⟩,⟨⟨Z473,Z4997,Z473,Z473⟩,⟨(R u93 Z1484 93),Z6494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7817 u40 40) u64 64) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩,⟨⟨Z601,(R (R Z5155 u14 14) u78 78),Z601,Z601⟩,⟨Z1759,(R (R Z6840 u40 40) u104 104),Z1759,Z1759⟩,(R u49 Z2682 49),Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4422,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5954,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2162,(R (R Z7375 u40 40) u104 104),Z2162,Z2162⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z299 u78 78),Z4836,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1359,Z6254,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z517,(R (R Z5060 u14 14) u78 78),Z517,Z517⟩,⟨(R u29 Z1505 29),(R Z6566 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z3722⟩,⟨⟨Z729,Z5208,Z729,Z729⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6945 u64 64) u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u120 Z2771 120),Z4088⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨(R Z1147 u88 88),(R Z6042 u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2209,(R (R (R Z7453 u40 40) u80 80) u104 104),Z2209,Z2209⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z343,(R (R (R Z4913 u14 14) u78 78) u103 103),Z343,Z343⟩,⟨Z1395,(R Z6340 u80 80),Z1395,Z1395⟩,⟨(R u109 Z2360 109),Z7724,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩,⟨⟨Z559,(R (R (R Z5096 u14 14) u78 78) u107 107),Z559,Z559⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6614 u40 40) u104 104),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u113 Z2557 113),Z3773⟩,⟨⟨(R (R Z803 u14 14) u32 32),Z5296,(R (R Z803 u14 14) u32 32),(R (R Z803 u14 14) u32 32)⟩,⟨Z1852,(R (R Z7014 u40 40) u104 104),Z1852,Z1852⟩,(R u120 Z2817 120),(R (R Z4137 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23599 ok23599)
