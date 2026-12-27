import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667712540696) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 1130511268542185492) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 140751985492038) (lf 57729259986953) (lf 57729259986953)) (lf 3490079)) (node (node (lf 79791760605869319544422404) (lf 7084369466302363254814) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 1107975678689460260) (lf 3154468903) (lf 3154468903)) (lf 2056395) (lf 3178857)) (node (node (lf 46732801187861) (lf 98967723868206) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 140754334580840) (lf 101717107957911) (lf 101717107957911)) (lf 7449927751) (lf 783718705078321192)) (node (node (lf 253979) (lf 828747552714588168) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 129753378816036) (lf 4362575901) (lf 4362575901)) (lf 134706416615604) (lf 85767544340496))) (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 891797948437413910) (lf 57727112241161) (lf 57727112241161)) (lf 5839167571) (lf 3244337)) (node (node (lf 11476787339) (lf 94569274638376) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 882806692436803640) (lf 4362461225) (lf 4362461225)) (lf 1827031) (lf 3424633)) (node (node (lf 30238247673875) (lf 864790090139303988) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655861) (lf 14496628744) (lf 3825655861) (lf 3825655861)) (lf 1908841) (lf 11544059948)) (node (node (lf 8117414155484147122316) (lf 698136016963354636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 135252279214136) (lf 4228309023) (lf 4228309023)) (lf 7986815033) (lf 11274616848))) (node (node (node (lf 11074117765) (lf 819740899725983772) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 13153894427) (lf 128104447402121) (lf 128104447402121)) (lf 119311441649815) (lf 3178821)) (node (node (lf 774704907278172292) (lf 11274911784) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308920467) (lf 138003206406212) (lf 16308920467) (lf 16308920467)) (lf 1990887) (lf 548880)) (node (node (lf 118209782161559) (lf 100062001201206) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107875993) (lf 81373255860236) (lf 101717107875993) (lf 101717107875993)) (lf 7449927727) (lf 107214598111286)) (node (node (lf 1400995) (lf 1062934733606715404) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 134155988795496) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3219847) (lf 12080021520))) (node (node (node (lf 9597689991) (lf 7084306415907579953182) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 16510050422) (lf 15772016811) (lf 15772016811)) (lf 778333) (lf 3424599)) (node (node (lf 1140973581) (lf 819749695282135084) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1130534361642156102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 819740898585133084)) (node (node (lf 1261038683667218452) (lf 786508) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548443) (lf 135249460641806) (lf 1548443) (lf 1548443)) (lf 2105577) (lf 688195)) (node (node (lf 6641602578041397330052) (lf 891797947900542990) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 140751985213476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3211535) (lf 6420169582758764707864)))) (node (node (node (node (lf 1204357) (lf 864774696439644184) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1044920335634071572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 140753462034542) (lf 1663115) (lf 1663115)) (lf 3227941)) (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 891803996086911014) (lf 61026049777679) (lf 61026049777679)) (lf 6510321749) (lf 3178861)) (node (node (lf 99516339626131) (lf 100067235512366) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1130537662861443182) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 13087604776)) (node (node (lf 1269907) (lf 891797947497889800) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 101166210285606) (lf 12953559221) (lf 12953559221)) (lf 974935) (lf 774706000279355408))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1130531059885998102) (lf 31338833158153) (lf 31338833158153)) (lf 12544308438262509879364) (lf 3424565)) (node (node (lf 24740957921293) (lf 7895990182247599030312) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020234769) (lf 138003206307896) (lf 3020234769) (lf 3020234769)) (lf 193520556818524) (lf 3416479)) (node (node (lf 30238650327059) (lf 98961684267060) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655833) (lf 17180983304) (lf 3825655833) (lf 3825655833)) (lf 128108541542568) (lf 819750800632234030)) (node (node (lf 10551960982613777399822) (lf 16845471756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 135253084520516) (lf 516127) (lf 516127)) (lf 2056435) (lf 864785690750451728))) (node (node (node (lf 13221798021) (lf 85767544733724) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 16845946950) (lf 128105521160329) (lf 128105521160329)) (lf 135804116066455) (lf 3162439)) (node (node (lf 25840603750411) (lf 11275075624) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 1130533261996294212) (lf 31339638464533) (lf 31339638464533)) (lf 1925283) (lf 783715955561054232)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288604825) (lf 127552744914956) (lf 106115288604825) (lf 106115288604825)) (lf 16040911023) (lf 12885426211)) (node (node (lf 88253503491431971867082756) (lf 1107970729880502284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 135255768875116) (lf 565315) (lf 565315)) (lf 3350935) (lf 100062001020944))) (node (node (node (lf 10134610055) (lf 7084324430306089467934) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 2097403) (lf 3020201997) (lf 3020201997)) (lf 1827037) (lf 3440987)) (node (node (lf 3422740499) (lf 864785692092792876) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 127557845606504) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 85768349966364)) (node (node (lf 101715094462613) (lf 698134917183275016) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 129752305074196) (lf 1564827) (lf 1564827)) (lf 16577896691) (lf 1335392)) (node (node (lf 8412526040113556504708) (lf 1044920335231418382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 8560118003799113007142) (lf 125357547602052) (lf 125357547602052)) (lf 3162391) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 963853888912982040) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 1130534358286712852) (lf 2751782949) (lf 2751782949)) (lf 1663119) (lf 3162407)) (node (node (lf 756688309476966532) (lf 10603888670) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664260774) (lf 1130531060959739942) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6241755165) (lf 3342701)) (node (node (lf 99516339626117) (lf 11677564974) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 140754334679156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257831) (lf 810742501865848876)) (node (node (lf 10478164998020038606868) (lf 1130531058946473992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 130853024677926) (lf 12685058205) (lf 12685058205)) (lf 135805189939383) (lf 86866519113744))) (node (node (node (lf 2483200005) (lf 774704903452196892) (lf 2483200005) (lf 2483200005)) (node (lf 7046897705) (lf 1130537656955863062) (lf 7046897705) (lf 7046897705)) (lf 12544308438262509764628) (lf 3506491)) (node (node (lf 80999653353768227677749252) (lf 810740298346299432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369119578441187344) (lf 1071957876786708536) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 23623114844) (lf 3441023)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543145) (lf 9002758780282980319240) (lf 4362543145) (lf 4362543145)) (lf 1941613) (lf 107214061273134)) (node (node (lf 999903581552459926) (lf 828747552983023628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 17181491270) (lf 12819292335) (lf 12819292335)) (lf 210014640652350) (lf 819750793317302288))) (node (node (node (lf 2617319431) (lf 85768350105628) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 15570526312) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076770979996205891734) (lf 3293511)) (node (node (lf 10671480971) (lf 783720898263105580) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 1130538759554515012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315726437) (lf 734173611149213724)) (node (node (lf 6715326495144419672198) (lf 12885524544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 17181016076) (lf 499763) (lf 499763)) (lf 17248936173) (lf 117660831105096)) (node (node (lf 99517413531813) (lf 1130485979371716622) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 17181868148) (lf 1614019) (lf 1614019)) (lf 3211529) (lf 5637767184))) (node (node (node (lf 13355901063) (lf 6715398556030482104350) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 1130511269615927332) (lf 95119232770189) (lf 95119232770189)) (lf 1810587) (lf 3440993)) (node (node (lf 1220629) (lf 963864884029259820) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 138005085618292) (lf 65424767508519) (lf 65424767508519)) (lf 16443547813) (lf 774708756708950046)) (node (node (lf 119309428007063) (lf 1130484879457419272) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056371) (lf 135249997512726) (lf 2056371) (lf 2056371)) (lf 9224480056519836713138) (lf 83567984181264)) (node (node (lf 88859811120685952419553314) (lf 1130534357884059662) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 9003056034351061729318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3490073) (lf 756688305114120216)))) (node (node (node (node (lf 1335435) (lf 10201333784) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 738675561106538518) (lf 2751782921) (lf 2751782921)) (lf 1826959) (lf 3309863)) (node (node (lf 1006739467) (lf 6715389554328785485864) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1130534359494672422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510338079) (lf 3309935)) (node (node (lf 810731505810817156) (lf 7084369478396991160372) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 81372987424776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 107213927022636)) (node (node (lf 846763051944411276) (lf 1130534357481406472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 108863999754296) (lf 4362592303) (lf 4362592303)) (lf 135805122822326) (lf 783718697226534928))) (node (node (node (lf 10000343173) (lf 95667980976156) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 11141341222) (lf 92919941079177) (lf 92919941079177)) (lf 12618104422856248672278) (lf 3408193)) (node (node (lf 774704907278172292) (lf 100066832859176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 140754334187576) (lf 12148170899) (lf 12148170899)) (lf 1892581) (lf 107213926793232)) (node (node (lf 100615985504407) (lf 864791190456238134) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974313) (lf 1044953869933412360) (lf 101717107974313) (lf 101717107974313)) (lf 15906676909) (lf 819754099167117364)) (node (node (lf 319523) (lf 891797947766325260) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 16376332404) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2105536) (lf 95663954444304))) (node (node (node (lf 4764852231) (lf 6346436652957855711262) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 15973179502) (lf 11745468587) (lf 11745468587)) (lf 14564376728) (lf 3391829)) (node (node (lf 11745222791) (lf 810742497369554988) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1130531063107223622) (lf 134702591025301) (lf 134702591025301)) (lf 7315693637) (lf 878296495806578716)) (node (node (lf 13745439023113) (lf 786504) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 101164599672846) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 2105583) (lf 1335372)) (node (node (lf 125906229469349) (lf 747682759824424974) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 8560036937906308562980) (lf 55531042086981) (lf 55531042086981)) (lf 3490059) (lf 688144))) (node (node (node (lf 40133852274697) (lf 95668115193886) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 1044925283906158628) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1826971) (lf 3539297)) (node (node (lf 29139004497941) (lf 117659287601196) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1071984265065775208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986815079) (lf 10603749406)) (node (node (lf 828746454143238280) (lf 738675560167014408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 91270471270436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443654372) (lf 783712100156669968)) (node (node (lf 100617059377319) (lf 747682760227078164) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 972886384317087812) (lf 127008023044231) (lf 127008023044231)) (lf 3522845) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810731500642664472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 891797948303196180) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9076897071433748742214) (lf 57729259970569) (lf 57729259970569)) (lf 3522847)) (node (node (lf 79791760605869320014209030) (lf 819741999237611550) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154436111) (lf 1130504672680280102) (lf 3154436111) (lf 3154436111)) (lf 1663131) (lf 3211625)) (node (node (lf 83417800140907063963435012) (lf 7084369475098456277038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 1071986464089030764) (lf 135802102669491) (lf 135802102669491)) (lf 7449927719) (lf 819747502097350696)) (node (node (lf 221195) (lf 1130504670667014152) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 134151425392676) (lf 4094074925) (lf 4094074925)) (lf 16443539636) (lf 85768349646864))) (node (node (node (lf 872488965) (lf 6346436651858344083484) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 1130512368188047382) (lf 3825541157) (lf 3825541157)) (lf 16309215443) (lf 3309873)) (node (node (lf 7453250302387237781643) (lf 6715398561528040243240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154452497) (lf 1130511270958104632) (lf 3154452497) (lf 3154452497)) (lf 14967038111) (lf 3449251)) (node (node (lf 30238650343447) (lf 864790090944610356) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 127552476479496) (lf 35737953558553) (lf 35737953558553)) (lf 13282128667113555558440) (lf 11543273516)) (node (node (lf 1302559) (lf 698139315498287116) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 17181376568) (lf 516151) (lf 516151)) (lf 7852597305) (lf 783720896249823248))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 13154607172) (lf 101716168319113) (lf 101716168319113)) (lf 135804250415255) (lf 3195205)) (node (node (lf 94568470126724) (lf 92365419872296) (lf 94568470126724) (lf 94568470126724)) (node (lf 8929043885775664726162) (lf 1044942876092203076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892547) (lf 1597456)) (node (node (lf 100615985488019) (lf 12214435894) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703145) (lf 91268860657676) (lf 106115288703145) (lf 106115288703145)) (lf 1648378493627318318) (lf 963877534855512118)) (node (node (lf 1466531) (lf 1130533258238197772) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 135255500439656) (lf 140750441922748) (lf 140750441922748)) (lf 3260675) (lf 864791188308672528))) (node (node (node (lf 10134560903) (lf 756691605259616286) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 16846340214) (lf 1417261) (lf 1417261)) (lf 761939) (lf 3490135)) (node (node (lf 1140973577) (lf 819749695819005996) (lf 1140973577) (lf 1140973577)) (node (lf 9002839869819446395028) (lf 1130537660177088582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443580645) (lf 864780749122306076)) (node (node (lf 1261038683667218440) (lf 14362001492) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056381) (lf 17181032462) (lf 2056381) (lf 2056381)) (lf 140753462198504) (lf 1597524)) (node (node (lf 8412526040113757855906) (lf 1130512367651176462) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15302435010) (lf 9003056033251550101540) (lf 15302435010) (lf 15302435010)) (lf 3244303) (lf 7084252369413516525592)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1130531059751780372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 9076897093423981297774) (lf 59928551661581) (lf 59928551661581)) (lf 3260709)) (node (node (lf 756688309476966532) (lf 10603790366) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 96218744414351) (lf 1130512369261789222) (lf 96218744414351) (lf 96218744414351)) (lf 6510321741) (lf 3195245)) (node (node (lf 86321931657349) (lf 864786791067549742) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 1130538762373087342) (lf 135802102669479) (lf 135802102669479)) (lf 16040927463) (lf 783720904101576748)) (node (node (lf 1269899) (lf 1130512367248523272) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 14496874534) (lf 12953559213) (lf 12953559213)) (lf 974903) (lf 783713199668314128))) (node (node (node (lf 1409392645) (lf 6420241642551826022428) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 1130533258909286422) (lf 57728185999397) (lf 57728185999397)) (lf 12544200348022960848916) (lf 3424567)) (node (node (lf 42333143965709) (lf 783718700582027304) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444817) (lf 1044936279022436408) (lf 4362444817) (lf 4362444817)) (lf 193520556818524) (lf 3359103)) (node (node (lf 47832447049751) (lf 98962489573428) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 972867688592605192) (lf 35737953542169) (lf 35737953542169)) (lf 7449976939) (lf 878301994572759086)) (node (node (lf 86441664369572064459407374) (lf 738675560435449868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 17181474884) (lf 12953575607) (lf 12953575607)) (lf 2056427) (lf 94563100622864))) (node (node (node (lf 1105927) (lf 963856087936237596) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 1769499) (lf 828755251310133384) (lf 828755251310133384)) (lf 9076798002144061571270) (lf 3211591)) (node (node (lf 81604190059559036492267526) (lf 6641611587432091074604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 1071964473856475204) (lf 64325255864357) (lf 64325255864357)) (lf 1990851) (lf 10939990040)) (node (node (lf 118208171532423) (lf 12214599734) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 129751768203276) (lf 864792845495992472) (lf 864792845495992472)) (lf 1958063) (lf 12886237248)) (node (node (lf 88255274378863047984037892) (lf 140747891376140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 135255903092846) (lf 581699) (lf 581699)) (lf 3449251) (lf 12214255632))) (node (node (node (lf 11208351879) (lf 774706002426953758) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 747687708499165220) (lf 7315234853) (lf 7315234853)) (lf 1810643) (lf 3318163)) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 138004280311912) (lf 31339772796951) (lf 31339772796951)) (lf 15906676933) (lf 10940022812)) (node (node (lf 119307280507029) (lf 1130480481410842632) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 134150351650836) (lf 2056383) (lf 2056383)) (lf 16443662547) (lf 786499)) (node (node (lf 1368103) (lf 1130531059349127182) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1044953871946678310) (lf 125357547602052) (lf 125357547602052)) (lf 3211543) (lf 711652309645639704)))) (node (node (node (node (lf 1335431) (lf 10201169944) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1107970730417373204) (lf 22542605918217) (lf 22542605918217)) (lf 1827015) (lf 3211559)) (node (node (lf 92369178402950) (lf 117658348077086) (lf 92369178402950) (lf 92369178402950)) (node (lf 1071952929991475342) (lf 1062940781927301158) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810588) (lf 3162479)) (node (node (lf 6641530511650192507012) (lf 11677630510) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 140754334695542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577847527) (lf 810742495423397932)) (node (node (lf 10478164998020038606860) (lf 1062934733338279944) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 134151559610406) (lf 12684992669) (lf 12684992669)) (lf 135805928259798) (lf 86867861291024))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 1130538756467507222) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 3522875)) (node (node (lf 81000834017446539126980612) (lf 98967321215016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1130534360702631992) (lf 3691421747) (lf 3691421747)) (lf 843843) (lf 3506559)) (node (node (lf 100615582834835) (lf 12080382004) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 972878683709046792) (lf 4362543129) (lf 4362543129)) (lf 1639370194860933164) (lf 95668451049518)) (node (node (lf 999903581552459918) (lf 1130504670935449612) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 15571026024) (lf 12819292319) (lf 12819292319)) (lf 210014640521278) (lf 864786790262095888))) (node (node (node (lf 4764803079) (lf 10469670940) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 16846225512) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9076798002144061472918) (lf 3342663)) (node (node (lf 11745222795) (lf 95669054717996) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740197) (lf 140754334285892) (lf 101716973740197) (lf 101716973740197)) (lf 7852597349) (lf 711654507528044572)) (node (node (lf 7895918115861830975622) (lf 12885590080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499739) (lf 9002749775282748817420) (lf 499739) (lf 499739)) (lf 1958125) (lf 1597512)) (node (node (lf 95119098552453) (lf 10403037198) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 17181884534) (lf 1630403) (lf 1630403)) (lf 3227913) (lf 6443073552))) (node (node (node (lf 13356032135) (lf 7084333437505344225310) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 891802896575283236) (lf 130303739076749) (lf 130303739076749)) (lf 1827027) (lf 3473761)) (node (node (lf 15944596496403) (lf 94564443062316) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508503) (lf 138005219836022) (lf 65424767508503) (lf 65424767508503)) (lf 15369543845) (lf 783715955963707422)) (node (node (lf 119307280490633) (lf 1130485978969063432) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 17181098006) (lf 1400987) (lf 1400987)) (lf 2007157) (lf 10200743952)) (node (node (lf 88859811084653856798556166) (lf 1130538755930636302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 9076897053841562697766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3375389) (lf 92369177608216)))) (node (node (node (node (lf 1597579) (lf 6346391615862070296604) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1130504671606538262) (lf 7046766631) (lf 7046766631)) (lf 1958031) (lf 3326247)) (node (node (lf 80396297311661228071944203) (lf 7084324435803647606824) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485289) (lf 1130537658029604902) (lf 3154485289) (lf 3154485289)) (lf 778327) (lf 3342703)) (node (node (lf 810733705035423876) (lf 819754094670823476) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1515577) (lf 90169080578056) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 94563100622883)) (node (node (lf 990878240020267148) (lf 1130537656016338952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 14497022008) (lf 4362592287) (lf 4362592287)) (lf 1112522164304265398) (lf 819747494782369808))) (node (node (node (lf 11074084997) (lf 810733699665920028) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 16845684774) (lf 128104447402149) (lf 128104447402149)) (lf 119311441748167) (lf 3506497)) (node (node (lf 85771370446980) (lf 105564391079976) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308936883) (lf 891820488761327684) (lf 16308936883) (lf 16308936883)) (lf 1990885) (lf 95668450738192)) (node (node (lf 118208171548823) (lf 105565330604086) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 140751984984072) (lf 101717107974297) (lf 101717107974297)) (lf 130307833233580) (lf 864790095440904244)) (node (node (lf 417827) (lf 118757658820620) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 16510550134) (lf 141300197744825) (lf 141300197744825)) (lf 3162371) (lf 11677319184))) (node (node (node (lf 2617434119) (lf 6420223629252828135454) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 16846274670) (lf 11611234443) (lf 11611234443)) (lf 14564376728) (lf 3424597)) (node (node (lf 11745353871) (lf 98967589650476) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 1062958374113345606) (lf 134702322458773) (lf 134702322458773)) (lf 7315693605) (lf 783715955829489692)) (node (node (lf 31337759301653) (lf 6443139148) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 14496677902) (lf 1564861) (lf 1564861)) (lf 17248919785) (lf 622659)) (node (node (lf 99517413499013) (lf 1130494775464869902) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 9002758795676143108132) (lf 46734412128261) (lf 46734412128261)) (lf 3195149) (lf 14362001424))) (node (node (node (lf 40134926016521) (lf 6715425577628246376478) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 1062939682415673380) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1728715) (lf 3162467)) (node (node (lf 46731190542357) (lf 11543511084) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 1130534363923857512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274567) (lf 13087522846)) (node (node (lf 972878684850667656) (lf 1130493675550572552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 101166076067876) (lf 1548349) (lf 1548349)) (lf 134706416615604) (lf 819740897712504848)) (node (node (lf 96218610196615) (lf 1130494775867523092) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 1044953873959944260) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3359007) (lf 94568200896536))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 118757658886164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181279307) (lf 140753059381352) (lf 7181279307) (lf 7181279307)) (lf 3178789)) (node (node (lf 79791760605869320014209028) (lf 100066161770526) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7449468967) (lf 882796796832153638) (lf 7449468967) (lf 7449468967)) (lf 9224371956932425629850) (lf 3309929)) (node (node (lf 86321931657363) (lf 819750794793762862) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 1130534364192292972) (lf 105015777091751) (lf 105015777091751)) (lf 7986798663) (lf 107213658587176)) (node (node (lf 1286299) (lf 882790748243132424) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 135250937036836) (lf 4094074909) (lf 4094074909)) (lf 2023543) (lf 10469212176))) (node (node (node (lf 1409359877) (lf 6715371533333206204444) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 138003206029334) (lf 2751766537) (lf 2751766537)) (lf 14430134419) (lf 3195187)) (node (node (lf 1155085) (lf 7084333443002902364200) (lf 1155085) (lf 1155085)) (node (lf 4362461201) (lf 891813891691561016) (lf 4362461201) (lf 4362461201)) (lf 1826975) (lf 3187075)) (node (node (lf 47830836387863) (lf 105565196386356) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 134149546344456) (lf 4362543159) (lf 4362543159)) (lf 15638257833) (lf 13087637548)) (node (node (lf 10551816850382935736334) (lf 698140415009931276) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 108864805060676) (lf 4228243487) (lf 4228243487)) (lf 206716105818168) (lf 810742494416699408))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 16845930564) (lf 128105521160357) (lf 128105521160357)) (lf 118211661586583) (lf 3227973)) (node (node (lf 1171471) (lf 11274977320) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1130531062973005892) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 756694357796782104)) (node (node (lf 118208171532435) (lf 12214501430) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 108861046964236) (lf 106115288703129) (lf 106115288703129)) (lf 1958123) (lf 12215148598)) (node (node (lf 1351717) (lf 1071941932861472780) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 17181769832) (lf 140750441922744) (lf 140750441922744)) (lf 3293443) (lf 100060390408208))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 2097179) (lf 3020251149) (lf 3020251149)) (lf 680011) (lf 3359067)) (node (node (lf 1140957193) (lf 100067101294636) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1130538759688732742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241477) (lf 85767544659996)) (node (node (lf 1261038683667202056) (lf 786516) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564851) (lf 140751985033230) (lf 1564851) (lf 1564851)) (lf 1990771) (lf 14362001475)) (node (node (lf 8412490009117514285188) (lf 118757658837006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13222035588) (lf 9076897052742051069988) (lf 13222035588) (lf 13222035588)) (lf 3195157) (lf 702645109585575960)))) (node (node (node (node (lf 1597573) (lf 83568521445400) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1130533258775068692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12249052438445024641036) (lf 3309861)) (node (node (lf 83572078723204) (lf 86867056361502) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403384938639) (lf 138003206160422) (lf 131403384938639) (lf 131403384938639)) (lf 6510321693) (lf 3244397)) (node (node (lf 99516339658901) (lf 105564793733166) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 140754334629998) (lf 135802102669463) (lf 135802102669463)) (lf 16577798375) (lf 783720897659125804)) (node (node (lf 1286173) (lf 138003205914632) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 127554489745446) (lf 12953559197) (lf 12953559197)) (lf 7986667575) (lf 819741997224149008))) (node (node (node (lf 2483134469) (lf 7084324429206577840156) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1071941933532561430) (lf 57727112224777) (lf 57727112224777)) (lf 12544308438262509879316) (lf 3359035)) (node (node (lf 42334217707533) (lf 95668786282536) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362412049) (lf 1130531062167699512) (lf 4362412049) (lf 4362412049)) (lf 193520556818524) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 12080218164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 9002749773083725561864) (lf 4362543157) (lf 4362543157)) (lf 16040960235) (lf 864786796906020910)) (node (node (lf 855771350710796430) (lf 1130493675819008012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 14497136710) (lf 12953575599) (lf 12953575599)) (lf 7986864191) (lf 94563637493776))) (node (node (node (lf 1006706695) (lf 85768350040092) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 1769627) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8191327264458147414166) (lf 3227975)) (node (node (lf 9961448974183116652550) (lf 6715398563727063498796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 1130534361507938372) (lf 64324987297813) (lf 64324987297813)) (lf 1990819) (lf 10201096216)) (node (node (lf 118209782210711) (lf 12885491776) (lf 118209782210711) (lf 118209782210711)) (node (lf 833265998702641304) (lf 134149814779916) (lf 833265998702641304) (lf 833265998702641304)) (lf 16040911023) (lf 12885450816)) (node (node (lf 88255274414891845003001860) (lf 698139315632504846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 17181818990) (lf 614467) (lf 614467)) (lf 3547567) (lf 105558753935376))) (node (node (node (lf 13355835527) (lf 94568603549726) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 828752501791981604) (lf 7315234829) (lf 7315234829)) (lf 1810635) (lf 3375457)) (node (node (lf 12013723795) (lf 94563100852268) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 138004548747372) (lf 65424767508531) (lf 65424767508531)) (lf 15906676901) (lf 13087506460)) (node (node (lf 101715094462601) (lf 1130481580922486792) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 135249863294996) (lf 1466539) (lf 1466539)) (lf 16577880275) (lf 1597536)) (node (node (lf 30239724216359) (lf 1062934733740933134) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1108004266729979942) (lf 1630279) (lf 1630279)) (lf 3277079) (lf 7895918115857467949080)))) (node (node (node (node (lf 1597575) (lf 10201235480) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 140754333892628) (lf 57727112241189) (lf 57727112241189)) (lf 1958087) (lf 3227943)) (node (node (lf 92369178402948) (lf 10603986974) (lf 92369178402948) (lf 92369178402948)) (node (lf 1071961176664260750) (lf 1130533259983028262) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510338135) (lf 3244399)) (node (node (lf 702645114753925252) (lf 117659421818926) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 76974940848136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911047) (lf 819749701120606252)) (node (node (lf 85837127663780156267462668) (lf 1130533257969762312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 135251071254566) (lf 1564735) (lf 1564735)) (lf 135805928259766) (lf 10603446288))) (node (node (node (lf 4630814725) (lf 7084333436405832597532) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 11007123492) (lf 57728185999369) (lf 57728185999369)) (lf 65426780905495) (lf 3350935)) (node (node (lf 95118293049483) (lf 819747495990444072) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 1130537659237564472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 843811) (lf 3539327)) (node (node (lf 118207768879251) (lf 864791188845625398) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 972885280778911752) (lf 3825541145) (lf 3825541145)) (lf 13429720636300764741676) (lf 11678277678)) (node (node (lf 8191210140077751713934) (lf 882790748511567884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 15839461484) (lf 12819226783) (lf 12819226783)) (lf 210014103650366) (lf 95662343831568))) (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 15838961772) (lf 1400875) (lf 1400875)) (lf 9076798001593970114710) (lf 3391821)) (node (node (lf 96217938911367) (lf 810742496027377708) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 138003206422598) (lf 101716973625493) (lf 101716973625493)) (lf 7047258181) (lf 756694358065217564)) (node (node (lf 7896026202252887867526) (lf 117660629778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 90169483231246) (lf 516147) (lf 516147)) (lf 17248936169) (lf 5637767203)) (node (node (lf 125905692598437) (lf 16845488142) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 6789149506826970382372) (lf 1613893) (lf 1613893)) (lf 3293449) (lf 622608))) (node (node (node (lf 1122313) (lf 783713202218582046) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 1130512369127571492) (lf 846771849111306380) (lf 846771849111306380)) (lf 1827019) (lf 3490145)) (node (node (lf 29139004465171) (lf 11543347244) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 1062977065811017832) (lf 65424633159703) (lf 65424633159703)) (lf 1892455) (lf 89620801552414)) (node (node (lf 119309428007061) (lf 10402988040) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 9076536757075279380502) (lf 2056363) (lf 2056363)) (lf 7852679253) (lf 711654505045000208)) (node (node (lf 88859811120682653817520134) (lf 698140415546802196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 1044953873154637880) (lf 15503909063) (lf 15503909063)) (lf 3391773) (lf 6420241640352802766872)))) (node (node (node (node (lf 1335443) (lf 6715326497336932417564) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 882790749182656534) (lf 31338833174537) (lf 31338833174537)) (lf 16040648847) (lf 3178801)) (node (node (lf 9597722763) (lf 774711499716657192) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 1130538757541249062) (lf 4362461229) (lf 4362461229)) (lf 6376054815) (lf 3482023)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 91268592222216) (lf 35737953558581) (lf 35737953558581)) (lf 15503777959) (lf 94568939356204)) (node (node (lf 990895282651873428) (lf 1130538755527983112) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532543) (lf 129754720993336) (lf 532543) (lf 532543)) (lf 7986913385) (lf 864783491727163408))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 12349300792) (lf 101716168335497) (lf 101716168335497)) (lf 122610110881991) (lf 3522881)) (node (node (lf 94567463469188) (lf 963862685005971496) (lf 94567463469188) (lf 94567463469188)) (node (lf 12282388627) (lf 1130512371275055172) (lf 12282388627) (lf 12282388627)) (lf 1876163) (lf 286736)) (node (node (lf 100615582834823) (lf 100061195894838) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719529) (lf 9003056017858387312648) (lf 106115288719529) (lf 106115288719529)) (lf 1957999) (lf 12080930868)) (node (node (lf 1351843) (lf 1044920335097200652) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 2097368) (lf 106115624304824) (lf 106115624304824)) (lf 3187075) (lf 864790088797028368))) (node (node (node (lf 4764917767) (lf 6641584558137745408030) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 16375832692) (lf 15772000427) (lf 15772000427)) (lf 14564376728) (lf 3539285)) (node (node (lf 783713206178758790) (lf 7084369473998944649260) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 1130533262130511942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852564549) (lf 878297595318222876)) (node (node (lf 31337759301641) (lf 688204) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 130851414065166) (lf 1548467) (lf 1548467)) (lf 1941737) (lf 1597516)) (node (node (lf 125906229502117) (lf 1130504671069667342) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8560118002699601379364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3244301) (lf 786448))) (node (node (node (lf 79790579942186610048679940) (lf 810734800788160542) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763625100) (lf 1130533259848810532) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056403) (lf 3309923)) (node (node (lf 46732801155093) (lf 7084360467899201519662) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 1130537662458789992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 774711505823563816)) (node (node (lf 972878684850651272) (lf 747682759421771784) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 14496858148) (lf 4362575925) (lf 4362575925)) (lf 16443654324) (lf 864776894657298448)) (node (node (lf 127005338443943) (lf 828747553519894548) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 140751985475652) (lf 57729259987013) (lf 57729259987013)) (lf 3408159) (lf 7084333434206809341976))))) (node (node (node (node (node (lf 1138821) (lf 100065759117336) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 138003206012948) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1925323) (lf 140753327816812) (lf 1925323) (lf 1925323)) (lf 3195173)) (node (node (lf 92919001325703) (lf 864777995511398430) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449468943) (lf 1130511269750145062) (lf 7449468943) (lf 7449468943)) (lf 1810525) (lf 3342697)) (node (node (lf 99516071190675) (lf 7896026214343152943150) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 1130537662727225452) (lf 135802505339063) (lf 135802505339063)) (lf 7986798631) (lf 11275624488)) (node (node (lf 1302683) (lf 1130511267736879112) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 17181212708) (lf 4094009373) (lf 4094009373)) (lf 974963) (lf 756691601501437968))) (node (node (node (lf 2483101701) (lf 756690504137375772) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 1044920335768289302) (lf 7046766629) (lf 7046766629)) (lf 64327135043605) (lf 3391797)) (node (node (lf 24740957888523) (lf 783718698971414568) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362444841) (lf 1130512370469748792) (lf 4362444841) (lf 4362444841)) (lf 193520556818524) (lf 3219847)) (node (node (lf 47832447000599) (lf 98961684234292) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 135249057988616) (lf 3825655849) (lf 3825655849)) (lf 15638241449) (lf 810743601377476654)) (node (node (lf 10551960982613777399830) (lf 10403020812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 14497120324) (lf 516143) (lf 516143)) (lf 206716105719864) (lf 819749693805658128))) (node (node (node (lf 13221666949) (lf 85767544700956) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 13288824902) (lf 128104447385737) (lf 128104447385737)) (lf 135804116164759) (lf 3293509)) (node (node (lf 25840603766799) (lf 117659019165736) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 1062957274601717828) (lf 31339638579237) (lf 31339638579237)) (lf 1925315) (lf 774708756306296856)) (node (node (lf 118209782145171) (lf 963870382258569270) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973658265) (lf 14496661516) (lf 101716973658265) (lf 101716973658265)) (lf 1958119) (lf 13087719478)) (node (node (lf 29140078370853) (lf 1098963530625744908) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 134156257230956) (lf 140750441906360) (lf 140750441906360)) (lf 3326211) (lf 100061195714576))) (node (node (node (lf 13355786375) (lf 6641602572536254922782) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 2097307) (lf 7315234859) (lf 7315234859)) (lf 12765570287955020955674) (lf 3391835)) (node (node (lf 1543675923) (lf 864785691555921964) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 140754334302278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241445) (lf 963856087936163868)) (node (node (lf 84122774184073) (lf 14362083414) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 14496727060) (lf 1564843) (lf 1564843)) (lf 7986913395) (lf 14362894422)) (node (node (lf 8412526037914533249156) (lf 138003205963790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125357547602052) (lf 972878685722312742) (lf 125357547602052) (lf 125357547602052)) (lf 3277077) (lf 7895909108658213191704)))) (node (node (node (node (lf 1138823) (lf 83568521478168) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1071941933398343700) (lf 1384489) (lf 1384489)) (lf 1663175) (lf 3326245)) (node (node (lf 92368171745412) (lf 10603823134) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 1044926383417786406) (lf 855780147877691534) (lf 855780147877691534)) (lf 6241820701) (lf 3309933)) (node (node (lf 99516071190661) (lf 95663149383726) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 1130538762775740532) (lf 135801968320663) (lf 135801968320663)) (lf 15638257863) (lf 878297596391964716)) (node (node (lf 10478164980977407000588) (lf 1044920334828765192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 129753513033766) (lf 12685058221) (lf 12685058221)) (lf 7986667575) (lf 864777994168942608))) (node (node (node (lf 4630618117) (lf 774704902915325980) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 1130534358420930582) (lf 3825541129) (lf 3825541129)) (lf 12544308434414017740820) (lf 3391803)) (node (node (lf 42334217805837) (lf 810740296735686696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474180087848) (lf 1130533261190987832) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 23623114846) (lf 3408255)) (node (node (lf 84023517546404981246148614) (lf 12080283700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 972868788104249352) (lf 3825639449) (lf 3825639449)) (lf 9224444023324234301610) (lf 107214061240366)) (node (node (lf 999886538786652302) (lf 747682759690207244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 135253218738246) (lf 12953575583) (lf 12953575583)) (lf 210014640652382) (lf 11543085072))) (node (node (node (lf 1543577607) (lf 10469605404) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 2056408) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9076798002144061571222) (lf 3260743)) (node (node (lf 96217938911371) (lf 7084333445201925619756) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1130537660042870852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8929278100447367282850) (lf 13087473688)) (node (node (lf 118209782145159) (lf 963875879145537600) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495894168) (lf 135249326424076) (lf 864792845495894168) (lf 864792845495894168)) (lf 16040960233) (lf 13087801408)) (node (node (lf 88255274414894044026257412) (lf 698140415144149006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 135256305746036) (lf 680003) (lf 680003)) (lf 3178761) (lf 12885426192))) (node (node (node (lf 11208417415) (lf 6641611579735509680158) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 882795697320525860) (lf 59926403915789) (lf 59926403915789)) (lf 2056413) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 94563637755948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 138004682965102) (lf 31339772698647) (lf 31339772698647)) (lf 16443547845) (lf 756694358199435294)) (node (node (lf 119307280507017) (lf 698139315229851656) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 17181081620) (lf 1466523) (lf 1466523)) (lf 16309182643) (lf 783709901133381648)) (node (node (lf 88858040197222780681601030) (lf 1071941932995690510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 140751985229862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3424537) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 16845553686) (lf 3825541159) (lf 3825541159)) (lf 1630351) (lf 3260711)) (node (node (lf 1138699) (lf 6420241649148895789096) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1071947981182058534) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 794719) (lf 3285391)) (node (node (lf 810733705035423890) (lf 11677728814) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076626847213796245654) (lf 78074452492296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911015) (lf 864785697394393132)) (node (node (lf 103914386137229) (lf 1071941932593037320) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 17181229094) (lf 4362592311) (lf 4362592311)) (lf 135805928128694) (lf 774711497837576208))) (node (node (node (lf 9463472261) (lf 783712102706954268) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 16845668388) (lf 101716168335525) (lf 101716168335525)) (lf 12618104422856248672326) (lf 3375425)) (node (node (lf 95118293049477) (lf 819747497601056808) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1130538758749208632) (lf 12282405043) (lf 12282405043)) (lf 106994141370981130044981282) (lf 94568939094032)) (node (node (lf 87421443301511) (lf 864791189114060854) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 972886380290555912) (lf 106115288719541) (lf 106115288719541)) (lf 15906726061) (lf 13087653934)) (node (node (lf 303139) (lf 1130511268005314572) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 15973679214) (lf 1581121) (lf 1581121)) (lf 1720439936224313406) (lf 95663149137936))) (node (node (node (lf 2617368583) (lf 10469769244) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 16846258284) (lf 3154485291) (lf 3154485291)) (lf 1777878) (lf 3457357)) (node (node (lf 10671480967) (lf 810742496564248620) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 1044943975603830854) (lf 134702591025317) (lf 134702591025317)) (lf 7047258149) (lf 774708756574732316)) (node (node (lf 1253401) (lf 12885688384) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 91268994875406) (lf 516123) (lf 516123)) (lf 1958121) (lf 13086916684)) (node (node (lf 99517145063557) (lf 738675560569667598) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 972868789983297572) (lf 46734412161093) (lf 46734412161093)) (lf 3326217) (lf 6443139088))) (node (node (node (lf 22541666230281) (lf 7895990176750040891422) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877763674276) (lf 138003206144036) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056415) (lf 3514795)) (node (node (lf 46731190509587) (lf 11543412780) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1130533264412213352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449944167) (lf 10940039198)) (node (node (lf 119309428007049) (lf 16845438984) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 9076545764274534137878) (lf 2056347) (lf 2056347)) (lf 7852433461) (lf 774704900767711248)) (node (node (lf 88859811120685952352403462) (lf 738675560972320788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 1153055657374416952) (lf 14430036103) (lf 14430036103)) (lf 3440925) (lf 774702703892070424)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084261378811794538524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1130511268676403222) (lf 57728185999399) (lf 57728185999399)) (lf 1071978770662473870) (lf 3211569)) (node (node (lf 13624254603) (lf 774711499985092648) (lf 13624254603) (lf 13624254603)) (node (lf 3154485265) (lf 140754334040102) (lf 3154485265) (lf 3154485265)) (lf 778271) (lf 3252619)) (node (node (lf 17044108140563) (lf 864790089602433076) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 101164197019656) (lf 31339772813337) (lf 31339772813337)) (lf 9076870068535266164902) (lf 107213927055404)) (node (node (lf 990895282651873420) (lf 140754333794312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 134152767569976) (lf 4228309039) (lf 4228309039)) (lf 7986913337) (lf 92363808899088))) (node (node (node (lf 10000375941) (lf 7084369465202851627036) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 16845832248) (lf 128105521160359) (lf 128105521160359)) (lf 135804250415303) (lf 3547567)) (node (node (lf 94568470126730) (lf 11274879016) (lf 94568470126730) (lf 94568470126730)) (node (lf 16308953267) (lf 118760410406980) (lf 16308953267) (lf 16308953267)) (lf 1876131) (lf 1335312)) (node (node (lf 118207768879239) (lf 963870381587398710) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 78074720927756) (lf 106115288719513) (lf 106115288719513)) (lf 7449960495) (lf 13087703092)) (node (node (lf 1368227) (lf 1130531059214909452) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 130857453863016) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3195139) (lf 98962489376784))) (node (node (node (lf 4765048839) (lf 6715371534432717832222) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 16846323828) (lf 11745452171) (lf 11745452171)) (lf 1777816) (lf 3359063)) (node (node (lf 9346855575561) (lf 819749695013699628) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 1071965573368102982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564517) (lf 810737553593761820)) (node (node (lf 31337759285257) (lf 14362001484) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 134149948997646) (lf 1548459) (lf 1548459)) (lf 2105581) (lf 1335380)) (node (node (lf 125906229436549) (lf 882790748645785614) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1044953871812460580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3162383) (lf 5829873772398985314328))) (node (node (node (lf 79791760605864921497911300) (lf 98966650126366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1071946881670430756) (lf 1433647) (lf 1433647)) (lf 1728667) (lf 3342691)) (node (node (lf 29139004465157) (lf 810743596881182766) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1130538761970434152) (lf 101717107957927) (lf 101717107957927)) (lf 7986864231) (lf 878296496611885096)) (node (node (lf 237595) (lf 1130494775062216712) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 127554355527716) (lf 4362575917) (lf 4362575917)) (lf 134706416615604) (lf 85767007469584)) (node (node (lf 127004935774343) (lf 882790749048438804) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 1044953874094161990) (lf 40136939708425) (lf 40136939708425)) (lf 3440927) (lf 783709903683698712))))))
set_option maxRecDepth 524288 in
private def p20060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318a694c36d06ce0c4a13ec131003d09e613c835f04f9324610d8c9086330f4c21f83189a4f13ac1f34c29876230a2692c2c50231186e31a861a9a4708c42914d2185fe0de2648c1b9050a3242350c4fb0d4131e624b8c789a3f33942914d1d88f6115268dc30b069d34660df830b0a36081a678c1bf19e1345e33786598d5219621efc3c907bd07d60dc81f4861f037c03f420d80de06fc187820c9a2b13ec1f74ce38372338a330c43708ce198435186689a2713f4675409f813e1212688c4d509ee148a687c0e500fd0b662b484ef05b133c628d8cf08b7b175c2de85229a1b16f42eb4d0b993201f2684c61b096e18d433f469f87a601c422483fa8d171a9c34545df8d4a177a34ac69f0d2933f613684d9081633f2683c6110561185e17a84350c2e33b2682c1730072024234dc5430c3618d434d43e989ca0fa2316c6ad0c5a0d6267ac15708b533ae0dc821919d5187630e8cf49a070bbc6764d0182e633a601c808c8c87017c3218cec989706fc6254c6f837e31ba321cce90c35187606685e30c99021632186a700be0212308c61d0c21141e28882410a0d17a635285e899ff11ec22543e787a2010c1f340838372020a67ec52b0a6933ee073812e86030c041bc4cf987960bd466e8ced19cf339c3284c7187a614346384cf78a02150a67ac50107dd32a602983ee841706fc105450789ca14a216cc2d90afd02163258ca48107141c6544001810600040424cf3850a150a678c30b041533be1e4802907bd31a60b48c6887d30f4402383e899db06e428481f498eb144463a4c9b837205741778c9b010533ae14181f299d318d43298ca48d431a8430d4ce78cd61862672cc850d01338e14281f28d4318d432983ee88a70f4c350445188a211cc2294ce189de322266fc2f50d2d193e2f6864e99bb141421a83f099b71a1404085d58cd6175266cc16f00c6024218cc51900ce0fea18bc31706ca0c6266bc037197533562718528818706dc061469783721a5a669c15500120232668c6150bc71a7c2f14ccf801200140a84ccd837208740f98c9901011a5e27e805b03e9185e09786170bdb1a5c2f642e78492024a171c2e706ba0b8a625c0731895332e1be837f11b533265cd815f16cd331e5e88b87059a2dba2c1c1bd008207822bec583097615f2662c57712a5330e27981e8860f034400f4303860e0c0c1bc4cc187620c42343c0eb02a516f631a868684df16f434041cb836e00b413781ca997f03ac08c4cbd813a037265dc09d017916662b4857e8b2f165c2608598997306fc106c51b041932de1d68c508c671ad41ac863f0c6532d617c86b10c571a8c31541b3876a06ca659c5950b260c3c2264cb1861a11320cfc185033d32be04e80ba995b062c0c280ba84b7070412d801e991f014c6474cab982a0d240894ca985e207d2324c3ad077916f62de864907dd329e00984ce994b14241f7c3cb07dd0f8e1e883e299470f2c02f83f099430adc1bc4c9f86c20dcc13a4c9d837e145c2674c9b83ea326660f85ce992f08f428b8065041132563e085770fb1324e03f86078c0e1a9c2e846218d3e1882648c52303e6307c340461d8d4a1872647c3cb07de01fc32486a50b9d32365318c8b8b3a297a32dc6a30cb532261e886a1807a0fa22b6c4cf0b5215b424245cb8b961a821eec3c907b9321e3028c858d4a19225bfcb79171a08445bf4b79844e086c5bc4c83836e072a640c063011915ae2bc85a90ad61212061c2c909ae00c40e640a184b2028406e40bf817e001c0614c238766308a63fc1810742048c0d34c7d8b1216ba63dc6750cee18ea0d8c1870361311e24484a6878f10e408dcc470bfd045e08b800902350f160de803b09e20b5c12181e6812b0f1c1ad83c48127025400280928b83011c1f245bf800617042df4c79895a16d463bc6ab0cd917be35185ee98eb06fc184823f041531ce26b81ca98bf0f4c62f4c71887e0fea637c511041531b615f837897db16845f64c6b856e0c4a634c0eb02a90fae1e883ea8d270f440de8049003d179635385e4888b1a943494413881e104c222848498cf27c44f7848498cb31843414c6389e601241f346478cd6191a630c6a70c0d317e22083fa8c1f03ac02282db023117262e4860e8147062c0514c5d83a6007a301c417082a0a522e6c603095a173433c4c5b8a7a0a5262cc66d0959315e0df820c81db03b40a84c5581d60542629c0db0529314612c8294836712940c380db0365313e0df851d0419191632285dd8d3e1772622c1851889179e34b85e68d1b1a7c3464c4d8d4e190a625c51d0415197e356865e989317d433746638cee198a623c5cb0cc131161c6819e98870e2c6174c418c521a8c2fb4c3f84b20a4261ec4b90b2930ee5d985a3173530e62898594986f0e2c1de4c3586920ef2619c345182530c60e081c306f130be12c827a8c7318e42fac6a90be930b60e8838f04e9189e35486269857108421c4c29856e309e12c838f06f130961c8810d0339308e0c38139036130863028c1f8d4a184231ec5cd0c7919ee2de867b096d3076075801e9837061c0d94c198c6e17ee35685fa982f1acc300c6770c011aae35686aa982b0d0c609c389077930461c78276981f1aac3568636833b06140ce44b182fe12341c08190895f060424c839b034d11862588461095d303629783730909) (ReplayFast.packedGroup 6 0x37e64e289c109a20d841b9827b03120da40c589af05220a14387826b135606f4349801f136a0f4c4dc805f07fa1a8a387c18903161c3c385801e8e3313dc2688189031606fc00f83d107a626d44dc83fd0a461a046428ca90e3237de13589aa995306fc0c4818b1952083c11989690076007c25e81e49953062c0c48693136a13dc0df8df5003e0f4c25e89b903ca0ff411c8ca912d137d60c581890d2626d4010803b008a25a44d1840319a2148c2138685138e17542788df502be26c411b81e29beb02046c48053134237ce20b89b88e330f4c4dc83fd0e31078e16b81e29be302bc0c94def891a36926f6c1450296007a2ecc49702fe12342ec4deb88be11426f4c4971b76379e63b84aa9bcb0ecc251814d0361378e26084b90afd06be251813b035d3786251813b0361377e2468dd69bbb12346eb8ddb989212b26ecc5cd035134762508d1d083d375e1c380a9032537562a882909ba70434171429789420fdc20f4293852e0d9c1494d9d872236726e8c1f9062d34a669482909857162461542078a36081a6e7c1051b9b10940774dcb875a30d26e4c06b0409371e1d4849f0b69371620480a29b3b04340cc4633875a30ca2dbc58b056618cc2d945a58b4a36742d941ab8b6e305c0d54c5b818a316a167c2b306420b3a6e1c2011981370629c8537099d36be24d8dae9b7f0e742d94d2f875634ba6dec6ab1b77125c6cb4db9856e36de0e882dc9b6b127c6cb4db383d60bda2ffc62b0bfd36c628b82068cbb152c14845f98bf219726d7c5890b6536b613a84ed03cd05ee1a4808702f5366e1c58d9a9b5701ac00f4da987ee04fc2284d938486364a6d3c3a90b66305c0d44da581f206426d1c36d04ed36861b382769b3f16946cec5cb0d61366e1d683c29b33163c2d94d978746162c2d94195820206526cac3490129364e01d80908cc7198c3594c1387560cdc6094d91808a07826c7c11d0b0a0c526c6c1f9051d0f061d5833f0781362e2708d549b130134071807c983b01a460e4c93804e03946498d7a9b0f039400044dd884e13726c2c4f307cd30360358c0c9b0701040f24d8185920722692c4e11a4935fe2518c1a9afb01bc184820a9af7135c6aa4d79875630ca6bbc4fb0802009c26b8d6e9aeb00a40404d7389ae13dc6a18d54861f008c026830e9ae311045f34d6f8b7a01fa6b6c40f090b10f421d84849ad7010c1f24d6984e20de26b3c4e507cd34f611d8d3c99c7140c6714d6585aa079a335c5030cd522be16488ae9ac70adc18a4d61993207ca6afc4e70a51357628885289ab714741044d5982de320232dc0570cb5355e21984569aab00b41348c829aa700cc16481cc98e7016c17781f48cb702640708c7288cf196c2334d5189e2079a6a7c2b707620c526a6c469089d352e1c78c2e9a9304d40774d4789ce07926a2c3ad1829350e63086830a45114e27284529a83017c2848ce29a7f348c3024d3d8a22139c69dc20b0412079c61481e49a7313cc0f34d3787160ef41b3827a9a6b00f41f24d33894a06c2692c0351a4a0732698c4fd044207ca61dc50900be0a1461d4c0d851a3032697c33f077934b625585d90cdd191615b82dc84c3098426740b389b20264017826d016619141ee4d2b89d60faa691cc850455137626e83de9a2713543514d03850607ca639c28318e533e6286852899db0e340ce4bdd875e06b2321c2ef0c852f6615c80ee97ab2f645ee821b17a933ae01e8ce789ca0faa66eca7314ea1212669c4a5035d334665984d500661a0c62683de999b015c14184fd03e532ce26a85229937339c6614c9180b231f261dcc3b0455116e0b7845a98fb08ac2848283187531ce0668cd103e530ee329861b03e52f66118821717b1303628b820897db054c0aa83b3094a306a5f3c51d07f51ab628d8cb28d5301a466946a780a23332352c21d19351a8e27e8c908d3b1344691461780be185a33fcbed17cd19f62d58c0c8cef30ec5dc4675809a344a335c05119d519a602f8cf88ccf0f2c66e466580be340a32bc1b718e518fe24d8c7c832305fc0c841a5830206920d4c1810351073e0db81ce839306dc0e441cd836e07320c9c17f032506560bf8194831f05fc0c743e187920f820d5c1810355069e0c081a683ef06e40fb41ef837207ba1f8c3cb07e107ce0dc81f283e306e40f843f387960fca2fcc63f0bf1026e33b809a8c6b19dc33a45f18cee17c22e3c6350b8d175e31a85d68b8b19ac2e246518cd6194232ac69d0cad18a635186288bb31aa42ec45c38d52170a318c6a90ca918963568624856b1a9c15a45db8d4e176a2ddc6a50b7512de33f84b68c5f19f425b44678cd2119a312c66508cd1766333846686b318c41ac45c38c5e0d6215ac6250569026e2ec809a8007170c00145bb8b76000a2e2c5c50005171e2e3800285cf05dc1734cc380be33b2652c1bd1985325e0df8c968397136c0e5422b80be3292061c22b018517061e885c0986f0eb461b4c5f80e2317a077c18901dd15c62d48570841306fc1044207837e081a0ccc1850331066e0c2819a834306140d041e9837a07a20f3c1bd03cd078e0de81e283cb06f40f24205837e08121f2c3d107c914be2d5852e87f70f4c1fd42c383860b0a0f0c1bd03c106be0c381ae836b061c0da41ad830e06b234fc5190d3d31d60378c74989f01cc6274c6387a2)) (q (ReplayFast.packedGroup 6 0x1a3626c8021030a09ac64186050c121834222868d0c8e1c744e28997081600e4417889f0d720f8238ec52b0a8633f42808df28d37318430f46998d32012401e89788d33261401d8a6e8c470dcc1b4831505220a5413f81150042188c53d869b09b6320c3028609088a1884158837306d209fc07289c50c0614ac2a185011371188e1b98369062a0a4414a827f022a0d8413d818903161a4c31180e5138a2274301852b13721404029854307de194434c4623808a062c0c4869304fe00840c3871d0e5e1cc444e826d0562187c311868b0baa33f403e89ff02ae05640af8a1d1542232e1848cce913b26d41ff8df28e63062c0c4869300fe17442e785d3189a321431082b104da26d44d184d909ba271c65489bd0476144466a472f938a2b2c136840b113e075c0fc823711aa23841908ab08e3b062c0c4869300a637cc38e841715bd1c7613682b10c3e1a2c67e8713882e2aea34dc021090611e4238847f14f626ac53f80e50562187c311868b0baa33f4537804713ee150434d807c8a8306240c3815702be05645368a190612054218ac3150a8228d234dc053082e33722a0c69b062a1504107897d044a089c1048511131d15062a0831514b229ec0e586090c421c640c5818701ba274a387c4991bb1150634d836106e609ec08a831514b229ec2388479090611fc33e8021135625a426d82251906181460f870f0a8226bc0288ce28a8314ac4d584db004208946418c610d0618142f481b70016003438e89bd0a2208fc2a089b507921c4c33d85650a4e133a389c4ff0a0227244dc8c71137515064d889ab036e002c006836106de011c27289a305ba133c16485650e26232c2a0867a8e3b13dc2918403080226d44dc89bb008e35c45f38c4f1346269421982e9009e056467d470f86c20dcc13d818b030e268444b469b934e045401e836106e609ec18a8a5914f6062c0c3869b0e1e072c304868d0c4233f438c80dd13bd1c6614380e105611c3e01e818b030e29bc20588d1050e03744eb469b807a1a6c537840b0e1d1a6e107803d044e0844387840b15861a6c542470f8e1e234235cc089141e03ec3fb4315862a296234dc51104110c560c581890d26045401d836106e609ec29583150d7226d44b484d90d3626bc10484f50a2226f41198df48d37086434d46b984da1ae420588d1113e1c3e15187aa8d7309b44c286b9150a082428e851115762b0c200823311391ae61428219112d0c56022803b031606243498021041e075c35c826d0e1e26144ff80e5062a2a14142850300a20ac430881f2862b083c0c581890d2608dc11d8aa11586057c27b83150d3a34346c3431586d20dbc2008abb157e313c5f3851d18be10fc18a470f84da061420584d919fa234441788d50d1e0a1432383dd07c204044fc896f0476100c50446b9841e14ac01d818b03121a4c4da896909b21a6c4d7823b137a13dc6fa469b850a140c028869b03e504561b0837304f606241b4818b13da1ae40de81c50d26380400f83d30e1e1c641368115138a26d44dc89af1bf20a4414289bd048e25a41ff872e8e330f4c1b9818506d227045818ac715b61c641488a93050a1cc405786dc8e331404017820f047208ec4c98af501ca0ffc029807f1a1a32ca387ca5506c20dcc13d818b03121ae40de801f038a27b41b4811505221c3a35cc9ed06c20dcc13d818906d2062c53d871d1bee0a440df801f0d7237f438c89bd0ac2272a6fec3d10816290a35cca7b030a1b6435c89c09bef29ec387c70f1bee120c0c48479031637ec0df801f07a6107a6fbc18b030e03724d0c28701ba268253dca7b1bee270253dc26904da29ea6fdcdfb050e0a0c54b4dfb890611e4238847f13b231f61428c6693db0d841b9827b03120da40c58dfb13da106c1478dfd1c0606f43498e01003e0f4c70289af134226d44dc805718fa0ff41ff89bd048e25a2702c26d1c0e1c3a701c36906c20dcc13d8dfb08360a3c4f68189031638141368e030e1e007c1e88e078e3a102c542828313bd38164d789a113560a0c135870e9c070d841b9827b13da061413686d70e3a02ac35b4dfd9bf6083c70085571bf938060c4818b03ca06f425e801e8e3f0e6c1dc471d8312062c38e871f003d25f67008211044a25f2700ca6b043225e26fecdfd044e086c5354dfd94f2084454749ed86c20dcc13d8dfb0312062c6fe801f13da2b1c25f83ea93db2a4c0de8a7b042227046c58605183e27b420a8ada93db142402f89ec9bfb0d841b9827b1bf62a4c4e083d107a62b1c56d802f0a12017c6fe8a7b04d213841088c830c0a307c4f6cd03083627b26feca9307a62b6c28483d1158e00bc25e81e5041e37f457a8247132603941ff8c8e9bfb083c54983d315b6017c28483d1158e0ff46fe865107dd37f602f85090316061c30c8ccd03e627b413f80dc9bf706240c581bf003e0f441e984bd1bfa27045638adb005e37ec53d81e5041e08e411d899315ea039420184fb191d37ee0c282691bf537f66fe81149bff089c6a1cd430cad37f61358724822b12f41e983d1030a04541368dfb8e3e1b6435cc0ab0d7104560c48185136a26e44d584d903ca083c11b8239047626c44b489bd0052100c02984fb0a461a142ea808102ae057c08a89a28e330d841b9827b138206240c589c51bf206fc38c801f041e089c25e81e51355) (ReplayFast.packedGroup 6 0x323c56f4669808e012c44f89bd151e2be401186988c9b106c1874647937a26944d789c9080219a225ac4d507b90dbe023800506de2b5c201864686df10041ff8d2b15850c3e06586890aa62952065c075008e01cc065824f06d201b41b9828f0096001410b8a55082a34ac1878a8f14d626bc1b78a84861f011c025830f15f229fc4e28acb06df100c649430f8cfa327c023804b113e338c30c85d500fe12d414488970e36100c39840cb808e01b403980710096227c03a836f04a21054631821701960c3c4f789e913b2344c4ef430f861e173c2ea8c1f0d0a14b433a866b15f114b65478a971a222a12065c21718c61a3425a80cb080625bc5428a1d0d2219d44ff86190baa0452065c4b50d1a26f45138a8f0e3a026406544b593d2100c4ef40cb81962ba42e78691022a2822187c30f134d0dbe023806d00e6085c1b784151bf50dbe1b4804700da0dcc039828f113e1e6210bca55041e157410b88f10fee1cbc0238073041e157410b87f70e5e011c478806b042e120c23c841f0a5a1574107836f08fe23c428b868f1afa08cc1128ad713d2289c53c83cb00a6038c276872f008e26f400a80050046026464e81e705aa0b5c504857101ce346413f80cd0bc2178c2df864d096a12cc6318ac28d1f08cc347472f80821cba10bc21712e91fde51a822d14a11cbe276827303c9085e10b8a3900ca261410780470fee1cba10bc985042e28f24c2c98502ee29323fbc2730fed26260028037008d261610780929303010c65645df86e60d840c2818b017602fc020827689670ffc1f741f3806e023a094c189031606fc039801e819706e42ef8c1f03e607bc06584b3025216ea4bec49f035125e660c83b892df100c55f496980e6356a478c21904662a3a476c49f1b6a305c63f469b8aca0ac634d82b091c30a146838ce291af0c4410b82ef1145227e02389a701c203944e9806112e9011e023889d8abe299a417c4eb19110c5618a8a428fef00ec7004731937a09a453c471b8e3626d2397ca35044628f238ec9e905062a3a38dc26914dd1c4e1b983690316061c06e841d0521073e0e78d808d73127c6d3469980fe3264671469380a2342c67146918312061402282d502ea044a347c22f15551a36011802913691a262418479083d19f601380231355139620a867d08061004272467d93120ff44c24647957613ac1f1462393de283c516867501ce056454b812f05d2315a30fc04d009e279462f89ce8bbb054c50e45c980a635da2dec05f0d4515961138d7a89cb105455d43e180a60fc2166c52d1939054e0c481870882054a0f1c4e51ab9073e303807c808f011c52a4115809e056403e404786c20dcc13d8115039e011c4ba81e3007a290c01c826d08160b34205841511da280c1fe855714110b3620a88ed059a0c5652383fd14a10b3601d8039059a142c18a8cd4859b0614417836106de0b9416688d4862b0614417803900760d841b7808904921fdc16e80f911a9078e0108969007a00ec4da8a7b1356078c2ab89bc83c71364113865718c21a0c20a89b907fa13ec2914047934e073c08a802106c20dcc13d80e503c60c5402380f3083627a2079c05309a208cc20084fb1add011e02983cb01ca09b4010809907c215945618049008e29e450481b7044a072c30286090c1a16ec2ee85d5016203cc03e456581ca0ffc05943e189a208cc20084fb0b7a0c3a18ac021082a03941368ad704660c542e886130c3e0ac413f83e1008e280c20d89e1199a3624544815902be145c62b8a2106122a921f0cabb08161eaa18ac4d10906062423c847108fe062c6268c61039633743498abb0816100c1ee42cd820223ba0f1c557039d02ce20580b2839f0454005800d06c20dcc13d848308f20da4238836f08fe19f418a82910c46083c0e78225046608bc1f082cd14fe2be40f18ab087c30dbc23f89ab137a26c40f1c4e70a2233c40f142cd88e2120c08a847908fe19f41b98369062a0a44311820f039e0894119822f059a0a54010800b001a0d8413d80e507c2159420587128acb09b43d543e187c22b0c26c8cfd08160ffc29ac68f0c8e0f721f0c501079609b4295851107c229b455084e709b233f420584cf0d121c6c2b2867a87c314441b7847f18ea33c41f084e703c7133c0f1857087c311e41f6847f08aa29bc50c8a81081610d447842cd801600341b7847f009229e41f08a6c839f188c107837306d20c54148847108f2120c23f867d022a002c006836f039e0b341ea8699044e088c4c7898107c314442728cf1099e33542b842cd839e25a418a8a590a5609fc4c28cfd0d12111467b86b8839f045401e862314b2073c34c822704462b0c55082e7157d073e1b98369062a045401d8a7b08e2120c01c852b0c460a4413f802106c209ec23c847f039e26ac67e8689088a150c280860319b9073e107836106de089c11181cf081626f44d1851119aa271c1728427059a235a0e7c4d90a56061441785350d121a3c34884450c8e17242a183e1039e13d427f8101041627f41858a128c470c5408a80210c461a3434c826b09b6320c30284450e3a265c01e8aca8e3b09fc1b983690a56150c28086b9007a180c55d46b986e60da430189888d1b0d841b9827b04fe0da414a868d0d7214ac38e896919fa1a24301844519ee262238ec03b14691ae64cb803b14fd))) (q (q (ReplayFast.packedGroup 6 0x304c2f9889501b6255c4a5858b0d72031406389170ed30eb42a58c508be7036c4ab83af182914de129824d00ca32e206dc3b701b507f660b8dc681b717cc0c2838f01b626d412c88190ed21db429c89a703a226c413b894b0a6e07f41da88ed112919d612c89aa8a7314e433a49ab876a26aa4e0c0b704e926f624f8c7e937734646d88c4f040a37244dcc06f1a3917ce15685f3136a23244d8c3b104b20e3c0e8833903f209dc61f854f049917ce156838f01b626d412c88190ed21db442b894b119225841c0839703a20bec13b85f30a6214e429b85fb000207f41da89b0936b0a9448b49b1912a127c09181a6935f16e453449ab8a96314a06dc98501b60d1c4d3c2ad1191036e06d85b9072204345d18331064a23246dc894a81b7036c4c2c2ab11f5036e2dc8a6710ae0e04152891701b626144a540db873a0c942c583b90c6e1aac6d7854112ce036c44a49a582620c1a4d1c1d705b9268608782dc8d6b0e0417d45478a8e1ad24cbc5411327305c0d3498f8a82363c0d3473183861cc24c4cdc718b625f206dc13b01b526165348c289303121c6124693893e1a4a179c2f30a8d09f609b827c92eb0184047430781ae0c1a0c4c3a5035103560c482b9184d033e06a80ce92df076c65748f18af20b7a465c57905c11fde0848111003d1ed609c80da8ef313c42bc452f9bda06c2067c0cf003d101e203852e8e630ae400f471b85221c6c14a4713833a1c4c0cf4261986209841bc471d80d633c238dc06b04151c4e01f80bc8d4b067c0ce803f19750a362ff828c8d330aec1bc4693818e06a20d2c12b03491a4600b81548d1f0194102468d86662e8a2a3c63d077115162a28547099d1a261c8819c8cfb07441294675871e0774335c25904ed187602c861c8967014c2594115804a0452334c3851b49199e0188d808b93089c6b942b5845a17220c1c0571a05026e0c1809a837706ec15a4491870e12422a0c49f0a8113961d184e48caf019c0f944dd80661372326c0711ae1191e10d8ccc8c47017433340db894a036a139c4ed04e5187e0398be68bd3012465245cf875217ec35585ce8bbb0ebc6f045cf893e15040d38585023a113a248c4911be115262468385095631246f74541875216ca296c1f91981139624d8d9885e7127c2fd86ab034e0bcc2d942fb89220bea06dc3b501b606d2270c497095507f60fe84cf0b520aec61341fd83fa152461f4483824612ba23cc495091a12aa1e3c3c7034d11c624e8125034d0f562558c770b650d561d88d8c862b31ec256430f82720ecc18842fd85220a5404e8daa85f702ac0c94273808209cc0f4428d85fa0d5417d421780a234c20e6cc611a49061e03180eb02ce0552060c189031603020a9c43f0b2d00060c3800100ce262465680468197023404781770499000600089751312032c52a837306d220bc6568153008e0194030828f039a01844e941cd80ca0c5451c82830f69061e000897482b300d42708c8282a732b444f4129802a329a000c0010197157452a402189c2354a000c075042e29541b9818506d2032c0008d2714a21004201896f157632b40028021007e010427289ff14de2b2c20b829509ae277c02680e3050e1de4094807d0d2617442e78a8518c217a428e8be7189e073462f843305d203d40978a1c8253055c0ac85dc818306f4020801e80032944065807514aa03041e98001004200a401380250252349c14640018182105406580c100020f4c10b81530252010c01f8041030e038c20b89de82a7032c060800102a6085c52a8d27150a1c4c02889df01c601fc6fd830e8003032c0008153800a32b2000c0c1082a000426a83d50182085c3898dfb02a60134187836f81c601fa187c5cf0baa307c3428d310a59054e4ec815300a21a8a000c0c107a6032c094803f0002038c187841713990c3e20a83d30252010428e807309aa085c071815306de13dc341868519a231842ea830f0102105c30f4001842e03041e98129019600fc02084d5000211c42e78c1f0bd210541e98129008200fc03a837306d211e414a8969189e094c184851d0c3e01cc688862308662f9a23cc0c506dd11c61e98129007e010426a80010a3a01fc026861f083a0dbe6888153890611e4238847f082e319a000c0050d061a146268c610baa0f7c03f8001009e055c18789f502a62812187c2d90a81061e0c38a6f13fe135c56584f70a461a0c3428c610baa030c00081151542055c4658a1c85b303f40e6428d94de27fc276872f04e607a416a82508183032c52a82d9051a00840148027030a062c06082731a5629ba146ccad061e0104002821704c60a34630865714690a36146864b1a2a291a146c18b030e014c028804d1512278414680dc861f061405f42d98196085c0c282d900a613ec1878cad017e0084020826314fe195c64383ee861f13ec10b8185061e32b405f8021008601041318a6f09ae350a187c4fb00a6085c1378d1085b3085c0c28adf195a260405f802100822aec1318a731a22319432b40cb842e2954023889f000a012c065830f00d619341b782d9135e008c03f85d50d0a34ac29642d9842e011c187806b0c9a2954065836f0cd201a4025889f09fa19ac3468023004a26e44d28647138a268c2de86a509a626c416c89c68cd7011c025889f042e01fc2e78c1f1a620a1410b84fd113e) (ReplayFast.packedGroup 6 0x1c3a681cca70e3d0836106844a99f70e942e64ccd837a333267bc72d053e1c5a35dccf10d760a7435b4cf185560a94385486990d2124440f44c9897e132429d4cdd8572352266ac04d01c62382669c789054e1e3a06ec48b0fa9001e003800501b93346246848910a533360df824a997305dc22f4c8199020cc4192885e996b038c0708b14890b103c24283f70bbe011a654cbad16422ed45db8bb3174e140420084b309a208cc68f4ca787020dfc4194ca580ce327e01d808e8b9b12642e681a697bf00ec4ba4bd791ba1f0c6ee883e972312542554b2b821e041c1834a2194422cac10a822d165d2cae595822117ad28865ef8b3904262faa467c4ef0af12296034806b13bd216615588588f3b122c44742a185421e723d9c48b12a105f60be81790882115a3d4c28705062e423cec7b30f521e7444d47b3919e229415487b28543288415044c18982327625c8578993306f4649c1c310c3133425f88f08f1f218443482a90f1d323e5d68b21168e2ed45d9802301ca03ca643c3a50e1d3206430832711011e7614d829f0f39257624587a3891225723cbc4990736376223dc47b083d15a617085690f2d19de2b0867685430a843d182a70f31288615582a5055a225a465c37f0f5d1fd615282ab0fe91e5e51088ca8d23003c34842a1853a0a843cb47a985460a6c3d449898d5617ec12c83b1131115fe26584bd0afd31d61fa845498a715dc62945c38566170a2c1c5831b22066217fc37905fe0a3a5fbc4f10af5044e0898932825315bc09484ce936b01844da808c802f02dc08581988023005c00880dc825304a400d80dc8d1f0c845fb42f987420be206cc0d9052506561c2848f0329171e102868f00de05e2099c1330b8d14be251852e98e30e1435c4c67875e34ca349c3a70d25214607c885098b706e468481f0826f0c1c09b801e8adb14642b645c384ae0e0c2e14c5587061ae2238c3a908e236ba168c31f05a1265e1d881f90752127c296899706250efe1c683be98a70e1453d8a808adf006400980dc822715dc4b2403f807e044a161c56f084a0b0a55dc31d072d24e649c8abb124524e61968321127129b61d48a6c988307e41d881fc986b07e41d88c3e8a8f0e742a34c2781c62ca260cc017001202ea60bc01701752f9e2fd86ab13112c7e29e85ae96070df456b485181fa214257cc1d30112094a57ac1bd037e093253dc10114f52ba601b80ba95bf0ebc61a4127824e03fa56dc38b07852b5e1ce8aa0959718dc563c6ab1b5d1ae62c586b8958717ec355897d1b8e031429e82988d730e8c19082b30302127c2a086b90b6e1ac406282550c5636cc1474abf8a7a0a421dfc3ab067a0efa287c50f099d2aee192891a956315a46f1859495570ec40fc833d1556180435985411b8e161429e8d2895570cf41d4849f12fa069c062811d154b0d541b6852c950b0ec45424aa1865a0ee22e3c2bd0a5903fe1d1858f196a139207ac0f501fe171a54bc201051d2a4e13b8041151f139c0f34a898bf625f2542c5fb0d56263c1b6898895030e14247810103210e5e1cb83b893130ea44c44a7f8bea06422ffc0491a710be6095849d05f217fc0d344e389c615ea53dcc4105a129e60208d5094d7006400580ba9407010401f82dc928f162c4a349a79406269c05e4a3d8b16367a501c00f000a02f24d0c1d7134126f624f83a9034d25f61d4897c81b7280c0d980da930b0e4451640db937a255c06d8984947328e401d82dc937b304c44a894b074229ac1a28819093e26f42c58a3c945b04345168d9c94e7333c6404a6f98aa0672536c3b9183226f2535ca0314ab0e243244a518a7a031414945478a8e16d2523c1c1037e0a42521c2011b8601a41494a3d982e16ca51cc2dd1442079234cc5a90d3115362a682948cc715a461e8578886f198c21b49a3872204444d1456b85c228842b54a2d9442360c16e4a278ab2107a4c7c49f075217ec355898e94430b7427882e0943b161422a44658812107a214c6310cb21034232842886b31a4c300835894330934129806518ad284e06386b888e31acc3008470866b0cd403b8164941f0ebc60d4a098a321652502c4a5184510e62c68421025610e2501c917053e036c47d49ed875e30ca4d2c9a513da2c7a31cc63907710f1e2c68421093a0f1a4fec48f13f927fe65e8005195d04de09b8cd293fb03ec0c849f980c20194147454d8a9a082c147413d827a370a4fbc3eb18c6010c13a49c1871e076c4e049978b0a04744cb49f58156063a23ac47513df02d405149ed846608645f449e9860e334a4f2c5890d7127860868178880f370420384ce928f16244a341fd875207f24efc2b7062127660d880691835275e1c78111016e06624e9c3070359273e4c1823113212736234846d083d02860508cbd04f5272e01b808c939301844da808a8a1b14342ca49c580c2023c4dac00701b9264e24e83a909ca04ac4c949a5934a087c10e8b22934b2e3411a8b1c8be70e9c6d7428d894a06c44d28c1a81b7036c4ab85f30686232414683ad13690a364e280db12ae17cc1a283371296206418d89c9112a048c1d081fd137a162c0f5828c939319d44e249c7806e09d24e2c0db12ae17cc1a189c48be717cc06d8957186e27120fec259051e30fc062853d03fa25f24e2c8c9136b0a8c48b49a7801205522f9c0db12ae)) (q (ReplayFast.packedGroup 6 0x2b924fdc67f047232a464289fb07de2a2a4fdc23904862a0c34f8c0893cf08e41e9803b0b5616a40de8ca3099e2a1c27881d9153613744fd8167197d19fe10782391952307c2d4867f1842146418c84490b360ba4546864703e20a144f3841b14b5308611c8cd28cff08e4121867f1842302402f85a115c9334e524805f14753086553805f150519fe11c82431842334c1b5837106261aa433f86a919aa32d455b4cd58d520bc45794cd3984208e41218ca9183e28ec32389f305e22772610c239048632a460f8cd31842191c4f985a113b9334e11c820f1952307c66981f11475334e11c8cd3153a0a1420e8b0a99a70dc41b5823904860c4c3548cb58b422aa2354c44102de1aa2654c681048608e4123820f09a6294a651c5ab0b5206f41e884f3099d2c36141841d13d5134e2d5848106ee11dc23781bd09a60f4c61d84f30ada2c3261dcc3b15062a8c27e8cb298770f4c2d584810b520ddc23b846f037a30ec2b684cf0a2a328c2d08ad0994734442d08b0a990f2c146888ac8987713b42788c3b09fa168c54d4c3b8d3a168c58344d389a630ec6478c87154e2a0c20d8c9113b9323e27d84fd1515321e34e8cb3159215445694c3b8b5616a40de83d109e6133c2898b0c98432a0c604c5a115392c365868ab719c2167455a4b0d8b462c325ffc5a115e52c3667085a1161d134e2698aa715c234442d18abd19c22b8a269c4fb09a62acc34e8b050abe2c32269c4fb1a22148c2698bff18762a1a5ffcc3b17fd30064178aec97ff338454d4beb95b22b141ff8990967f13542698ace9677142410881831842056259cc065047a023a59ac26b19052cce032803b0472023a597c38d03312a8624484e0872f0c941cb415b82b6039c019810294f30b5c53c4a4d805208d427d8cdb196528b65168c00948f106c6044a2d96760ffc5fe461180be0a1467182af8c220aba510c0230432343a4ffc051043201fa416c509194514d6205802f0a6a33f23d3cd17095114be1d7852e824f0acc0934775871634ba33ec3b918f6118230ec3a91b5d171e1be8aa08b6f0e9c6854439893a10e21f2c38107c906961d081a482670d040994373870a37ba1b0c373000214c41b0827a85fb291c17e4485874616da232c3a3120510666f48842880f0e1c0c943e5870e23aa083c1070ee90b4e6de866c81671564059417d818e321a059c17d08be02ca0bec3e50b7215840be82510cfa10641c48c13077a347c4e68c25017e3344169417d8b720e241de836b06ca29546098561016610642af895d08ae05f424984850b8e2694686840708ca04422e3c5c7040e05ac68e417d984a04340be89cc88cb128424989ff090a1192203c95d145a02fc169c11105a61e120c4c0c703110b4e59987a68167156416980b30b72158433e838f077a0d9c20c855f04ee318c1318a4f149a28846258ca885a7156420c84070ac20b4c2af8b2116b62edc5d98bad105a038c1438401012e1872526cb2116b62edc5c58b2f19a928865268b2116b62edc5d98c29050e08cc071879887cb0d142dc42d385a602cc4eb83e50ab215842af8ca885a702cc20c85b90ac2275c1f28185066e0d0c1dd8c4b05a6288459c447b89421132239c47308f52cce6a887d48a3b14742674b178932376a1f1c66f0959044665a8b1701ca2cfa059c559166a10642af856107c602cc20c8561166a0f8c5998b3904a2157c08883910b72347c1de4b3997662c845ad8ba70806038c3cf4b358ab2101c2af8561022332a46478111017d101e20c85610b720cdc1a18c4b12ba2c845ad8b2f01c6343212ec4cf04ba101a415cb3510562ce2597cbeb1672086c5974bfb892e36fa5fcc8a105561e825dac36506b60b7a059c0bf16b62e9c5a38bb316422ed465a840301652fd667f841e90b306f442c496f871e09dc4b7827a8833156420c4b37873a31e24ffc0bb03b6368c50149e19bd21e324e7c07902c51e9e6f487a6845f273c1178233155910662dc84190abe158420b8bf5166e0e3c1a28c371a6e02844ff806913c12cde22f8b37186e2fe259bc38f07762fe412c8b3704ee06141694bf9800e0f946544bf581a20ebc619845f1a5220b2169c38f05a60b54344819908de35a259bc38f01a609646a58277008202ea4fac59508a91e463c88bfb07fe2ffa42cc1c104ed20d61ce83b8905b323c6548043017520ae1fe8b368f2310042018bf88f1f122c244890e8f131e3c3c482ad19a51e2642c87868a7713b429d4775884a33722b5c56b105a0a94415456b85560a7c41a44199a4a2fd41a380c50b720e2456f84190ac21044128825300d6075c65d8047182a304c6ce8365092615ac078895d0eea1184336866f0d5617d46a18de913ea250a3bac95d0eea1e446a88d070f1135462488d498bea19bc23047919a0e1e423bacd070ee9350e6dd884297eb349406285610b720d146198c13072a0ebc1d68dc912ba2694387886493bf05044ef43e398c60f8c2e084ef05c52cce599822f04622ce2599cb3304662fd269cc4891bd134c624b831497d708641198bea9a4b117c2af8561082e3494694c45f1952044608883e49a4b02fc6474d1f87560eb46274d15868616e23abc48b09121d5a689c48b1bd134366f4879a9a17125c1ea41118722044402181989a13123424487808e630e4439882e105be06f43fb4d078752) (q (ReplayFast.packedGroup 6 0x30cc15041f780fe327a07ac1f7013603d46318ac483ef03d463185a91582077c16b8ad083bf16842ce8aa315522b3a0ebc59d161106e62ce899a81eb06f42d485ab07a603d4267851508ee11bc24083770ada020c0ae840300fe0dd41b581b912fe26744cc83f5082e0a644b682890436162445441b980fe329207ac15d080601ce27884ed09aa0f2420b80f5009601c4039806712e625fc4c68995133625b427e8415133214ac14481b903de26720dcc1b90ace0bd425b861b03ed03d625c841709e213b426a83c906c611bc1fd841503ae00ec022804103be26344ca899b12da26644b881a112d6317c21f84f70a56109c205809912e6267442489290eaa01542b380f5096d075e25c83fb082e13c427681d7131a266c21f859d1339075e1e9807f06ea12041b181bd0cae0244051827b003e041c0f0415d94a6026e0de84e70a1d01fe03f809b046e08ec0de808309e2075a027c04f02ba1d0a0ebca5314be168c51f407f80fe2922041c5ab0b520f4c28e407f80fe020c04d823b132208dc4c185a903ae168c2bc899a83af026c11d808300fe264411b898309e2274203fc07f013608ec529408186c60dac1de85b880ff026c03f8ca30a3602042d185a113ce2c3a040c09b00fe328c28d82370ea22ada03fc40109f6014c04d8237041e09bc0408aa3156a09cc0eb81d1196600a434285d500fe039407189b319762772040c26f013602041408af105b6057451885a1161e110c12242db8802014c52642818b521de2139c5a917ed02061378acf0102055c0af815d1402183c50f408184de2b3c20084fb00a6083c1f786530ca2175c34280811b0e1a7401289b71592280416d827284df026c11b826f0b462a8a137c20f080213ec029826f050109162d48244850313ec65942458a36164a0f7c5a905ad07662ce8a9a8137026c51d41538b522822090c3fd09b9026e0908681183e020c0f7809b048a083c554899b0b3a26744c6815305d20c3434b897282a716a40a98c39131635044cc4121810607bc04d81d9130e267c68a812083b3020c04d824509fa07644cd898d0b5216744ce828107fa262c16bc519087e164a140c20f1965076655481ee8137091404d81d90802014435041d98136307c3408245041e07646318ac108063444577841515a9076663181ef1552026c30c85d500a2091410781d90e86055c22f41d9957a2b3c2ce8ad315a2054c0b0c33d0b71026e028824503de083c04d840308022aa414081d905ae2af4671816085af0f4402881bd0c8e338c16b841514650b5e2d5848106ee11dc2378b0915c215b42ce8b0a8503338c0908abd02c3105456641218bd201241ba836313f5026e0f785a905ae297c0f7824518c6014458686850baa28843418c4d0d022cfc10b8281041e338c32384fd03ea0ba41cf81b90636167457f83c9005212d467784dd0e8615d433d840501361acc2d8409b8be2026c0b081210b7d2c3659f820f09fa148a57fc5a915a230e45664aa98b520b5a519c41b13c50b5e16b8bf6848b07bc1228a5293f73614695827a865316a42c9859508660ba457f41ef93f6294c29281bd09ce143c5198a3f03de16ac2d48ca3099e0ca4353c56115cd0ca61b58371155200a41ff8b0d06260ca41b8836b0626162c3a045558b122bfa194ca9d0a121d0419486a716260a142aa8b0a961b2aa41ff820f0b52164c2ca843308860ba45468aff993620b2554c56115a528ce4fd8083132228be2b0899e8a1f16ac2d483d30a1d27ee041852104a127ce2d5848106ee11dc2378ad1157a0f4c2b649e789e616a42bc49d18b46266a483c51313311d462ce84c115690f7620583dc8e87100c6ba467f8802100c55e466598c62faa286caeb080226320f7c08304a214940f743198b12241a178cad307fe267a0f7c1bd06e20dac188808304a2139c0f785ab0b52328c267847708fa0f4c22a837106d60c4418c850d05e2267457283ff15a10bc626982f105ea286a286c97f15160ffc54344d38b121d0a18cc47708fa0f4c22a837106d60c443a087510b1e2adc54e82ef146507be2d4850c810716a41b583710472090c04181ef09a60c443328a0906320dc41b5831108ee11f4226859686330c64631837106d60c4433f83fd154616a42d18595193a2b3a33fc37106d60c442d48aa70b46165464e8ae28ccb07bc1218a3f0b42298a2cdcab90b422c4a269c03b1ab2090c2cd869f09a607ba2cdc08303de318c52283fd1491134e5ff8aa888932b541fe8ac083df091c5294083848e134c0f7808315b107be2698247195208e46918a908107134c123820f1952307c1218aad04722a442cd8a290b52105c4f5828300ae060c0f7808309ea0ba42248afe8b37016c33282ef19c62b640f78b0d15f5134e6548c85183e090c10784d30b3613f433f8a2518e62aa233fc64709fa19fc50d89d113ce28cc1788cc303e2288c142841d145d279e18c822b144519fe27e8c7319be2adc18c822b154d166e11c8a3a89a7083c11c824309a61a0c626859b09ea13f44f38c8e8b37083c6548c1f0b5219fc4fd864703ea0ba44f98c090a321126224859a981332141078c1f19c607d417485a91812166c289822b15c13026219844307e22b524f9c20f1952307c671824313e62774559841d1a462a9a4f9c20f1952307c6718c85010627cc585841d0456) (ReplayFast.packedGroup 6 0x30da178c53d05e215643ab8c79072a2b6c1e1838d05b50bc6178874e860b368456d42f5892e16ba178c53d0eae2cda177cd4906e50b961a482d485c3162c26942df805e09da16dc2470dd90b5e017837506c609da16ac38d07790a6632a8672851f1b0c6ef8724851311645de4281805e34ea09cc3b30272358a139ca810bf210b20acc45f02b109be1ce837d15962b5a123c75d1aa21c92120c2e502ea0b7a11dc39d1a15087e5948213172d07de5cd82cb16f9078608e858508a1077e1d78d7e836b136c59a415984de077c0da81f7048e2f840f0824100be09bc0ef821f041e0f445fe8c0702b208ec3028b65183e338c523424184de06d40ef81f704822fba137c56103ed05661358158847709ac59d41f783ee2eca117c4690339087e0fb855d0abe30120fbc1e107fa0f445d341e187a62eb20efc3d3175a130c25e852907a22ecc1fe8ba6836b0f441e981b50f22158451641b583be15840da41df87a20f4c51641d78ec615dc39f41b587a60f4441541a1947a365a0c3c6431741057625e84cb0af103d619d89de81bf0c14690407d81be01f204dc4d70a45024659080e316b5021626c818680ff04b432783f280e700d41ef402f98c600ba022c177012100be0178085008a2b6404286a6808b0574017c02f008a105452d402f80fe0114652804509ee00bc26880f500fe0dd41b58073130e08cc2918681183e026c10f8a8681370a1410b4073808a00bc26880f500fe14d404d81a112d629e44cd8073189a1a0c688804f0b3a09144ce407381ea01fc26e897100e608ea0d0c23301ea01fc45f409b81ea14841178d110d02111402284f7005e14ac03f809b0a8609fc142896912fd026e03f80f5005e3444022879f01c61a0422284f70a560dd41b58543082e180c142896913b501160428a48805f0214017804515b9020e2ce8ae2808b157c573402f81ea01fc2d585a9037a0f4c04d8045158a2bdc39784ed137e020c267802f152213d428a8afb050a068465289908343086407280511ac227fa022c41500fe0dd41b58045043e013e10d8a3a808b077c0eb8045036a2c12022c0f500fe34443418685189a17540da8045005200bc4ca8657138501160da84d501ea01fc1ef804503ca078425c84f1160e13745068aed05aa317c5578073009e28aa022c0f500fe0d8c237803b008a01044ca8a0d0342270c6c380fb104d077e04281bd159213b40ef89f283af0f4c07a85ab09020ddc23b846f037a07dc6438d1109da020c2b68c3b16162aa40eb41f78d02307c0de81f7160a13b40418a990c8e105c4f841f78d02307c0fb807f04570dd41b5821f8c0625a20fbc07f06ea0d8c1b5829103ee157c13d8a950cae0a1410b899483ef03d403f81f6836b16ac29d4187805e0f72090c2e90866061a042c26f024202140da8085010106d62d18ab882430a0452f4085843e06d407a8aa9010a2bf458784fb167e091454d81210d0209ca090c2451536017c27d85a9190a0fc421985930a2616f45844085843e298c04281b501ea01fc1228121152208ac505823b02ea12e4049832904322642115c22b158904860908a3b048b16a428d830b0b2904865548b3f01ea01fc12285590512086c2de8329159a12e4090823b14210a2627d8c4d0d0609ce10d8522848b2aa407a8273048a20b4219859705d20a2410d8cc2848b091432542898c2609166268244845713743208c850512146c1158a90851316a42c9859508660c2c4168a9084e706d407a807f04760b540ba84b9069a0c2c049827313222a4410c832884e7267c54f82210651021610f83ed01ea01fc2d4847708fa2b045798aa915e20214503823b0972164c6588594810b0fb42d4847d08ee1ab4546808509b9087e10f81b514a62aa4645421f836a087c65a8aea843f087c137c1b514a5087e13981b504de168410f84d501ea15641178ab30b7a2ccc541426f8a0a03d403f8cb30d02321431185a1143609bc259898284e706d40ef8ac484df00ec66c421f8b0a087c554859a848b2c445698121142908ee0228d64843f2c042ce8b10836b06d411d807f09ce155c07a85ab06ea16a41b581bd0ac2087c38284cf0a220a440fbc1f7153d087e2b0821f0a22086454f423b8aae296a0fbc285114d06d651783ed00fe120423b855717be107a07ac1b503ee318c07a856105e1087e03f8d5e81eb03d435381f783ee06d407a866483ef06d407a8c6303bb19fc4c583fd130d06d607a807f007607dc0ee8a8f0bfe087c56c8449012601940318a23151601844f1848108ee0dac1b88177036a2a9a10fc07f03ba17fc01d8a8f03ee01840318065012629141b58375051e0ff44f58a9115d60a0c0bb823a83bb01fc04981f700c211dc00a80f50b5612042d481bd03ba087c56c84e7048a133a10fc1f700c603d45118065151601844f1807f090211dc1b58371036a2a9c0bb826e836b06d418d821f05de0c443cd885f018e228c2a5841e83bb07dc1b5806300ca01fc1b881dd07fa0a2418d831105ae0a641b18371144a09cc50f42d786c60dc45468a8704e705cc139429985de087c45c428986c60dc4137817702e62a8c139cce105c109be07a8c63089107760fb806108ee03d424081dd14a60916285841e847728a4548836b06e2235c55641dd86d60dd40fb806100ca0a3c00a807f0b5616a40de84cf03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2a418d81bf03860c3c1cf86d1058e092c66083170db61614509424b86de092c0e181bd06b20b740b38ccc86b302a41c482ab0dc50b1e1cf80a9063606fc0e1830f037a1b7c1e982c702ce05bc5be82c916cd0b1e1c186d1063606fc0e181bd198215bc36d80c704ae2d54163835887a70dbc1cf824b063633321cfc0a51b3a0e7c1e8c73d0aee1d7a1cfc0a51b3a12fc2668581037a09a45c1437587560e34618436f85520d8e0df81c1055a0a8c38b870b075a1972125c6fd01521b52044c08903a6092a194c1f918d50c8e00780050175069e4bc81a6860f0a1c6e34125824a173217ec45f17790bae24a8c46831312640c440d384b202d40698dc485bf19b4355861c85b30e04199863913f909ce247810104e506ee60d835b033d01ce0188c4d18c20b64039407d809a0dba011c04d004601f2074c0e905d606ec2f5812e801b003460e42cd801a14ba146c00d0e610976006825c84fb00345954261801a1fda09bc00d026d096e006827c848b00344f4422b801a15120f7c00d13a50776006828c83b3003418340cf801a033a0e6c00d04c106e600682fc82c300341664153801a3702075c00d1bd90206006825a803f003400f404f94d2013c040409b81d6059c01c81cc8107319406140758c7a2aea031c32314d9013e21f83d114d200bc041806300ea093c04d8559009e0dd41b58291114e28ec1428a5a813710042018a4f0ab2157c524837506d60a4402781ef0136058454e409b8136105c1f9409b805e0dd41b18277112e101451b406380c629a41e88083082a026c1ba836b0522013c017836312fe093c4cc82850abe09dc1ef8896813729a404185a908ee11f4033809b02a605b40bb844f07f616e425c81b9068a15ea0dcc09b1919054e20a841700ce272c0178a3b135228dc4ea83f30181026e534836302a616e4697833d0125018e0dc8a6314d2026c041804f149215641e881dd0b2e0764221850d0892018c0b6803d0119076623b847d089a157c2dc83b7197207620eeca690106013c524855906c6157c2dc83b71a5e0cf404981d992fe26641ef8610837329a404d82df0106323c027802f06ea0dac0dc81d903ba29d426b822b0ab2157c1488ae115ba14ac142870d0b16161c62d422b805e29d4135855f15b907762c28a6908ee11f40ee822b02ee0912115c02f14ee09ac11542df86c6157c16f42458abe11741e9845500c6272a115cc01089107761fe8a6901060764027859d0ab216e41db8611161210b456641d995160ff40b0ca87085a076204dc0830136292451d858b0106013c2aa409b809e00bc04d897f12f626744c584d7065216f4483409b809e00bc5318a3b0136135c26a84d114e220bc53e409b94920ca42de851314b5020e228897714d207740b08451048a020c04d416186ea0dac3018161189d026e122809b0866298c5248a4f086a285c0b8845c813711442378245005e28dc5318a4909f2026c67283e083bb1144237824508ee11f411589770106298c1cf83090b12115445e408388020774572842d010506e60ee842d037111be0178227046625ea1cfc02f146e298c4bb8a49044e0e7a228c23d012605dc5274445868615f221fc3d114a510b62d488ce884f08f4022440b8dde1bcc14d86f0880b09ac52b43f3890211dc237847d050631f21f7c4fb01350f7e017897b04d626521e9c02f07be0f4c53e43df84d609a44e143dd89b200d41358dfe87a709b44d643d18ac229a21cfc4010b1622d2060c0e10181064e1c0848d162e064a0c7c0fb031d0bc6006827b04ee027462e40d5801a0ec412c82b7185203540c583611406007c4528a968183089c134869a808f0034060804685c30b84591821917190b86119821b16390b6e0868db685a70cec6a7428f87020e5a006c00d0ed9087e31b871e801b00343a786c3043e2a843b1421f8cda1aac178828f05560a9415687250e6e30d4384420b8666056624684e118f605620f0c5fb0d5612bc0f08dbe83af1e5c1438c7882b30e0441a41298cda1182045c3ab043d006e1d68c3e802b302c1428bf2801b006c1c584c3097a005400684cb0116082c169859518ae075c26184c70416132c25e8129002a0b4c62b81590eda0bc416d87a91bd21caa16dc0150986082c1698c57099616541788b5716ba2d84142858b0e550b4e04587750035082e045801b07160bc42618015075a30fc1698d2f04150b4e00d808b0716372a0ebc3af0bba2b7c61982e103ce15fc0eb801b04c60edc17883d31806302c5f98be5042218420acc7570ed9022e00a800d02b2006c1c583ab077a0cf4045870905a61b3c03b86c285a7304c2bf81d71649056616981590e810b4e3b687571bd10a3e6dd874684470e1c4fe421f866e358a00dc01b02b21d4a0f4c21f170d07965ea8223044e08445f4415d98ee311a05ec2d308c1006e00684bd0036079405e815d03d2075c00684bd03ca2f445c182470ac21bfc1138bc0848f2f445c1855f04d62f1a0f4c3451ba502f637682470ed9006e14782db098612f4006801b017a36740f4834906e602542b08a18851f0b6c3b6839f0bba1bb414784950ecd0e7e36186fb09320a3c36e829f0db10d660c083a906b10a3e2468ddb051d0b6e1d683490eda0b5416d437782ee05b42284373871a34ba1b8c4971bb90b7e1ba82de85e30bc43b6430d867e) (ReplayFast.packedGroup 6 0x15c0288b4f006e10545e58ce30c2631840da8bc90aba032c5dd405180ae00845d782110396362a013c0511752009c0108baf024207d202fc6a3030d01460288021175e084402f8bc304ba338c3238bcb083a2d8212ec0270c2631842b281b5169e349c5e4421f8042085e20b8bae83eb105c5b04121850600845d7821103ea06d45e481210aba2f0a090c21109fa100c10b8c1f024107d602881cb8c0a307c671818680bf00845d7841716c208446b38b4f00be061e20a8bca80bf140c32d40218422017c0c3802103962c9c1ff8ba91ace2d3c13480e50aae23845e541cb830e142402f821103962ea401a821f0c2631840fa421f99c6060c5e5841b16c1072e675818682ab106c5e54021830e017c108821f164e00845d4882f1ace2f245a781cb0c0a307c6718557179500860c3821f164e0fb4108815500422e84124816d0125087e01381870422348c30281f5836a15745e44187978607d40c38d3f0ac907d65e18509042207140f5840107fa2c9c5d48bbb030e00f4065856500c218145b08c1f0305061e5e18b4f030e0ff46b58ba88243135c090418789ae14241088d2302431a04291409b8c8e2d82010c09b16da00843028bbb190a20b4219845a8137142402f809b0c26192c0fa8121105905565d7815505ce2eea0aacb710422061a004c009000a05520fbc0ff18f107b6196801c82470e84091418f891e063a093c31f024d07360178d3c83870ec417f41c18d22269a0dfc22b04b906f61a389a083570b7c23040ff89122312016c32101fd004e0168013037a0e2c42c8735037e06ac1d7856f0382154416341c1972e0a0c5b141bd80261d2c39a82a50d7d06ae2988001186206fc51d8a69050a15440f6401380261d2c016804f03ed004e01681ab037a063400941bd898a12fc0df81c1099a070c3758185072621640de8291039a154453441bd87620ed437b86cb11da1d120d5c02d0356004e0de81c114d609d41ad801283570c4c1c981ab06fa1c1c39e8347193106ae1c9831500260ec40d5831b1932087a0d5c1bf03550c560e089ab0ded0c4e15686be835706ac38f40ff856603fa016c31300590c1e183897c86270ba400584c5099a16542c585b917a500b638a802d0d6d0b1e3d482c68623016c6718bcb19be2efa187cdbd0c6d0b2e24b8dda83ef0eb40fb42c796ae0a145ae428d8166036a136c38505f500562bb8014849705b40bb844e843f0cb4192873883db07040e18a5914b60de20e3c339065106ae31b85fb0d5602e2091c12b078d02e64be8a511b8d007618a83b8802706fc0e0865c8017133400583ab098a16540e380b9075a0ebc1ca81bf0026007410f8343068a0544205849f03da1c04362858b02462ddc1418285035507b60df81bd0b1607b4364812316ea08445bb41ed837e0a6c0f686c702462dda10fc1bd00160d6c64980b8838f02e400583ab06b6070c0de8715038e1c0c1a18860838f0eac1d6829b0e5100562c580148173002c1d786f700160eb439a818100160eac1ca80b90e8a1c842e1873c817306fc005849f0d5e0e542fe81a9072a16d429e87a88033095c242400b809e092c1c683890e42071c1e884bf099a15ec00581bd003202e410f424b8e42071c0e081c306f206f41358a34843f09b41358b52838f00046188389043e06fc0e081bd16fe071c388824b1702153c14d82910e4d092e38881bd037e2dfc00581c1003a0844134829b171e2d0c393854f0371071e0de81bf16fe070439081c71702153c14d82910e69087e383838d0016006405c83890992087c57a84cd037a2d2c5ce8b81058e138c38882cb178d087e1c68389001600740de834919562d2c5b482c7062507de0e081c30716216444e837882cf104c5fa402d837e002c00981c3037a0d640168573043e092c18881f705c6059c04641f783ee1cf2125c1f7005a15cc1ac81bd07562ed41b741f786b2087c005802d049635640de81f68497087c0058013011a06f41ac802d037e070c1878cc10ade092c2bb8733018e1bd2125cb5905962d5210fc21f06b233320cbc59f174500b601684bf099a15e2016c359005a002c0e08013038606f400c8b4d14ba2e7c52f8b830172092c146836306f2065c5b582c906df1c44155873a86c706fc5c983b307620d8a1acc21f067a0d640d986bb19ed0d6610f84bf099a0ce42bd8359067a06fc0e0836f076219721b7c1bf17260d8e2b78b5f0d760a0c3964359843e0ce41e843138e221b1c07c86d6843f087c1b186fc849706141ba421f85521c1a016c02d015a1d62016c24b06de1bf40168339067a1c4438b837d06260d640d986f1043e06fc0e08ac286b30dbc37e802d067a33c438b431387621aea016c24b06b21c2c01683b30de215bc0638b58805b06fc1258b89037a2dec1b784bf03860ba41898311005a181460f839e805b00b40e48c83058a137c2cc8b9e86b306f41258b7b037e2e241b786fd03860ba41d8852d06260e7c3098c6103960d645ce439f99861a7c5cc4359837e070457a854f0521092e125831b037e070c1ac831307560ec435d871686b3092c18d8359098a13342c98585037e070c18786f102823304509870a86b3092c363831b097e13340e181bd06b20cbc388838911e10d6636383330e2d0b1e13682691701092e12582c701ca06f41348b1a858f002c009808c8497)) (q (ReplayFast.packedGroup 6 0xf241e783cd091204520cdc7a70855061e0c08d2c82df0f3c1e684ab02de19b41a9862482df0f3c1e6801d06ae34b20afc4a7053210320aac7610ed60554219815e82ab12240aa415f88ba292a07ec3af002633b206cc0fd01b1056e369818102a903ae1d1858f01d505561e783cb079a126c2c4866082a70fdc04640d98aee036209bcba71a6a2c82090c577177100f6174803c822b119c21540fb820a0192079c57704e500f62cb803c81d710dc6d740d9885e118c21840d583aa149c12940cf81b61f72066c25906ba0af413b8c2f0082007a065c5fb0d560c1a061c0b1189209b2060c3ab0a5a37440fc836d0b0a2c7c14840b18916138204dc393033d026604c809b0fca0404406409b81f203f442340999076200c07d89268017002c06a409780160bc2006c00b0019021600582cc8107002c0df407d801609f2039c00b04c10196005813680bf002c12d405b8016091202cc00b0455015e00581ee80a7002c0ee405180160762026c00b019d01260058152808b002c075401f8016007a01ac19903360d6c009c4690361002e01a8013001500d63a580350d7d00f62c680208027098c00940358556004a014c58b004100962c48020804707ec06c4021805200945e180211752008c2018b2707fa2ebc0338049177500a60128bc300422ea40118403164e0ff45d78415179601440338029170a00d430986150d161a545e9855f179214ac67e8b4f03e608e46798b94806b00945e180211752008c2018b2707fa2ebc0148b85082a2eec01a844116e20c445998b94806b00945e180211752008c1fe8baf0c3e2e5420b809a805300f45d0802300422ea40128bc307fa2ebc5dd8403164e0f240db8035008a05bc0b98b7116da039c06182c90c0a182c2f3815b031a105c5b0802900aa2d3c2dd8037012e02ea022c02300422ea40128bc307fa2ebc2018b2700ce272c5a78029804a2f0c0108ba900460ff45d7841517961354014403d804a2f0c0108ba90046100c59383fd175e10545e58067177613540bb89cb169e364c5c280299aaa09a430486210e3207d2013c22f0361008e01e8baf00a200845d48025178613540118b2700a62f3c0228c4d009a2f240428b4f00ae148c34285d50052009a02bc0251786083c11a822d174229e45c24053804a2f0c0108ba9008a31342d184dd17762e845b6817508bd01460128bc309ee061a01ec025178613ec0108ba900462c9c1198bbb196613ec02986810d0a32142ea803c808b1a0c32585d100422ea40118b27005200945e182331a2201f45e58b61083a2ebc02984fb177600f61f88743086633d2011c021175200945e1803d172a01145d784fb00462eec02880570c961a0c6888bcb181a2d8402c8d5707e1015e0108ba9177600f45ca806500a234145b68023004a2f0c26a8c4d18c213745e78057174205dc1e287f100e62e1202bc065004a2f0c53080c3170a00ec27884c10501014601e8b95008a2ebc0128bc309f600845d48239170a0f745e4804d8abe2f4a011c0251786008c1138b84804700f45ca8065004a2f0c01d80231775011601e8b9500ca00945e18bbb008a0126113802300762e12022c03d172a01145998b84808b2eec01e8b9500ca01246828b6d12d2312c30f8441008a2d3c01b84271742353c4574049807a2e5411c8b85047a2e845dd8065004a2f0c0108ba9082a2f2c6808d1101062db2022c025178617240c3403d804a2f0c10d803d175e01146488b60808b00945e180211752135401e8baf0b7a055201ec045007a2d82022c021175200945e184d500ae017a01ec025178613f40108ba909aa10745e586a31a220a1402d868116e2307c0f882e90d522eea013c07d03e900962b08bd2804317040104023841e08c4022402180422e142798c89164e008c5e18b6d004a00845c2803d1792009c5d780f301ca36145a74027804e07d201ec021170a01246954021804e2d840118bc316da00840268bc9007a1a0c63085651a4e2d3a01ecb271786089c01e404d964e2f0c1138031036a3184341803d842e10041f7402180422e545e1803d00a22e8411e8974804f318c5c28021172a008c5e18b6d0062009c13f8287179601345e480b1164e038c04c40b180462f0c64b8051174102660118bc318c62e141138b6d006206d430685d500422e5408a82b516e22ebc3268bba809b318c5c28021172a008c5e18b6d0062009c1438bcb0a2e09fc11384eb1a4e2d3c07085650c1a17541f58005007a082462b8b2704a604541848b70804f009c59380e3009a2f2469380c1169d013611381b504d60ac2013c0c1169e00f40108b9507ce2ce4277802680472db40af8b6102422ebc01181cb1729008e2298b2701c600940268ce718c6010c5c28b4f044a09a404c8023019a09fc4b4823f1742032c33386071b11008e04c80250bc2178c2ed8c610ba602c40e480f9004504865b68d67169e072c5ca8c6302422e120e5c0210395057e0af81cb98c62e12022c0451741057e5b68021172a359c20b8b4f175e048613480310a0e2c9c11280e500a6078c11f8ba1039e032e0af83e916d9009e0138ba080a33384013c5a3179d00860138b2700422ebc0288ba908a62f0c26b8415105e2f2c5e4826b0a56087c5b086470c261a2c299405180a2087c5b04051806a00845d78027164e019c10881c503d6) (q (ReplayFast.packedGroup 6 0x45c5b380990ac22ecc09b8bad07ee105c5ad809101c2272c5a3413787fa100409b41ff8efa2a043de41fd82e2065a0a5c5611349015e0a58056839b0a9443c4075998a2492036c39d0cda0bcc33c403180da16e401880dd03e206bc24b84ab0cda17ec35587950a82371c4de85850a7a04740fa81cd06760b4c15b831700ea25a468e41fb88d635320facde90f9501b60f880c50b7200c403681cc83e316e417e406d8062037403681e1892e12ac33685fb12fa1e520ecc5b9177907362be8c9517a106b622f8deb089a30e42394135873a0e9c23240a388da028a026c135009a11ca0aec3f903fe147a09fc4230ae104d622a8585047504be05b81d304f104b6239847a821302d4042409b86fa2aea042c13f0269013629e8b36806702d40264031806200cc04d808512ba275c24c84ab0cda117c0964085810a12242458929101e2c0c47682a50c6e24f44c4890e813700cc01883a90136275c3d98d0b18f2173438785850a7a04740628d1d08be0fdc5de808d0165026e3d980858096138433684a108be173a019c031006625741d481cc8067005c1c98031093200cc08484870912122c04d819d125202d4082837d065a2c0c00f85470c6e04fc29e85fb0d5625f42a080c50b0a0212084c03100660ea42dc857d17a2128408487971a1631e42e680c50b0a14f408e8d1d087616140cb824b184d042600b8109025b128424c85cf03c211ac21283f703b104662c2853d018a3472084c66d09c100ce3d98017075216e4019818912fa26f448680c5023a09640db8bbd1a1631e42c2853d1a3a0fdc21d801f020a03bc1b28c5080970e4c23584250136067405b8118806717ec33680b112a100c6018888900661e746f482ad054a221443289b110f100ce444839d0f3a138463c86790a7a18f45818de910f60a94156803310dd00c60258031021206b46f2834b0b721a3440241098096379401882c5069616e45d1832b063a201a025c0311bca06b42dc834b0095040e6f4893a809715f40974033986a2172018c15d002e055c0c68433021221fc08681071b3a16e45b780b5003e012c09f8b7301ce04b42f585e5020600c40198b8718c62eaa084c889160618ec31a8aa101622232036c95d1bc20e540d7813b0946005c0848c251b3a11ac05a801f00da2874685417b827e05ea09ac135003d07be2bb8dbb0b160c846cf41d9803e02d404d41cd8942125c00b8c25020e367423580b5003e04fc1fb81d908a906b608489d700b6052e028814b008a02040db415d802e01966f08365035e04ec068806501f63732097c93b092e04bc6dd815d124104be662868e80eb0e4c16d4063839a0a4a026c0b7003d000e09785ed000500a63ed8063009a00a447c8967053e24541d682a9118e0d2416a81ee8053018c026838b1a5e00a2026c7db12aa0aac47c82a5122a096415688c700c601d44a4813306820d540fc8c4101120134449407592ce25543ed82ad118e0a9448a82ab11f2018c0d9889300ea2154052c48d032501d64af80a5016224c433c837d00e9017e159832118a5009e1da82590726005c01381ad009a017c23a8c1a804f04c4082802683df0dc442a41e38596377a0e5c597039600820eec38b15bd005e1c9801683b316141ea41d5816a11ac032805f01dd06e612c85590abe1c6c13b84b903cd06d60da81b8839f0ebc16a41cb8b160c620e4c4690d4906fe08580b7165d010e2d48c6c8007010c00141b9808618ba0dac0430b8904861d6838b04b20c0461b406380c61f6c09081b4836f10244f741b592aa0a9448a8675055623e20c3c57d177105be6098de9127d048607589310afa258c22c812081d7304c014c0291291018e4b3889302de1f6c0c389550932205c0db88f900c60dec1c0837d036a2154498866d030a17ec07584831291018e031894918820ab446341b7855625520dac95d0951064e0c980e10f2d05be4b387db030e205c0da816e830f1f6c4498497122a1a4c2fd8186836b0eb412c889312be2f9c33680b083372a14336416f912605bc476894882df2aac0b741878cda311c4b1416f91f20aa446340cd809203320b0c9d7184a3674086846b016a017c009836501de01920afc3ab067a0b520adc3330039055654085f50cde311a08ac2b70672265a075c259076230a40fe869905ae080c02440298b2e00a2052c39303a219ac12c89c1185a04341a382e305ba0d9415c82bb09d207f40b081b8813b31ec1cb40438ed6125c021848d079e0f342ec83e2808702943b280eb013a1dac24b80430df2056c0aa40438792010c0788761022a1704520409d813a1dac24b874d0d9a1d6c245833302dd0276052876b013a1d943b0848902aa1be42ee874c813b1dac1db8497079e0f343b084891a5a16e4532408587ee3472021c4a307920f2c0ef83af165e02740d8808500862e9c2208ba482b712243b04155879e0f340c084991a590426212814502122f62075c6e902be1ba424b83cf079a061c05286e70dd21b4c6f28de90dc10296052815b0da605540758a050dc1056e052819b0346056a0cdc0a50dd2057e24486e481d7126c1e783cb01d502961e483cf0d821d6c3b5849509160294078819b0ec102963b5848b092a0f241e680a5095219bc318840d015a1c8c1c98198814b1dac245849507920f34052815e835b0ed402681ac822b) (ReplayFast.packedGroup 6 0x34bc00285dd092e03741a48099095601ac336879901961e1a059c3a9000a03742e68c791a161c3c08e8118811302ec04480930165022600280dd092e12ac044866d0d56033405085ad0f2a1c3c14387ba819b00c405d838b00cd02ee018838b01760d0c0e88c1518260d9c5da82770982156c50c40bb800a15f464a845f1771028663c8dc7074e1e2a044c5b70f7501ae0a9817705c1018e627820c808f12ac6f487950cda032c3d84005806200146cd80468097117c59040478062001404a804b1b2a011c5e6838b07860eac1d7839513762e5c1428063018a1e3c270870f0cda36f4438406396c603840718b511652195c0b681770259012e002803107160f0c1d583af072a0254023804b179a26ec5cb828500c603144e48b29043203fc387885a80c72d8c07180931651012e018800507160f0c1d78263076e02540238bcd00962d8c1078bcd136a2ca40728b51082e32f45d8806b0c222e5a025c20f050e038c5948249047a2f145cb84f7055e060a023c55700620e2c002804b0782012c00280310112011c20a8553012a0e2c0318304808f02240188005013214f456d82e1008d022602580051b2a00c202bc3ab0085012e00282fc808f0e540fb40078402012c0238378800b001c0028031061a015a002c031000e022402b800500fb0e2c6e58c370c6609641d6807d0942152c00d8c4b0e3a11540b8844a800b0e2c6e5863304b20eb42a680050371027e10180ba812f09641c5819280af00c40038089009e01a402b40898002227c03fc5310bbd01a661b825907160c0c09081c301be37ac20e801a80af001c0188c37075a0e2c2a5801b00ae039c146834c80af08dc2af866a80970afc10180cc80230db40778080800f00c4003805700220e2c146855f0ac2019c050804b00d60b82033c3af0bba37941a683bc80c700ec1a2837703ce017625d8c3c80af001c018838b0942015c04985dd1a5e02642af85610ab2017420f89cd08e61024031804b16fe00ec0f38085097612e44fa4063868a30945748d3680bb195c652827880af001c018838b03be158402582e112d202641d58d2f077a0c2468c8dea809703fc456817d10c900464e285dd0125001e018838b00960ef41d780070abe158403080a0800f00c41c5804b077a0d9c00381d10abe3042003c05700ba021c018838b00960ef41b38011000e12841d5836b06ca018c6808dcd003e06dc2048dc50112289a031c04b0afa19da02ec0310716012c1de836700ae004400383ab013e117c03384a100c6108c0d640578062012c00384a107160ef41ca812f0ab2103c68e858512ba342a008c1d3138d001e018838b00960ef41d78057000e0044034855f00fd015e018804b07160ef402e809709420214204812f1ab20d9c6e281b706d60da425080570926111c2ac8166825f15842ac82511a3e107a02ec3bd07560ebc53981110ac21564128805d1a3e01bc4e68a6e813f02340e9803704f2156c09b8537013d02ee2c88316813f313c6f54089887a10ec627808900ad025e2b08af8812337a448e404b809600c41a4845e80ff020404b407196be038c592404b809600c41a1834901210176667832302a1015e24980bb195a027a025c03107760d0c19e834912ba157c2b0812f0096161402b85b700fe200202bc4a10362051402b404b8942012c0c2838b089e112c0388cbf189e105c0468199141e093c138805c8327310c0e6827683132a4c13d41539766086c5c54151982e0542030c06b00c2094209bc1d3049903b66648b2081cf09644fc808f0076271a06bc48b102502666278dc91b62081410389b880ff118433685fb10f2126463f890880bb128402e804f06f101f623e82c306f1018e0a9847a80bb0b0c225844f07ee03b2026c2b301f20b42018c04d0f9e16e40268137071e00c402e82590a72152c53389f700c62eac2498a67135e2ef42ae8d6d129a07f45e2405d80ba013404c405d8b7204dc0d18433177a117c0ab81af027601f420d841716e62dbc5e68bb101ce0174280807e8133118433685fb11120624486404d8b7204dc0268a6914ce30a40c9406384b20e3c6a5827712de158c19181db00c5013609b81d90b7207c453389af094200c404c8d090926035c0f080c50f2a0e6c2e6811d0099035e0838157071e37946f081af0276035c03e805106ca0d9c5b98b6f03b606f407382411b9209d420b81f30cc62e5c5d881e90c2e00820c9c031013234240fa40998422065c2468193041219bc2fa8098842319d40cb82111bca0e04152848d042e0b2c17d4217872e2412108c197091a34c2104c48d09c1065e2508031135e334409b838f041209642a58211076230a400589b1052a30fc23f833b0612346c0cb421184220c94421421184b20e3c1568211042e07441a3866b0abe2e8a10bcde9104908461c7845f177a2e6c2af80b3069e090c13b4209854a20e20fec3fd176107360208cae812302445de4197882e115209bc57d0b722f4464a85b9006204dc2be8bd100ea299c534849319a2138433686ab039a152c5de845f1ada2fec2c281fd032e347418d80c502b21e5c41041cd99a2138433685fb0afa2f4403a8a6714d2124c25081cd137a25f45de811d018a01366b6804c826f16e42be813700ea2f4209bc03108c219e431e8de5073a171c41e828f1239026635a888e8123)))) (q (q (ReplayFast.packedGroup 6 0x18c357400381ee000a07dc43902360692079c597128e0082074c1810d5618b42a0858701d1038e19d80d881bf0e140ca857714f5036615b898481930be41a8807c817b108407940458946011204fc589102d01de1c284848037257400d8005009e015c4af401b813e006c002804f00ee25440278c13004901de0b7894e80370014496804f000a257c5c8866d0d5613944a18005009e257c05e888f172219c42f7832f12a2006c0af87d500ee230204fccd1013e001402780c900ae212a064c20b013f334400280c901b225445c8866d0d5613942f98943013e244206ccb910cde17d4427866912590326027800512bd030612f80e080af162411d4005809e0464064804f0052036400280570366030200dc01b02c903062458497095619b435584e50182234c15488ad02be2422060c48b0115015e245804f005202f424b84ab0cda1aac27280d9000a221433885ef071a015c0718337056e03bc06080a30b0a16bc29e8a430d0e15a202bc48b017a125c255866d0d5603ea002c0050366001406c804f005200941d782d50636122c24b8029095619c42f7866d0d56057c2f988ad00ee0cd400dc16301e2047407e4005809e00a42458497095619b435584e5017a037c4428259075a19b4355838d030a015c31f853d0036080c0248c4305ae09dc05a800481bf122c24b8029095619b435580bd01f5036602780290916125c25580bd0f2a06cc33686ab0241032606c804f004a032406c8c130366125c24584a70cda1aac09285f301bd049624b84a70cda1aac2f98838824317cc3dd40d9809e00a2064c04f0052122c24b84ab0cda1aac272866f0bea02f406c80c90f1a02ac0c7888281b3304c06c411f8b1e342a08cc5b9051103ee2f98878804b165c01240c9817a139440e40bd87520492045c5890b6d013e0348813009e01a404540b986fe0df446a408b8002022a058c30f072d022e05e87a30161013e018806912a100c6018895d1bca01a4045403180d2204c02784610cda01a400080310172223a027c06900023344027849711ea37744274069806206cc03440c1867a0302058c497073a056a034c0b100d21fba058c069000200c424583a90ff631e4685870f0a7a03143b982930b16201c0fc806b85521fca034c0b1000201ac034879511120aac436406980d200c403586710bde19b4355800109161e540648497075a038c19b82b701de03040fc80a31346051c0a78585003e0bd412f8abe81df2194154886c81c7125c43682a910fe2194197833d018204744e7888a81c30ec4650406b83e201a41c68031075a19b42fd86ab000226f42a08be7023a161412f806a81730eb45f3825f0d5615042c285fb137a04741c6806b81c61c4a034c0b1000219bc2fa806901c2122c06c8c13019101a6000849900d20e6c2458ca702b501a6035800100d101ae0008031075a19b45f3835f077a1aac2fd80b90516126463f80bf00d61f2c088823d012501ae6098aab0126044403540e7805e0012071c45f03f503864348333092e122c255866f0cf217d431e8869073a0ee40ac837f1035033624580c99bd22212050c48b18b1027e19b8a5480c70e9c2e14031806224444ae803100c605f44478de5011737a44a1406380621f52027c04f0efe125c255866f0bea088c3e840318002018c3dd84970062122c256866d11a637743558dbb121220e4154815f115901ae230866f0bea0382031c06b08be00c4250800101c60e345078de5019a1a94235806280d70004245806b02fa0a7c436406b88c219bc32c866d0d5617ec24580310ee616dc050858509fe14fc03587950d7a33ec4be8587023a015408f87d90192022c04f87c081c7000407184610cde17d424585b70b0a03bc0738dd7083103be0a6808b053e20cc06188da81cf122c072cde911c9038e230866f0bea000424587730b6e16146f487cb029a022c070c0e109221e12070c77705de1e92066cbbd1716156406640df90020bbc48040d98fde21fc1778820819b0a145db40bd86fe23d205dc10b01f501361c2804c807b10cc01e40b3800200a2051c3b1038d01f61cd81a680170e3c005404f80021eaa023c48d07020072018c07d0146011c4008879073600c402788d28147243403ec04700fa1e74065812880fb01f40238497095a19b414e80cb006221b203ec7b3092e12b433680cb00f9027e06c83db07b206d203ec889008f011c000807d012f1eec044c2ab11a501f6023800100fa01fe14e87ae80d31ecc4a8884500d223aa023c7b31bca011c6f487c2809f0dfc027407d9bca011a034c2cb0921013e199867c808b01140d840478002011c027806909160a7c6f4890280d3011c05e8936809f237468988e6808f00041ce82ab054a2344466858b0916342a01dcc1b06ce028c0dd4007849a094401d808c800b096400340018062011c00283ad04b20e2c000804f067e05041b98043013e012404b8768809f00c402380050002152c03e8cb6800b001401880dd008e00042a58675196e125c02780c500d212ac3368a8913c10006000807f06c1018e2508c4f00c611ea035c7950ee623b43e54047800a00c404485dd092e0e2c03583c101ba011a044c2fd00d715840188089071634bc00285dd092e037403583bd072a12ac33685fb0f2a06a463c80b31bd214f468f87a90f6101ae01880890716) (ReplayFast.packedGroup 6 0x125c1ce81ec806b207c5408886805b1f3c03487ca800b00140d9805b006a0ebc2ee8029094a28140d8811d005a251201ac0050fb200140d98913006a0a9447440358556254a002c005000606cc02d80550052177409d857d0b72019408580350082331a02aca05092e1224253866d0d5613942f98908800b001403780550bba06cc02d807b092e030c04e8ddd11d1027615588ee80f706cc02a85dd000a1edc3d6829d0f990156037800500aa00a45028371007a238a02ac1b300b601bc0bf80050f6e1f6c02a87ac80df00143c0883103660a7c41b400580de125c0aa800480df2814037807b0bba34e441f407b894a01bc0d98489092e01ec1d781b10956047433686ab0cbe00a427280a680f7122441f8029026a047a037c4a5184606cc02d839d0912125c1be83b7003a15ac18e877a80d31394607809a80c72a042fa866f1541015650287c700c6046a002c1b300b5000e162800300b601a424a80550f3a00142554055811601544c08cd080db031c4f240058cda1aac2f9800480ab0b140018069000a0e94092404787220d1c02a802f0c89000e0d98003008e21b4155879480ab0d1c1c882b70266030409e89a3003d011e00181b3011618cc444400380de351400185b908ae2ef2001c055000601bc03684890116011c1bf80b1128901b602a8003093212ac155808b00de011c1bf809d0f95000e037808b008e000c4c08d4502050156037807b091223da023c3b1013d000e0d9800310da000c668808b106618cc47583e507361264255801d0cda01b418d8a8511c9000e0d9800310420e1c0bf800319a206cc04586331112138411d8159073a19b43378585054e17d443284070146099444282ed0c59000e6688003093212ac33c863d0cda17ec0458633108a0dfc3cb84af054e031408e882901960e5c421400399a2022c31980470006254a023c499095619bc2fa8407070e19b42fd82c50116055c1cd8797008e12bc13280550d5636bc0744003811618cc24c84ab0cde17d433686ab0bf6055c3a483a91bd226f44be8daf0005027e0fc80f480f70454072406f80f601bc04f87ce80df01ec037808b01b203bc04f87b3020503be0868391056e0cec51c40d980f6036424c809f108a377447540d9836603ba03dc0f100f6037406c40f1855a0aac45040d981b20cc43d0407b876e03c2037c08b00de0cec1a2831b021e12640948c25090e12ac06c88bb0b722ca4090807b0f9d036606c8bf88253043c24c808b00de0cec1a2831b19a212ac33c863d1a0637a45eb410f811601bc1a280f183661e2206cc4990736007415688ca813f18cc045406f8366295406c808b0b722ca45d18c81013e05e408e80f1043a08d45cb806f178903c607f83a90b99027e24c808b01e2043c0868cd1095619bc33c85f50c7a027c11a8229178a351c5c3409f9176027c25882ab0f09036652a80d88183062c06040d9811603640d98cd10f1212640cd84aa824319b43558dbb11be24d415587c4813f226c44c828f1045022e00d808b009e027a083c04f020e04663ce8124813f035c3f783a9013e342a044c04f023202243f340eb94fe19ba037c06f18dd0336219802481970ce455240a798562102045c2c50366022c034809700b61fbc09c82eb1029022e034809700b611c43ce808a8143122c0924069814203ac05080a7012e122c02d806902fa304c0fa406980d235e406640a7809e025c053812119a2032a090cc25090e032e0be87d4814f016c44740a1814e025c02d81211126126406580a08243029c4af411980362042053c1190242025c05381288273032c33640a78916029a094c121012e0a943ea4121812e04643d9817d0f9d046602d80970242000408c412180b6222208cc29d10d9041e00d87ec814f0e940eb4097800a2402001c055000500ae16f8b90800b001402d802b10f212646bc89091b761acc31a8c47122500ae002805b0056025c486891507360494243848d184a20e204bc87310ee0e74092848910e900ae4868001012d000e1c38407014e0644015800280ff0b7c23c40059202016c0028879100223b448483ab056e0cdc4c78128800b00140008118800b001400d87f50edd016e02d807f020e048447e85dd026f28140e5412193da2432002c7fd000a242a083c05b0036200202dc05b016605140008a050049016e02d8145026e1774090802880b704dc0a2805b039e0d2408388b2826f051402d807f094a247c2458c231bd22462096c83d1bba236a083c29b05461e9202dc14500fe053402d85dd026d016e0a6848d074e016c000812c80b7125c0a6848d0272041c09d8de100b60d941ad8146829b27b44228161021a1a242348c23029a0094014414d872237840328365028f06f4150414580fe051400d880a827304e40144145803600c401480d7011504e66f385f282430e9c0908cd1172104de014848d011504be49680051009022624887f880ff022403f87ba811301fc04480b3073a16243c78d0a80ff01fc15287c0825b00a4092cb9102432b1c336407f82420a9403f816100361dca03fc2a500fd048615283990f0a049403f80b3092a011c18d8120824b1e143b982d90fb1048668480b30732342c2c2858f02721f2a08dc4e50f8d03f607e8b2d17c608845ed40fd81fa08541168b3081fb2fc41098b3c81ef1284042845480c7)) (q (ReplayFast.packedGroup 6 0x5a46d68d36802b003c0018da9005100460018029002e0414172834906ca04fc0bd8033188a34dc235846900920fd4225400f801e002c2be800300520dcc0df839300420814047802702ea05c40ce819908d602d4019801101ee01a416083f506ca01241e181890ab20b8400a4027801e002c0df808f0afa0dcc1028026804312840df82e506920d94034813f016a2cbc6228d3702d611ac63a8048801f002c0018029037e0084007401580020052007c00f06e615f404c806508d633b40ba8173004f025400085590296005645b88ab116200544614021800600a4005857d05ca0d2404380d506ca04fc04180590a4a057200bc017072606740cc810903f5006600087dc801700042be81130b722f42001c0030366000401080db00420064001800b008e038a00cc00100420e440018259004e00bc06d800b858a002c00c402b86420682012c3210b4900860008021004a246c2c68003036621f424e83a100560e34324811306361692015c001123621f4095849d0b1a248c49c80c8804b000401083731246000401087bf004a0aac46c40258062000a010c0cd06e600041378956803b000406740038002000c010801d00361ee2010c021000b000400240218006000406780010f7e01b443e401f8002259200dc00101b5006600087d68017002c00080db0f26048c3e4400b8002246c091887c80070004001800588662814079400384de000448b800300021f7444a80c70002259407d83731295000e4ab8001800a06cc000808b000a18cc0298019091a006c0018057007a2202001c0010006022c0028633135e002a00dc001011601fc0294019803e02144104001803604bc00c80530002008400c801b003e0014492807b0cea21fa010c38b1a5e009200dc01f19a2125c255866f0bea006c137801f19a2125c255866f0bea008400dc01b003e014c059808880430084027802480430084015801f19a2125c255866d0d56010c00d801f0c3a0142015c005061a0062010c01f19a2125c255866f0bea19b4355801b000a01bc03a87b50c3a00d2003c561000d007e00d802b011620140108497003e00ac403806301350086015880b0056007c0668029005a1fbc00283ad100e008462a87fa80430e8c01580b30b1e0104685401f80760084015801f05561fea010c03b0056007c002880b0ff60084014802d0fde2aac035402180560e342c4808b08c206ac33887ef0b96073c0af80210636160c3f9830b16f2169a021c1b3000900ae0158042805f0614086833b0c8a00bc0704043800a00640138053008600f44424043803200ee01880048057014c015848b0912264c49e801f0056001400c8c4101fe0ab41b987b3005700ac029403187260614069854b04b20ec40218c3f0406039c0248276803f1dcc0028019004e014c3ca83a901ba0492002c09700b6001424b85490076007c41c4005803e025c01880b3000a2002018c0310077006c00f809700762002018c01f012e10cc09b801f012e016c3f080bd0ffd007e00d8031003e025c02a805a8063025c0188019140a02cc2ee8024806300c4152880b003e0064059809700b609bc00c80b3012e016c42280bd12a500c600f8031074e013c04887da80630e9c03e8018803f025c00f802d00520e9c01d80410249007e04b801f054a00c2031c63b0c6a018a018c03b101500b62ee8030803f025c252802d075e283c0d889d901a21dcc098801f037e0062016c097005a02cc0028772805b025c02d802d140a1dca04bc097010a21e203ec07d0165025e0428097074e041a04bc08500320e9c08c80b28123006c0508770810b013c0d5802880fb3424092407b8f82029441e403b8076006203ac7e304da2022027c04f00020062037c1ff0f99018e06b84ac80a702cc00c40518fbe018c3f5403b80a2041405d803b001e00ca028c01700a60d941c9819903aa067201dc4a50216041405d8051007501a60428dcf003d01563f480631029002e19d800a808f0434023404181ae206200ec09711fd006e0ab801a8033006447b8019003a1224020837301c9010600188db00c620ca00cc003003a010402a8069125e12640c0806f06e60e0c4898019128901be1c183ad06e61ae44a240698082001444840558082001444880550932377442940558fb20106034801d00820e3424480030afa015424c817d094e19bc313806f070615dc1238373038a160c1678dcb121101be1b9809080ab000c00e8041000a21fc1b9805480d3007402084891bd20dcc3e5406587ee03da020c069091200740f18041093205f4253866d00de20e4032833f150901be001812c80d300140018785070e1e543e084890202126407584aa80cb214c0f7884280ab22440f7888480830014410401d803a23ac00e87b3000601043e78075015a11844a9866f08520f5c4a6404192a20076020801d00060154032848b073612640018ccb03d9019600188da80ab02e446a88ef09120192020c01d000a21ac24580030082219a00ec06900aa000c037801d09160dfc032401d89160e6c24c837f054e22cc03d8797003a031414e831b064a025c552891c80f704740a0807d064a2472037c005000621fc1bf832d00de22442be8577173e0d04058888480df0a9c432406980060014447837f12ba24b4032c39b093207b202ac2ab0052037402b404186fa) (q (ReplayFast.packedGroup 5 0x8c003400980160eb42a5801d003200c400d82d5069a008c00980090119003e00a80f900210016005800f000a000c017829f055201240108aab0055004e0278024801b02fc0098111162a105c00b856116a10016002800c802f2d1400b8b48804b15f459240178802005a00dc079002d0006008801b031a055c02780008023006c008401f983200fa007c7750007002c01e800300420e84007802500620d2400c858b093e16cc3598601003e1a4c024401f875a295416a801118e20052001c00f004a00c401e85dd00060ebc0ee8d9500520054619802f0b1a126c0bf801100ee13942cb83a30642095c35880490c5600b2007c01d00320094018802b007a0c9c00882b30066003c00a802701be007a019c02b055200ba016c17f056601dc17b825504ce07ac6ea8bc8802700cc009802c804b009401e8021003a0044093800c804f02ac023400d801a00a2012c8ed0079000608b857d00022daa009c013008602bc0124013815a02a4013400d8026000c00681f080270054009801d006a3794020805f007500ce05580ad1065004e00e80111bca00640068031002a0e1417d85f70c52007401e804f009900362ee800a80070064001800d0bba117a006c1cf001a0d0c222804f17710036001838d0036019a004c039006e2cba001c029000600cc6338691002600241c684a5038200340cc4013875e0e341de838d075e00cc009804500310026019802900060ebc1c6800917ba07240d84013833e004c23489d880670ebc69980290006050c0a48bed0052000c0a181490062014c597803319ae1164076833700a1014e0a48029000603440398050802706640cf8c69002500361d78a0f001a06c2022c0b5075e02dc02280290006006c028c459009e061a005c01d001500060008850809f000408940498002245a023c00112c1010e00087d2808300044a0403d8002252a01dc00112b500d6000892a8063000440c402f800223ea016c00111e500ae00088c8804f0004426402580021e0a010c0011129005e0008958802b000442b4011800224ca007c00b001e366c1b983931b960eb40df81b8801f0004007857d02262ee2007c001001e161400581bf000600a42ee801106e615f4089820700ba079c67c8015063605dc07e88630752127c2d2401580020dcc16a81e5072a218c45b88b1093e0092008c0030052002c0df82e5069236541b2801100d202d42af8d3680230004007800b02be2ac46ca8349000600a42ee8087022600442ac8561002a018414b4015882201c2008c0010f7e1e4c3e4849f0055003e00581bf000600a41c9857d001e005c0828011002a00cc0408c4503f6) (ReplayFast.packedGroup 2 0x19000a001c024800100320a8c01540018016000c0af80310032000400a40078032152c00380090046003c0068c350005003e00c8031001e005467489cb004e2d02004c0190062001c007801d002a006c0498b19003e009c58a4007801200c400580070032024c00d804a800f152c1df81f9067a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20060 : (runProg 6 (evenMask 217) (s20060,get4 s20060 0) p20060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h62 h63 h64 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4977 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z6196,Z979,Z979⟩,⟨Z1828,(R (R Z7781 u44 44) u64 64),Z1828,Z1828⟩,Z3465⟩,⟨⟨Z165,Z5247,Z165,Z165⟩,⟨(R u24 Z1149 24),Z6394,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 Z2325 109),Z3793⟩,⟨⟨Z478,(R (R Z5519 u62 62) u126 126),Z478,Z478⟩,⟨Z1389,(R Z6672 u64 64),Z1389,Z1389⟩,(R u49 Z2587 49),Z4258⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2997 u106 106) u126 126),(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5071 u62 62) u126 126),Z35,Z35⟩,⟨Z999,Z6258,Z999,Z999⟩,(R u45 Z2084 45),Z3547⟩,⟨⟨(R u65 Z232 65),(R (R Z5325 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),Z6494,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3860⟩,⟨⟨Z515,(R Z5601 u106 106),Z515,Z515⟩,⟨(R u60 Z1417 60),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2628,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z722,Z6030,Z722,Z722⟩,⟨(R u29 Z1565 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z3061 60),(R (R (R Z4797 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5131 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R (R Z6309 u16 16) u80 80),Z1025,Z1025⟩,Z2224,Z3632⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5388 u62 62) u102 102) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1299 93),(R Z6544 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2512 113),(R (R (R Z4043 u62 62) u72 72) u126 126)⟩,⟨⟨Z548,(R (R Z5675 u102 102) u112 112),Z548,Z548⟩,⟨Z1447,(R (R Z6902 u16 16) u80 80),Z1447,Z1447⟩,(R u63 Z2805 63),(R Z4476 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6082,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z7476 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3320,(R (R (R Z4836 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5197,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2297 45),Z3719⟩,⟨⟨(R u24 Z356 24),(R Z5445 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1356,Z6588,Z1356,Z1356⟩,(R u49 Z2532 49),Z4143⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R (R Z5809 u62 62) u102 102) u112 112) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 (R u104 Z2883 104) 120),(R (R (R Z4667 u62 62) u106 106) u126 126)⟩,⟨⟨Z930,Z6134,Z930,Z930⟩,⟨Z1737,(R (R Z7551 u44 44) u64 64),Z1737,Z1737⟩,Z3384,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5003 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z6210,Z985,Z985⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7829 u44 44) u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3491⟩,⟨⟨Z181,(R (R Z5266 u62 62) u126 126),Z181,Z181⟩,⟨Z1167,Z6414,Z1167,Z1167⟩,(R u45 Z2330 45),Z3810⟩,⟨⟨Z491,(R (R Z5530 u62 62) u126 126),Z491,Z491⟩,⟨Z1394,Z6692,Z1394,Z1394⟩,(R u49 Z2591 49),(R (R Z4308 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5994,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5086 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z6272,Z1003,Z1003⟩,(R Z2157 u44 44),Z3566⟩,⟨⟨Z261,Z5334,Z261,Z261⟩,⟨(R u24 Z1213 24),(R Z6508 u44 44),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3875⟩,⟨⟨Z524,(R (R Z5618 u102 102) u106 106),Z524,Z524⟩,⟨(R u60 Z1423 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2678 u100 100) u124 124),Z4374⟩,⟨⟨(R Z748 u16 16),(R (R Z6044 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7451 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5158 u102 102) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,(R (R Z6316 u16 16) u80 80),Z1035,Z1035⟩,Z2235,Z3642⟩,⟨⟨Z314,(R (R (R Z5410 u62 62) u112 112) u126 126),Z314,Z314⟩,⟨Z1321,Z6552,Z1321,Z1321⟩,(R u113 Z2517 113),Z4066⟩,⟨⟨Z555,(R (R Z5696 u62 62) u126 126),Z555,Z555⟩,⟨Z1456,(R (R Z6940 u16 16) u80 80),Z1456,Z1456⟩,(R u120 Z2820 120),(R (R Z4545 u62 62) u126 126)⟩,⟨⟨Z904,Z6094,Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3328,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2313 109),Z3737⟩,⟨⟨(R u1 Z420 1),(R Z5457 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R Z6630 u44 44),Z1360,Z1360⟩,(R u113 Z2553 113),(R Z4171 u112 112)⟩,⟨⟨Z594,Z5954,Z594,Z594⟩,⟨(R u93 Z1491 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2921 113),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨Z934,Z6146,Z934,Z934⟩,⟨(R (R Z1762 u100 100) u106 106),Z7582,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3422,(R (R Z4919 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5023 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z6220,(R u24 Z990 24),(R u24 Z990 24)⟩,(R u104 (R u103 Z2007 103) 104),Z3498⟩,⟨⟨(R Z191 u100 100),(R (R (R Z5296 u62 62) u106 106) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1196 u88 88),Z6428,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2338 45),Z3817⟩,⟨⟨Z502,(R (R (R Z5557 u62 62) u102 102) u126 126),Z502,Z502⟩,⟨Z1407,(R Z6708 u64 64),Z1407,Z1407⟩,(R u113 Z2605 113),Z4318⟩,⟨⟨(R Z694 u16 16),Z6008,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z3045,(R (R Z4775 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5095 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1007 24),Z6284,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R Z2162 u44 44),Z3595⟩,⟨⟨Z268,(R Z5347 u112 112),Z268,Z268⟩,⟨(R (R u24 Z1224 24) u56 56),Z6518,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3883⟩,⟨⟨Z539,(R (R Z5641 u62 62) u126 126),Z539,Z539⟩,⟨(R u60 Z1431 60),Z6815,(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2734,(R Z4388 u102 102)⟩,⟨⟨(R Z773 u80 80),Z6058,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5173 u106 106) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R (R Z6326 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2239,Z3649⟩,⟨⟨(R u103 Z341 103),(R Z5422 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1330,Z6564,Z1330,Z1330⟩,(R u49 Z2523 49),Z4122⟩,⟨⟨Z559,(R (R (R Z5723 u62 62) u102 102) u126 126),Z559,Z559⟩,⟨(R u29 Z1469 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 Z2868 120),(R Z4568 u100 100)⟩,⟨⟨Z920,Z6108,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3352,(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5223,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z6364,Z1127,Z1127⟩,(R u109 Z2317 109),Z3760⟩,⟨⟨Z459,(R Z5475 u102 102),Z459,Z459⟩,⟨Z1369,(R Z6644 u44 44),Z1369,Z1369⟩,(R u113 Z2557 113),Z4194⟩,⟨⟨Z601,Z5964,Z601,Z601⟩,⟨(R u93 Z1495 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2942,(R (R Z4742 u72 72) u102 102)⟩,⟨⟨Z958,Z6156,Z958,Z958⟩,⟨Z1789,Z7620,Z1789,Z1789⟩,Z3437,(R Z4942 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5049 u62 62) u112 112) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z995 24),Z6238,(R u24 Z995 24),(R u24 Z995 24)⟩,(R u104 (R u103 Z2012 103) 104),Z3505⟩,⟨⟨(R u1 Z195 1),Z5315,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z6436,Z1200,Z1200⟩,(R u45 Z2386 45),Z3824⟩,⟨⟨(R Z509 u106 106),Z5587,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1411,(R (R Z6749 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2615 113),(R Z4332 u100 100)⟩,⟨⟨(R Z718 u80 80),Z6016,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z3050 u124 124) u127 127),(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5113 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R (R Z6298 u16 16) u80 80),Z1018,Z1018⟩,(R Z2212 u44 44),Z3615⟩,⟨⟨(R Z294 u72 72),(R (R Z5361 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),(R Z6532 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2506 113),(R Z3992 u72 72)⟩,⟨⟨Z544,(R Z5658 u112 112),Z544,Z544⟩,⟨Z1441,(R Z6863 u44 44),Z1441,Z1441⟩,(R u120 Z2773 120),Z4422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5193,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3708⟩,⟨⟨(R u103 Z345 103),(R Z5438 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,Z6580,Z1349,Z1349⟩,(R u49 Z2528 49),Z4132⟩,⟨⟨Z567,(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7071 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u120 (R u104 Z2874 104) 120),(R (R (R Z4614 u62 62) u102 102) u126 126)⟩,⟨⟨Z924,Z6118,Z924,Z924⟩,⟨Z1729,Z7495,Z1729,Z1729⟩,Z3368,(R (R (R (R Z4887 u62 62) u72 72) u106 106) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5233 u62 62) u126 126),Z159,Z159⟩,⟨(R Z1144 u88 88),Z6378,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2321 109),Z3764⟩,⟨⟨Z471,(R (R Z5497 u62 62) u126 126),Z471,Z471⟩,⟨Z1383,Z6658,Z1383,Z1383⟩,(R u49 Z2577 49),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨(R Z612 u80 80),Z5974,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4754 u72 72)⟩,⟨⟨Z967,Z6182,Z967,Z967⟩,⟨Z1811,(R Z7734 u44 44),Z1811,Z1811⟩,Z3458,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4981 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,Z6198,Z980,Z980⟩,⟨Z1834,Z7794,Z1834,Z1834⟩,Z3467⟩,⟨⟨Z166,(R Z5251 u106 106),Z166,Z166⟩,⟨(R u24 Z1154 24),Z6408,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2326 109),Z3794⟩,⟨⟨Z480,Z5521,Z480,Z480⟩,⟨Z1390,Z6674,Z1390,Z1390⟩,(R u49 Z2588 49),Z4266⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5988,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5073,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1000 24),Z6260,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u109 Z2121 109),Z3550⟩,⟨⟨Z244,Z5328,Z244,Z244⟩,⟨(R u24 Z1207 24),Z6496,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨Z518,(R Z5603 u112 112),Z518,Z518⟩,⟨Z1419,(R (R Z6787 u16 16) u80 80),Z1419,Z1419⟩,(R Z2651 u56 56),(R (R Z4363 u62 62) u126 126)⟩,⟨⟨Z724,Z6034,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u60 Z3067 60),(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5136 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R Z6310 u16 16) u80 80),Z1029,Z1029⟩,Z2225,Z3633⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5398 u106 106) u112 112),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1304,Z6546,Z1304,Z1304⟩,(R u113 Z2513 113),(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨Z550,(R (R (R Z5678 u62 62) u102 102) u126 126),Z550,Z550⟩,⟨Z1450,(R (R Z6933 u16 16) u80 80),Z1450,Z1450⟩,(R (R Z2810 u39 39) u56 56),Z4492⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6084,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7477 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3323,(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5203 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z6344 u16 16) u80 80),Z1095,Z1095⟩,(R u45 Z2298 45),Z3722⟩,⟨⟨(R u24 Z359 24),(R Z5447 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1357,Z6592,Z1357,Z1357⟩,(R u113 Z2550 113),Z4146⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z5841 u62 62) u106 106) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 (R Z2888 u88 88) 120),(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨Z931,Z6136,Z931,Z931⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7554,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3385,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5010 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z6212,Z986,Z986⟩,⟨Z1943,Z7849,Z1943,Z1943⟩,Z3493⟩,⟨⟨(R Z188 u72 72),(R (R (R Z5275 u62 62) u100 100) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1186,Z6416,Z1186,Z1186⟩,(R u45 Z2331 45),Z3811⟩,⟨⟨Z496,(R Z5533 u102 102),Z496,Z496⟩,⟨Z1395,Z6696,Z1395,Z1395⟩,(R u113 Z2602 113),Z4314⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5996,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u63 (R u60 Z3006 60) 63),(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z6276,Z1004,Z1004⟩,(R Z2158 u44 44),Z3575⟩,⟨⟨Z262,(R Z5335 u112 112),Z262,Z262⟩,⟨(R u24 Z1215 24),Z6510,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3880⟩,⟨⟨Z531,(R (R Z5620 u102 102) u112 112),Z531,Z531⟩,⟨Z1425,(R Z6799 u44 44),Z1425,Z1425⟩,(R u49 Z2682 49),Z4376⟩,⟨⟨Z750,Z6046,Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5159 u102 102),Z88,Z88⟩,⟨(R Z1036 u88 88),(R (R (R Z6321 u16 16) u44 44) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2236,Z3644⟩,⟨⟨Z321,Z5418,Z321,Z321⟩,⟨Z1322,Z6554,Z1322,Z1322⟩,(R u113 Z2518 113),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z556,(R (R (R Z5700 u62 62) u112 112) u126 126),Z556,Z556⟩,⟨(R Z1462 u124 124),(R (R Z6941 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z906,(R Z6098 u64 64),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3333,(R (R (R Z4847 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5213 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z6350,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 Z2314 109),Z3756⟩,⟨⟨(R u65 Z434 65),(R (R Z5462 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z6632 u44 44),Z1363,Z1363⟩,(R u113 Z2554 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z595,Z5956,Z595,Z595⟩,⟨(R u93 Z1492 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2927 113),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩,⟨⟨Z936,Z6148,Z936,Z936⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7612 u44 44),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3424,(R Z4930 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5027 u62 62) u102 102) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z6226,Z992,Z992⟩,(R u104 (R u103 Z2008 103) 104),Z3500⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5301 u62 62) u126 126),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1197 u88 88),Z6430,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z3818⟩,⟨⟨Z506,(R (R (R Z5570 u62 62) u106 106) u126 126),Z506,Z506⟩,⟨Z1408,(R Z6712 u64 64),Z1408,Z1408⟩,(R u113 Z2612 113),Z4319⟩,⟨⟨(R Z695 u16 16),Z6010,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5100 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1008 24),Z6288,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2189,Z3596⟩,⟨⟨Z270,(R (R Z5350 u62 62) u126 126),Z270,Z270⟩,⟨(R u29 Z1255 29),Z6520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2497 49),Z3885⟩,⟨⟨Z541,(R (R (R Z5645 u62 62) u112 112) u126 126),Z541,Z541⟩,⟨(R u60 Z1432 60),(R Z6832 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2756 u56 56) u62 62),(R Z4394 u106 106)⟩,⟨⟨(R Z774 u80 80),Z6060,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4815 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2240,Z3651⟩,⟨⟨(R u103 Z342 103),(R (R Z5429 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1335,(R Z6568 u64 64),Z1335,Z1335⟩,(R u49 Z2524 49),Z4123⟩,⟨⟨Z560,(R (R (R Z5736 u62 62) u106 106) u126 126),Z560,Z560⟩,⟨(R u29 Z1471 29),Z6956,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 (R u104 Z2869 104) 120),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z921,(R (R Z6110 u16 16) u80 80),Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3353,(R (R (R Z4871 u72 72) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z6366,Z1140,Z1140⟩,(R u109 Z2318 109),Z3761⟩,⟨⟨Z460,(R (R Z5476 u102 102) u112 112),Z460,Z460⟩,⟨Z1370,(R Z6648 u44 44),Z1370,Z1370⟩,(R u113 Z2558 113),Z4198⟩,⟨⟨Z606,Z5968,Z606,Z606⟩,⟨(R u93 Z1496 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2946,(R (R (R Z4749 u62 62) u72 72) u126 126)⟩,⟨⟨Z959,Z6164,Z959,Z959⟩,⟨(R Z1791 u39 39),Z7630,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3451,(R (R Z4950 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),Z6252,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u104 (R u103 Z2013 103) 104),Z3506⟩,⟨⟨Z218,Z5316,Z218,Z218⟩,⟨(R u24 Z1202 24),Z6440,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u63 (R u45 Z2394 45) 63),Z3825⟩,⟨⟨(R Z511 u106 106),(R Z5593 u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1413,(R (R Z6779 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2616 113),(R Z4333 u102 102)⟩,⟨⟨(R Z719 u80 80),Z6020,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z3051 u127 127),(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5117 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R (R Z6300 u16 16) u80 80),Z1019,Z1019⟩,Z2217,Z3618⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5371 u62 62) u126 126),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),Z6534,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2508 113),(R Z3994 u72 72)⟩,⟨⟨Z545,(R (R Z5661 u62 62) u126 126),Z545,Z545⟩,⟨Z1442,(R (R Z6868 u44 44) u64 64),Z1442,Z1442⟩,(R (R Z2785 u102 102) u126 126),Z4426⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6074 u44 44),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1639,Z1639⟩,Z3317,(R (R (R Z4824 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5194,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R Z2292 u100 100) u106 106) u124 124),Z3710⟩,⟨⟨(R u103 Z346 103),(R (R Z5441 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z6582,Z1353,Z1353⟩,(R u49 Z2529 49),Z4134⟩,⟨⟨Z568,(R (R (R Z5797 u102 102) u106 106) u112 112),Z568,Z568⟩,⟨(R u93 Z1484 93),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 Z2877 120),(R (R (R Z4615 u62 62) u102 102) u126 126)⟩,⟨⟨Z926,Z6120,Z926,Z926⟩,⟨Z1730,Z7498,Z1730,Z1730⟩,Z3373,(R (R (R Z4892 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z160,Z5235,Z160,Z160⟩,⟨(R Z1145 u88 88),Z6382,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2322 109),Z3765⟩,⟨⟨Z472,(R (R (R Z5501 u62 62) u112 112) u126 126),Z472,Z472⟩,⟨Z1384,Z6660,Z1384,Z1384⟩,(R u49 Z2578 49),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R Z616 u80 80),Z5976,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R (R Z7400 u16 16) u80 80),Z1500,Z1500⟩,(R (R Z2994 u124 124) u126 126),(R Z4756 u72 72)⟩,⟨⟨Z968,Z6184,Z968,Z968⟩,⟨(R Z1815 u100 100),(R Z7748 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3460,(R (R Z4964 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4989 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,(R Z6206 u44 44),Z983,Z983⟩,⟨(R u45 Z1879 45),(R (R Z7822 u44 44) u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3488⟩,⟨⟨Z167,(R (R Z5256 u62 62) u126 126),Z167,Z167⟩,⟨(R u24 Z1155 24),Z6410,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2328 109),Z3799⟩,⟨⟨Z486,(R Z5523 u102 102),Z486,Z486⟩,⟨Z1391,Z6676,Z1391,Z1391⟩,(R u49 Z2589 49),(R Z4276 u100 100)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5990,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2999,(R (R (R Z4766 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1001 24),(R Z6268 u44 44),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u109 Z2122 109),Z3555⟩,⟨⟨Z247,Z5329,Z247,Z247⟩,⟨(R u24 Z1209 24),Z6498,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3866⟩,⟨⟨Z519,(R (R Z5606 u62 62) u126 126),Z519,Z519⟩,⟨(R u60 Z1420 60),(R (R Z6790 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u120 Z2661 120),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R Z745 u16 16),Z6038,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5146 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z6312 u16 16) u80 80),Z1030,Z1030⟩,Z2230,Z3635⟩,⟨⟨Z300,(R (R (R Z5401 u62 62) u106 106) u126 126),Z300,Z300⟩,⟨Z1307,Z6548,Z1307,Z1307⟩,(R u113 Z2514 113),Z4058⟩,⟨⟨Z551,(R (R (R Z5691 u62 62) u106 106) u126 126),Z551,Z551⟩,⟨Z1451,(R (R Z6937 u16 16) u80 80),Z1451,Z1451⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z883,Z6086,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z3325,(R (R Z4839 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5206 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u45 Z2306 45),Z3733⟩,⟨⟨(R u24 Z365 24),(R (R Z5452 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1358,Z6596,Z1358,Z1358⟩,(R u113 Z2551 113),(R Z4163 u106 106)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R (R Z5845 u62 62) u106 106) u112 112) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z7157 u44 44) u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2893,(R (R Z4687 u62 62) u126 126)⟩,⟨⟨Z932,(R Z6142 u44 44),Z932,Z932⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7564,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3413,(R Z4911 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5014 u100 100) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z6216,Z988,Z988⟩,(R Z1946 u40 40),Z3495⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5278 u102 102) u106 106),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1193,(R Z6424 u44 44),Z1193,Z1193⟩,(R u45 Z2333 45),Z3813⟩,⟨⟨Z497,(R (R Z5540 u62 62) u126 126),Z497,Z497⟩,⟨Z1396,(R Z6700 u64 64),Z1396,Z1396⟩,(R u113 Z2603 113),Z4315⟩,⟨⟨Z671,(R Z6004 u44 44),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u60 Z3009 60),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z6278,Z1005,Z1005⟩,(R Z2159 u44 44),Z3589⟩,⟨⟨Z263,(R (R Z5338 u62 62) u126 126),Z263,Z263⟩,⟨(R u24 Z1218 24),Z6512,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3881⟩,⟨⟨Z534,(R (R (R Z5623 u62 62) u102 102) u126 126),Z534,Z534⟩,⟨(R u60 Z1426 60),Z6803,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2708 113),Z4378⟩,⟨⟨(R Z771 u80 80),Z6048,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u63 Z3229 63),(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5160 u102 102) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2237,Z3645⟩,⟨⟨(R Z323 u39 39),Z5419,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,Z6556,Z1327,Z1327⟩,(R u113 Z2519 113),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z557,(R (R (R Z5715 u62 62) u100 100) u126 126),Z557,Z557⟩,⟨(R Z1463 u124 124),(R (R Z6943 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u103 Z2832 103),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z907,Z6102,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3339,(R (R Z4852 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5220 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),Z6358,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u109 Z2315 109),Z3758⟩,⟨⟨(R u65 Z446 65),(R (R Z5464 u100 100) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z6636 u44 44),Z1364,Z1364⟩,(R u113 Z2555 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z599,Z5960,Z599,Z599⟩,⟨(R u93 Z1493 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2933 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z941,Z6150,Z941,Z941⟩,⟨Z1765,(R Z7616 u44 44),Z1765,Z1765⟩,Z3427,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5040 u62 62) u106 106) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z6232 u64 64),Z993,Z993⟩,(R u104 (R u103 Z2009 103) 104),Z3501⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z5305 u62 62) u112 112) u126 126),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1198 u88 88),Z6432,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2383 45),Z3821⟩,⟨⟨(R Z507 u106 106),(R (R Z5575 u62 62) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1409,(R (R Z6716 u16 16) u80 80),Z1409,Z1409⟩,(R u113 Z2613 113),Z4322⟩,⟨⟨Z696,Z6012,Z696,Z696⟩,⟨Z1553,(R (R Z7421 u16 16) u80 80),Z1553,Z1553⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z4782 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R (R Z6294 u16 16) u80 80),Z1009,Z1009⟩,Z2209,Z3613⟩,⟨⟨Z281,(R Z5353 u100 100),Z281,Z281⟩,⟨Z1278,Z6524,Z1278,Z1278⟩,(R u49 Z2498 49),Z3886⟩,⟨⟨Z542,(R Z5653 u100 100),Z542,Z542⟩,⟨(R u60 Z1433 60),(R Z6841 u44 44),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R Z2757 u56 56),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z776,Z6062,Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5181 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z6330 u16 16) u80 80),Z1042,Z1042⟩,Z2241,Z3672⟩,⟨⟨Z343,(R Z5434 u102 102),Z343,Z343⟩,⟨Z1347,(R Z6576 u44 44),Z1347,Z1347⟩,(R u49 Z2525 49),Z4126⟩,⟨⟨Z562,(R (R Z5741 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 Z2871 120),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z922,(R (R Z6112 u16 16) u80 80),Z922,Z922⟩,⟨Z1712,Z7490,Z1712,Z1712⟩,Z3357,(R (R (R (R Z4874 u62 62) u72 72) u102 102) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5228 u106 106),Z141,Z141⟩,⟨(R Z1142 u88 88),Z6368,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2319 109),Z3762⟩,⟨⟨Z465,(R (R (R Z5479 u62 62) u102 102) u126 126),Z465,Z465⟩,⟨Z1380,Z6654,Z1380,Z1380⟩,Z2575,(R Z4226 u106 106)⟩,⟨⟨Z607,(R (R Z5970 u16 16) u80 80),Z607,Z607⟩,⟨(R u93 Z1497 93),Z7318,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u60 Z2949 60),(R Z4751 u72 72)⟩,⟨⟨Z960,Z6170,Z960,Z960⟩,⟨(R u103 Z1808 103),(R Z7712 u44 44),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3452,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5061,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z6254,Z997,Z997⟩,(R u103 Z2022 103),Z3545⟩,⟨⟨(R u65 Z221 65),(R Z5317 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),Z6444,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2395 45),Z3830⟩,⟨⟨Z512,(R (R Z5596 u62 62) u126 126),Z512,Z512⟩,⟨Z1414,(R (R Z6780 u16 16) u80 80),Z1414,Z1414⟩,(R u113 Z2617 113),(R Z4334 u102 102)⟩,⟨⟨(R Z720 u80 80),Z6024,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7439 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u60 Z3054 60),(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5125 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z6306 u16 16) u80 80),Z1023,Z1023⟩,Z2220,Z3619⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5376 u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1292 93),Z6536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2509 113),(R (R (R Z4041 u62 62) u72 72) u126 126)⟩,⟨⟨Z546,(R (R Z5673 u102 102) u106 106),Z546,Z546⟩,⟨Z1444,Z6871,Z1444,Z1444⟩,Z2787,(R (R Z4462 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6078,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3318,(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5195,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3715⟩,⟨⟨(R Z347 u72 72),Z5443,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,Z6584,Z1354,Z1354⟩,(R u49 Z2530 49),Z4136⟩,⟨⟨Z573,(R (R (R (R Z5800 u62 62) u102 102) u106 106) u126 126),Z573,Z573⟩,⟨(R u93 Z1485 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u120 (R u104 Z2878 104) 120),(R (R (R Z4616 u62 62) u102 102) u126 126)⟩,⟨⟨Z927,Z6128,Z927,Z927⟩,⟨Z1735,Z7516,Z1735,Z1735⟩,Z3375,(R (R (R (R Z4896 u62 62) u72 72) u112 112) u126 126)⟩⟩,⟨⟨⟨Z162,(R Z5242 u112 112),Z162,Z162⟩,⟨(R Z1147 u88 88),Z6384,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2323 109),Z3773⟩,⟨⟨Z475,Z5510,Z475,Z475⟩,⟨Z1385,Z6664,Z1385,Z1385⟩,(R u49 Z2579 49),Z4254⟩,⟨⟨(R Z617 u80 80),Z5978,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4757 u72 72)⟩,⟨⟨Z969,Z6190,Z969,Z969⟩,⟨Z1821,(R (R Z7753 u44 44) u64 64),Z1821,Z1821⟩,Z3462,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5000 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R Z6208 u44 44),Z984,Z984⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7826 u44 44) u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3489⟩,⟨⟨Z175,(R Z5261 u106 106),Z175,Z175⟩,⟨(R u24 Z1158 24),Z6412,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2329,Z3800⟩,⟨⟨Z488,Z5526,Z488,Z488⟩,⟨Z1393,Z6680,Z1393,Z1393⟩,(R u49 Z2590 49),(R (R Z4306 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5992,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5078 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1002 24),Z6270,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2156,Z3564⟩,⟨⟨Z255,(R Z5330 u100 100),Z255,Z255⟩,⟨(R u24 Z1212 24),Z6500,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3868⟩,⟨⟨Z522,(R (R Z5610 u100 100) u106 106),Z522,Z522⟩,⟨(R u60 Z1422 60),(R (R Z6791 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u120 Z2667 120),Z4370⟩,⟨⟨(R Z747 u16 16),(R (R Z6042 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5150 u100 100) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z6314 u16 16) u80 80),Z1031,Z1031⟩,Z2231,Z3639⟩,⟨⟨Z308,(R (R Z5406 u62 62) u126 126),Z308,Z308⟩,⟨Z1309,Z6550,Z1309,Z1309⟩,(R u113 Z2516 113),Z4062⟩,⟨⟨Z554,(R Z5693 u112 112),Z554,Z554⟩,⟨Z1453,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1453,Z1453⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z894,Z6090,Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7480 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z3327,(R (R Z4842 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5209,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R (R u45 Z2312 45) u61 61),Z3735⟩,⟨⟨(R u1 Z408 1),(R Z5455 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R Z6600 u64 64),Z1359,Z1359⟩,(R u113 Z2552 113),Z4167⟩,⟨⟨Z593,(R (R (R Z5855 u62 62) u112 112) u126 126),Z593,Z593⟩,⟨(R u93 Z1490 93),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2895 49),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨Z933,(R Z6144 u44 44),Z933,Z933⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7581 u44 44),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3417,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5022 u102 102) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z6218,Z989,Z989⟩,(R u104 (R u103 Z2004 103) 104),Z3496⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z5283 u62 62) u102 102) u126 126),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1195 u88 88),Z6426,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2336 45),Z3816⟩,⟨⟨Z499,(R (R Z5552 u102 102) u106 106),Z499,Z499⟩,⟨Z1406,Z6704,Z1406,Z1406⟩,(R u113 Z2604 113),Z4316⟩,⟨⟨(R Z693 u16 16),Z6006,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u63 Z3018 63),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5093 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),Z6280,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z2160 u44 44),Z3591⟩,⟨⟨Z267,(R Z5342 u100 100),Z267,Z267⟩,⟨(R (R u24 Z1223 24) u56 56),Z6516,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3882⟩,⟨⟨Z536,(R (R (R Z5636 u62 62) u106 106) u126 126),Z536,Z536⟩,⟨(R u60 Z1429 60),(R Z6811 u44 44),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2731,(R Z4384 u100 100)⟩,⟨⟨(R Z772 u80 80),Z6050,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4811 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5163 u62 62) u102 102) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2238,Z3647⟩,⟨⟨Z340,Z5420,Z340,Z340⟩,⟨Z1329,Z6560,Z1329,Z1329⟩,(R u113 Z2521 113),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z558,(R Z5719 u102 102),Z558,Z558⟩,⟨(R Z1464 u124 124),(R (R Z6944 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u120 Z2867 120),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z908,Z6106,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7486 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3351,(R (R (R Z4857 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5222,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z6362,Z1114,Z1114⟩,(R u109 Z2316 109),Z3759⟩,⟨⟨Z455,(R (R Z5474 u102 102) u106 106),Z455,Z455⟩,⟨Z1368,(R Z6640 u44 44),Z1368,Z1368⟩,(R u113 Z2556 113),Z4190⟩,⟨⟨Z600,Z5962,Z600,Z600⟩,⟨(R u93 Z1494 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2939 113),(R Z4737 u72 72)⟩,⟨⟨Z957,Z6154,Z957,Z957⟩,⟨(R Z1788 u39 39),(R (R Z7617 u44 44) u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3434,(R (R Z4935 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5045 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z994 24),(R (R Z6236 u16 16) u80 80),(R u24 Z994 24),(R u24 Z994 24)⟩,(R u104 (R u103 Z2010 103) 104),Z3503⟩,⟨⟨Z194,Z5313,Z194,Z194⟩,⟨(R Z1199 u88 88),Z6434,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3823⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5579 u62 62) u112 112) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1410,(R (R Z6733 u16 16) u80 80),Z1410,Z1410⟩,(R u113 Z2614 113),Z4326⟩,⟨⟨Z714,Z6014,Z714,Z714⟩,⟨(R u29 Z1554 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z3048 u124 124) u127 127),(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5108 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,(R (R Z6296 u16 16) u80 80),Z1017,Z1017⟩,(R Z2210 u44 44),Z3614⟩,⟨⟨Z290,(R Z5358 u112 112),Z290,Z290⟩,⟨(R u93 Z1281 93),Z6528,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2505 49),(R Z3990 u72 72)⟩,⟨⟨Z543,(R Z5654 u102 102),Z543,Z543⟩,⟨Z1440,(R Z6849 u44 44),Z1440,Z1440⟩,(R u120 Z2764 120),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6064,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R (R Z7470 u16 16) u44 44) u80 80),Z1606,Z1606⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5185 u62 62) u112 112) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3675⟩,⟨⟨(R u103 Z344 103),(R Z5436 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z6578,Z1348,Z1348⟩,(R u49 Z2526 49),Z4130⟩,⟨⟨Z565,(R (R (R Z5745 u62 62) u112 112) u126 126),Z565,Z565⟩,⟨(R u29 Z1475 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u120 (R u104 Z2872 104) 120),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z923,Z6114,Z923,Z923⟩,⟨Z1723,(R Z7494 u44 44),Z1723,Z1723⟩,Z3359,(R (R (R Z4884 u72 72) u106 106) u112 112)⟩⟩,⟨⟨⟨Z158,Z5229,Z158,Z158⟩,⟨(R Z1143 u88 88),(R Z6376 u44 44),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2320 109),Z3763⟩,⟨⟨Z466,(R (R (R Z5492 u62 62) u106 106) u126 126),Z466,Z466⟩,⟨Z1382,Z6656,Z1382,Z1382⟩,(R u49 Z2576 49),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z611,(R (R Z5972 u16 16) u80 80),Z611,Z611⟩,⟨(R u93 Z1498 93),Z7330,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u60 Z2962 60),(R Z4753 u72 72)⟩,⟨⟨Z962,Z6178,Z962,Z962⟩,⟨(R u103 Z1809 103),(R Z7731 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3454,(R Z4957 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z6256,Z998,Z998⟩,(R u103 Z2029 103),Z3546⟩,⟨⟨(R u65 Z227 65),(R Z5318 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1204 24),(R Z6448 u64 64),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u63 (R u45 Z2398 45) 63),Z3854⟩,⟨⟨Z513,(R Z5599 u102 102),Z513,Z513⟩,⟨Z1416,(R (R Z6782 u16 16) u80 80),Z1416,Z1416⟩,Z2626,(R Z4336 u102 102)⟩,⟨⟨(R Z721 u80 80),(R Z6028 u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z3056 60),(R (R Z4789 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5127,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1024,(R (R Z6308 u16 16) u80 80),Z1024,Z1024⟩,Z2223,Z3620⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z5380 u62 62) u100 100) u126 126),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1293 93),(R Z6542 u44 44),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2510 113),(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨Z547,(R Z5674 u102 102),Z547,Z547⟩,⟨Z1445,(R (R Z6886 u16 16) u80 80),Z1445,Z1445⟩,(R u63 Z2802 63),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6080,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z7475 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3319,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5196,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3716⟩,⟨⟨Z354,(R Z5444 u100 100),Z354,Z354⟩,⟨Z1355,Z6586,Z1355,Z1355⟩,(R u49 Z2531 49),Z4138⟩,⟨⟨Z579,(R (R (R Z5805 u62 62) u102 102) u126 126),Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 (R u104 Z2880 104) 120),(R (R (R Z4666 u62 62) u106 106) u126 126)⟩,⟨⟨Z929,Z6130,Z929,Z929⟩,⟨Z1736,(R Z7546 u44 44),Z1736,Z1736⟩,Z3382,Z4904⟩⟩,⟨⟨⟨Z164,(R (R Z5245 u62 62) u126 126),Z164,Z164⟩,⟨Z1148,Z6386,Z1148,Z1148⟩,(R u109 Z2324 109),Z3774⟩,⟨⟨Z476,(R Z5516 u112 112),Z476,Z476⟩,⟨Z1388,Z6668,Z1388,Z1388⟩,(R u49 Z2586 49),Z4256⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5980,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4759 u72 72) u102 102)⟩,⟨⟨Z972,Z6194,Z972,Z972⟩,⟨Z1822,(R Z7776 u44 44),Z1822,Z1822⟩,Z3463,(R Z4972 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20060 ok20060)
