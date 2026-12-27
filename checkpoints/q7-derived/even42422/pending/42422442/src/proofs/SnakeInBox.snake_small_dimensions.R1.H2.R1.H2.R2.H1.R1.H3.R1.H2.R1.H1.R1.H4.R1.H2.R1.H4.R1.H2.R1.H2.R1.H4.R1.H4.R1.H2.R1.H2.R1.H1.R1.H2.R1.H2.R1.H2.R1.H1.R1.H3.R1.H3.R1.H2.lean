import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900818886352986164) (lf 57349) (lf 57349)) (node (lf 319523) (lf 112161864384588) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 16510484598) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2023543)) (node (node (lf 9740205143286557491204) (lf 12214992950) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93089501971846011145191444) (lf 85221547401228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8191327264458147414166) (lf 3375385)) (node (node (lf 79724190736521) (lf 7527082313574408159256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466523) (lf 16375570548) (lf 1466523) (lf 1466523)) (lf 15101321375) (lf 3473751)) (node (node (lf 118208171548823) (lf 109961766567966) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259970569) (lf 14496628744) (lf 57729259970569) (lf 57729259970569)) (lf 7449927751) (lf 963877532842246168))) (node (node (node (lf 1204363) (lf 954873077803057219) (lf 1204363) (lf 1204363)) (node (lf 1324087979878400006) (lf 954873083708735560) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 16309215443) (lf 17181884534) (lf 16309215443) (lf 16309215443)) (lf 206715971502136)) (node (node (lf 900803498022609028) (lf 819754097892048948) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1499191) (lf 747682759690207244) (lf 1499191) (lf 1499191)) (lf 1008925627905638552) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 7379409283991684235292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1044926383417786406) (lf 12819292335) (lf 12819292335)) (lf 141302345474257) (lf 3162467)) (node (node (lf 13745439023113) (lf 954858789118050334) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502109321) (lf 1062968268442927112) (lf 119310502109321) (lf 119310502109321)) (lf 860233) (lf 963856087936163868))) (node (node (node (lf 10000343173) (lf 711652313672171544) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 954875282866208844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237781) (lf 140751448604740) (lf 121510599237781) (lf 121510599237781)) (lf 17248936127)) (node (node (lf 112710479093899) (lf 7379400274593406222360) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 118757658837006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 3473729)) (node (node (lf 117110136283283) (lf 918828892453175324) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412161093) (lf 1071964473856475204) (lf 46734412161093) (lf 46734412161093)) (lf 1876163) (lf 107212585435160)) (node (node (lf 972861642219094152) (lf 8265060166213724373022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1679437) (lf 127553416003606) (lf 1679437) (lf 1679437)) (lf 130307900154029) (lf 1008893184392585246))) (node (node (node (lf 4764852231) (lf 900805697045331996) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1008905279020580916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 127557846040680) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3547567)) (node (node (lf 43432789794823) (lf 123155503644696) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416614552) (lf 140747891458070) (lf 12416614552) (lf 12416614552)) (lf 1843421) (lf 3539273)) (node (node (lf 1237015) (lf 7896017197248293535772) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 17181638779) (lf 56630687948871) (lf 56630687948871)) (lf 7852564549) (lf 878288798956634136)) (node (node (lf 846763051944411276) (lf 1425486) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130306155323533) (lf 108864805060676) (lf 130306155323533) (lf 130306155323533)) (lf 16443662515) (lf 98967589650467)))) (node (node (node (node (lf 548875) (lf 963869282075697204) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 819754099771097140) (lf 1466531) (lf 1466531)) (node (lf 123709085524113) (lf 15973679214) (lf 123709085524113) (lf 123709085524113)) (lf 16577880247)) (node (node (lf 1188989885655097348) (lf 15033565280) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 99517816152213) (lf 10402988040) (lf 99517816152213) (lf 99517816152213)) (lf 9076798001593970114710) (lf 3440925)) (node (node (lf 79724123619464) (lf 7896026202248525037592) (lf 79724123619464) (lf 79724123619464)) (node (lf 499765) (lf 2097179) (lf 499765) (lf 499765)) (lf 1843297) (lf 3391835)) (node (node (lf 100615985488019) (lf 95669055635486) (lf 100615985488019) (lf 100615985488019)) (node (lf 119310502125765) (lf 7231952413996934955016) (lf 119310502125765) (lf 119310502125765)) (lf 6912794663) (lf 10469531676))) (node (node (node (lf 1089541) (lf 112155421147203) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 117659287601230) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 8560172056890246201400) (lf 64327135043605) (lf 64327135043605)) (lf 17248985309)) (node (node (lf 11476787339) (lf 918834389206007862) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 118757658820620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 778333) (lf 3326247)) (node (node (lf 29139004497941) (lf 7895918118056491204636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 140748629696550) (lf 1564847) (lf 1564847)) (lf 1153045214564942040) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 7527082316872943042590) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 128107132035209) (lf 135249326424076) (lf 128107132035209) (lf 128107132035209)) (lf 128108541542600) (lf 13087522846))) (node (node (node (lf 11074117765) (lf 810731505474502680) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 117659421818958) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206597) (lf 1153049061109858372) (lf 134705007206597) (lf 134705007206597)) (lf 135255903944894)) (node (node (lf 95118293082253) (lf 6641539518842936737816) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 140747891392526) (lf 3825655861) (lf 3825655861)) (lf 1728667) (lf 3178821)) (node (node (lf 99516071190661) (lf 810743600907714588) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115941660810297348) (lf 114362498113606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892547) (lf 107212988088350)) (node (node (lf 1269787) (lf 1425580) (lf 1269787) (lf 1269787)) (node (lf 12249052438445024641036) (lf 14496858148) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1067481769849749676) (lf 1425571))) (node (node (node (lf 10134560903) (lf 963856091828633628) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 7896125297933001785398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 1062977069904658536) (lf 135804250415315) (lf 135804250415315)) (lf 3260681)) (node (node (lf 96216999387275) (lf 900814493675225112) (lf 96216999387275) (lf 96216999387275)) (node (lf 516147) (lf 12349300792) (lf 516147) (lf 516147)) (lf 14832803997) (lf 3359055)) (node (node (lf 47830836387863) (lf 8264961085922410414108) (lf 47830836387863) (lf 47830836387863)) (node (lf 127008023060679) (lf 1099009161364930670) (lf 127008023060679) (lf 127008023060679)) (lf 16443580645) (lf 810731500307120152)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854109071898132676) (lf 135253084520516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108019665060905138) (lf 100067101401142)))) (node (node (node (node (lf 1138821) (lf 100060793167926) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 954862088592457780) (lf 99517413499013) (lf 99517413499013)) (node (lf 123159329734800) (lf 129757942218856) (lf 123159329734800) (lf 123159329734800)) (lf 1112522164304265398)) (node (node (lf 84122371432581) (lf 109962706681928) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702591025301) (lf 118757658787848) (lf 134702591025301) (lf 134702591025301)) (lf 123709622509769) (lf 3440927)) (node (node (lf 114358941221000) (lf 7896125281440327368728) (lf 114358941221000) (lf 114358941221000)) (node (lf 12685058205) (lf 891802896575283236) (lf 12685058205) (lf 12685058205)) (lf 193520556818524) (lf 3318163)) (node (node (lf 118209782210711) (lf 918828892587393054) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107132035271) (lf 972885280778911752) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831) (lf 810733699330375708))) (node (node (node (lf 4630585349) (lf 116553870327875) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963869287981432884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544308434414017740820) (lf 1044953873154637880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140753864851676)) (node (node (lf 1155085) (lf 112159850348620) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 140747891376140) (lf 135802102669479) (lf 135802102669479)) (lf 1007711) (lf 3359031)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (node (lf 581699) (lf 1107986673805738040) (lf 581699) (lf 581699)) (lf 843877) (lf 3309943)) (node (node (lf 101715094462601) (lf 7379517371482252951582) (lf 101715094462601) (lf 101715094462601)) (node (lf 8560262138234951729288) (lf 82473304375316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 878301993499017246))) (node (node (node (lf 13221798021) (lf 954846693550620696) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1008923975952891990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 1044953874094161990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 112710479093893) (lf 7895918115857467949080) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825639449) (lf 1071941933398343700) (lf 3825639449) (lf 3825639449)) (lf 6510321749) (lf 3342661)) (node (node (lf 117108525670533) (lf 95667981238300) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182341) (lf 1098987171132375110) (lf 125908377182341) (lf 125908377182341)) (lf 1990851) (lf 112159850332227)) (node (node (lf 1302683) (lf 13691617356) (lf 1302683) (lf 1302683)) (node (lf 114912724082829) (lf 107764488110136) (lf 114912724082829) (lf 114912724082829)) (lf 131407344877742) (lf 12214362166))) (node (node (node (lf 11208351879) (lf 810734804009386014) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 140753059381352) (lf 135804250415303) (lf 135804250415303)) (lf 3244301)) (node (node (lf 96217938911371) (lf 963864888458526744) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564861) (lf 13288562758) (lf 1564861) (lf 1564861)) (lf 6510338135) (lf 3391829)) (node (node (lf 47830836371463) (lf 7822338307344378200092) (lf 47830836371463) (lf 47830836371463)) (node (lf 963880284776317062) (lf 140753864188020) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906676933) (lf 900803493190197272)) (node (node (lf 10551960982613777399822) (lf 116560447045686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854107422429315212) (lf 127556637229126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662549) (lf 116559775957059)))) (node (node (node (node (lf 1138823) (lf 1008906378532118582) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 100067101491254) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7718232147) (lf 135255768875116) (lf 7718232147) (lf 7718232147)) (lf 7852597305)) (node (node (lf 7379382255801213173892) (lf 100067236249654) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002857885867424759956) (lf 698139315498287116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622493337) (lf 3178789)) (node (node (lf 14161191059) (lf 774706007795548188) (lf 14161191059) (lf 14161191059)) (node (lf 1548445) (lf 882796796832153638) (lf 1548445) (lf 1548445)) (lf 141302345490649) (lf 3473761)) (node (node (lf 7896026205551489900690) (lf 819750800296689694) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 119311039013061) (lf 1153030365385375752) (lf 119311039013061) (lf 119311039013061)) (lf 16577781959) (lf 918820090991370268))) (node (node (node (lf 2483200005) (lf 963886874261880899) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 954863188238303286) (lf 15772000427) (lf 15772000427)) (node (lf 134704738771155) (lf 972886384317087812) (lf 134704738771155) (lf 134704738771155)) (lf 134156258083004)) (node (node (lf 86321394720907) (lf 774704908015468568) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 828747553117241358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 3350935)) (node (node (lf 99516071190675) (lf 123155772080156) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630403) (lf 118760409694235) (lf 1630403) (lf 1630403)) (lf 106994141370981130044981282) (lf 3219847)) (node (node (lf 119307280490633) (lf 900806792127774750) (lf 119307280490633) (lf 119307280490633)) (node (lf 15772262603) (lf 972886381095862292) (lf 15772262603) (lf 15772262603)) (lf 1071986469458493610) (lf 107212987547678))) (node (node (node (lf 2617319431) (lf 94568470151196) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 8264961099116549947444) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1108004268877463622) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 7527046280383705464964) (lf 98966247473176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107974297) (lf 891797948437413910) (lf 101717107974297) (lf 101717107974297)) (lf 6241820701) (lf 3293511)) (node (node (lf 7822122132367603810436) (lf 6715425576528734748700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412670170696942895236) (lf 127557308735592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258181) (lf 117660831580246)) (node (node (lf 10478164980977407000588) (lf 15033794656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 121510062301381) (lf 129754720993336) (lf 121510062301381) (lf 121510062301381)) (lf 893033) (lf 1597518))) (node (node (node (lf 13356032135) (lf 954849992085504030) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 8265096220299510841420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1153052362060709992) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 783705509597364358) (lf 954858788715397144) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564851) (lf 15570526312) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3539285)) (node (node (lf 87421443301523) (lf 11544018974) (lf 87421443301523) (lf 87421443301523)) (node (lf 1646665) (lf 101164197019656) (lf 1646665) (lf 1646665)) (lf 15369543845) (lf 83568118751256)) (node (node (lf 999903581552459926) (lf 117661166649416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 61028197523471) (lf 1769680) (lf 61028197523471) (lf 61028197523471)) (lf 16443547829) (lf 109962840309795))))) (node (node (node (node (node (lf 90117) (lf 900827139937992756) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 11678351438) (lf 1351843) (lf 1351843)) (node (lf 123709085556937) (lf 2097360) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575)) (node (node (lf 1188989884648439812) (lf 13422952520) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337380) (lf 90170356359204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9076798002144061571222) (lf 3424537)) (node (node (lf 114908697059469) (lf 7896017195049270280216) (lf 114908697059469) (lf 114908697059469)) (node (lf 1400987) (lf 16509747227) (lf 1400987) (lf 1400987)) (lf 1827031) (lf 3490135)) (node (node (lf 100615582834823) (lf 112160789856286) (lf 100615582834823) (lf 100615582834823)) (node (lf 1477237857281687620) (lf 127552476479496) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 7449927719) (lf 1008889885857701912))) (node (node (node (lf 1597579) (lf 954873085252239432) (lf 1597579) (lf 1597579)) (node (lf 1324114368157466630) (lf 954875282731991116) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14430134419) (lf 972886382169604132) (lf 14430134419) (lf 14430134419)) (lf 1007731)) (node (node (lf 1006739467) (lf 918833289694380084) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 882790748511567884) (lf 31339772698647) (lf 31339772698647)) (lf 977398781112287384) (lf 3211559)) (node (node (lf 1220629) (lf 7526983236581629083676) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 1071947981182058534) (lf 12819292319) (lf 12819292319)) (lf 141302345441489) (lf 3309923)) (node (node (lf 31337759301653) (lf 963865988372807710) (lf 31337759301653) (lf 31337759301653)) (node (lf 128106595131529) (lf 140751984984072) (lf 128106595131529) (lf 128106595131529)) (lf 128108541542600) (lf 963877533110681628))) (node (node (node (lf 11074084997) (lf 10201727000) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 963882482120966220) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771141) (lf 1044953873959944260) (lf 134704738771141) (lf 134704738771141)) (lf 140753999085790)) (node (node (lf 86321394720901) (lf 7526974227183351070744) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515577) (lf 1044920335231418382) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 3506497)) (node (node (lf 86321931657349) (lf 94568469610524) (lf 86321931657349) (lf 86321931657349)) (node (lf 55531042086981) (lf 1098986071620747332) (lf 55531042086981) (lf 55531042086981)) (lf 1876131) (lf 89620667826204)) (node (node (lf 972878684850667668) (lf 954849988058923038) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 42336231399437) (lf 135249997512726) (lf 42336231399437) (lf 42336231399437)) (lf 15906676941) (lf 1409059))) (node (node (node (lf 4764917767) (lf 918820095554846748) (lf 4764917767) (lf 4764917767)) (node (lf 1071952929991475342) (lf 8265096207105371308084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 1062977069367787624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3383707)) (node (node (lf 1215988393071165446) (lf 95669055586328) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 499763) (lf 11007123492) (lf 499763) (lf 499763)) (lf 15101304989) (lf 3391821)) (node (node (lf 17044108140563) (lf 8264952078723155656732) (lf 17044108140563) (lf 17044108140563)) (node (lf 47834057990151) (lf 1071984265065775208) (lf 47834057990151) (lf 47834057990151)) (lf 7852564517) (lf 10201096216)) (node (node (lf 990878240020267148) (lf 14228504660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306960629957) (lf 13960249412) (lf 130306960629957) (lf 130306960629957)) (lf 16577880275) (lf 98967589773364)))) (node (node (node (node (lf 548883) (lf 1008905279020490804) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 900818893063913524) (lf 1351717) (lf 1351717)) (node (lf 123159329734856) (lf 16376332404) (lf 123159329734856) (lf 123159329734856)) (lf 16577781975)) (node (node (lf 84122371432583) (lf 11678351504) (lf 84122371432583) (lf 84122371432583)) (node (lf 134702322573477) (lf 882790748243132424) (lf 134702322573477) (lf 134702322573477)) (lf 123709622509781) (lf 3522845)) (node (node (lf 936828446616682632) (lf 8264961083723387158552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 499741) (lf 2097307) (lf 499741) (lf 499741)) (lf 193520556818524) (lf 3440987)) (node (node (lf 118208171532435) (lf 810742501530304542) (lf 118208171532435) (lf 118208171532435)) (node (lf 128106595147973) (lf 7305739390291907379208) (lf 128106595147973) (lf 128106595147973)) (lf 16040927463) (lf 94568469520412))) (node (node (node (lf 872488965) (lf 954875276826345539) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 819754099905314868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12544308438262509879364) (lf 972886383511781432) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17248985277)) (node (node (lf 13624270987) (lf 100065222443062) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1044920335097200652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 761939) (lf 3391797)) (node (node (lf 46731190542357) (lf 8264852999531353325596) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564831) (lf 882806692436803640) (lf 1564831) (lf 1564831)) (lf 1153045214564942032) (lf 3277173)) (node (node (lf 1261038683667218452) (lf 810734799580200990) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 128107668906121) (lf 936838891842076684) (lf 128107668906121) (lf 128107668906121)) (lf 15638249672) (lf 94568603738142))) (node (node (node (lf 13221601413) (lf 819738704729260056) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 123156980039758) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 1153052359644790852) (lf 134704470204565) (lf 134704470204565)) (lf 2105569)) (node (node (lf 112710479126669) (lf 6715326495137909162008) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 882790749048438804) (lf 3825655833) (lf 3825655833)) (lf 1663131) (lf 3195205)) (node (node (lf 117108257235077) (lf 819750800162471964) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 118760544624710) (lf 117111747322053) (lf 117111747322053)) (lf 1892515) (lf 11543904323)) (node (node (lf 237595) (lf 12081004596) (lf 237595) (lf 237595)) (node (lf 12249124504285601153036) (lf 135250937036836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1957999) (lf 1597614))) (node (node (node (lf 11208302727) (lf 10604380190) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1071984269159415912) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 87420906365063) (lf 918828892184739864) (lf 87420906365063) (lf 87420906365063)) (node (lf 516123) (lf 13154607172) (lf 516123) (lf 516123)) (lf 1810637) (lf 3408207)) (node (node (lf 47832447000599) (lf 7822320292945868685340) (lf 47832447000599) (lf 47832447000599)) (node (lf 118210990497927) (lf 1108016360619688046) (lf 118210990497927) (lf 118210990497927)) (lf 15638241477) (lf 878300893584719896)) (node (node (lf 10551816850382935736334) (lf 109963242962996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8117504253868195217548) (lf 17181474884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 109962706092099)))) (node (node (node (node (lf 1204357) (lf 954863182198366262) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 963869287847215156) (lf 125906229502117) (lf 125906229502117)) (node (lf 123159329702032) (lf 130857453863016) (lf 123159329702032) (lf 123159329702032)) (lf 7986913385)) (node (node (lf 110510650499205) (lf 112161729937484) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702322458773) (lf 1044920334828765192) (lf 134702322458773) (lf 134702322458773)) (lf 123709622509721) (lf 3473695)) (node (node (lf 1543675923) (lf 963853888912998424) (lf 1543675923) (lf 1543675923)) (node (lf 1548469) (lf 118758262923300) (lf 1548469) (lf 1548469)) (lf 23623114846) (lf 3375457)) (node (node (lf 118209782145159) (lf 94568603828254) (lf 118209782145159) (lf 118209782145159)) (node (lf 114912455614601) (lf 1153029265873731592) (lf 114912455614601) (lf 114912455614601)) (lf 16577847527) (lf 819740898585133084))) (node (node (node (lf 1409392645) (lf 117653516173379) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 900819992709759030) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 1098997068683182136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140753864851644)) (node (node (lf 42333143932939) (lf 954875280852942924) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669463) (lf 698140415144149006) (lf 135802102669463) (lf 135802102669463)) (lf 778267) (lf 3424567)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 140749837656120) (lf 614467) (lf 614467)) (lf 942181) (lf 3424633)) (node (node (lf 119307280507017) (lf 7527091324072197799966) (lf 119307280507017) (lf 119307280507017)) (node (lf 8560262142083443753096) (lf 101165002326036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 900806791725080606))) (node (node (node (lf 1105927) (lf 963853892805378072) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7379517383576880857140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1062968272603676742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3219847)) (node (node (lf 112711552835717) (lf 8264852997332330070040) (lf 112711552835717) (lf 112711552835717)) (node (lf 466997) (lf 10403102742) (lf 466997) (lf 466997)) (lf 6510321741) (lf 3162439)) (node (node (lf 117110136348821) (lf 954858788983832604) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670172896167502018) (lf 1107994370387132486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1597603) (lf 116557896908867)) (node (node (lf 1269907) (lf 1409102) (lf 1269907) (lf 1269907)) (node (lf 130305886871749) (lf 108863999754296) (lf 130305886871749) (lf 130305886871749)) (lf 7449976937) (lf 13422362659))) (node (node (node (lf 13355835527) (lf 819742003264143390) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 963882476215320652) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 1071986468182671468) (lf 119311441649815) (lf 119311441649815)) (lf 3162383)) (node (node (lf 96217938911367) (lf 819750799894036504) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548467) (lf 1704091) (lf 1548467) (lf 1548467)) (lf 6510338127) (lf 3424597)) (node (node (lf 47832447049751) (lf 7896125283639350624284) (lf 47832447049751) (lf 47832447049751)) (node (lf 1035937878814244998) (lf 140753998405750) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676901) (lf 900827138058944536)) (node (node (lf 86441664369572064459407374) (lf 117659958689846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8707854109071898083468) (lf 134153707094086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662517) (lf 117659287601187)))) (node (node (node (node (lf 1204359) (lf 918844280247222339) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 954863188104085558) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430150867) (lf 135255903092846) (lf 14430150867) (lf 14430150867)) (lf 206716105818216)) (node (node (lf 900799099506311300) (lf 112161864155212) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002839869819446395028) (lf 698140415009931276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311307448473) (lf 3195173)) (node (node (lf 12013723795) (lf 783713207050289180) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 891803996086911014) (lf 516151) (lf 516151)) (lf 141302345490641) (lf 3490145)) (node (node (lf 7896026202252887867526) (lf 900815593589506078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128107132035269) (lf 118761215557640) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927) (lf 918841536836894748))) (node (node (node (lf 4630683653) (lf 1008922871206674499) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 963870387493060662) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530389) (lf 1153030369411907652) (lf 119311307530389) (lf 119311307530389)) (lf 17249001711)) (node (node (lf 95117487743115) (lf 783712107270209560) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925142) (lf 882790748645785614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 3375425)) (node (node (lf 117108257235091) (lf 95669055619100) (lf 117108257235091) (lf 117108257235091)) (node (lf 1663171) (lf 118760410406980) (lf 1663171) (lf 1663171)) (lf 1892581) (lf 3416479)) (node (node (lf 119309428007061) (lf 918821190637289502) (lf 119309428007061) (lf 119309428007061)) (node (lf 13758980235) (lf 101165136543766) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 954849988058832926))) (node (node (node (lf 4764803079) (lf 95667981778972) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 7896125296833490157620) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 140751985492038) (lf 47834326425623) (lf 47834326425623)) (lf 3326211)) (node (node (lf 7527046286980775231620) (lf 100065759117336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416630964) (lf 114359612391446) (lf 12416630964) (lf 12416630964)) (lf 6241755165) (lf 3342663)) (node (node (lf 7822230220957885309074) (lf 7379508363183486566428) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8412670172895966150788) (lf 130855843618926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047258149) (lf 123154966773827)) (node (node (lf 10478164998020038606868) (lf 12081020980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 130306155323589) (lf 130854232637496) (lf 130306155323589) (lf 130306155323589)) (lf 202317522370664) (lf 15033172035))) (node (node (node (lf 7305658333200028598407) (lf 1409168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 8265105227498765598796) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1153052362329145452) (lf 135804653068487) (lf 135804653068487)) (lf 3277077)) (node (node (lf 783713206245908618) (lf 963865987970154520) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564843) (lf 15570264168) (lf 1564843) (lf 1564843)) (lf 6375989279) (lf 3359063)) (node (node (lf 118207768879251) (lf 11678236702) (lf 118207768879251) (lf 118207768879251)) (node (lf 57729259987013) (lf 107761266884616) (lf 57729259987013) (lf 57729259987013)) (lf 1892455) (lf 107212584894488)) (node (node (lf 999903581552459918) (lf 123158724870216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12322920488879339946054) (lf 15570960488) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16443416757) (lf 112161863598147))))) (node (node (node (node (node (lf 548869) (lf 98961281540148) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 116559910895700) (lf 1368227) (lf 1368227)) (node (lf 114912724066449) (lf 15571026024) (lf 114912724066449) (lf 114912724066449)) (lf 13798700558169410289718)) (node (node (lf 9740205143286557491204) (lf 14228258900) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593337364) (lf 91269867986982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076770979996205891734) (lf 3375389)) (node (node (lf 114908697059465) (lf 8264952076524132401176) (lf 114908697059465) (lf 114908697059465)) (node (lf 855787295240175770) (lf 16510050422) (lf 855787295240175770) (lf 855787295240175770)) (lf 14967038111) (lf 3539287)) (node (node (lf 118207768879239) (lf 117658348077086) (lf 118207768879239) (lf 118207768879239)) (node (lf 1477220814650114056) (lf 135249057988616) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 7986798663) (lf 711654507528044572))) (node (node (node (lf 1597587) (lf 963880277192015939) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 963882481986748492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8929188018558074372242) (lf 8560181054193896308774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1007723)) (node (node (lf 9597722763) (lf 98965710815284) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 891797947766325260) (lf 65424767508519) (lf 65424767508519)) (lf 1008925627905540248) (lf 3227943)) (node (node (lf 29139004465171) (lf 711654508266242076) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564855) (lf 1098969578946330662) (lf 1564855) (lf 1564855)) (lf 9445746397716005191888) (lf 3285391)) (node (node (lf 31337759301641) (lf 1008901984646594590) (lf 31337759301641) (lf 31337759301641)) (node (lf 128107668971721) (lf 1153049057083326472) (lf 128107668971721) (lf 128107668971721)) (lf 15638249700) (lf 1008892084880957468))) (node (node (node (lf 13221568645) (lf 94568201715736) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1008918478394753100) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1062968272469459012) (lf 119311307415701) (lf 119311307415701)) (lf 140753998954686)) (node (node (lf 95117487743109) (lf 774706007527112728) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825655861) (lf 1071941932995690510) (lf 3825655861) (lf 3825655861)) (lf 1826971) (lf 3522881)) (node (node (lf 99516339658901) (lf 954857689472204828) (lf 99516339658901) (lf 99516339658901)) (node (lf 46734412128261) (lf 1107993270875504708) (lf 46734412128261) (lf 46734412128261)) (lf 1925351) (lf 107212853870620)) (node (node (lf 7969822186296669536392) (lf 963857187447881758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 59928551661581) (lf 17181098006) (lf 59928551661581) (lf 59928551661581)) (lf 15906676909) (lf 1409187))) (node (node (node (lf 4765048839) (lf 85771571281948) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 8265105214304626065460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 1071984268622545000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178761)) (node (node (lf 1216014781350232070) (lf 810742501127651352) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 499739) (lf 11141341222) (lf 499739) (lf 499739)) (lf 14832804045) (lf 3440973)) (node (node (lf 17044108140551) (lf 7527091322972686172188) (lf 17044108140551) (lf 17044108140551)) (node (lf 98531217785703672605851654) (lf 1108013062084804712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6778560549) (lf 13087473688)) (node (node (lf 990895282651873428) (lf 14362722390) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 121509793800333) (lf 14497120324) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243) (lf 107214464712756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819985864613942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 918833291573428276) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1008921229187940496) (lf 16510550134) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577781943)) (node (node (lf 110510650499207) (lf 98967590404148) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702322573461) (lf 891797947497889800) (lf 134702322573461) (lf 134702322573461)) (lf 119311441764553) (lf 3359007)) (node (node (lf 114358941237388) (lf 918817892102406168) (lf 114358941237388) (lf 114358941237388)) (node (lf 4094074909) (lf 2097275) (lf 4094074909) (lf 4094074909)) (lf 193520556818524) (lf 3473755)) (node (node (lf 100615985488007) (lf 819749700785061918) (lf 100615985488007) (lf 100615985488007)) (node (lf 110514274869385) (lf 8560117987306438590472) (lf 110514274869385) (lf 110514274869385)) (lf 16577798375) (lf 107213927710748))) (node (node (node (lf 1409359877) (lf 963882476215304259) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 918833291707646004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544200348022960848916) (lf 8560181064089500958776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17248919773)) (node (node (lf 13624500363) (lf 954863186225037366) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 1071941932861472780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778323) (lf 3424565)) (node (node (lf 46732801155093) (lf 11544002588) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926021685304) (lf 891813891691561016) (lf 175926021685304) (lf 175926021685304)) (lf 1153045214564909264) (lf 3162487)) (node (node (lf 1261038683667218440) (lf 7896017198347805163550) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 7969930299079227113608) (lf 14496677902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638233288) (lf 95668115365918))) (node (node (node (lf 11074183301) (lf 918817896531591192) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 963886880167477332) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 118761216065606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371)) (node (node (lf 112711552868493) (lf 7526983234382605828120) (lf 112711552868493) (lf 112711552868493)) (node (lf 466999) (lf 891797948303196180) (lf 466999) (lf 466999)) (lf 999920077649821850) (lf 3227973)) (node (node (lf 117110136316053) (lf 900815593455288348) (lf 117110136316053) (lf 117110136316053)) (node (lf 125908377247941) (lf 1044943975603830854) (lf 125908377247941) (lf 125908377247941)) (lf 1990891) (lf 13087637648)) (node (node (lf 253979) (lf 12215222326) (lf 253979) (lf 253979)) (node (lf 114912724082885) (lf 14496874534) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791) (lf 12080144436))) (node (node (node (lf 13355786375) (lf 94568604368926) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 1008906378532208694) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1099005866923688040) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 96216999387271) (lf 94568201175064) (lf 96216999387271) (lf 96216999387271)) (node (lf 1007679) (lf 13154345028) (lf 1007679) (lf 1007679)) (lf 14832738461) (lf 3457359)) (node (node (lf 30238650327059) (lf 7896107269240841109532) (lf 30238650327059) (lf 30238650327059)) (node (lf 127008023044231) (lf 140753461534830) (lf 127008023044231) (lf 127008023044231)) (lf 15638241445) (lf 819738699561877528)) (node (node (lf 10551960965571011592206) (lf 112162266251316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8707800064226900869260) (lf 13960265798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852433461) (lf 109964250415176)))) (node (node (node (node (lf 1335429) (lf 963870381587324982) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 900819992575541302) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 135255500439656) (lf 1728595) (lf 1728595)) (lf 7986913337)) (node (node (lf 110511187370117) (lf 11543904334) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936804533563976614036) (lf 1071941932593037320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441666201) (lf 3490079)) (node (node (lf 10134659219) (lf 8265105198911463276568) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 1044925283906158628) (lf 12684992669) (lf 12684992669)) (lf 23623114844) (lf 3408225)) (node (node (lf 6715326495144419672198) (lf 954857689606422558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 119310502125705) (lf 936857583271591944) (lf 119310502125705) (lf 119310502125705)) (lf 16040911047) (lf 900805692213452828))) (node (node (node (lf 2483134469) (lf 117660831105102) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 918834391219273782) (lf 11745468587) (lf 11745468587)) (node (lf 12544308438262509764628) (lf 1108004267937939512) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 140753864720572)) (node (node (lf 1206980094170578948) (lf 116557896908878) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 100617327796375) (lf 738675560569667598) (lf 100617327796375) (lf 100617327796375)) (lf 680011) (lf 3506487)) (node (node (lf 83418980840614172431630340) (lf 112160655638556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 680003) (lf 891820488761327684) (lf 680003) (lf 680003)) (lf 843843) (lf 3449251)) (node (node (lf 119309428007063) (lf 819741998834958366) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663051) (lf 14496727060) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 918821190502998046))) (node (node (node (lf 1006706695) (lf 711654512695427100) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 7527091336166825705524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 1071975471858434118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 112711552966797) (lf 11543969816) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 738675561106538518) (lf 3825639449) (lf 3825639449)) (lf 6510321693) (lf 3211591)) (node (node (lf 117110136283269) (lf 963865988238589980) (lf 117110136283269) (lf 117110136283269)) (node (lf 7822338331541218279556) (lf 140750777180230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8929278100447367282850) (lf 116561319952468)) (node (node (lf 1269899) (lf 14228488276) (lf 1269899) (lf 1269899)) (node (lf 112713566560397) (lf 13960151096) (lf 112713566560397) (lf 112713566560397)) (lf 909421) (lf 13423370312))) (node (node (node (lf 11208417415) (lf 918821195066474526) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 1008918473160114252) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1108019663248212084) (lf 135804250415255) (lf 135804250415255)) (lf 3244303)) (node (node (lf 6420178585566483398790) (lf 918829991696367640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548459) (lf 1769627) (lf 1548459) (lf 1548459)) (lf 6510338079) (lf 3473749)) (node (node (lf 84022336846697872777953286) (lf 8265060165114212745244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8486466154191170060422) (lf 81372987424776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547845) (lf 918817891968114712)) (node (node (lf 855771350710796430) (lf 123157516910646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 43435743043599) (lf 135253218738246) (lf 43435743043599) (lf 43435743043599)) (lf 134706483601589) (lf 117659287601219)))) (node (node (node (node (lf 1335431) (lf 109956397858883) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 918844286689706056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16309199059) (lf 17181818990) (lf 16309199059) (lf 16309199059)) (lf 206716105818168)) (node (node (lf 900803497552822404) (lf 11678122062) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857884217955877012) (lf 10403020812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622395033) (lf 3227941)) (node (node (lf 14161207443) (lf 6641539521041959993372) (lf 14161207443) (lf 14161207443)) (node (lf 516127) (lf 114360350629926) (lf 516127) (lf 516127)) (lf 123709890961617) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 918829992099020830) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 114912455598217) (lf 1044949471886901256) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959) (lf 85767142006812))) (node (node (node (lf 4630814725) (lf 1008923970718318659) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 1008906383766847542) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 118761216049220) (lf 134704470319301) (lf 134704470319301)) (lf 17249001695)) (node (node (lf 112709673787531) (lf 6641530511643681980440) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076626847213796245654) (lf 891797947900542990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3408193)) (node (node (lf 99516339626131) (lf 810742501396086812) (lf 99516339626131) (lf 99516339626131)) (node (lf 1728707) (lf 118760410144836) (lf 1728707) (lf 1728707)) (lf 1925349) (lf 3383707)) (node (node (lf 119309428007049) (lf 7822338308443889827870) (lf 119309428007049) (lf 119309428007049)) (node (lf 15772246155) (lf 13959872534) (lf 15772246155) (lf 15772246155)) (lf 15906726093) (lf 963857187447791646))) (node (node (node (lf 1543626759) (lf 810733704497758236) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 8265060178308352278580) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1153049061244076102) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 101717040857240) (lf 1044920335768289302) (lf 101717040857240) (lf 101717040857240)) (lf 15101305045) (lf 3408201)) (node (node (lf 7822230218758660702340) (lf 7527082315773431414812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1630279) (lf 127557845606504) (lf 1630279) (lf 1630279)) (lf 7315693637) (lf 702645109250031640)) (node (node (lf 10478164998020038606860) (lf 12215238710) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912724033677) (lf 135252279214136) (lf 114912724033677) (lf 114912724033677)) (lf 16577896691) (lf 15033983072))) (node (node (node (lf 1122313) (lf 1425552) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 1008923970718318670) (lf 31339638464533) (lf 31339638464533)) (lf 135804116066455) (lf 3162391)) (node (node (lf 783713206245908614) (lf 1008901984243941400) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (lf 15101321431) (lf 3408215)) (node (node (lf 87421443301511) (lf 98966650126366) (lf 87421443301511) (lf 87421443301511)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (lf 7047274567) (lf 954846689523949592)) (node (node (lf 8191210140077751713934) (lf 117661435084876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12322848423038629232654) (lf 15839395948) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 134705544077493) (lf 123156980039715))))) (node (node (node (node (node (lf 548871) (lf 954862082686738484) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 117659422523478) (lf 1400995) (lf 1400995)) (node (lf 123709085556881) (lf 15839461484) (lf 123709085556881) (lf 123709085556881)) (lf 16577880279)) (node (node (lf 1188989885655097350) (lf 14362476630) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 101716973740197) (lf 130852286586990) (lf 101716973740197) (lf 101716973740197)) (lf 9076798002144061472918) (lf 3391773)) (node (node (lf 114908697043081) (lf 7527091320773662916632) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 16509788278) (lf 1548349) (lf 1548349)) (lf 1826975) (lf 3359067)) (node (node (lf 118209782161559) (lf 123155906297886) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 17180983304) (lf 114912455614661) (lf 114912455614661)) (lf 7986798631) (lf 878288799225069596))) (node (node (node (lf 7158066364012550996100) (lf 1008916274136809539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1008918478260535372) (lf 100617059360903) (lf 100617059360903)) (node (lf 1744981) (lf 7305793459875714990136) (lf 1744981) (lf 1744981)) (lf 17248985325)) (node (node (lf 13624254603) (lf 954862086713409588) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 114359612309516) (lf 65424633159703) (lf 65424633159703)) (lf 1008925627771322520) (lf 3309863)) (node (node (lf 15944596496389) (lf 7822131141761518780444) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819226783) (lf 1107976778201088038) (lf 12819226783) (lf 12819226783)) (lf 1013431976714764496) (lf 3457393)) (node (node (lf 31337759285257) (lf 6715425577628246376478) (lf 31337759285257) (lf 31337759285257)) (node (lf 119311039013001) (lf 14496661516) (lf 119311039013001) (lf 119311039013001)) (lf 128108541542600) (lf 10603749406))) (node (node (node (lf 10000375941) (lf 95667713343512) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 116559910174798) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 140751985475652) (lf 134704738771093) (lf 134704738771093)) (lf 140753462083774)) (node (node (lf 112709673787525) (lf 783713206781853720) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772813337) (lf 1107970730014720014) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3547567)) (node (node (lf 117108525703317) (lf 963864888726962204) (lf 117108525703317) (lf 117108525703317)) (node (lf 97926681079912863791333380) (lf 140750642962500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990887) (lf 86871082819614)) (node (node (lf 972878684850651272) (lf 8265105202209998159902) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12249124504285601153092) (lf 13959987236) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 15906480301) (lf 1597612))) (node (node (node (lf 9597689991) (lf 954848892573876252) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 8265042165009354391606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1071986467645800556) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 87420906365067) (lf 819749700382408728) (lf 87420906365067) (lf 87420906365067)) (node (lf 1007677) (lf 11141079078) (lf 1007677) (lf 1007677)) (lf 1810645) (lf 3457357)) (node (node (lf 30238650343447) (lf 7896026204447548293148) (lf 30238650343447) (lf 30238650343447)) (node (lf 98531217821732469624815622) (lf 140753058881640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906709733) (lf 94568201084952)) (node (node (lf 990895282651873420) (lf 15033811040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 130305886822541) (lf 127556503011396) (lf 130305886822541) (lf 130305886822541)) (lf 16309182643) (lf 100067101294627)))) (node (node (node (node (lf 1106053) (lf 918834384642531382) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 98967589863476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912656949392) (lf 2097368) (lf 114912656949392) (lf 114912656949392)) (lf 16577650871)) (node (node (lf 110511187370119) (lf 100067102031926) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702591025317) (lf 114359612276744) (lf 134702591025317) (lf 134702591025317)) (lf 119311441764505) (lf 3408159)) (node (node (lf 114358941237384) (lf 7822338305145354944536) (lf 114358941237384) (lf 114358941237384)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (lf 193520556818524) (lf 3539291)) (node (node (lf 118208171532423) (lf 900814494077878302) (lf 118208171532423) (lf 118208171532423)) (node (lf 119311039013063) (lf 936856483759947784) (lf 119311039013063) (lf 119311039013063)) (lf 15638257863) (lf 107214061928476))) (node (node (node (lf 2483101701) (lf 1008918473160097859) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 98967724081204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308438262509879316) (lf 1044949475108126776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17248919741)) (node (node (lf 7453250302387237781643) (lf 1008916277358231624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 1107970729880502284) (lf 101717107859607) (lf 101717107859607)) (lf 778315) (lf 3522869)) (node (node (lf 29139004465157) (lf 11678220316) (lf 29139004465157) (lf 29139004465157)) (node (lf 565315) (lf 1071957876786708536) (lf 565315) (lf 565315)) (lf 1153045214430691536) (lf 3252619)) (node (node (lf 84122774184073) (lf 8264952079822667284510) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560226109437932765320) (lf 135249460641806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1925227) (lf 810734798842003486))) (node (node (node (lf 13221666949) (lf 83572548026392) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1008922876441264212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 1044949476047650886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075)) (node (node (lf 95118293049477) (lf 711652309242986520) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655833) (lf 114359612375060) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3293509)) (node (node (lf 99516339626117) (lf 918829991964803100) (lf 99516339626117) (lf 99516339626117)) (node (lf 117111747289221) (lf 1071965573368102982) (lf 117111747289221) (lf 117111747289221)) (lf 1925315) (lf 13087654032)) (node (node (lf 1286299) (lf 13423181896) (lf 1286299) (lf 1286299)) (node (lf 130306155323595) (lf 135251071254566) (lf 130306155323595) (lf 130306155323595)) (lf 16040911023) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 95668115996702) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 1108013066178445416) (lf 122610110881943) (lf 122610110881943)) (lf 3195149)) (node (node (lf 96217938927759) (lf 954857689203769368) (lf 96217938927759) (lf 96217938927759)) (node (lf 94905178124558540946620442) (lf 13288824902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1810589) (lf 3375445)) (node (node (lf 47830836371475) (lf 8265042150715703230492) (lf 47830836371475) (lf 47830836371475)) (node (lf 1035945575462789314) (lf 1108019659154571380) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443613413) (lf 878301993096364056)) (node (node (lf 10551960982613777399830) (lf 12214452278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8707854109071898132620) (lf 14497136710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13724904574675183108148) (lf 112161729380419)))) (node (node (node (node (lf 1597573) (lf 963877534855512118) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 918834391085056054) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5839167571) (lf 17181769832) (lf 5839167571) (lf 5839167571)) (lf 7986815033)) (node (node (lf 110511187435657) (lf 116559776448596) (lf 110511187435657) (lf 110511187435657)) (node (lf 9002857885867424759972) (lf 698136016963354636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622493385) (lf 3522847)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 1071946881670430756) (lf 1548461) (lf 1548461)) (lf 123710025179345) (lf 3440993)) (node (node (lf 7895918115861830975622) (lf 963864888861179934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 128106595147913) (lf 972886380290555912) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015) (lf 900827138327379996))) (node (node (node (lf 4630618117) (lf 123151745400899) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 100067235708982) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530437) (lf 936857587298123844) (lf 119311307530437) (lf 119311307530437)) (lf 140753327849660)) (node (node (lf 1207006482449645572) (lf 5829873772398985314328) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 747682759824424974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608356753915930) (lf 3359035)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 114362363895876) (lf 1614019) (lf 1614019)) (lf 942147) (lf 3187075)) (node (node (lf 101715094446217) (lf 8264961087021922041886) (lf 101715094446217) (lf 101715094446217)) (node (lf 5302231115) (lf 135249863294996) (lf 5302231115) (lf 5302231115)) (lf 15772246187) (lf 86866653634590))) (node (node (node (lf 1543577607) (lf 10470162460) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 7896026217641687826484) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834291348) (lf 1098997069622706246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260675)) (node (node (lf 7526974222789667537028) (lf 11678187544) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 466969) (lf 882790749182656534) (lf 466969) (lf 466969)) (lf 6241820749) (lf 3227975)) (node (node (lf 6641530511650192507012) (lf 1008901984512376860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8412634141899923931268) (lf 14497218715) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852597349) (lf 117657408553027)) (node (node (lf 1286173) (lf 14362706006) (lf 1286173) (lf 1286173)) (node (lf 130305886871693) (lf 14497022008) (lf 130305886871693) (lf 130305886871693)) (lf 909417) (lf 13691805772))) (node (node (node (lf 13355901063) (lf 86871082909726) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 7896161338824648720460) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1153051262549065832) (lf 135804116164807) (lf 135804116164807)) (lf 3178773)) (node (node (lf 711647915559436422) (lf 95667712802840) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548443) (lf 1769595) (lf 1548443) (lf 1548443)) (lf 6376054863) (lf 3490133)) (node (node (lf 84023517546404981246148614) (lf 963856087936253980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1035945575395639430) (lf 82472499068936) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547813) (lf 918841536568459288)) (node (node (lf 999886538786652302) (lf 116561655005256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 52232104501263) (lf 17181491270) (lf 52232104501263) (lf 52232104501263)) (lf 16443547861) (lf 123156845822019)))) (node (node (node (node (lf 1597575) (lf 109964249645128) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 109962706141256) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 135256305746036) (lf 14295916691) (lf 14295916691)) (lf 206716105719864)) (node (node (lf 900803498022609030) (lf 116559910666324) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9002857885867424645268) (lf 738675560435449868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1008925627905638600) (lf 3309861)) (node (node (lf 14161436819) (lf 6715326497336932417564) (lf 14161436819) (lf 14161436819)) (node (lf 4228309023) (lf 118758397141030) (lf 4228309023) (lf 4228309023)) (lf 141302345474265) (lf 3539297)) (node (node (lf 1253401) (lf 95668115456030) (lf 1253401) (lf 1253401)) (node (lf 128107668906181) (lf 1044953869933412360) (lf 128107668906181) (lf 128107668906181)) (lf 1908841) (lf 954848888547205148))) (node (node (node (lf 9463472261) (lf 702645114417414168) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 963880283097710664) (lf 15771984011) (lf 15771984011)) (node (lf 134705007239381) (lf 1044949475913433156) (lf 134705007239381) (lf 134705007239381)) (lf 17248936159)) (node (node (lf 95118293049483) (lf 6715317487938654404632) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 114359612325902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3440961)) (node (node (lf 117108525670547) (lf 819749700650844188) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (lf 1990885) (lf 83572547936280)) (node (node (lf 828746454143238280) (lf 7896125284738862252062) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1053954476615417994) (lf 14496743446) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906726061) (lf 963877533244899358))) (node (node (node (lf 2617368583) (lf 819740903752515612) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 963869282075787316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 1153052359779008582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3482023)) (node (node (lf 43432789794827) (lf 117657945423896) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416630936) (lf 1071941933532561430) (lf 12416630936) (lf 12416630936)) (lf 15101305037) (lf 3457353)) (node (node (lf 7822230220957885309060) (lf 810733700068573212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 47834058006599) (lf 130856380489838) (lf 47834058006599) (lf 47834058006599)) (lf 7315693605) (lf 878287699444989976)) (node (node (lf 85837127663780156267462668) (lf 13423198280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 121510062301325) (lf 17181376568) (lf 121510062301325) (lf 121510062301325)) (lf 16443662547) (lf 11678351395))) (node (node (node (lf 1188963496369373188) (lf 12080775220) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64324987297813) (lf 8265105231896812109908) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061571270) (lf 3293463)) (node (node (lf 783713206178758790) (lf 6715425574329711493144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 15973179502) (lf 1466539) (lf 1466539)) (lf 1843423) (lf 3424599)) (node (node (lf 100615985504407) (lf 100066161770526) (lf 100615985504407) (lf 100615985504407)) (node (lf 57729259986953) (lf 13959757832) (lf 57729259986953) (lf 57729259986953)) (lf 7047274535) (lf 963853888912908312)) (node (node (lf 303139) (lf 100067236479030) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 15973613678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1103514964915290292) (lf 819754092724666420))))))
set_option maxRecDepth 524288 in
private def p21120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc639d86f086930cbc1a4422584020892661c20519851bfe37f87350e15330e1578cc29b3b15fc111422f8b3608ba0dbc1b71b3911ee698807e88ef11ec23b4da18b1e0de466e443b8876133223ec33900ee11f41ba4373867201b41b946738e6e19ca6cfc1b91b3b010404e439f8ad60e7a6cdc3790b4536661bc85aa873f11141cf46b78b22168a177c73d0d6e0bba690c56b1a41365e2a285a4844708041114d7d8b1a35f26cac3ab0b55364e2c083f906c936462a685d09b1f0a8c6ba43978672163c1cb837288af0814661445388a612ec22b4d8d8ad2347a1acc33706b1362e1b286d781ca19d436b4d8989d2078a6c3c5a51b0b14f42e84d7d9afa184233ec7370cf90f9619b804b07c90a9610082a49b07107c266454b8a92152c013446f86620a9c6b28d7508de1b621c5c3390ace012c1c583e587ce0d5a1eac3e507aa133223bc4770999360623a819a9aff178418245858b0a0cc46b2845d0db2181438887308e5b1cdc3964d538b1e0e2c6a94d7d8a7e16922c3c5670b490a962c382a4811316c42e4408786520c12000c08700020222117c2b1045d35ee1978031069135e62d885d0873f0cdc1cf4d2b847a0c12365cd2b0d950e7e027839e9aef16442d24d75840216241124d73840a08ba6b8c32b0a0e19121cfc39f06b135be195850703f111be38886a688d711bc23584cc890f18bc1824485890a13042434cd780f2335a6b6c48f1ad7106c2414d698bba15d42aa4d678aea110c6914721866e1c825d5c02f00562eaa6b2c58508ba0d9a335c7110cd50afe2cc806d06e90af615e82f9057d345e0ff8d168e5f080411180e30d4a19d639786749ac7004c00781949ac3003c0cb436f86720dba6afc3ab013d0a7e039837285370a7c179829a9abb137427e8526998701e46614d5b830214142414d59828e13a42284d5788e20dba6aac39b1aa715ac2d1419d864a19120ccc19d003606626a8cbb517ae068c5df4c95822a055a060c021018232526a7c529074e14aa6a6c4ff0a4d352e19082b69a9304540cb420d83fe00d41064d4782a60a62652c5dd0bfd14be0e88ca5099914b629784b90a591ace39a86b283cf073c0f34d458a02149a6a1c1d5039e035a6a0c41d0bd103de05280f69a7f081c11b80269a7b18ec2f44d2780b6349a152c2a5044934ee2c4836498eb165c2e8436586620d9261acc750c3230d2395c33100ca0d9a392c7250e5534e613783049a6f06d40cb4c318c2a30c269ac2f70606092a699c2050b2e1552612c05900b63092698c0fd0cc934be08e846b084934b6041869b8d3634ae39c86669a5310dc2664d2786620d94692c0830da71b4c39b86648de71cd43794d23866e0e8402283588bc715542f184cc9a430e7c2d14d1f8b161692399c30b0659197632e8732868f0cbc1a34d1d8e6e1b4a68dc1ff0419214e429884b02e6210268cc58b0b451a76338869c8bbf177c2664d1784fa156c01c820e9a2b17ec31a4d13822a0562688c3b709a60f22687c5070656191a647c323191d3436281860f0c89342e0e6831f02ce07ba684c5f70be21552683c71b0e3a1b0a0fcc1d103f134162d8815e9a07118c680ccbf0d2133fe275863682bf18d431b85dd0ade15520adc15b0026057a050c203008615dc147821c813f0284007809e99fb01a404f4653809e0d52328c00d0ca6194267dc5b5077d0dde03b83768d071cd43414377867211f42cc837699f30ca43244cf78ada169a671c55b0419112619c8ce2887b10f422484cc99eb09dc18242b984de0ae21b8c33906e133ce19b820300a2009a678c41b099933be11a824a99db2b142664ceb8af201441ab46cf8e221b3a674c7390d35339e2ee861086e311cc1c7837099cb0e442c78cdc99c711cc1c7837499c30134149815c815f07540574cdf86720dc266ec33906e5336e2ce826099af0ce466d46618d2e1444330871e8d1b335c346469387fa197c3494cdb8b3a0dca66cc4030a4d1ba627984d507fa14443748cd78e7a1c4a66ac151027e009a669c13b0296009a668c23504c9079627481e4999f13942274ccd86720dda118c2050b3a08c2665c41b08a91b3636686718e5e19c2664c73d0dd119ee392867a998f137c1f546af8cc21aba662c7390d95330e2ce822e99831c4c37dc73d0df51bb634387148cbf197c3764cbf8cba1bfa381c7030e3a1ad265bc1cf196d32f627583f0990713b46414cbb8d5a1cd43444cb789de32da65cc1d103aa03da65bc31903cd304e60885d5182532d611a82608b5b16342d145ab8b5614ec2d64cb382aa0d3c22b47278cbe1c9a658c2c105fe09a2657c0d103cd32b61038209060932ae11a825099530c5c2e3863899230c6c6484ca78d7a1a1e39d8686994b04740fc46ab8e761aaa651c33b067a1332650c417085d327e20b8462993b034c1088252993709bc64cc235061e0c1264bc311028a31fa331c6630df6118a64ac1e703c60c440ae4c93863628ca648c26d0559323e0e8817f03f132362b485a28e4315d41ac46a18d3203f639b86a081f703ec00c80fc8d8b1984362464f8c9e1c8429c4c8b822a009a0fdc1d103f5322635d8c878e7a1a3234ac71d0d293216187824c9907073c06a831503cd3206279851083cb073c0a381e498ff073c0f24c7d8396135418581da8a2b073427a831d03dd144e28a84a90a25) (ReplayFast.packedGroup 6 0x30fe2478e9e973b30fc5ce837d189d3a962d983be9d470c6431a4e8d89de3a3274bc4ef1d2d099e2778c9684c7099c17d82629b13051c6c44e9186223a42750c4170e0d3a4e3078e9294a70b4c1668a529d3f051c2274e5785a6395a74ec3290c8d3a6e0658cb69d33138427f864b0a553a5e18c8c7e9d2b13f424985269d27061c15d4e91828a078271bc4dd1c6d3a3e268850a9d1b0c6431b4e8b86320792744c2e905093a1e091842c87970edc1e54e858b7618e26a5c2271a953a0e034809a9ccb138418b84ff0c960c9431b86450c8e16fc7324e81880e137c2934e7d818a39f273fc2350652099273ec0bb004d39ee2b883589cf3180c3634e778d5e1be2738c4e11ce139d61db83c69ce7192c31a4e7189fe39be32585289cdb1acc3484e6b8aea0d5a734c07104c9399e32586369cbf0c5472f4e658b26057a731c41f0241398634586f89cbf138c7174e5d8ae6087272dc41b090139660648cb69caf17b430e4e5581920782729c4fd092614a2728c3b707fd393e0a682989c9b01c40134e4b8dee142a724c0cd04a1391e2808c8e9c770c9c71d4e458252076a721c15318fd390620a86569c7f10e42664e3d82d60ab271bc4fd1c6d38ee07786da9c73126426e85289c6f122c2944e3581de0992719c59906e538c61df84cc9c5f03240f34e2d809e30c2715c4090b5538a627181e69c4f01dc66f420d8aca0832712c0430435388e02a807e9c43069c6ec869b0001322e0378c8a9c3f16241114e1d9a5a083208bc11704f133862238ce09c3700bc6968e069c3313fc3224e1780e6369a2b0c4290ac1385626b83ff0cbe1c22220c071088136462a38d909c2715e4028821a9bfb15e46fe4703855a1c0c23143f38aca0fca2f0c5e104f138462bc80511b95383e29184109c1b08b464d8d729c17012c1aa4e098a4604242084e078ab60832702c0a719f5021601880849c07153429e85fe9c0300ac6ffc05501050a4e02682931bad37f602883589bf711b423384cc9bf30e1c39b4df78ab237ca6fac56b07361cda6b2c04f1ac91cde02587369be70d241a384d7082e37c61e586e70e1137be2b1820c8b07160c1114ded8b061cd26f5c565068d0e462c783909bd30ee42dc4de784de0aea6f2c0831a62088a6f1c3a50b5137861d285aa87230e4414f45a78722169a6efc59d0459377602a8d9301031b4c0404ddb8cda02da6ecc03b04fa083a385c6f30e15375e2bb821c9bab09bc19082ba9ba70c3c6554dd182f604826e7c069036202722b6c56d0435373626085269b9735cc116821d1936086a6e4c1630c993526022839d0135085e0218216872f01b41cb46ff828a0c442768c7e87e700f41a4820f084e1bfa1f6c3ed097a0fca67ec58900ca03f4111473b822a33f46a4444184ba1cea21dc4410875371e28786570e291b5e03086d71b25371613782949b8709dc6a04dc1847a1552225c44b06b51b362c58d788abb15740518037016e1b341a34d1f8ace347a6dfc325060936f627086309b771a1c63e4db98b2a33326dbc32b0a0e07ea4fcc4df07d126060a081208ac315841a4465591ba27e40b4898081cb19540724db1808a15ac1ab4d8f808a01ac04e467585a6229232ac6750ca90fae22784c707d535a628381f69acb112c3904d3b80da337a671c32303e932ce58884cc99630c846584caf8cb21a9a648c05f1b390dd62ca83748d5301842c486a91a7530c62b883568e7b02e401346db8a0207ea354c6db0d52088a39dc59704591ce62ce83748e5f017c397458580c6161239bc3371b611cd602c82228e530cdc6b4446f80ca11ba391c3311ac91c760328d8e8e37184c618471183fe338a387c4e51965076e0e581da83d707340f541f1839a07c2386c4ed195d083e0ff820e83bb072c0ee41df8396077a0ecc1cb03b11b1e1628c9083e707340f941ef839a07ba0f6c1cd03d90886100822086cf0cc41b346978d8e1a5a345c6c70d151bde38e871a8d731c7437b465b8d72196a32cc7110cb11b6638886d88cff1c4433f46e78e521b9a36fc7290dbd1ab639a86ac8caf1cec32b46e38e761b8a383c73d0e0d1ac639e86b08cdf1ce4337464d8e6e193229cc7230a7112de38784b68e171c2c25b47098e1a12da383c707096d195e38484b6801b195c00646558caa0032326c64d0019196632c800c8cb7196c0064d89839e36226dac59506dd364e0308d929abb122c6ae4d5f837a357a6bac0651ae90a7e19c829e9b67157c1064d2f867a34ba69dc0651a7533ee19d8cfa8ca70cdc329437180ee0dc2224c077089133de2c88cf68243074c0904241840e0902116c20504590efe19d83be83c3073c0f041e3839e078a0f4c1cf03d10876101821c8433080c10c421b8406086a1aac33706a90d6e19b835a86eb0ce41ba4279841209e2212c33d0849085e101821683ef07440fb41fd83a207f20fac1d103e90d5e19b835686a70cdc1a9447d8b3211f2686c3251a1908c603c823099d70cdc6754ca989d632a26d8c3dd06ad36be20d847e9b5b05e40134cfd81ce009a12ac1b119f9093e12782f504a936ae1c68cdc9b5301b46d3c59519b90afe1ca833908e20afa1f2c57107c9326e1908c9a9b4b046c0cd46ff84f60572354c6b90d510ac625b86ff08c508ae10282b10b3608aa060c4ed018108be102822e9aaf16646ab4da38e2a)) (q (ReplayFast.packedGroup 6 0x2ab62eb8aac86eb0c0c17e8b6c84330c0c17e81d503a208645958b4919e62d6c1ba826101fe042c55f83f911390dd610c837516b21644679830305fa08b4777826499e736341ba82191a3e2d62595c37515f236342b38b2b0b3a1692595cb2b04322a3a66dc0831a62160a595cb2b04322a9a595cb2b1b42336a23dc05908f6160a66dc2191656363468f802b19672c745a5c0590106199407e858316b52cae10c837516b12b46084887c84330dd410c8af895230e6477a42198432378454842198606086417e8b4b04ca366456883a513bd2b4610c82fd098a2b442c6c58d0c912b466cc8b4b0606086417e826503aa074c17b8b2b049633cc5b482031b1a159c0e784bf0992169c11687cb004e0844026844f184a016449789db0106278c332813301fa37b45684c2595422c8c58d86d7156d2eae6838c8096db09847644b69805600c45514b4b9b1a159c10c81d506060bf40e880ff1aee0982595c2191b1a2d2c595856706060bf45b486b704c12da6764810911152cae18182fd080a2cac132888a969736342b38d970b911a7634e80b69657101465c42199b1a347c10c4a9396960df459d4a8d805e00ac54f459f8ace346210ccd8d151a2dcc1ba8aab15262cfc0158219162a08342b2869f0cd6167c70e8e0100b22b0c2ae8b208b3f0de41be8da71699086654985730b3e08642bd85950b2e30946f28b20843316c42b9820305ee12fc18084c91d8a086400b8eb50aaa34f431a4a8d86ea2a3457c4a958c762d9a546c58b1b1a0bdc181824b0ae616922cfc1d503a633cc1bc8da70b3e3464549459f86f2167c1be8d191699167e1bc8d19167d0dd66c6830303a60bdc0ea859f152a0dd45458cf304962dca545c3791b4e2a2c1c0837f16552a2e546837b15150dd654782f7060607540e9859f168e33cc1258a9506f207441bf8b57154e2eac5e38b4903fe381c70b83750d321a7c0858abf08e619ac3a5886d0146015456d8dc91c452d1e5478381166d2a5654a8ef2959f3b645674a958b3e0de46c6830305ee2d1c1258a9507020bdc18085d7162e2d7c5a0857107b638b41a98ad108862da414e827f13952d1e2cf8a9503aa074c67983810bae2d02441c30305fa07540e880ff19b60a7a2cfc1d303aa2a245798cb319e63494015859f11062a142be805b1a4e020c3338665198a34745b88b471a6e175c0848b410ab20d1c1e08e0f16d934de27b81c901ba175c5438b410ab20d241a38417078638525a9c5d715fd220e2cf8af3168e0c0c17e81d503a20e3c4418cdd0b3a098407f8108968f175c5af4b4580aa015c560844915652a162eb8b4e8b3f2bcc6598a851b1a2d142cf8edb0c762d4c3098eea8b3f36345798cb3150a2d140ea81d319e6167c5a58ee91b4d2d162d885730406131417e8b4516960ce42ca8555199a181c3224b459db62d52595cb3b1db62cd2542ca8915e632cc692802b03aa074c679857d00b6020c3328d1d16e211645428b3b03a607445a3863b168a185c3918b2b1a6e2b5a542ca8915e632cc692802b0afa349c02d80830cca34745b884f70cce33142ac8349068e135c20b83c107862a1457a8e0916152a162e581c903aa074406e80ff1bca0ffc12e86eb150a195a692c1d503a633cc6c685bb15522a8c01885d7155a3b6c7698aa50afa016c6928b709da700c476d8ed3154932ce5798a891b1a16ec18182f70496175c6598aa9153e2ab40178edb154a15f402d80830cca34745b88ed31de32a8c5b9c57116e53b4e02d857d15020724693808309ee199c7698cc5152e0fd46fb4cb38bae2bcc5448ef11966016c70d8ae29de33bc476d8afe9de33bc45894ef787320f6c77ac44306a53b8e7718ad69de7175c5ad4cb38996131425f84c91966386c2eb805900aa2d3c58d844115793bc670d85d700b201545af8b1f0aba2b02441c38f11053bbe0888cb8952b175c54a46d781460fe436b4d8b80c2362a774cd8d0ae6080c2d8830109923ba41d885950aaa18ec31385e8992b013c64a4b7387b60222564cac90b2e164c5934ac996d6166c5914ac7959218ec5634b7180b60d9a599c63b16652dbe5b98b6916de18ec5b84b739dde189c5b94eef8ade17743138b6d16523bb62d88d329dd7189c5a84ee9866e0ce41d84ee78ae23b72040c0810e453b962a285c89dc7074c0e88473032d3b86108824a9dbf15c41cc8edd87b60d5a2a5c1d303aa152a6f1c5671bc536366c68afc9db70e3c6d34ed980ae068403f4ed7814602da76acaef06f62be2769c05b03aa074407f825d15423b462c48de49b1b3634767c5d915f13b2e291840a9aab162c6aa4d8d9d96363417b84bf0c7115760ea81d104ba03fa1e2c3c50ab9358e1578d629d9b13d46274ecb8baa2bfa764c1d503a203fa762c1d303aa3b12763cd3101053b1610d82030a82009a761c31d065907b60b481ec9a2b139c1898d149c23167403c8e109d8315c42b7844c8d670c6c154832d0d661afa75fc5b509993af626a8e449d7732dc0238e969d73062c0c780269d6f08ec13243cb89a60f2a75ac5f30bf21552759c3230a0a06440fc4eb18a8e14ec2ff43ad87660eb42c78ccc9d5f0c8c0bf81f48e0314140c081f68cbf0ff432f87009d5b14140c081f89d570c8c0c681f49d531a342894ea78aea35941ac80d181a207a274fc4c70986120a627c66103e1) (q (ReplayFast.packedGroup 6 0x1e60008afd06060bf403c822b00a601cc12f87d506c908ae03c8001003a2bf41a3822b163a0164237422b86060bf43ea822b04bd0d1e03c801d068e01541b2c0830cca03f46ce8ed280f3000419c8d97003a012403c83650cce33a42ae86250e222f1a312cedb0e222c4a2aec07906060bf42ae826516d9157606e834686cb167403c808300aa0d942ae83478bae0d1a1b2c055168a2afa1a3c4cb098a12fc2648ced04562d6a0ffc12d041d072602c8ae480f708bc5874001803a01ec00080f5805200c40178afd039e075429880db049207fa000c00115fa03d402d80830cce33140e483c1068d072602d80830cce33a46628afd0162073c0ea80db04921c440e481ff978e2c3c76f8b1281eb2bf40e781d516920f846a1810301b62af412480551622020c34d871080032bf42d8800f03fe00041e080c701ea33141a3c7cf0a6107fe024800f018a03d4674871115c503d607a8667010503d60ea81d100b6016402a8b1b157a097407a40018092011c02580b103a207fc33380830002016c02c8057033e2cd45668b1116362b642ac8e211ac62cb20ffcafd19d207fc5658b0f0ab6083c2e4827f0ade2d0a0ffccc515fa0724566856116a215bc2e441c98ab20cbc0e4805b0afa020c69386651a3a0d9c1a386230c4a2a0c0ff864e80f700741b28a8501622bf40e4805b0afa349c04186670cca33146748d1d06ce175c5438a8d068e1c4403d434789ee15645408346951b2a1c27b80b10392012c0248b41162e15646f58a81876e37ca328c249178d14c61f083e7166d0d9657e8029006200bc2eb807b839e07545a0807b162d08ae0818cb880f70f9c12480da803b086400e807100f63b4c10c801d00e201ec57e8ec504560d94298802b155914c610c805308dd0d9610c805315562c845b1802b19b508ae10c800f16ba08ac76e8b4c84570dfc115407b9d8a08640078afd06ca01ec5ae8b3f04562d3203dc01d043201c476280530a62194410c80531d8a0074038806f0a622a0403d863b15612a0601580830cca03f468e8ad30e463674593863b165114c65408b4c86cb3b1400e8365043201c40298531169a194658d86511b3914c610c80530a622a065558b2100563b42298c21900a614c2328c21900a61a9c335808300562a72298caa7163a00ac237cec71b390d965ac837f169101ee5558a9b15422abc1bf846e803b3b14298807b003a2d32152cb53098a0bf418084c90bd2189c322401d957a2a9457e822b1c02199407e8c91163615cc10c801d001e007c18084c9150a16c42cb8d33043a0d945aa422b96920de41c08e69166901ee2988ec50432014c007865106fe15f403d82a50056020c69386651a3a2a0411585d7158908ae03a8ab30b9608aa540c21900ea2bf42b9801d001e007c18084c907f208ac56f85b10b2e34cc10e8ae106cb3ad469e422b80a61c8c10f8ac915fa15cc007801f060213245408365043a0a3c11585e91dda2daa115c01d003e0bdc25f822b0c763412540cafd0c322dba1b2cb2f16662cc2152c57d06fe2bf40e48a81152e3b243338665198a34741b2836707ea0fdc5548aa71dbe2da46fb8aa280f708640078afd00f62da40158aa71dbe2aa203dc07d043201ec2be837f00a6132c26284bf09920744041866501fa34741b38459151a2adc2c18d7519da0a840cc8ac70106199407e82a5158206d455c4a8d86fe086402980830cca347407e82fd0606097c6c9837f15fa131417e8c91184a16c42e88ded15921914309862716491f3e2ac83468ca30864029800f15fa2aac0158edd0106199407e865115ba01d459085890e69194657e8ac3155608640078edd0dae2d8c029802b0106199468e8723152a2d92298cec50432014c57e830305fa074469a8a8d16ba020c333866519d23474774833115a2097c113826500ea1f3c58a8aab15862b740ff8e1d01461944298897902de0d9a3e7c3310432014c54680830cca19cc68e8d350afa0d9c6ef8ab5153e2b5405180e302de05cc3e7864c9bbf0864029855b0afa2bf40e48e1b15022a5c6ef8ef1154d3ba65a6871116212d7669a8219001e2d741bf8edd967e2d625aecb4d07022d2459a8b7315092cfe1bf837d16ba3b7c59f4ed9956a364c58b4ed587f2349a769cb210bae2c8a6e4cabf15b62a9c58e8ec90056028c6e44ec99c022a72762c21905fa01cc181807904be2b4603e8ad09cd30f6c6754e158b2a1742117c0491c2908ae18182fd045639a41174e158ae6092410d4d4387c2350a707c10104313826007803f0431150e0e981d50a8537b62c985d09bbf016c01880831a4e199c33283f707ea331468e8df316e137260b68664952315d45484da186fa0d926ccc107007e026a6cbc1d303aa081403c80269a5b159401e8d2d1a3505b6100867301fa088c11080e30a6a05b43264d8d893a124c1b7454b8a96337207fc00f01fd34965ad8583163933ce644832c96770e0459d4b6d80f2377a523c12b148d2d4e31d815e8fab16546bc43c387861c1a10ccd8d04322bcc4e787d48a8715042a18026939f15c4022839d1db91f5618182f70faa080c12587c48fab0bdc18182190faa010c1258cf316da2bcc5758af5074e273c76a8da716a51f560ea81d3004e0ce45b68af3043234943ea8d379daa2baa692c3a715e933ce57c8b6d95e60864595c3a90b55) (ReplayFast.packedGroup 6 0x93425f828f0c712c961bd8b94953701a454d4b2383f201bc0fd4b2180d2065258fc42509992aee1948aba963b0c9c64c4a9389d22a4a58dc31b05960cb2564c60f0c912a0e1878a8305292aee2e785cd1575095e19081d102fe0f4c18282571ad10aee19282d904de05fc1e982bb0b362b22314c62919463ad258ccca302bd2c5e19485cf04c22c562cd8a94962717ec2294b1189761202587c1b503f12bfe0c2836b09092bbe25d84c707e12af61048abc95d708e41824ae582fa36b2571c06701352ae606a8ab895c305e47314adf82c235b256ec1c71d06070a56dc48f0836356256cc1d304e23262561c0f315852b261e9817f159208b256bc1fb014a2a8256ac507191d2b4609e814f004d242e16b82cd121527d616689f4959f0c7416b8cf308952b361888d4695970c3c17f828904952b260388d68958f14ec6c24ac582d606aa48ac30504721742469c91502e6234a561c0f1004d29c609c8026936f242c5388169136d2b0613985e8957f0a5c14c804d04352af6138802695770c3c64c8cad04e6155255cc4ed03d12ade117829c951b18345464ab5827a009a559c3b907760902558c3290c1a1824557ccad1b820c12556c31d063626da2b6c0490ad92aae0388d72846708cc1294aa984e60c12553c53f0a761842552c305195a08e42aa4287861e0a1a551ccf31a152a860fc81fb00de03e254fc04b06b52a76350820e9537019c6b44a999ae237b46874a978422093a229c34b0936114a143c24d050e0c1254ac50706561922549c15303d12a3e2e78554951b18242aa456589d21592545c2391bd12a262e68de8950f0c8c18243f38d2e0fca34dc3110d352a160b984f903dd2a0e17f825295030c4463f456389a210ba060c0110181152e2ba854a80a7158c029489d80b6368239cc3251d251cd620d8c3e83db13e40f64723861a391202fc05f04451c360328e1e8ac300ec2b046b7862a38ba34dc4e91c85197e19c8d5680c7018c3914651986a184c30b8c328c9f073c386422b8aea08aa312c4ef1d45169e1d18db08b3f073c18c86390b8616f426684210aa9164626985108b0f1354186850f0dda3af22c0cceb07ca092a2b2cc7f03ce029466a455d82a207a20cec4ff0339152e1a984ed1d4d14c60b3851488f713c426a850e88df340c0f7444b89f205a40f743f3876e135c25b43e39a0e14421e9c17f06460ada1d5c26104ca0294726438b89da079a1bac5c719fd0d961e983e309990d1e2b78eec854b197c230427f80b23672118ccc519d20fca115c04f0895072601e8565069103d60348115035e066a03cc1d303aa01e2029c27f041d00ae2b88ef68053019c707400195ea014c000806d072a38242a5400180022a245798e0901ea00ac57e830305fa273c014821900d6019c12f8d3713bd03d602983a715e5014e0008a88805700042d583ab074a2a3a014c1071a85005601e85651a35000657e8029000200542c8822a802b2bf4000802906f2167c57e8015005208c4000802b15260a945ab402b95fa0054014823101ea0c0c17e826106f2000403e81c906ca0f941cf821900a60d1c085806f1a4a1a9c3358375005600b454c4375959e2b6a1a3c1d101f6227455f83f9169107266f0800081eb2d3c1be8b4116b63b7c5af402995fa00042b380f50052163c2d340f581ea00a60148aee81eb03d400a800115fa0ce46cb838b068e0724575833903aa074c01382031a5a2b8a1a3c0f500022bf41c58339002a365c18182fd00a601cc12f83470b1e35e21a3cb371a4a00c476340f5802a00a410c8053003e2d246cb807700e63722014c001005200ac01680f516d22a641cf8aa881eb03d4014c05b002a000457e81cf03aa0d1c1ba8029054a0f846a1810301b6092404186651a3a3b646968abb1b262d02014c375000200a4659437595fa347c000434795fa000468f834700b6020c33280fd15fa00042b3846f1aee0dd2237c05b0106199407e821900e211bc2c18b1d074a2c7a237c21900e2074418182fd04c203ec03e8b5f074a04421a3cafd0002167c02d80830cca03f42b383470d6e0dd61ae8e1f18490d1e02d80830cca03f410c807115fe160c57242a587363b9a115c5671b3500560008015005316441154015868e08c400a801715fa00042b382a5001e08640258b1916360df40148b2306ea160476a8ab6868f08c400782190096000457e8059068e2a4c237847b0cca03f42c182230b122d3a23dc029010511be00a80170ace0a921a3c231002a005c57e80010ace11bc1a3847b054b16c42c585550b62005400b82f7097e0a9223dc02916950d1e00782190ace0f841d2834688df003c10c804b0ace0de41b283e1068f378c2a285c9018a0d1a1b2cb3706fa2d221a3c3e1081d08c6000858f0457161c57e407f8aca376203dc07b109204ac42e407b826604b441f401d8b1e159c2d3400180fa2bf418181cf05fa0074000837907ca2be41bf8381168e2cec2988b3500f6003c014804700922a2c5658b0f1682220c132855b15760154497822b00fe11ec3338665163233a433e859d0e7208c4107844908b20a84092817715ad08ae0cf81a11dc501ee19c8afd039e07546cb80db163209242bf8b0f0e6a00bc350871080f3080c024802680032be400e8afd039e07540008079005200c4017853100f6036c32885711bf1)))) (q (q (ReplayFast.packedGroup 6 0x3e612e80f88b530ce45f783790a9215042d48337180a0dec5f247bf82ce05ac3df4df38a0613326f5cbe517de0df45c04de9864e07ea6bdc4e31af52c9629084cc96170e04592451f96162bcc601851f0a32328a6f2c6890de610b241ac50f09e613c441a4d7b89fe328a585c523161635ea40fc4f3103d35ee28b851d19451b2e2ac83810d9635ea0dbc53b1dc9020603581b680af015c04047438bf61d0a6f1cceb019a384a6efc03d06911b2e3658dc0855301646f240f58542116407a420184020aa22fac4450be937662ac83811af5375e03b84730712337a042c38101091a862c4805f002b1a8400a42898a3a37ea08bc289022d0ad617f82b49ba304ac3278b2e9a8f0c846a34dc9859a2da2163c1671a160b1c3484b5f851e2d7a48ac30f1932245215bc30105fa0ada352c05f1dae19c43524dc180b2020a395c5890e5536fe71d85d09b4713942264da19b461432558c167063e19823a1c26f05b2393a315c3270a0e36dc0fc8179158507ce26a8da11b82135426888670bf6217416983090bee17c46df832b0a0e07443a18745099e340c5b4885f10b62a3c687864903e618ac5584dbf89aa36846df8dc1995221626dfc4d510aa0c7426888670bf621746d8c30905a635d61968d038d861bdc28948698b1e0dba2cdc5d70c3d09a6759885e83e70bfc6d0870305e6133c26888671b5a0be43a187451aea17942aa859b04d203740f947038b7a37a20f9c601095612a417c826b0c161834434885f03e6215428382cd063607e40b0870283e712ac25481731a0607ca6baccf9152a140c42a88691aea144a6d6c5c30bee18e26bac31d0e26321c542885f04de2174621c71f0d8a30b61848c24962713c42874ae1861a076a0a6c14d1625220e70b888283e70c7c0f9413b82762b82544c23d1511014e01c805296af0c3475e473b860600042dd82f704a1167e277859e87572d5c1d5416d80ba05b2037c06f0e7530a61858c2881b7006400780da98532cdc0ee4b9f827235d25c5c44516892a7e2ba835a8beb110c14c444b863a112a2f4c2730bea17a2399c31d0e6516e61c484a487cf0f9c54f423f847e16e25c4cb8906f62e2a5cbcc2906fa30b25c8cc4317222e5c5cf4d9b898e12f42284b55862618e2549c2731a81080e1018d9a84e313bc31c4141802609c40a08b5493030c44549441f883e26026d0c4d509a6218a6b1c2731ac536761c08c3c950f07445434d9786160772621cd9718860df46284d9b840e09325cbc37b172d365e1bf83811871290626984d1148135d62118d749b27134c26888b296670c4c59946b98d721b0a4b8c4d509a613444b8428b861e0a2a6c2c3131d6a18e21f4c4eb07d1031e0638026930309c44c04d7584e237426b1c5f51a8110fe21f8e3e88fb2a54195847d03f12a961878aa49ab31bc42154a71808e29c26abc57106a52a7e2b88a9e9a970b344bf466189ea19840f74d47951a19226a1c26f1b7d34f60c08495090134d66628d7a9a6701b4087438b81960e2a155c31b0555349667981f0989f13d418e8c4e9a3f13c422f41f389f205cc0f94d058aa215042ff4acd86562b3267fc4e71a1218d25b2c5ed16c92c660b486910895060e0c182270579271e0e789c6936f051c0f448d391a626da4e3c4ef16311cd6274873491a7271c46941e1819e050c0f04ced836207e22f1cca30bc52b360e88acc855b0c7c1564ab9862a2ae20f5c16703d515762748315019e157266dc5051ad50a161848284997704b46504cb99d2e3aec0ae4245860a091465b4375862e0dd2482c2d305ae2412657c31706090fc627283f1195e0fba5b2c30d16c908ce105823296cb2d945b54cb39952171c31d860b15163422656c6030c392c9e19581d1195a2c9c31b4caf8696104a593c5bf164d0a06186812905021c8a61fc60f1ad930d62f3842304f118ce5b186328d6709b416286b298670b4459b872296cb04cc5b242a986620aa2566ccad15992b261928ac896db04cc2f68284968717ac5b6470d86462d0a154c065195e1c320f5c31f0d62321c15481eb043e037412f464f8c9e1a22612c2d30659196e092812f0cb50ad615a825e972b09d41824b6f808608725b6c20b05052dae18684d90266076a5b4c31b06592a1618f8a8485031a243568280855b05cc27c82ad1cda07ba5b2ccbb05092d8e128824d16bf01246eb4ab18c7a328c5584a8f8b9a2a3a55fc313157e18e25aecd1316a903de132826100e203da06cc019001e03625adc3130bf6139c31c429596aa010c14a49c782d6059c4e34b598a9a15143084b57840e08141304b55852a2d2410d4b5388361234272834b089906360c68189004d2d465a68b4f80ea097a5a6c26504be165c6b94b4b89ca33c2566c4eb19fe16f45934ab58c0638f2540c41b08aa114424683e48dff17ec56646918d22193e34181aa81831a6c18881cf09da1bfc32780c1156a2a025a4c2950aee0a62543c26f150d2afe14b8573157d2d1e28281fc87ff13dc66486fb07fe12d42314b4589ca0fa25a1c505032207f25a0c26f0e712cfe0b081aa9677141c651458d8b16163259bcca706592cd6301841708df13e42374b2f89b22cba599c4ef1d2e0a4431c4b3189b20c2c597c12b03b52cb6033806b04bd2ca60c18d4a85170bfc145824c964f35c468785070b262c62143c30f050e) (q (ReplayFast.packedGroup 6 0xe46628ce903fe377a401c07319bd1fb66488d311c451f9620b84f108c11f7626f84070a551f6602583e706b61f2e2ba86388f8f16cc05383be802f005c64547bf802e351a315c0170c551ec600b8aa48f53005c6c2479b802e2af23cbc01719fd1e3e00b8a708f1b005c5684787802e32ca0c6c01703191e0600b8ae48ef7005c54740c1802e03023bbc01715851dce00b8aba8edf005c557476b802e2a322b2c0170ac90eae00b83aa8ecb005c7764347802e0d1a2cfc0170b3d1d8600b8eb88ebf005c6694759802e3ad23aac01719a91d3e00b8e7c8e9b005c732406f802e01ba3a4c0171a7d1d1600b8d0882bf005c0af4555802e1552013c017004d1d0666e8545077d1cf65f88bf30c322f4a36bc10515c51ade0368daa8133043404c4231808a0d5208ac115035e0104118468d8d8a18f61628b688aa70b344f4455185a21efa0ecc12b03b1031e00b80bd018d153e00b80c30e7915065dd8b7903422eca03cc2d705a6236202bc0170ae63bb2012c01700f20862001cd8b0006349a00fc0131ac1005e00b85510f51005e01287dd002e0c7427a801f0a261c4c64381f101ba1d3473f874e803f00943ee801f09aa313c06e87c7002e39fc3e5401f803e00943ee878d00ae313c65e879a80af007c00b80dd1cfe1e3a00fc01f0a9e150402b8e9b1c1212e42a94629863a19822d4c6c50b0b0c2c6e445518aa2007a2a9c6b7192e0c642e48b988a6703bc757433d8de61b9202bce8b003f015c19e801f0e821d140e784ef1676328c3a485030a260ce43ac433d8a66007c3a0830b05ae0cf43a48549972e144a299c7650616007c3aa87a3165d147e6dd8714867b139c59d43398d1a112a19bc30905a20cb2159c3271c69065628287b880c713fc321401f803e015e3ee80258a3e39c200fc549003e15042d18509004a16a464784a50b520ce419b8d370a063882012c01f103e1dcc012879709aa0c2c2c3850f10061c543438c7d165e048c7178822804b39643f6401f803e0de400b8339004a041408383a718122fbc5d686d7174d00962a485410b4a2fec00b85d717fd007e26282b3003e009460e8c0e804b005c31e802515d22f6c651862d0baa2f62012c7dd032a0c4c31e8e090aa6153c2a482d70ebe0b3426a876f0c1e09bc41a87150d0e31f40918e2f0532128457a8628803f1314159837900ae0a8400b8339004a007c19b8a95064a192428181971bce0cf40ca8bd117a62de45dd8bd700c6161425086d50a66109c69a419585ae065219ec025003e065c5c28bdd178606940cac2d30ed5015e1598017004a007c02b8b8517ba2a540ca8bc3067a06943c08e4d0ec1015e00b8025003e015c54a819480af13143ee82b300ae101400b8a950eee0cf43d88bbf17760e9430b8bc0867b0ce419e8e3e8eef005c19c87770ef61dbc26982cd1c9e2f4c1fc8bda80af0acc1bc8339066e2fb45f18b7f177a2f5401881a500ad13162048e9886770c9432342b386720cdc2a485410b4a0ebc1d88405081230743ee82df002e0c9428987150d0e0acc25c84e70c92183c25042b385be0c943ec854905c209bc13d8017004a007c1598649098a140c0cb84a1058238343f242b38fba0b7c17085530a9e15242a0833b0c7a0acc30785e31c1212845698e2f0f0e34160918c7c8fb3005c1958a950a0e1f6260ec017183a300c1d285d7182d3226064824a8aa3005c54a85070aa12e66682863895fb016c69647d99b0207e23ebc7a316ad008e5c9802317311ee60778de8802f005c3e3402386f62e9200bc017004635ec27786b7078b320c2084023802e39846014017802e15242a085a515e6300c5fd863f0bb2328c3168bfc802f008c2a785491912008c57e83c51c1e1f7420287b90f36143438a86e3002e03743cd8c4f0f51005e2a785490ba20ca418b8e630b7608d43ee8541003e005c12f8dcb049602c43eb83cb0fb1398e11a85490a82007c00b8251049a040c6e5825e9c1f2bf40118cbd08150f1600f8219019a0f1420583a51d9e000257ec51f0789008e1e2851f062e153c2a485d115fa008c00b80d70fba10447078cab0c5a300a707c50908222bcc7078c0295fb0f1419d833709d6171c1ba83e90c9618fc2098ca3074a3b3c57e47e58a9e15042e48b5b0fc9388619d8337067a10ec21f8e209cc318fc70443c5878a2bd4730863f181d39862758ca29c1f18fc65143c597f20cdc5f28af51ce2104420585a9181e18fc6518e0f020a041c5d68ba7078a18b46034c898ba2205e0778db68f7f112c6448ec28f631efc40b81690f61393e62787609c9b05cc3b74b8f86fe2e3a722c6e70e31323e1bc8c8e9c870b5c184812d0bda3a241964c8f894e16a25cbc31d1a0e0cb22a8cc8f0aa12cee0e88b3a8f7313cc27a87b88f371354269879a971b13642f68ca0885f2dac730842e97132e245cb8b8c87e713ec0e6841707e6112a276c4ed019607a271fc50309113606012801f056636022a8c5490aa2184471ec32b1d59309e189829897132e241bf8381184d38be19b833d0bf6388627384549c3f0df45c14e1d84da0b2430182ac997b0cec19b85c7019a32f2707c5490a820ce419b8e0e9a7b141469e4e0f8b4a0ec2704c1cf09de328a3d1c6ed0a251e1e3af87a302d21e1a6bdc1cf1af5380625c86449bf3140c24043e187c217226fbc55f1a35) (ReplayFast.packedGroup 6 0x1b641b386a3198a1aa41fa83f7006e028c07c87cf04021cbc26b841702de0ac2029c0151796300402186d680a301f401ec5ab18020e946064035800600d460a839f181900d660080350732303201ac0031aca307c30c8003006a2f2c6fe8445181900d65ee8035170a00545e7803d06fe035a01ec015179e08140018d65183e013c01e8c0d088a194c1ac8e7b13ee14ec29e84a709be17b43d489ea807b06ec60640358006020400a8bce803b335c5e74003980200d460a8003179600f40288edf1819000e0018baf006a014c03e8c19170a00545e78c15003a2fd41bf805b1802386c2eb8ba9183602940818070803b00545e78c15003a167412e8d7880a7305401e89cf1801000e02f8003170a0e74600400380be0de40018bcb002a2f3c01a8c15176e00e402a8dff1c3603643338ba9183233a41f38053183e0d1c00e40d9806a01f62ec8c1480bf000c5e58035182a017c5c280550bb230641f28ba91c3601f42eb837f001e306c6d38bf480bf011403e805f1751035e66b8bf480fb156c051869d0bb20f046188c1880bf0f9401e4003806a30545db800300662ea4117803d8bb23062001c57900a200d460a8b0500062e1401e806b007f372c2cb801c807b000c5c28579006a30545e78c910d4619bc600839d19d61cdc1e08ed71751000e2bc8051006a30545db8b05007a069c0d08bdd178630340018bcf19221a9c3358dc118020de41bf8ca317ea11b47134003855e330c03a8d7317ea15ec2cb837f00060fe460d403d960a1fb45e7803d1c222fd201ec03d06f201f402880dd0bb2377460c8c1b18022dcc76f83db049204247388410807b33ac2ec8c1907b6300201acc01073616aa017cc8b003b175c60d4015802a2fd400e8b85005701b46008c8b183633942eb8c14803b00545fa802f006a2fa401e8c150b1e3034600844907222f0c5d7801d00562ea201ec035007a2fa201ac059002a2fd401a8c15007e160c6488c1b175e385c1c38c00807f00bc35180fd19d207247038df706f22ea41f28c18806b00546a98bf4803b00545fa80351bee306401e8c15003a300201ec0590702083a00ec015003a2fd201ac059160a1a6434f80fd0cd6160c1118dff183615ec1bc8c0d18021d541b78dfb05120f7c205402b807a0834051816d0d310056032803f006a00545c2837d18022fa46068df51752355460d85830baa1a8c60c8ce9005637bc60f40158b12019402f8be9002a088a02fcc01007e15ac01a837900ca273c6fa8c19175236cc34c80fd0b06346460d4035807e082c02f8b85180200d41d480d717d2273c6fa824f1121035e01f805f170a30041d4803506ba1c7407a825517b9017e2c4802f055100fe60a803f022a300201fcc150b120de41bf837b170a30045f48035007e011404d8e0700ce1a645d780fd00bd00fe60a8ba9022a0de41bf837b170a2fa46068035007e0f7404d80d701b2382c2748315088a31fa08ac065022a2e14107c1c901fa09fa0e4c02f0cca020a08ac55b19fa1a6436485d9183230844e78be9007a072410785ed0c4e307a01ac589020e04145d48baf006a017c35286a10d460f045f48ce90b4e1c4460a40f581ea2edc03f86990d3e303468e86cf0e56072422c84270366128a07ac58900ca045435186d5044a03d4395471d97ea1c746af8c0c8e3b2f0c5ee80150e3932ce0078cde8eab029c1e88cfa888f3a5c5bc84471ce10db627481cf0836133474b8cb70eaa0f5c13884470e8a0db423f4271863209c2651c35706b20f661ec83cd1a513256009800f0335323e0e9874f0e751bb65ab86ed08f52e56190823504be089c18b8c8f0e9e074c5ca4c8f862e0c8411a873b155f33d45574c3f85a62e9a5ccc50317312e3668183369047139c4114b35863e2cd22a8c3090aa1076626c81d8826704cc5c64b1d83a22c7215ac2f905692e660c38c3e957b13745cc4a8b8a0a2af23a1c3130e85220e2758dac8f8f01cc44143d787ae1f1a2e0c5c11515322e1c98da88f0f1e1c1ba46b386121aca55ac2cf15692b161678ac488fb141c23e4b27862e2c9a644c50319f21c0c55d48d98a062aec32247c99d52112a149c293049d1f160a38ab88413192c46c4207862e171c72442038f8a081c1048317040616ec00087c9060930ce18a8c88983b13ec5724bf386f20dfc6d38bf68d3b00d434e8d1a97b7102424e8d4497b3136c61447c986521f220d8c1b1037a120a5e8c30b09b6076a5e0c50103f12cd60b98b34885f0c2c2174bad89ea13545d3c3e306592e6627e848b0a492e5e742800096f3192c31241e389de078a59dc43707a92cde27c81690d211d961868c3284cb09943b2825e81af006400780d695cb33cc0f7429984de0b6414c44b5879212d421647dd8a021f72381c23d0e052b8e0b4866095a70c9c07781f495a307ec5918564958713c47474abd8846062c2414abb8c16181c2aa40d1863213bc0a880d080af08d402b4aaf846a334402bc25f1956015c1254aa585ae3742547c451192a1132546c5030c851a4618e869103dd29c632583130c69236627f84e10c8a207c323442f966e2cba123c4d9026610ba121c243048e0c12369c58916e21b4c6e04835812a023c01340f9806e0d22038c07101f1005e0528047002d208e2fd8a8116b5207e2c986370b62057a2f8c4991ce10d1e2f8834683ff))) (q (ReplayFast.packedGroup 6 0xe143da8e3b0ff50e161b8838b1ce2192c2cf8385084e111a1c2c3830926122c2f143719ce20e141b885a109fe0e2c195843b08fb36dc70b847c88770cbc1988bef17c22fc42c68d20870b0e1424c848b0c960dd421d438587160cbc74c864b07222faa1b8c38b0706206c1b8879519061faa1b8c38b06e21af42c2880d01021faa1b8c38b0706206c1c287b30a02196c1988d6f1d32192c1b88bf6870b1bc41c5866b070a1dc42498499104a208459a8133101a2004337c3130a9d19ae1c58383103613fc32dc4df1cdd178e2f1877488730cbc19884388ca7035c013834f089d18f621f86308b3f0e0c41584990916167c3ba462b8bf632a22f1c82b0afa1e622cfc435105916763428b308ab705cc5428d0108c115361b78cdf0a76003c1ab452f8902166414f443b8fea1d9c21a87aa83cf073c63f81e71c0a10ea224c70b0859111e197833117ee11245f5438387060d1e223831909c6073c1c5832f06622de4325854f098a152c7468c3b0faa018c2cc85dd0c220d1c23b4385871615f421a8821091620921c1c3851ce21e24297857d086a192c26d831d0eca0e0c27d854d1012345441c454d891620c2297c3851ce214bc27d84f90ef2124c419452f8c960e0e3c4838509b607341c5832f066a0cc41998b0d0cae1c2436e86eb0dce0f1c2ad85d907f60e0c40e44398b420e0a1c2c38507820e2c219c64b1d32343c6b88593081e36fc2d88438870b0e143c28433088e1eea219c3850f0a0c642718c7f0246079c058832f066a0ccc26b83c90dca1bcc21985eb16f110e668785b50a9a0cac6b78d710a0207442708e711d7e18c4297847508721092224ccb306a90e161c2832b06521eb21c2c4ff07160cbc198864b0412112432383170626167437087ab0fd60e141c18b2317e5167618586c50fd218f43f144499ce202043d584ff064a192c32386450b260cc474c81f908922fda2c7caed15e2354c57d42fd85fa0bdc10444c5865208221c5c4c507151626165842e8b073a1c63f438b871613843258b270e950e2e1c587468aff06443078cda848f17b4123457d865e0cd426c812b1bca2cc22bdc2e3156915e613782d90e7115d618c82088acb0cc419984fb0d2607c21c5c38b1ce1156e19783330baa0f1a2aac4df19b111b604b81c08863025c0e2438b8922125c24e838b0efe1df459a876d09f20cd4198846d08be1bf421884d90aaa1d72236c6010c9606721c5c4970922156c378838b086b13e421a87050d2e112a1c5c83908da135c26c882d0f420c641c587568ab7125c248868f0dfa15942548435107213642ad4565892e12442b284fb09f220ca2b2c6fd0d1e10d441c846d0df21a2c598855b9a161e8440a85558632153e192820888db0cbc19a842d024604ac74b87a0886b0cd4198816908c110c619a84e10de20cbc21585eb0bda29c43b443f9886212ac21a43f78b321ada1f0c0fd03f90f7e2f5862087bb2d6c2fd8ab687b70f6c624837d18b90f6e1c0837f18750e7e1378c26826f04dc112439b8a02057c0fc439189c20e1c31b863105e20c4c2ba8ca51c310e1e1ed8d5686db0c540f34367865232d21a3c56f0b66017a101c20306d90c461018b948563080c64742af84062362154c2031911005e101801684ff080c41a425584062aea124c203103d08261018208845b080c56842258406153a063c203018d088e10187be841f080c315420d84061ea2102c2030bc50806101879683ff080c3c741c984061e320c6c203138d05b6101878682bf080c0c6411584061e02081c2030ef5030610180c081fb080c3bb40f984061daa07ac2030ac90396101859e81b3080c3b040d784061d7a050c2030eb10216101874e8103080c3a6406f840601ba03ec2030e5101c6101874480cb080c0af405f84061552013c203004d0156121821a80a735fc31a405189ba128a01fc311071500f61878d42806b0c9c657403189d618e2017c11300ba1932015c05d0146039200ac03d182a00d45f4801507022e14600837b005e2fd200ec57d113900560158bcf007a30542eb8c1b0b2e014460c85b1002a09742e84015807a3054606801518020e3c5fa857d1842148c028803517d200745c2803116062c1c5d78dff0cce19946938cc51a3a0fdc1fa8dd90f9e2dc41e084d7082e10446f880b1021100ae00a8c0100562fd41c78c0c805700f460a801d170a00d45f48031180200541ae83b10bb230646108627183e18645ee85230d961b4c213842908b22edc0dd84a0803b005460083a7181900566008c0d002a2e1400e803d182a00d45f48031198a1f3c1e08ecb1841007636a8667006a2fa400a8b85006200f460a85d71bfe306c5d78e1717ea016c2be8c0d06ce02146008459033e12942918c20802b00d45f4803d182a15641978015179e01ac00e8bf50afa30343e98d9f176e00ec01586d50bae300460d8d990b2e11046108ba91ae608b45d7852300c2028c1b38459093e12942138d89037a06cc1a489331baa1b4432d89ea805700d45f48c0d002a2f3c0358d9f176e00f460a8559198a33a42b08c1f00562f740de80a111ba07fc5e5402b80d600f460a8b051a2e2f2c0218577007d007600e8015802a2f2c01a8be9007a30545818b0700a230642b9802b17ea175c60d85b11802014c5d78055175209241f040558ab23244032857f0d4e) (q (ReplayFast.packedGroup 6 0x1b1438986fb066a0cc42ad8d1f0c020e2c409822d184a0c941618de7100d0e2e1c583f88acb032c1fc84d50aca0b941a3832f06622bdc57685b915e115961fc84f5019613542b2830b063a2e9c16682d3102a1d0c404456587f213d42ad87d107f2032c26a82e505da0b9c589871f0d8a1d0c61287cc8863126c218454b89ce01c43184377999a0ddc0398d68899f20e426788088a9315f406544cf81960cd4123427784ee040a224c30b16d1111e185817309f22b92222c3250c12192221cc42115810fe61a387da87cf09b41648b6487932a5420d85071ad2152424141fd8a0a03640fe4387861237221b8c1f50b490a9612a82af151a0ca470a40e586320a942a580e503c5092631d824883eb15a42b3827083cb13c40fa413b83ca362417982f1018602e409d42c7862a3952152c04f1aca39ec1384203883613a422485fb16b6054c4c083e508a903d61eb827081cb0f9c13840cb8f1203d41a38203107a0e1c1a3831d088e0cbc15284a90196048c163883b0b1e0dc440581450f061a440b3816101ca20621b8c3090bda0dc419642c782460c742238503068e054c0a3880b0f060cdc16386910d8220640b086df07f1032e1a384470a06078c065858f10461114184880a81970d1c065875a854b0d1c18e84470a060cbc19a82a50792202c184832d0d821afc36f86830872111441d85ed0855111618e832d0d7e19741a3841b088a17ac30e86210c021684413848d0906058460e8836888b078c2778a8104e110e62818347065e0cd40918445085a1e0c41d81ab02c2059c40c83f98c1e35ac2468439104d0f261a3832f066a0fe4091815307910fe61a381e310460fe441d4447868e0b0c16682d305ae20644058b410f050fe61a3832f066a10b409181e30eb603243fb42a5839a0d1c19a83330dde1be43628ec305ce0a92101c789088e134410183f90b3d03962818ac9064a183c18c81cf1a8609bc6f382c10522165c12c8ca9156603921fcce9b0ea5080e3c4844709a612a410183f91d161dd21fcc751002e1ed4414831d0a26159438987fb01ba321c3f783111a16203a101c3f908361e2422384cf0632073c4418503099a0eec1dc82550405185616982d70ed1178e281841b0656036454a81fd19b61526244848d1c2d1126277841b0bf6054c2468450888f1e242238449045a13cc27a80170f6d112616b876304ce1e22223c447045a13cc27a87b7002e1e22223c2d30f990fe607a87890eae13bc00b87bd09ea0c741fc822d09a613444168839019626046d8880887f30b4c16b8809192e1dfa1adc2cf06362e9a152c2a50e0d0b9619a8333039a13d46e342a589f620da0fac4f3106503d60fa83470f4a13c4152855b0f2603d4192831d066a0cc4330850f045a058438982c30df6347c30082e4854b07d43c2834703ea1e94278833506620ccc6b78db7054a1e72172cde7088d03d61a381f50f4a13c407a833506620d6c0b084610e0a1a5c36285150f0a05fc3c983470f4a13443cf84d30f320b946e4435b83ea0d1c3d283350662112468f87050d8a0d6c1fc444983ea0d1c3d284d10f3e03d430187930e861e44169844915aa1e12224c34703ea1e9426984d10f3e1e641728548888f0b4c3c8435b83ea0d1c3d284d10f3e134c3cc82e509e203d42ad831d0f261d0c612879083eb0d1c0fa835b0eb511161a3832f066a048c0a383c9885a20ea1adc0f5088a0d6c74b84f1065e0cd409181470b1e111c415435b89e20cbc19984d3079232da0fac0f51d160d6a09dc13b0b0604540fa435b888a11242c7838706b63a5c65b812301620cbc19a842d0dea1b9c00b87b51a221eda2c7c3470b3e20ec26b882e889311142c784f91cb2073419787f11d2e08ac0918aed0891167e26884d31055163e27c81cd068e0cbc19a8333107620bc74b822b09ae048c21686ef15da1c1a222ce9b0889160e07580e7004d156e19a83310ab511261978335066613442244447885a1bc438a8e8e888b11141a3875a888b03d47458753071713c4197833509a23a3c2c1822d0e2a18546ac40f581ea1d741a387830716134c3ba8e9b0e7d0e2e1a3878306620cd41c58d1f197e1c5c589438b868e1e0c27884590c061db41a38783045a0e2c16182d30efa1da413786fe886b03ac75543f99ade1e1207ac43502d203d421d878485cb0c243c8862b0f1508b619a83330a1e111c38982e705ca1c1a07ac43502d605a40b0822d09e20fe422280f50876163c26987b51d361d1a222cd6f0f7503d634d81610f5e1ffc67183191d2e03d403984448b1f0c241688447866a0ccc5d382eb05da371a1e4c0b10a1e39141e44445865e0cc45f0844517dd10d61168331066a13c42308cbf0e2e144a1adc0170f7508b61fc83470f4a20ec11684350f8108b6283832b063208b2115c31909de1f640f1804f04560d6c2b8827087f310d41a3833506620fe43d284470f09160e19a83311a3e3304561444789e23a3c38986fb08c210ee0b08d6e87f30cbc19a84ef06320e1c27884d11b42160a1c5c4d1063213bc2138347065e0cd41998e8f09421c4c38a86f1085a10ac09185eb03d209c41f38b3d16721c1a1c3c3470f82005e6b78cb71d2e005c6db42a582c20374152433d87920cf42164385870e2a443184383865e0cc42c743718d720fe21a3c34706e20e0c3a883710706) (ReplayFast.packedGroup 6 0xdb613489c2857b040c15441f58c1e2b240fa848484d31e8c5b541758bd605d20c5cdb70a0a106c0e884cd015615fc1958d6f1542062c54785e1010d091618d876483eb172c1ae840083d30ddc336414780fa07cc0a384f5063a144438f86c5185a21fa0ddc1c31091051e03e81f303d20c2c0fa814702f6144416987d70e2a1c7c5d388410d0e1b1418d8b6b0b722e6443c414783ea01f40f48147048a106c0dd424580fa144c38a871f0d0e1b145b58eb3019d051e2848413028d07d603e81e910e2144c38f86c50b0a3acc45041e983e6217442a886506120b4c2798ba7063609a20e2c37b17ed06ee24781b9830636da069c34f01a60fb20c3c4c707d106162098bf883070604282852f1ab5056e2388184828f3acc2d44035846a00d20a2cc2d0b0a21720a1c07905c22f7a03dc15b00f63acc16e8565176503965f68bfb06f60dfc5f1804516fd035645385b510f1033e4338585115902fe05f80cf06f6387a067cbf107022df205fcbe117ce0dfc5bd407b80f6219c4288129114d01f618a850306da01f420d84e90aba1f142478735028e2e6429b81e9017e12c46b6848107ee0dac0e2814505b501f61b6807d0af2061c192860f0a062b2418a81cf0a1213bc2d281430826039406a85390306174411a8cf500be0e6c1388577049e38140dc80ce8307061c2ca8597090a0af40dd8c7e82f713d4279887680fb0db4133807c81f708e4128407d86da140c28480fb0b4a050c303860b04aa0e6c0fa827100fa15dc1e284ef092a073c06a83b30a72023c067824e828705ec24a850315fe120c211856281f7144c38b865d01f61804303860b073609c42f5861b0c3a168452940fb839e0db471e85a50a0613bc284841301ca035429c817b062a17dc266842104f2021c07d82450c920bec23081830285021e11a8086848b169418a81cf0ba23ac413886250c8209122fbc3bf046e02ac23040d581aa171c1f645b9914221cc2dac31d1859050e18a8027019e050c0f4436d8a1216e40e78503083613a42668c830d3616d41b645b98b720a3443e45b99906140c0e78cb909de169429c446789e639420c2ca951c2e35a20bdc18502f6158a0dcc4cd03073a5c2818bf917c612540dd846908ce06e45ea8bed16fe0df45298ac9030631d415e45b58822381456485a98aca0b745ea45a58b7e380c138428d9d2e04f475d8cb7039e08d41948c99051a09c42e2859f8ee60eaa2c7c5b50afb02ac1df45699bda191a2b2c2cd0ac9159e27a89ba8acb0b5c16988fe888311042ad4563819e32da29bc5630e69051618a8145173e14da253c4a7181d158e7358ada8ab709bc1604549973a2c2c5c78c3687c31d2405743db864e0f82011c3db00450d361a68da286d30da402f45398042108c71844b1830a12c229bc1e9019f02fc0674535861230fa267c275195d12ce24a8afe896305ec0134461817e02bc25e836c86eb192c1ba443385d22d921fcc2290edd02de05b825e87d713442698a76819f033c01343c786160c244b0439f8bda04b42b1439b8b8a16fc02f438b8bda04b414243898e3e0c243464383861a07720f0c1e1041d0d6e02281c683c30c540f0423389ea08ca1a3c34706b5094e19482351572035418a81cf0706094c29f8aa9009a08721c1c1cf062a035455c8305022e094a017c4fb052d000e001802e8057000c015400d800600321bbc0030c990d6e0018538868f000c32c433597d60cce2918be486630c6c51d432f95b2326c0cd432389e625da177c4f306b50b962798912852f0b2c551423389e62712116c9670e46295a052c4e31c5231fc02383230736029436d41e5862e08220bac4b309620bbc11982828237128460740b7823602da065c2d7174d02de03a819a8017084c14b400989c23a645ed84070865001e27280c7069e0faa002c59906ed000e1fc80cb0616000c27981e507160e0c4084003800a000c06583f909aa143c116871505860b5c16686150d0e1db4682839e800b0b9419580cb07f213540e5832f066a0cc41998ead1ade07946e38af715da375c57840038bd6032c1fc84d5066a0cbc1a3850f0e2a1bc421583330396371c173868703b6077438f86c50e2e197437187130df60bb400185370016001c0028535066208b42c28c2505ae04d433b86790cfa1cb4338817508c2181430d80cb07f213541978009000a0ccc2ec83c7016d0d1e1fc84f309e20b94195834707120fe42798549099e07922a4c0cb07f2135418d88310ef217ec3b28804899f20441c5ceb305c90e261fc84f30a921de40f28e3d05c90e0e2898d071b9107960f283f8868f3ab441942e580061e9a0bbc5a90e3d000e06583f909aa0b9457b838b02ee032c1fc84d505ca0b9c27a850f0e2a1a1c0ed8123065e0cc41c18aed15e2110c2388b010c26000a153c503054d0abe281841b09ce18c431b85f7054f0bc417b82af1d7e191a0bbc17701960fe426a82ed05c905de1c583f9019613541a3832f06620b943308af715da2bc42388389094e1164583833115e2002c003819f099e05dc1538cd715cd133e1988af10a6e14d433f87310c0a0a84153845715cd0e2e1fc84f50196135419783350aca0b9428782e70e2a1c7c34386f10d8a076c091838b099e20e41168dc908560b0c40a85eb073d0e2e06583f909aa0b9417384f50a1e0bb433081610e3e))))) (q (q (q (ReplayFast.packedGroup 6 0xaa05ac0b500f621ea2dbc3cb10ed0dde1908d38848b0c5411a80c9078902d605a82451cb225e20a8c151027e059607480ed004d02d626984f50a1e09142fb84f50e26321c68587170cba1c5437181d709a61454627816502c6186c3f382d707be16dc01bc4d301be0f2c73a803706ee02d21efc5bb0bb20f7c138461b822e0c5411a80c9186632ac0f1804d06d239722fbc5f7022e09143898c870a2a058419081cf0632186c13783050c1e108412c855a8c37045c122871309ea0c7464381f101ba185438f86c5066e272a30ac321039e0c5411a80c9155d181e184829685bb0ca42818e9d0c8a181c2e78235062e0da41cd8632848b091416e86150a261c7c36289190b0a263230ac4f50b2213d426987130e2a1c7c64386870d8a342c314813d127d0b761228979022e0c8412284f50c1e10842e685cf0b221c4c16e8c8704de0c4c050851502c2156c12c8305097e2e5a16ec71f0d8a0b7418e833712790b7638f86c50e2a1a1c3898c87027a1452122c4d3022e185416e83690aca186c2c884f3135626d412289248c371c5438f86870d8a186c48e8387123d186e185872316d2269a2cfc9170fae25f216ec4d309ea0da416e850e86d30c5c194823515b20da425f80010e7616ec0628c850c720eac10985f302050da6194823506d2374c64280c50426167a16ec4f50e26321c685871f0d8a159418e8ec3066e0c2c4ac4287865208d416e82870b7600041b44615822e182619082350842173c18b831101da0ac40438cf504ea0852302c5cb08cd17de27a85908b831c8c4c545b98c02187a2dbca19156223b22d2cc090bae30122b9c573077d0856042839b04a2093c11c8749042a017a2c0c0a1158115ce2db83048a3f13cc2c844738346147a1c5c2d70715111e18f844687bb0c4c1ee40558ae601520adc47302b515fe03d88868ac70c74572455d859e32b20c6c319031914de18d8a348a63161445b452f80f6224a246c4d506162e9a224c2cb08910ef626a84d3129d04f61858c7d03463b0a08bc3bd11ea045c18e81470a260c1c184830b0e262804516894f190e01ec064853103c604f451a43bd822e13d4269851111ae1c4c64385310a062774564860f13c2172c18e84f509a614443898c8703de058466481cd076e0fec1ae8489082a1c1c1738146822f045c4bd414f846e08e41df40b58cda02d2006c67b001904f60e783250c1e140c564826f1a86053c09e89150e92165c0c9855a828f0b5c6ba4117822e280c08b801711ee254418587d705ae144c517871f0a5e1b140a3832c822f045c2798017140223d44a782d709aa0c2c3eb8ba7145a0c6c2978a34822f134c27985110e2633241de871f0d8a005c08b83c9927607d62c289fe822f134c27985110e2633241de871f0d8a1c5434380170a6e045c2b281f506161c8c5b48a2a83eb252c1c38948822f134c27985110e2633241de871f0d8a1c5c34187150dc61a1c2848117125e06a62c28b311471045e20d81d109ce37cc59383b7065614145ad85fb03ea16ec2d985c5089a123473a8255046e102c19f8a95079210e465784550b96058408b812307f606a45e3837d15f914de45d858511e5051606280bb02890ef62828ac90e1a172c1de452f865614140e881911592183c13789150b2e156a1dec0dd08cd08fe1de823e839307240f144838322183c1e4447f8ca231b2238cceb0b020932230c5030c761222226c62d0b7e38c2219c4bb0972120207dcd7901f50a4e2e38293195110862818ac881f703ec2e8406980d201b472d4401808a2a7a1fec1a516e90ed626483b487ef0fa463185d718cd0fa62ea85d918c90f16128857304950ed661a8304869b1a0c59f41c5838a305a06ac30f193901ee43e807b01aa142403d887d08222bcc1a683698a0616fc2e2877304aa33e21a6c07b10fa14242088bfd069a17545ff434d861e0ca411a8af31552040c109823519090616284818483eb106c2fd8b5b09ce140c2df85c5089a114412a8e2d08fe10e41b441bb84aa2a3203ec63b00f9062e2fe834c82f7106c23f80771ad5051e18d8a36828b03646b740d5995217e42f982bc819f13ac106407d8b82095203dc07b028a0c2406a814700fa1c5438f86870d8a2d5c1c385b905a63b0c5cc884080fb01f40f98c81019d051e06a8145019e01f442a831d185a1b0c37b83e881ab03540a3417589e60edc1fe4147828a033c0a3807b091a01f41f4871f0d8a0e1c2bf885e828b033c0a3807b091a01f40f9885d061605144388c810e261c5438f8c870d0e1b1428a8c7d1d86058409182c305ae06ea0a2c07d10ba035603d841b03a2141427384cd076a0c5c0678147091a01f46db818b01ba34f41ae86e8819f01f40f988a5061219d4067817b10ee0f8c76140cf80fa051c03d848d019e106c45288650b0e213c6ad857f02da22ac458831b028a341c2c840cf80fa07cc03d841b028e123445288650cea074428284e7099a0c5c1848db70afe062c05588ab1a7a356c18d814504da16641b5860718521aec35e80d7073602c4355817508a101ee03e887f10ae01ec06787150e3e1a1c3628b6b01a9033e03e83e9078901ee03e8147078a13cc43f88570a0a01ec24a818107d21c4c38a871f19921a1c3628b6b019e36dc06e81f487d307cc64043c590ca22d44528b6b0d0e1af433a84331859) (ReplayFast.packedGroup 6 0x26ca070c0fd002e038407e81cf005a02d40a981d713fa076464d82ef063a2b8a0ecc44b190e1c4c5208b1283af264464d899c81c303f401680b503ae07644d4822d01c107660ec8512845b39644c841d9816a00b419c81d7937e296c0d4c31d171903f601680b5027a05d449a89fd08f61c543438c7d1662048c4e8826f163a03f20bac02d016a24d426a817516261c54343872313d905d652d858702c713cc539413d805a02d409e89730f92248a09ec02d016a04f423d8713190e112c4c1413d831e26fa07bc36106c60d1a071ccc1193d03862a8887480c30c7c301846e80931bec64f40378252193a016c02d002e134c05a802d006e13c428787130092321c2258978809302d4016803709a613c42878713190e112c38f86c50d6201241ee8e5910e501260168319039e14241928049046a021c72c8c9b04ea104465b8cb9180603dc5fc404989a613c42878713190e112c4bd403780920b5c26982330a1e1c5c32e87150dc6075c51487f3132e0c74627866101c2058c1ef803680933964443402d827a012405a894709a613c42878713190e112c38b865d0d061c543718cc91232250c16b893b10b203bc6b48161035606b401685cb0bae16e454a402d805a0edc278846707f601841af80830cce1994662867301c6028c1e58d110bb2145209ec049016a275c278847b0e2a1a1c38f86c517a2048c1858b1b1662134c39186e3039605d44e480cb05da06a430d838914120edc68a813d16b506a6283832b03a2012426989cb062609bc5438d2b04760efc4e983b70cae105426684e713a905d63438bd102462cc4371818f0616072c2698509132617044ca83b70236032c5ad82ed027b390419f4049816a04f411681d10656141c0248175125e35bc591832e82eb074426984f10a1e1c7c36287150de21a1c389830b03b22c6c0ba8195193622020bac4d30a1e1c543438bd102461c7c362830b1636072c37180fd035228dc0a38d1516b60edc1768245067d03f618b826f04060a742fd89e2809308b40e880b5027a0c5c284847302ea08d40438049016e03bc20885a8816f0cac05b8d688093074418b8087046a141c1958cf504ea2c5c1cd8cab049a01241ed80fd056905d628381d109a613c4287871f0d8a1c5c34187150de21b8c355871319920c5c4a88949076e0b4418483370a5e0ba417582ed12a6371c273841502ea2c9c26681ab029e048c19f824d168618e219fc4e7067d11ce11684d3016a04f4278850f0e3e1b1438a868706161c8c6cb8b1b016211cc4f482350656074418b8cf519562c5c1cd447389a6143c38a86870e46276a1e3c415099a053c128833f8b76189c19f8e74845b134c05a813d09e2143c38f86c50e26321c22586b10a12167c1e3891b045a247c1eec31b0af637221e3c30b163625ec4bf822d993615840f3c41115e504f644384d3027a079c4f28195865607440ca41e7926e063c4c2413d910e079c18d831d078e144c38a868708e608b4279813d01de0c421e3c233135a161c49441e7878e051a07bc0f709d218fc0f3433f867e11520bac16108b635a406e817482a709bc0a983dd1301065611a80ef032a35a2302cce7152917de16f8bba8acf097c03a8da5195d158664d82b101da0c42101c30f150e08dc192826f03a22bac109821101f2057c54a84411ad107660e58417165e076409582028a5f17b465d45158ac21882239c9770e46297a216c23b06ed0f0e34d84a1177d0b9e3588ab48237345408d4245882a371a101c42d05ce0f0a0cacb4f065d04f6518858712a9045e0778b5115a502d605a813d109a02d409e811709aa1344461890f002e080c466890102ef0c746d84117827a02d408b81771186073c0ca88cd09ea313c28880dd0e3e1b1447582450c2a39fc4838773070e24020bbc13d016a23ac09e80b5022e1824486890702ee3202143c4f30acd04f605a813d0a5d064e1848a0c827b045c0ca813d016a064c72c82870612285c4c88a0d1562080c177c4d114450a1e0a3826b86360c744d94193827a02d408b8e5913220c740c98b8d141904f609e80b510c602d409e807b04d6063c43a8eb309aa22a417788b0831f0c2c26a84f5063a143c5d384730cc104f608b80b5027a03bc386818f05ae09ac68181c884d70c2c4a041c996d2285a0c7c117027a0c9c0778b47031e1c3411a8b4c827b045c05a813d04d60a1c49189b306160722143c0b509ea0a1c28a862c850f1c4c643860484d7045c05a8329027a08d418b8369050e1594574830504d617dc27a863109aa25944ae831d0c0d18c631687130e2a07ac34389650e46295209ec609132204f428ac4d5128104f631687130e2a1c7c64386870d8a145409e89408c5b13d428746059322342c50b45f792461f5c4d4447589ce3b0415740b588ea005c05a44758a12045c05a85f700f6104428283271b6e07e475980dd0a262fe4389871f08ea33243628cf90c0a186e4a18585143117de05a85050f72045a1c4ca1b166224fa0e4c31b028d02d605a81c9108202d40e48117118a0da430488cf1192232c112c4f3071216420e4c0b5039201ec42241c9816a17dc46a419389de0c640e783290a06183c2108d430b9a08ec12c85390ab6064c11281c88bef134c05a84f50a221c7c362811706d2182472c85f7117e0e1c45e45f78aca1cca092c12f024a)) (q (ReplayFast.packedGroup 6 0x2a5207dc0cd0525036606685c706262a0c108820701f608dc2ca808c818717ec5ad841b06ca332a05cc4f105c9024e195870d0842183c0c88440800f141c0e88b4b07760ee420d818b04aa178c0bd8a8b02aa001a046c1fd01b212242118582810b325c74880c301720482020c0470082042203ac4e50ca5015e027835680a7004407f403581260234013402f93b20c5c01780cd0b8e32ac4f3402f93b20c5c017805303a2279c11a82b301de0c9c01a8aa900ae097c56c80c5010a165c03a839b07b604f425c8b548263031454b4053805e04c44f38053033e27641b482ce826300bc4ec856113cd02de3098014805f279c177816d00a6067c48289d9046a0c5c0a2831b026229744b18a610b0a0c2c26d8bd9085e1af401780b114c61a1c37189af19561cec2738bd101de00d45938123016e30d419f413193ce0ca44ec8235026203bc6b4825f02c2087c359413184da0c6c4f3832900a6067c48289d9046a0cdc09881eb0d7505164ec823500a6067c18b8a5912d229ac26d826505d22ab414081d101de00d410580b7028a092a0b6c0f513b1053e0a784cc82632704132892a81bf077c09181c3037e025c24f405381be0c54029813113ea27646db8d6f02f2160c2e380cd152e36dc6b781790b060244073850713b20cac5918e3d062e171c0668cab09d632a40e885e115d605b4758858d05ce035c1a7840515de113c23e81b5171227ea0b6c5d10c0904c64ec83170b8e033465588fc8243045425d84b903f207dc17c80eb0b0607fc09040df862a014c4ec8317019a171c65589a5063e276418b80cd0b8e32ac47e830b13b20c5c06685c719560f045568a4b0ffa28f411684fb059a161452885630d761af40b08c870d0e07c406f816d149e13646cb81db0262000c6ed416d8a0605b46b6431f93b20c5c06685c719563a6c4ab431593b203d44f342ef9cb22762070c0e119b90bae0748eb685cf031c15a41ad825206ac0d6803685c7025c24d81c685af18ec5498102835b06b4340429786360a5a067c4eb16aa033c2fc85cf04450b3e4698199121617da050c26f157e0c4c19485f901410b2e202849b06960eb2163c1331cee085215ec5070b7a170c15582231ae2040c3138dc28573364422242b587da0fbc1a783bb004d0aa615485bd0b860af412a85f308710aa62758b551512033c2fc85cf055102862f982ad02060ae4381822901410ac644184eb0b9a173c1248103040201c420e8d410c7e00c422a830106c90ab627582490e0603e2155c5bd0b8603e214fc5c3019d00be18e8a61005e296213ac2e30559099626d876484270be40ebc2ff04e60992029c05300c2075c4e08a27022e29120ebc05300c2084c72c897504ea29ac0eb820914f60b7452241d784ea29ac72c897506160b346e482090d7629ec3588503148a0da453a8a5d09f60f9c136856314f2075c56f427581ea2912109c053144d045e11a8116841b0c5c11a824d19560ca456c82130756173c2e68773097e083210ac30d16d9002e13783170c1a03e4050800a822f14cc19381168293022c013405393b2279c40b8987065203d44fa8235062e0c74029850305ba0da41da814909b630a40588cab0e76092c22680111cb9075e300863b0556087c1b3405381ea052413a81d709f6014a0a4ce59127103d61948235062e0c4407682b101ea33d410a82290b9e0d9a09cc1390292009a121c4e7061a0c5c57081dd024602c422886271955014e11a8329063a0c5c5ec873301621aec655824b078a1cec643824303e2037413285e51c02014a0ebc27509f60edc11a8329063a0c5c18584db17b21ccc2b180b10d761af435f8cab0e760f146438cc90d0e1b8c32e808703e22f4406e81231cfe09942e587730bce0fec19f81d70412117452c8e5714dd09d653e820914d9091e247841b08e909162478dae845b28f44d28209859a111a0ecc417048d075e53f8b6b14c9008e2d5802283930844013419589ee3a820bac6470c8a36442c98ded0c2211a475f414386260822030c8e100c2050c471416389b6365a0a1c64b098a0c4c0a1415386ba0fea09ec28b16c5049e66e829f1a6503f6170837705bd03d611a8321099d03862ca8cd704c5018618b84c511ad01260e78315010d00de01b8722805b054c09380e1005a02d4284813d009222a40b580610a0e0b3c07a406183320f0a024c4f1002e03f40b18049019205d42558061132105d6558899080930b2c0f1898102461a440d589bd0d02180c024416393660b5c59b8123058e285a09eca69110e005c4df8ab107d626040648a24824f00b40938863027a02d4093888708f61c7c3628448827b00b409380e11151049e0ba8163027a054c13d802d016a049c4a08195129d06b62558662824f05ac278847b0e261c5c37d86830cba180c167855d193e2b14232861f08c606b4093805b0aae0dfc20c80830bde1c94334417582c613c409e815301c200b405a89650616135423d871f0d8a0b5c06581c9032a14da0b1c0e1005a02d45348973059e0c6c0b1848c81eb05ac27784f1039e180c28987130e2e1bec341865d08c606ac2ae8415024617ac26680f503c5054e0a9801702e9054e01680e1016a15940a980fd03ae29544d4806109562ac20ebc26b0aa20cdc4d986bb04da0b9a0a9ca69137e296c0b384f50612158a07ec16b02d2) (q (ReplayFast.packedGroup 6 0x17cc012407d82e6158a037c26f1652016409c402582060ca401283f904c501660ea842c8093007c0248a9b0a0e0c9c6768db701e204e41898059062603c454d832701ee0a543cd80fb008617e414d405f836635ba024c01f04ce007c02f804904de05fc16c8b291ad2071c078813880bf007c133801f0a0e0c9c58783130092016613782568093144c01cc71f0d8a27342c2892c803f007c13d805500b2158400f827b00aa016411a8207016a00e405c805f0192012456581e280bf01bc01c80c102421444389871f190e1b1402f8a8511b501be05a803911bd016613d8055003e142402c806f03ce326a037c039003e15fc060805904f60154146812116261c4c38f8c870d8a017c542884a80bf14c44654059803e01ec13d805500b2326c00f850900dd016600f8509018200e403d819900be214c5df4039803e09ec02a802d00b201ec2848039193601be57a805f8c56128202cc32915b20c3c06680590e76021a02cc30f046a033405080e304a20f1402c80268073007c13d805506522b64016830f046a0304284862b0b8e0aa406a8253033212840ac8af501fa354200fc01f006b00b446a401f803e00d42848d15094d00d600f887b080a300a00fc87b018209ec02a8039006a0c84137831316b617ec44182a90b7a0aac16b8d6300be08a42ad801f04360a740378262806b00e413d805510f6028406085090256066420f8035094a16ac03e8c050bfa2a9c05b8c0a814308ec07483bb017a02ba03ec3290332107c07c82eb006a12942d585a4806b101401a810f022203b4063405981da075a01fc4f1046500e6284887b018209ec02a812b09422bd403e831302620ab401c826f06420c4c6958377045209643b782230982160201cc0a1062604c41568af504de0c8469584eb054200fc13d855b179a007c10d8d1317922ed414e80390c4e17cc0678c070206130c2af80591702373c20283ef0202098a02cc059153a088203ec87b0256142425080c102620b7c5eb8d4b0a1212840cc8bbf00fa115c6bb8bef180a04f420280fe827b19541bf837b1702363c5f2407d97ae2f3415189f313de236c03e89f0826314ec29e829e825709ec15480548243135426988c28237068c1fe40f98206107407c40c1818209ec02a8db701de00b442140ff8a1212845fc40c3818617542eb8c68818731cc2ec8c6a8183141c18980c308b2074413d80551b6e030416f80fd047a096c06785c3044503066b780f301e20c4c19381d1065e03040508c950336050407f40a189d6028207fc79b16b903ee17f82730206098207cc63b0bd2040a07bc25d162a2aaa071c235061e3b8206fc0770119030e061827b0197205c02a40c3910e09ec02a82a9016902ce048814880cf044408680670139015600589da805707a476b400b800e032c4bd805510fa099c27a831d01860ef43148161005627940b98267077a143c38a8687125e12346cb82c301621cec4ee803d064a08e40058de6805713d413380c3077a143c38a86f10d0e1c4c37d862902c2313c18e8313039a281c06f893b0fbe05bc5e88163091a03ec091803301660b0c1378743064a0a645a4802b140a379c2f583b7082e180407c86570856117c2d78623068603da061c3c101be27940668ca90be617e43158267018609bc16c8325125e135431481610e76379c30687b08187038c0618d0708f5037e1338a0701f6099c503850905b21d0c49d84d5061611ec62786290e2a05840b8816f0d0e1f7c06f8c7d00663b5c05181e881f70f2435d86c3190e1bdc542847b1295038e4a98b351295032e065805481b30c2c5d640cb8af2144c38f86c504ce030e4ee8585125d01f620b816909a213d40e6850d0cc21c4c38a82ed190e1bec32b807d03d901564ed80070186015401f88d712f6063c49740c39116030c315802d108d030e284807b023612842848bf915ea10442e38ca9180e17e42f9828b0baa17646048c050c82162c3d840938bce09e2046c0051b722a52042c507065635f454a858d1b0d01f61fa87e4800f276c43e800700fa023404282bb077a252c1668e3d1b6e35bc4aa895101ba058427886030a161c4c38b83ff0cba166a046c07d000e00b400b88ba80fb001c26a8055057638f403e871f0d8a16144ee407d9626290c28f8a4880ab00b446b4007807e001c15d80551296254416684f31c7a36dc6b7895501ce058408a8603012201f44a980e31d1d01f66b785fb029a1c3c1a7894d08fa06d42d58b8880ab001c6db8d6f01ce045402a85c70261015600382bb1c7a03ec38f86c503e9001e01f892f09aa0c2c00380fb0e2a1c7c34386c503ba31f42c280b10246015403e85c7011a080c127408d81b223ca03ec4eb0626141c0e889ff0572350c6b78ab303122c7a02ac313065607442fd8b5b195216f44ff826f1a860a74120801100a9001e049807d000e2814046868718fa2cc406188f309e60c6c06540078a0a07440038b5b079e2d2a06cc0ff08f61c5438f86870d8a036463e40ff94760cc42c48a4c81f71354287847b09e6292206cc12b089228e2061ca4711ed023626a86bd0e2a320447b8449146d001e1898507065607442fd8b5b11062d2c0618b53000e16f41dd815502b6095404640c389d6030a065c4d50616032c5d382cd11cd01f665480fb0bf20c4c56685070656024c03e82df01b2) (ReplayFast.packedGroup 6 0x13d4001800509aa03d405e85110e3e1b145298732810b000c08b800509aa26e4640871f0d8a045c07a85851361017602a800500ba003418684f509aa1fe418e85b505a61af436185631852349434386f715c23204092405d80aa003402e8005061a1354649807d133638f451f405d95aa266a006c00d00ba001426a84f50a1e1c7c362800301ea02f4042858513d102160018317046a081c284840b000a135427a850f0e321c9c38a8687070602c4655824b0b7616842ed85cb06ce33dc5fd405d801a000c05e8003001a045c11a850901ea081c20585a10b560b6c6a58c2e801b002c00640498b0a2662006c00d000a135427a850f0e3e1b141858ec305a60152006c00312f614246db8d6f1c7a11f456a80e7022a0034205808501c900366db80e71ade045404885c719520034069834f1bd6378405f40058006396400281770092001406783bd000a033c02e891a8093001406f80cf123635bc71e8ad502c2012206fc005019e246c00283091c7a2b5402e89730a6e01f202ec27b00b9033e0018117046a081c49180f5124a089448f400580aa001418e84f501be16443898c8703de058466484d3189e03740018317046a0c440678959150a25841948e7f05ba0ed44af85cb08c20edc0a940df8006037c4ae80cf00a9037e18b80cd0b8e32ac02a40058006001448e800b019f000c05ec329017a2b6410681650b761714109800119310126024895509a6252c064c60301921b1a037c2d900dd030627282b4817b031407140b7805a0482049c11f0125002e13d800a805b067c01640a383a614e203ac399070901c6325839080bb000c2e380cd09d60c5c6558ca9001a38f456a8db71ade039c07580df02f2045406b805d056a0d3c04880d51bc206d4498893305922e22006ce0306563ac471e8ad50a0e17446738648800b045c0034003800a01c427a84d30006144418e8c428007000c0604005800600144494003800601c40028e8b001a134c067800500e2000c745800d09a63a5c65b80b102460c7427a802500ea284405e87150e3e02dc37186f10d8a284c65085eb04e216ec1e580a2801b00940c98a0d1446134400640bd804a284405e8a0a819f0c7427a8534816f3a5c65b813701163a2c1158495016d02f62698341017a1c5428584af095a0cf205ec6e30de212d2006c31d001902de259836b0762182c1b8407d89e230fa018c4d3162500162898031000a21b418e807c80eb009403a40a3985a283a03ec02518862232018ce9b000700c4001807101ba135462740759d1e2842018c03109ea000c06e831d03e2321c35d8025185a24f202ec097059500ce18e84f5016d003627a8c3e8007000c012885909aa01c418e8895001a2232015c9a90a3e26aa006cc431901000e001802b006601c427a850f0e2a1a1c18e866102c2313c213819f004a14240068309125a2e9c63e8d97058609f409180b10862102c5e382170215000e0158071000600ce26a892c80070f0421384f50a1e1c54343831d0cc2313c0cf800d125a31f46cb812f01463b5c33687c30005003602e8025127a1f8463e8d970066044c09a80a3001901c6002897880bf0b1403e402b805625c402f84f5063a143c38f86c5185a00944e5405f800a01c402f402b805601d418e84f5125a02de169848c811b0c94160407580560014038c0310a261c543438b6b132900c60028918805701c418e84f50782009401884d5189e143c330871500ba1a1c63e8d97022600cc05187e1005501c6002805f804a262a018c0251279001605e80050a1210445fc8031017a222a018c0b709ce141c1958b0f091e126c6db805f000a02f4079808d006201c468782490b26173412e82f30a9617241e98aa680e302dc05e800500be36dc24d8507091e03cc046803101e2139c284840d03a218ec0388437099a0efc29e85b30b5a0fda038c0b7091e36dc079808d017a00942478ad5154e033a018c4e70a12103428381d1152a163c2d584cd086e15244484005816e00c405e888b1ade03a40388005016e1394195850703a205fc0be817916b22a9c03a84c7040a163407b834b076236dc078827e81ef03a405e818481d301c405b80bd004a35bc6db80f1000a05fc08a8aa7069e033a06acaef199d033e19585070a12017c24d8b0f08262f542d6854914a501c605b80bd004a142403840a98b0a215a03ac4e5099a0eec03a40719ae22a5419585071ade2b540bc80711542364413c80a880e335c454a84e5041e173c2e6814b069e01c4158845308aa18bc20981868063123c20d8505030212046b6859903a22d2c1dc807116a6368c0c18365168e0bc401840a9877607440fd8ad70152121c1f840bd816e033c05e8817140d033e067881715aa27fa067c0b70276205c00384f1127613541f18386817b1c0407580e701ae0604247846d0179032672586b4817b106c0dc40b7802e02f405b8896817b02f405b830b01822dac34486870d5a1af4169832d05d20852060c025111902f642c80b7816e205c50240b7817a205c0038b6b0d0e1af456a8e3d0e2a2b0c05b40bd902e24ea05bc387147502be13682c9058d01262788322804b09ec01280548073176460b4025803e099c012804912f1009649684f509aa143c38f86c50e2a1a1c189801f0616313c63e8ec301ba048c161803904de2ca414c8dc51692)))) (q (q (ReplayFast.packedGroup 6 0x9c004864b1c7613746db832b0a0207443ee8647153214a42c785b10c79002602880091ce23a6420484a280a30cac71d850103a23acc028405586162a92028c4e10c9605d473840498a822ddc0d38bb0807f0e8c0228358806b106c27084fd05fa0abc12384cd0b660a9c12a820100c61654122400380060182019c00314cd00c6001896e805f000c457402d89fe14b4028852a80570ca470c4027800600ba004c003001200ba012c0031ce200ba00fc63b047e0952006c47f0bd61c6c3288c6e80172e6c6ce8c60800b099c002800780062222002c64b196e3a2c3128e8d0ade13bc0e784ff1d323ac470185ff031a177c3aa80628007001c001802506522b6400f800b000a00340f085130e3e1b140548880801b000c0038513004a007c1948ad90016009400f80050afe1c4c643800d150a21aa006c01f000a2202005c30f05b20164037826f1b8a2ca40e44003801a002c00380330006272a006c00310fd001e02a8003804e00c4001800700560c2400b800b000a0cac0e887d7028e144c18d803f01de35a40068483126100360068946800f009c018800300560b4c18486ed002e001c0778d6902c2116400580050656074428481470a260c6c38b800d0d0624fc0d584350312048c06380488057340c00b8035001600141c3802b0906239c01988f28057242447880f511f5000e01880270056000c6b78161005a0b540f9807b006e2162001c02b0062009c039800300f732a42f5857f0b8e0c5c169830903e601f458982e90e2a1c5c34386ab0cba0a14141861d0246082c300824f152a02c41588d9710b501ce001803100f6221c184802b004e07cc589807d0e2a0c6c34386e310fa139c0f98b27062e074413d808700e6217c45588a901262b841c1812301620cfc6554073846a2c5c18b832b03a233d41cd8b630c7100c6013827b010a00b40188073002e0c243eb81470a260ba438a86ab07162512042c02704f600c4002800b002e01cc45c826911dd01ce18b80cd0b8e32a46558e031d62174454a85dd0bfe15dc127400380062112018c02b10ae09a4442402b802e009e0158085004e06a4184802d0fae051c289831b007e247c07a8918804f00ac042808d063200b427680b500620c2409f81231106034416a8989014205440138319005a051c289831b131a1c5c1a68072816b0c2409182d5005a32a42f58147016a144a046c02b011a06a405b84f306da249205bc2d50b0e249c09685ed016d0236042802b005a0b5418c84ed024600c404685ed016e12b41cf86f90d8a1abc72140b789a20c247478ba7016b1c5417486ab0509023672c899480630c24018802a810b00ac0d4886a80630c740a3402b806200140158177118900ae01580310016001418b80cd0b8e32ac463800b0b8e0c5c0668cab05a6001427a831d091a22ea039c2ad044e01ca015c02b006101ce6588277011900c604280311906000c0bb88408063021405a807b110e0b4c18c8177108221d4039803101621c5438b86e30cba0f7c2db40b580f6221c27882d30612364c05a8ba6810b021403d8887061207cc03e80b5863a21aa042c2d3010a15fc0018841107e13d418e848c810b07cc184807d16260c7438a884110aa21bc343800303ba0c5c11a85c70162094203dc0b500f6000a039c4e9136d017e69d8cdf00bb01cc084400780ba002c00386ed0a2600fe18482d10e2a1c7c35586c5066e0ba449d80cd007d0176065800b1d3600d2024c0ef1ad2028402f40358016001401a84d508f61c5434386ab070602c402e804880bf0af421a815f03120d3c06080d5080a129202ec0ef1ad20cac0e88459001a2352024c30900160014169805d05d2238c01fc5c7049e2d0c6544035917622e4019c0cd0b8e0c5c655402b9d36002e015800b063a001400f84f5016a00b401989011206134c2c88ecd0e26239406e8c8706222a1447f40338056002c00284f5016a00b418480331222017c48380f511d500ce269800b000a007c015830909ea00b4288871f0d8a3b0c2b280f511a900ae00280b5005a23ec02a802d000a23d4184800b063a134c03e400b800a00b4005802b1cb22312015c0170017001400f80b5005a002c46688d1119213c446388c50b221c7c362838701ea232a005c00b0056001401a402b800a03bc19381d1016a00346b4400b805a00140058005005600b4471402b8612001405b80b5005a02e428887150d0e22ec0e581dd03b62dac0588123000a02d401680b90a221c7c36287150dc61c4c47a8317016a02e428381d111ee23e461683b709ce0bb438383c7164d003611a83110acd002e005800711910016001804901ea02f40068005063a00cc2a980d8801b00340018049022e08d410380bd010a00aa006c0050006012408b823509aa081c07a800d050e09ac29a400d8092000c0068117000a03d413484d5010a2c4c28f803f138a26d44e182dd08360e1c6538242810b0124001811701ea001438f86c50b0a25fa024c055009200cc002403f892a00fc2854049800a032405f826909aa267c0428bab009102fe13d800d000a36dc71e8ad501ce03ac05f8269149903264bd8d6f15aa058406440bf81ae02fa064c00509e2135428587150de204cc343827b001a2b8409180bf019228e205fc2db05c502164d18b991341017618684d500f90036006805d010a) (q (ReplayFast.packedGroup 6 0x3a5404c410b9c6e0262082cd4d0131040e6ae809881ff353c04c40fd89fa026207dc519013103e628b809881ef122c04c40f589320262079c497013103c6249809881df124404c40eb89ba0262070c49d0131037e325809881b3140404c40d7880e0262058c52d013102be2958098815b14a404c40a58a4e026204ec5230131025e29080988123147404c408b8a360262040c4e301310176270809880ab137c04c400d81320034740809717f2034c4e785a7180e1764602400d81323a0404b80910116003406c8526801b026436b810706e60384028800d049e2722028c021036d012627f809880733a6404c4037813203046088c050a4600e2012c025170100d62ca802f99ba01b402e4017808a005a012cbd7034a2efa003c007114600940244007800e00dc4314007800e00bc45981d907ce221c06f88a8805f001c02a8875063a00bc0018035110e38744548081112500be003864b005e014202ac32b000e07944494037800e15d4012c3291135005e0258110800b00143258006800b00144438017125a00dc44b809d108a0154686888f02ce0f9c43680251119027600384e11ca500de71b8006802f001c18c84c51115001600b888d000e0c4c002854f111d001600b888d000a21b4012c32b0091001630182cd041213e44968005108a09d414b4017802e027442240178612001c01280170162223c18c80a5159e21b200bc0250d6a1a54225801710d90096169892d004a223c301816b006d02760038005125a009444780af0be2225a012c92d000e0b4c012884502522cdc436864b033a180421d8036804b0b4c18681cb000e391c43684f903b2225c27084ff0c9612640ce833b0a4a18042e585b50ac61aec35f86c51992197406b80251126225426d83b707f6116c5b084b680df311c0758ba2804f10240134023815a008a021cb2b00860e9c603404381823042006c3730a7634ec083806d0086389410e809d001a2e7c249803100dd03ae0298c5a80c7018c0158ac681d3192c6de40ab81aa148c05540e780663102042c08505c1037e3258d0c80c3018461880de81cb38ac01340e38b56035206fc0c118d103765d08c45001231a2056c0ad099903460688b7e81b3303c2908bf881af030430f40d597da2f8c0268bfa81a716ac05540cb814e032a068cbfb00122f8a067c0cf16f62e0c0268b7c809f02ac027835a819f033c5f3805317e1033e02c800917c1032e1e883be818f003c1ac40c59a76200c08740bf9c2627e41178cc681770ec4055cc0517de01345f240a989fa14b46a78393162102860de80939ce20262018c4bd0061020e1bc808280e70de41a440098702002202cc37f0011014e1be8008809b0dec00440358c9600d201fc56b007d01260a18098807b34ec434800a804b10142018006804715cc2664021804e02fc01080250a46365420480090b42305a010c0271ce2008c0108027017e101c05483170a46145c31b86350b7616fc000803d099a10fc2ef8d2f084a04640df80490005008e0108027017e101c72f80a9062e13f401285230926122c31b8635000616ec2df8001014600f4049804919c20564062802304960bec5e04021804e02a418b80211ce5010608c811d00f9008601384ff0041008e02680530081008602c80ab014217ec0118027017e10242038e5f01520c5c0398471089e02ec2dd85bf0c4e000471c84cd077e00440108156817702a401383171ccd02ae01380bf080e02a418b85c50aee18dc126851b00e502860548027017e102418b84070142008c05d84fd018e3ac414880ab019300242d58b90818f00242d1836f172102ee0548027017e101c02c802300e6031c2668529004e02fc20383170c4e094412680bb051e380c1df40c7804e02fc20380a900e60c5c39d80010b762d7c12640ab9c4e01f60e0807c80b3009c05483171cce130401180270152189c294403d87ae0efc05581088047009c05f852300b202a418b86370b7600042038a910812002401e8493004503062d08008817f3a640134053818a33bc029400b80160ecc00440bd97fa17645fd4099804e001a006c04300da38cc69d839709fa026405e830f013602740868b9f00de1d2426382510362189c00640998a46124c04c40bd86e614ec5b740b9801207145f540b78ae2348a05acde30ada02ce1d78549001101865c8800880670d04004402f82520182004c9df065200bc2ba8329005e13fc05980090616192c0f281430c8e19144c78a1f1416164c2e6831d09f616d435e868716d6288471c854b11d20a5c132803305562872059c327005e07940178e3b112100be013802e80fb01f400140498a82046c0244031898614a2004c0310c9600c400482cd05a600cc337895a801300c4738800912422f7c0598d0d033a0c942a7896d0c02050c183895b1d862b3c35f88c10cba126472b896a816700c47388009124200cc05982de8013002443040b3892612644b58b3512d900ce0198a33098a0c5c50a402380f6008a056c0ad060902c60b58e788153138401340a186a6355c3e540938a3a11aa046c3951a75021e25d8dcc810b0a7413782de807b0b7c01e82e080fb2ed45c081a1177d01ee32f8db500c501ce181814e80df022c0488107020a0f84059406185aa2c6202cc4ff05f608d411c85691c3100de0d684a9006d014671b88868013) (ReplayFast.packedGroup 6 0x3fc0578b2b01ea006c321833b057e2a9c6918022803703d4645801a8047038405c400d81e20034094835d0865006e05c8ac71a45005e02a8049015d004602480ac801f006c007835906aa14fc1e68b1e801303045fd4001805e03dc000800901ea03cc04f80cf01a2027403d400981e6030400480f30b5602745fd4009805a03cc07c800907b216ac0608af880130004079840e8003004401a800901e6005c0868001167600dc00480e28003002400b810d01ea00d406682f70996000405f85bb168a2e2c0114017806e00d400480f501e6005c17b84cb000200a42dd8111168a2e2c06680b50047110c0428022802f00d400480f3006e03d42d5803b004e005c06a403b802200240808b3b016500de00480f301ee031201ac0f3001200f4017800b001202f2017c0f30b55008e0088022804f0024033401180120042011c02301e603d41a78009086e0f54033402381ea03cc18082f7000217d4011402581c216aa011c0090b560b8403c85d9185d00860048038803f0024207401981e203d40898cdf0a76031a009c3a10461004607d803c8013006400480d7004e00440098397005e017c645805101ee030a009c013004e035c00885a7139e00da009c027002603940554013804e16ac01380b88023009c2d580090212007c00880130175007e00c800901ae009c017805f0f8e15142be801e80270044020801880230084008856b0ae2030c04e80228023008400481090032035c013805706ae0044009800f043200ec00f80250b5600d201dc57d1d4a151401d809d0b56008e0258023009900ee6cd8c8d018500d606b807d00420064075802700a6065c06c80ad0016030a012c0eb01f234a2010c0090212006406b80270b1e009401a802106ae003c10c8049087a026201ac0d70b1e00640758351158e059402481d31b05009601a80270b56009405d4019804e16ac021803b003200d46094043804e011a01dc019004e035c0058c168033009c06b801906a6010c0058051004200bc2eb803a8043035c01080888087009c03085d90086037404e8035009d01862ec804d013a030a026c5d718f5012e0118c768077312c0268c5e804717642ea8c78803314f429d8049003200ec031864705e20174032401980320274011401980320244011c035009500660138ac700c203b406b801919f6018c00d8329009214fc00480690096042459682ff05ea0c0c0118469084901a666b8db504be0c0c23b4061804e16ac6d380478096027402380b88097011c01380d2808f009c03840358012009c01a402f8012009c01740418012009c07b805f004b0274027401f81fa03ac6784009804e007c07c804b020e03f40048869011601ba004c01f011603e4004401f803e009c2d58091012e00260258107004e2e8c6388009188d007e0138025003e02742d5804b020e009c018cc1700c22e1a00fc1070096009c06480310196151429e80d7014e009c3a0836f00ee3a7c2d68027020e012c00f402581ca01a4264804b020e009c012809d019e37ec03d402580e601b4034804b020e009c06e80bb004a36d42ea8c08804b012c08380bb0082000c20d847900fa011c0ac815d16660092039c0690126012c0838027013a01cc2a38113009d01ce07880f5013a012c0838027084a006c66f804f97ee013c0268059172501b6072802701ae0144025810700da0dbc067406d804e035c00580ad00d213240258107022a033a034c4cd15ea133404e80270b562d9c01380c080c300245f5404b81ae009c39b8e0b19d6012c1f2853d01d6032c03080f9086e13340e782f7060601a42a140619bea009c06b806d0096041c03085d91bea3012036c7370a7a032c29d83e519d6382c66e854d01fa042c20d812f039e0bdc1818069849a036a029c0f50125013e5d280531891011602e8074807b02c4016c0f501e60464016400b8016027401c400b8b5600f402780450076027c005403d809e011420780e9021e00f2027c04500a216ac01d812701d1011601d8d5701d6041201dc09d0125007e5c08c050012047a006c0f101fa007c006805d0149007e02280f100da023c069400d81e2003404a801f072e0304602401f812a16ac050809501e2013a006c0fd01e2003404d8393075201a45f880f1008a30e407880a1035e30ac25880fd001a026c5dc803b00fe308c07886170c32316462d8c570aee007a01dc03b0ab21a7c36780730852185c62b8c5918b6189c31d8c530ba63152034c0fd01e2003404d83930142021c5e980f101520e4c034408781e203f4006809b07260ea45f8401f8c4e007a034c4850c76315430c85d318ae189c629404581fa03c40068045020601a46a44045808a03f4078800d026202845e94045807e03f4078800d02620114628811b177206bc6fc8087073a1c84099411b81fa03c40068131007e314402280a102462b7408d84010267186462b4131808a01b41c6809a821f017408740e9987a31340268c60813303a404c412f964a0262031c063013102ae0558098815302a404c40bf817e0262096c375013100c6018809880f701ec04c412b8aea0262043c087013104a67298098805b00b404c402b80560262092c1e50131048619a8098823f0ccc04c411d898a0262038c0710131046e2aa809882332af404c411796f2026208ac2890131044e6c68098821f))) (q (ReplayFast.packedGroup 3 0xedc1f981950b3a2152007c021000a0cac092400d804204b400240098126009400680e100120274007803101c20062007c009013a0034070800f170d00260708008801b06cc006400f982e01645fb400d801a03c4070809d1a76038c07880e10042003404e81bd01ea359c05b8bbd1a7600fc4438bfd001e005431d83e8801f117439e400d801a0384607400d80260084006801700aa006c00880f5037a03e400f8d23154e352403582b7001d007e00685ab1a7602e2008c01700aa004200dc02b0035005e00f8013801a02c407a80e1002e004c01385ab0045009e04680b0804702c407080d4803701740068049015a) (q (ReplayFast.packedGroup 2 0x37c19283291d1a15bc003888b113216fc59a8167110e2f140dd80ef0d9a028c1528b210175002e0108011001e04ac194886e800f008400680070066002c09080e68023003c0018021001a001c26b803901be024c5868b09008a04840198345074e0e941c780ef170e305c5fb888700b6020c3328d1d003a) (ReplayFast.packedGroup 1 0x42000c00080928007001401083170006047444f40038012109c007801100160084024800d00060204115812b022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21120 : (runProg 6 (evenMask 217) (s21120,get4 s21120 0) p21120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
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
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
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
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1219 24) 32) 56)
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
  have good : Claims4 f s21120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4431,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5422 u22 22) u23 23),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2002 u40 40),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2999⟩,⟨⟨(R Z163 u8 8),(R (R (R Z4787 u8 8) u20 20) u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1328,Z5879,Z1328,Z1328⟩,Z2237,Z3432⟩,⟨⟨Z380,Z4982,Z380,Z380⟩,⟨(R u93 Z1494 93),(R (R Z6339 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2412 109),Z3721⟩,⟨⟨Z545,(R (R Z5198 u20 20) u84 84),Z545,Z545⟩,⟨Z1834,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1834,Z1834⟩,(R u49 Z2587 49),Z4100⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5466 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z2121 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z193 u84 84),(R Z4826 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1360,Z6050,Z1360,Z1360⟩,(R Z2291 u124 124),Z3498⟩,⟨⟨Z455,Z5063,Z455,Z455⟩,⟨(R u93 Z1590 93),Z6426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2475,Z3765⟩,⟨⟨Z567,(R Z5228 u23 23),Z567,Z567⟩,⟨Z1859,(R Z6864 u44 44),Z1859,Z1859⟩,(R u60 (R u56 Z2645 56) 60),Z4167⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4734 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z5552 u23 23),Z1091,Z1091⟩,⟨Z2175,(R (R Z7747 u40 40) u64 64),Z2175,Z2175⟩,(R u127 Z3246 127)⟩,⟨⟨Z282,Z4911,Z282,Z282⟩,⟨Z1412,(R Z6142 u44 44),Z1412,Z1412⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨Z495,(R Z5093 u22 22),Z495,Z495⟩,⟨Z1723,Z6554,Z1723,Z1723⟩,(R u113 Z2509 113),(R Z3976 u8 8)⟩,⟨⟨(R Z613 u80 80),Z5280,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1924,(R (R Z7301 u16 16) u80 80),Z1924,Z1924⟩,Z2770,Z4235⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4758 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z5627 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u44 44),(R (R Z7797 u40 40) u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3339⟩,⟨⟨Z318,(R (R Z4947 u20 20) u84 84),Z318,Z318⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z6290 u64 64),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u126 (R u109 Z2358 109) 126),Z3660⟩,⟨⟨Z512,Z5121,Z512,Z512⟩,⟨Z1782,(R (R Z6651 u44 44) u64 64),Z1782,Z1782⟩,(R u49 Z2530 49),Z4056⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z5332 u20 20) u23 23) u84 84) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1966,(R (R Z7444 u16 16) u80 80),Z1966,Z1966⟩,(R u113 Z2928 113),(R Z4317 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5431 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2074,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2074,Z2074⟩,(R u127 Z3038 127)⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R Z4794 u8 8) u20 20) u84 84),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1341,(R (R Z5970 u16 16) u80 80),Z1341,Z1341⟩,Z2241,Z3454⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4996,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,Z2435,Z3735⟩,⟨⟨Z550,(R (R Z5208 u22 22) u23 23),Z550,Z550⟩,⟨Z1846,Z6829,Z1846,Z1846⟩,(R u49 Z2591 49),(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4591 u103 103),Z35,Z35⟩,⟨Z980,(R (R Z5482 u22 22) u103 103),Z980,Z980⟩,⟨Z2156,Z7691,Z2156,Z2156⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z232 65),(R Z4840 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z6074 u44 44),Z1381,Z1381⟩,(R u45 Z2297 45),Z3506⟩,⟨⟨Z471,Z5067,Z471,Z471⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6446 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2484 u80 80),Z3830⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5238,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1863,(R (R Z6944 u16 16) u80 80),Z1863,Z1863⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4738 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z5560 u23 23) u103 103),Z1140,Z1140⟩,⟨Z2179,(R Z7758 u64 64),Z2179,Z2179⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z287,Z4924,Z287,Z287⟩,⟨(R u60 Z1417 60),(R Z6166 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2324 109),Z3632⟩,⟨⟨Z499,(R Z5102 u23 23),Z499,Z499⟩,⟨Z1736,(R Z6570 u40 40),Z1736,Z1736⟩,(R u113 Z2513 113),(R Z3984 u8 8)⟩,⟨⟨Z618,(R (R (R (R Z5313 u20 20) u22 22) u23 23) u84 84),Z618,Z618⟩,⟨(R Z1946 u40 40),(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z2783 u120 120),(R (R (R Z4258 u20 20) u23 23) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4762 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5674,Z1200,Z1200⟩,⟨Z2218,(R Z7818 u44 44),Z2218,Z2218⟩,Z3355⟩,⟨⟨Z329,(R Z4956 u22 22),Z329,Z329⟩,⟨(R u29 Z1473 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2362 109),Z3680⟩,⟨⟨Z519,Z5133,Z519,Z519⟩,⟨Z1799,Z6690,Z1799,Z1799⟩,(R u113 Z2550 113),Z4071⟩,⟨⟨Z722,(R (R Z5340 u20 20) u84 84),Z722,Z722⟩,⟨Z1971,(R (R Z7451 u16 16) u80 80),Z1971,Z1971⟩,(R Z2942 u125 125),(R Z4323 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4483 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5436 u22 22),Z926,Z926⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7474 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨Z178,(R (R Z4803 u8 8) u22 22),Z178,Z178⟩,⟨Z1349,(R Z6002 u44 44),Z1349,Z1349⟩,Z2273,Z3463⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5023,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1532 93),Z6366,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3756⟩,⟨⟨Z557,(R Z5213 u22 22),Z557,Z557⟩,⟨Z1850,(R Z6841 u44 44),Z1850,Z1850⟩,(R u113 Z2605 113),Z4139⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4623 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,(R Z5515 u23 23),Z988,Z988⟩,⟨(R Z2160 u44 44),(R Z7712 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z247,(R (R Z4868 u8 8) u103 103),Z247,Z247⟩,⟨Z1395,(R Z6098 u64 64),Z1395,Z1395⟩,(R u45 Z2304 45),Z3572⟩,⟨⟨Z477,(R (R Z5076 u20 20) u84 84),Z477,Z477⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2490 49),Z3856⟩,⟨⟨Z599,Z5248,Z599,Z599⟩,⟨Z1868,(R (R Z7173 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2708 113),Z4208⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4744 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R Z5572 u23 23),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,(R Z7776 u44 44),Z2185,Z2185⟩,Z3319⟩,⟨⟨Z291,Z4931,Z291,Z291⟩,⟨(R u32 Z1425 32),Z6218,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u45 Z2330 45),Z3641⟩,⟨⟨Z503,(R (R Z5107 u23 23) u103 103),Z503,Z503⟩,⟨Z1758,Z6590,Z1758,Z1758⟩,(R u113 Z2518 113),(R Z4015 u8 8)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5318 u20 20) u22 22) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1954,(R (R Z7434 u16 16) u80 80),Z1954,Z1954⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4267 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4771 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5693,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z7822 u44 44) u64 64),Z2223,Z2223⟩,Z3375⟩,⟨⟨Z340,(R Z4960 u22 22),Z340,Z340⟩,⟨(R u93 Z1484 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2383 45),Z3708⟩,⟨⟨Z530,Z5158,Z530,Z530⟩,⟨(R Z1813 u103 103),(R Z6706 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2554 113),Z4083⟩,⟨⟨(R Z748 u16 16),(R (R Z5356 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1975,(R (R Z7455 u16 16) u80 80),Z1975,Z1975⟩,(R u126 Z2978 126),(R Z4343 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R (R Z5446 u22 22) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u45 Z2095 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z189,(R (R Z4814 u8 8) u23 23),Z189,Z189⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,Z2281,Z3488⟩,⟨⟨(R u65 Z441 65),(R Z5058 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6410,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2467,Z3761⟩,⟨⟨Z561,(R Z5223 u23 23),Z561,Z561⟩,⟨Z1855,(R Z6855 u64 64),Z1855,Z1855⟩,(R u113 Z2615 113),Z4155⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5525 u23 23),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2165,(R Z7734 u44 44),Z2165,Z2165⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z275,(R Z4906 u22 22),Z275,Z275⟩,⟨Z1408,Z6126,Z1408,Z1408⟩,(R u109 Z2313 109),Z3613⟩,⟨⟨Z488,(R (R Z5083 u20 20) u84 84),Z488,Z488⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6541 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2505 49),Z3868⟩,⟨⟨Z606,(R Z5269 u103 103),Z606,Z606⟩,⟨(R u109 Z1905 109),(R Z7258 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2731 u125 125),(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4753 u8 8) u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,Z5593,Z1187,Z1187⟩,⟨Z2189,(R Z7780 u44 44),Z2189,Z2189⟩,Z3325⟩,⟨⟨Z296,(R (R Z4939 u20 20) u84 84),Z296,Z296⟩,⟨Z1442,Z6258,Z1442,Z1442⟩,(R u45 Z2336 45),Z3649⟩,⟨⟨Z507,Z5115,Z507,Z507⟩,⟨Z1762,(R Z6606 u40 40),Z1762,Z1762⟩,(R u49 Z2525 49),(R Z4028 u8 8)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5322 u20 20) u22 22) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1961,(R (R Z7439 u16 16) u80 80),Z1961,Z1961⟩,(R u56 (R u24 Z2853 24) 56),(R (R (R Z4284 u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4777 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5797,Z1304,Z1304⟩,⟨Z2230,(R Z7839 u64 64),Z2230,Z2230⟩,Z3415⟩,⟨⟨(R Z349 u103 103),(R Z4972 u23 23),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3715⟩,⟨⟨Z539,(R (R (R Z5193 u20 20) u22 22) u84 84),Z539,Z539⟩,⟨Z1818,(R (R Z6782 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2558 113),(R Z4091 u103 103)⟩,⟨⟨(R Z773 u80 80),(R (R Z5376 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1996,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),Z1996,Z1996⟩,(R u126 Z2990 126),(R Z4381 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4432,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5423 u22 22) u23 23) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2067,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z2067,Z2067⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4789 u8 8) u20 20) u84 84),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1329,Z5899,Z1329,Z1329⟩,Z2238,Z3434⟩,⟨⟨Z383,Z4985,Z383,Z383⟩,⟨(R u93 Z1496 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3722⟩,⟨⟨Z546,(R (R Z5199 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6787 u16 16) u80 80),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R u49 Z2588 49),Z4103⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5474 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u109 Z2122 109),(R Z7532 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u1 Z195 1),(R Z4829 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z6062,Z1368,Z1368⟩,(R Z2292 u124 124),Z3500⟩,⟨⟨Z459,Z5064,Z459,Z459⟩,⟨(R u93 Z1591 93),Z6434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2478,Z3773⟩,⟨⟨Z568,(R Z5229 u23 23),Z568,Z568⟩,⟨Z1860,(R (R Z6868 u44 44) u64 64),Z1860,Z1860⟩,(R (R Z2675 u120 120) u124 124),Z4168⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z5553 u23 23),Z1128,Z1128⟩,⟨Z2176,(R Z7748 u44 44),Z2176,Z2176⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z284,Z4912,Z284,Z284⟩,⟨Z1413,Z6146,Z1413,Z1413⟩,(R u109 Z2319 109),Z3618⟩,⟨⟨Z496,(R (R Z5094 u22 22) u103 103),Z496,Z496⟩,⟨Z1729,Z6558,Z1729,Z1729⟩,(R u113 Z2510 113),(R Z3978 u8 8)⟩,⟨⟨(R Z614 u80 80),(R Z5285 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1931,(R (R Z7305 u16 16) u80 80),Z1931,Z1931⟩,(R u126 Z2777 126),(R (R (R Z4253 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4759 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5633,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),(R Z7803 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3341⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4952 u22 22) u23 23),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u29 Z1469 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2359 109),Z3672⟩,⟨⟨Z513,Z5122,Z513,Z513⟩,⟨Z1783,Z6658,Z1783,Z1783⟩,(R u49 Z2531 49),(R (R Z4059 u20 20) u84 84)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5333 u20 20) u23 23) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1967,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1967,Z1967⟩,(R u113 Z2933 113),(R Z4319 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R Z5433 u22 22),Z883,Z883⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 Z3042 127)⟩,⟨⟨Z172,(R (R (R Z4799 u8 8) u22 22) u23 23),Z172,Z172⟩,⟨Z1342,Z5990,Z1342,Z1342⟩,Z2269,Z3458⟩,⟨⟨(R Z402 u88 88),Z4997,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3737⟩,⟨⟨Z551,(R Z5209 u22 22),Z551,Z551⟩,⟨Z1847,Z6830,Z1847,Z1847⟩,(R u113 Z2602 113),(R Z4131 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R Z5509 u23 23),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z2157 u44 44),(R Z7698 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4841 u8 8) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z6078,Z1382,Z1382⟩,(R u45 Z2298 45),Z3564⟩,⟨⟨Z472,Z5068,Z472,Z472⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6494,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2485 u80 80),Z3847⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5239 u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1864,(R Z6951 u40 40),Z1864,Z1864⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z5561 u23 23) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2182,(R Z7765 u64 64),Z2182,Z2182⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z288,Z4925,Z288,Z288⟩,⟨(R u32 Z1419 32),Z6194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u109 Z2326 109),Z3633⟩,⟨⟨Z500,(R Z5103 u23 23),Z500,Z500⟩,⟨Z1749,(R Z6574 u44 44),Z1749,Z1749⟩,(R u113 Z2514 113),(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5314 u20 20) u22 22) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1948 u40 40),(R (R Z7409 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2787,(R (R (R Z4260 u20 20) u23 23) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4768 u8 8) u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5675,Z1254,Z1254⟩,⟨Z2219,(R Z7819 u44 44),Z2219,Z2219⟩,Z3357⟩,⟨⟨Z331,(R Z4957 u22 22),Z331,Z331⟩,⟨(R u29 Z1475 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3682⟩,⟨⟨Z522,Z5150,Z522,Z522⟩,⟨Z1800,Z6694,Z1800,Z1800⟩,(R u113 Z2551 113),Z4072⟩,⟨⟨(R Z745 u16 16),(R (R Z5342 u20 20) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1972,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1972,Z1972⟩,Z2946,(R Z4331 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4487,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z5437 u22 22),Z927,Z927⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7475 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z180,(R (R Z4804 u8 8) u22 22),Z180,Z180⟩,⟨Z1353,Z6006,Z1353,Z1353⟩,Z2275,Z3464⟩,⟨⟨(R u1 Z408 1),(R Z5030 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6374 u44 44),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3758⟩,⟨⟨Z558,(R (R Z5214 u22 22) u103 103),Z558,Z558⟩,⟨Z1851,(R Z6847 u64 64),Z1851,Z1851⟩,(R u113 Z2612 113),Z4143⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4627 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z5522 u23 23),Z1042,Z1042⟩,⟨Z2161,(R Z7715 u44 44),Z2161,Z2161⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z256,(R Z4869 u8 8),Z256,Z256⟩,⟨Z1396,Z6106,Z1396,Z1396⟩,(R u45 Z2305 45),Z3575⟩,⟨⟨Z478,(R (R Z5078 u20 20) u84 84),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6530 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2492 49),Z3860⟩,⟨⟨Z600,Z5249,Z600,Z600⟩,⟨Z1870,(R (R Z7191 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2713 113),Z4215⟩⟩,⟨⟨⟨Z88,(R Z4745 u8 8),Z88,Z88⟩,⟨Z1146,Z5588,Z1146,Z1146⟩,⟨Z2186,(R Z7777 u44 44),Z2186,Z2186⟩,Z3320⟩,⟨⟨Z292,Z4932,Z292,Z292⟩,⟨(R u60 (R u32 Z1426 32) 60),(R (R Z6234 u16 16) u80 80),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,(R u45 Z2331 45),Z3642⟩,⟨⟨Z504,(R Z5108 u23 23),Z504,Z504⟩,⟨Z1759,Z6594,Z1759,Z1759⟩,(R u113 Z2520 113),(R Z4023 u8 8)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5319 u20 20) u22 22) u84 84) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1956,(R (R Z7435 u16 16) u80 80),Z1956,Z1956⟩,(R u56 Z2841 56),(R (R Z4273 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4772 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z5790 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R Z7823 u44 44),Z2224,Z2224⟩,Z3382⟩,⟨⟨Z343,(R Z4967 u23 23),Z343,Z343⟩,⟨(R u93 Z1485 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2384 45),Z3710⟩,⟨⟨Z531,Z5159,Z531,Z531⟩,⟨(R Z1814 u103 103),(R Z6710 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2555 113),Z4084⟩,⟨⟨Z750,(R (R Z5357 u20 20) u84 84),Z750,Z750⟩,⟨Z1976,(R (R Z7458 u16 16) u80 80),Z1976,Z1976⟩,(R u126 Z2979 126),(R Z4345 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R Z5447 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z190 u84 84),(R (R Z4817 u8 8) u23 23),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1357,Z6038,Z1357,Z1357⟩,Z2283,Z3489⟩,⟨⟨(R u65 Z446 65),(R Z5059 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6414,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,Z2469,Z3762⟩,⟨⟨Z562,(R Z5225 u23 23),Z562,Z562⟩,⟨Z1856,(R (R Z6856 u40 40) u44 44),Z1856,Z1856⟩,(R u113 Z2616 113),Z4156⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4655,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5526 u23 23),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2166,(R Z7740 u64 64),Z2166,Z2166⟩,(R u127 Z3242 127)⟩,⟨⟨Z276,(R Z4907 u23 23),Z276,Z276⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,(R u109 Z2314 109),Z3614⟩,⟨⟨Z489,(R (R Z5088 u22 22) u23 23),Z489,Z489⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6542 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2506 113),Z3875⟩,⟨⟨Z607,(R Z5277 u103 103),Z607,Z607⟩,⟨(R u109 Z1906 109),(R (R Z7296 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2734,Z4227⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4754 u8 8) u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,Z5619,Z1190,Z1190⟩,⟨Z2204,(R (R Z7781 u44 44) u64 64),Z2204,Z2204⟩,Z3327⟩,⟨⟨Z298,(R (R Z4940 u20 20) u84 84),Z298,Z298⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z6262 u40 40),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u45 Z2338 45),Z3651⟩,⟨⟨Z508,Z5117,Z508,Z508⟩,⟨Z1763,(R Z6614 u40 40),Z1763,Z1763⟩,(R u49 Z2526 49),(R Z4031 u8 8)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5327 u20 20) u23 23) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1962,(R (R Z7440 u16 16) u80 80),Z1962,Z1962⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z4295 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4784 u8 8) u20 20) u22 22) u84 84),Z139,Z139⟩,⟨Z1307,Z5802,Z1307,Z1307⟩,⟨Z2232,(R Z7845 u64 64),Z2232,Z2232⟩,Z3417⟩,⟨⟨(R Z350 u103 103),(R Z4973 u23 23),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z6327 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2397 45),Z3716⟩,⟨⟨Z542,(R (R (R Z5194 u20 20) u23 23) u84 84),Z542,Z542⟩,⟨Z1821,(R (R Z6783 u16 16) u80 80),Z1821,Z1821⟩,Z2575,(R Z4092 u103 103)⟩,⟨⟨(R Z774 u80 80),(R (R Z5377 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1998 u40 40),(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u126 Z2991 126),(R Z4387 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4439 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5424 u22 22) u23 23),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2069,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2069,Z2069⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z165 u20 20),(R (R (R Z4792 u8 8) u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1330,Z5903,Z1330,Z1330⟩,Z2239,Z3451⟩,⟨⟨Z386,Z4986,Z386,Z386⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6342 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2421 109),Z3724⟩,⟨⟨Z547,(R (R Z5202 u20 20) u84 84),Z547,Z547⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6791 u16 16) u80 80),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u49 Z2589 49),Z4123⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z960 u20 20),(R Z5475 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2133,Z7599,Z2133,Z2133⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z221 65),(R (R Z4830 u8 8) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z6066,Z1369,Z1369⟩,(R Z2293 u124 124),Z3501⟩,⟨⟨Z465,(R Z5065 u103 103),Z465,Z465⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6438,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2482,Z3823⟩,⟨⟨Z573,(R Z5230 u23 23),Z573,Z573⟩,⟨Z1861,(R Z6873 u64 64),Z1861,Z1861⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4171⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4736 u8 8) u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,(R Z5554 u23 23),Z1131,Z1131⟩,⟨Z2177,(R Z7749 u44 44),Z2177,Z2177⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z285,(R Z4922 u22 22),Z285,Z285⟩,⟨(R u32 Z1414 32),Z6154,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u109 Z2321 109),Z3619⟩,⟨⟨Z497,(R Z5095 u22 22),Z497,Z497⟩,⟨Z1730,Z6562,Z1730,Z1730⟩,(R u113 Z2511 113),(R Z3980 u8 8)⟩,⟨⟨Z615,(R Z5286 u103 103),Z615,Z615⟩,⟨Z1943,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R u126 Z2778 126),(R (R (R Z4254 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4760 u8 8) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5638,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2214 u44 44),(R Z7804 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3351⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4953 u22 22),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u29 Z1471 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2360 109),Z3674⟩,⟨⟨Z517,Z5129,Z517,Z517⟩,⟨Z1788,Z6666,Z1788,Z1788⟩,(R u49 Z2532 49),(R (R Z4060 u20 20) u84 84)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5334 u20 20) u23 23) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1968,(R (R (R Z7446 u16 16) u44 44) u80 80),Z1968,Z1968⟩,(R u113 Z2934 113),(R Z4320 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4475,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5434 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z2078 u103 103),(R (R (R Z7472 u16 16) u44 44) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u127 Z3043 127)⟩,⟨⟨Z174,(R (R Z4800 u8 8) u22 22),Z174,Z174⟩,⟨Z1343,Z5994,Z1343,Z1343⟩,Z2270,Z3460⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5021 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1506 29),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3738⟩,⟨⟨Z555,(R Z5210 u22 22),Z555,Z555⟩,⟨Z1848,Z6833,Z1848,Z1848⟩,(R u113 Z2603 113),(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4599,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z985 u84 84),(R Z5512 u23 23),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z2158 u44 44),Z7699,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z239 65),(R Z4842 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,Z6086,Z1383,Z1383⟩,(R u45 Z2302 45),Z3566⟩,⟨⟨Z475,(R (R (R Z5073 u20 20) u22 22) u84 84),Z475,Z475⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6498,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R Z2486 u80 80),Z3850⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5241,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1866,(R (R (R Z7075 u16 16) u44 44) u80 80),Z1866,Z1866⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z4199 u23 23)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4742 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5566 u23 23),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,(R (R Z7769 u40 40) u44 44),Z2183,Z2183⟩,Z3317⟩,⟨⟨Z289,Z4928,Z289,Z289⟩,⟨(R u60 (R u32 Z1420 32) 60),Z6198,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,(R (R u109 Z2328 109) u125 125),Z3635⟩,⟨⟨Z501,(R Z5105 u23 23),Z501,Z501⟩,⟨Z1755,Z6578,Z1755,Z1755⟩,(R u113 Z2515 113),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5315 u20 20) u22 22) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1951,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1951,Z1951⟩,(R u127 Z2828 127),(R (R Z4263 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4769 u8 8) u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R Z5682 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,(R Z7820 u44 44),Z2220,Z2220⟩,Z3372⟩,⟨⟨Z332,(R (R Z4958 u22 22) u103 103),Z332,Z332⟩,⟨(R u29 Z1476 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2364 109),Z3684⟩,⟨⟨Z524,Z5151,Z524,Z524⟩,⟨Z1811,(R Z6698 u64 64),Z1811,Z1811⟩,(R u113 Z2552 113),Z4075⟩,⟨⟨(R Z746 u16 16),(R (R Z5343 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1973,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1973,Z1973⟩,(R u60 Z2962 60),(R Z4332 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z5444 u22 22),Z928,Z928⟩,⟨Z2083,(R (R Z7477 u16 16) u80 80),Z2083,Z2083⟩,(R u60 Z3056 60)⟩,⟨⟨Z182,(R (R (R Z4805 u8 8) u22 22) u103 103),Z182,Z182⟩,⟨Z1354,Z6014,Z1354,Z1354⟩,Z2277,Z3465⟩,⟨⟨(R u65 Z434 65),Z5042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1534 93),Z6378,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3759⟩,⟨⟨Z559,(R Z5215 u22 22),Z559,Z559⟩,⟨Z1853,(R Z6848 u40 40),Z1853,Z1853⟩,(R u113 Z2613 113),Z4151⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4628 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5523 u23 23),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2162 u44 44),(R Z7716 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z4876 u8 8) u103 103),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1400,Z6114,Z1400,Z1400⟩,(R u45 Z2306 45),Z3578⟩,⟨⟨Z483,(R (R Z5079 u20 20) u84 84),Z483,Z483⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6534,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2497 49),Z3861⟩,⟨⟨Z601,(R Z5250 u103 103),Z601,Z601⟩,⟨Z1871,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1871,Z1871⟩,(R u113 Z2719 113),Z4219⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4751 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5589,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,(R Z7778 u44 44),Z2187,Z2187⟩,Z3321⟩,⟨⟨Z293,(R (R (R Z4937 u20 20) u22 22) u84 84),Z293,Z293⟩,⟨(R u60 Z1429 60),Z6238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2333 45),Z3644⟩,⟨⟨Z505,(R Z5109 u23 23),Z505,Z505⟩,⟨Z1760,(R Z6598 u64 64),Z1760,Z1760⟩,(R u113 Z2521 113),(R Z4024 u8 8)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5320 u20 20) u22 22) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1957,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1957,Z1957⟩,(R u56 (R u24 Z2844 24) 56),(R (R Z4276 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4775 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z5791 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z7830 u44 44),Z2225,Z2225⟩,Z3385⟩,⟨⟨Z347,(R Z4970 u23 23),Z347,Z347⟩,⟨(R u93 Z1486 93),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2386 45),Z3712⟩,⟨⟨Z533,Z5160,Z533,Z533⟩,⟨Z1815,(R (R Z6749 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2556 113),Z4087⟩,⟨⟨(R Z771 u80 80),(R (R Z5358 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1990,(R (R Z7459 u16 16) u80 80),Z1990,Z1990⟩,Z2982,(R Z4347 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4559 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R Z5464 u22 22),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z2115 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4818 u8 8) u23 23) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1358,(R (R Z6042 u16 16) u80 80),Z1358,Z1358⟩,Z2286,Z3491⟩,⟨⟨(R u65 Z447 65),Z5060,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z6418 u40 40),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,Z2472,Z3763⟩,⟨⟨Z563,(R Z5226 u23 23),Z563,Z563⟩,⟨Z1857,(R Z6857 u40 40),Z1857,Z1857⟩,(R u113 Z2617 113),(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R Z5527 u23 23),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,(R (R Z7741 u40 40) u44 44),Z2170,Z2170⟩,(R u127 Z3243 127)⟩,⟨⟨Z277,Z4908,Z277,Z277⟩,⟨Z1410,Z6134,Z1410,Z1410⟩,(R u109 Z2315 109),Z3615⟩,⟨⟨Z491,(R Z5089 u22 22),Z491,Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6543 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2507 113),Z3881⟩,⟨⟨Z611,Z5278,Z611,Z611⟩,⟨(R u109 Z1917 109),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u126 Z2768 126),Z4231⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4755 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5620,Z1193,Z1193⟩,⟨Z2209,(R Z7786 u64 64),Z2209,Z2209⟩,Z3333⟩,⟨⟨Z300,(R (R Z4942 u20 20) u84 84),Z300,Z300⟩,⟨(R (R Z1462 u96 96) u124 124),Z6270,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2356 109),Z3653⟩,⟨⟨Z509,Z5118,Z509,Z509⟩,⟨Z1765,(R Z6630 u44 44),Z1765,Z1765⟩,(R u49 Z2528 49),Z4051⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5328 u20 20) u23 23) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1963,(R (R Z7442 u16 16) u80 80),Z1963,Z1963⟩,(R u113 Z2921 113),(R (R Z4296 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4785 u8 8) u20 20) u23 23) u84 84),Z141,Z141⟩,⟨Z1321,(R Z5823 u103 103),Z1321,Z1321⟩,Z2235,Z3422⟩,⟨⟨(R Z351 u103 103),(R Z4974 u23 23),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1491 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2409 109),Z3718⟩,⟨⟨Z543,(R (R Z5195 u20 20) u84 84),Z543,Z543⟩,⟨Z1822,(R (R Z6784 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2578 49),Z4095⟩,⟨⟨Z776,(R (R Z5384 u20 20) u84 84),Z776,Z776⟩,⟨(R Z1999 u40 40),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2992,(R Z4401 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5425 u22 22) u23 23),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2071,(R (R (R Z7469 u16 16) u44 44) u80 80),Z2071,Z2071⟩,(R u127 Z3037 127)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4793 u8 8) u20 20) u84 84),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1335,Z5939,Z1335,Z1335⟩,Z2240,Z3452⟩,⟨⟨Z392,Z4993,Z392,Z392⟩,⟨Z1500,(R (R Z6343 u16 16) u80 80),Z1500,Z1500⟩,(R u127 (R u109 Z2424 109) 127),Z3733⟩,⟨⟨Z548,(R (R Z5203 u20 20) u84 84),Z548,Z548⟩,⟨Z1845,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1845,Z1845⟩,(R u49 Z2590 49),Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R Z5476 u22 22),Z979,Z979⟩,⟨Z2136,Z7688,Z2136,Z2136⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z227 65),(R Z4831 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R Z6070 u40 40),Z1380,Z1380⟩,(R Z2294 u124 124),Z3505⟩,⟨⟨Z470,Z5066,Z470,Z470⟩,⟨(R u93 Z1593 93),Z6442,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2483 u80 80),Z3829⟩,⟨⟨Z579,Z5235,Z579,Z579⟩,⟨Z1862,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1862,Z1862⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4191 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4737 u8 8) u23 23),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R Z5559 u23 23) u103 103),Z1139,Z1139⟩,⟨Z2178,(R (R Z7753 u44 44) u64 64),Z2178,Z2178⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z286,(R Z4923 u23 23),Z286,Z286⟩,⟨Z1416,Z6162,Z1416,Z1416⟩,(R u109 Z2322 109),Z3620⟩,⟨⟨Z498,(R Z5096 u22 22),Z498,Z498⟩,⟨Z1735,(R Z6566 u64 64),Z1735,Z1735⟩,(R u113 Z2512 113),(R Z3983 u8 8)⟩,⟨⟨(R Z617 u80 80),Z5298,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1945 u40 40),(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u126 Z2780 126),(R (R (R Z4256 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4761 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5667,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R Z7808 u40 40),Z2217,Z2217⟩,Z3352⟩,⟨⟨Z328,(R Z4954 u22 22),Z328,Z328⟩,⟨(R u29 Z1472 29),(R (R Z6299 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u126 (R u109 Z2361 109) 126),Z3675⟩,⟨⟨Z518,Z5132,Z518,Z518⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,(R u113 Z2549 113),(R Z4063 u22 22)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5335 u20 20) u23 23) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1969,(R (R Z7447 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2939 113),(R Z4321 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4479,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z907 u20 20),(R (R Z5435 u22 22) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3044 127)⟩,⟨⟨Z176,(R (R Z4801 u8 8) u22 22),Z176,Z176⟩,⟨Z1348,(R Z5998 u40 40),Z1348,Z1348⟩,Z2272,Z3462⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5022,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3741⟩,⟨⟨Z556,(R Z5212 u22 22),Z556,Z556⟩,⟨Z1849,(R Z6840 u40 40),Z1849,Z1849⟩,(R u113 Z2604 113),(R Z4136 u23 23)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4603,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R (R Z5513 u23 23) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2159 u44 44),(R Z7706 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3199 126)⟩,⟨⟨Z244,(R Z4863 u8 8),Z244,Z244⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,(R u45 Z2303 45),Z3570⟩,⟨⟨Z476,(R (R (R Z5074 u20 20) u23 23) u84 84),Z476,Z476⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6518,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2487 u80 80),Z3854⟩,⟨⟨Z593,Z5242,Z593,Z593⟩,⟨Z1867,(R (R Z7080 u16 16) u80 80),Z1867,Z1867⟩,Z2681,Z4203⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4743 u8 8) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R Z5567 u23 23),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,(R Z7770 u40 40),Z2184,Z2184⟩,Z3318⟩,⟨⟨Z290,(R Z4929 u103 103),Z290,Z290⟩,⟨(R u60 Z1423 60),(R Z6202 u40 40),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2329,Z3639⟩,⟨⟨Z502,(R Z5106 u23 23),Z502,Z502⟩,⟨Z1756,Z6586,Z1756,Z1756⟩,(R u113 Z2516 113),(R (R Z3996 u8 8) u23 23)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5317 u20 20) u22 22) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1953,(R (R Z7421 u16 16) u80 80),Z1953,Z1953⟩,(R u127 Z2831 127),(R (R Z4265 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4770 u8 8) u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,(R Z7821 u44 44),Z2222,Z2222⟩,Z3373⟩,⟨⟨Z334,(R Z4959 u22 22),Z334,Z334⟩,⟨(R u29 Z1483 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u126 (R u109 Z2365 109) 126),Z3707⟩,⟨⟨Z525,Z5152,Z525,Z525⟩,⟨(R Z1812 u103 103),Z6702,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2553 113),Z4076⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5355 u20 20) u84 84) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1974,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1974,Z1974⟩,(R Z2971 u62 62),(R Z4335 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4492,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R Z5445 u22 22),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z185,(R (R Z4806 u8 8) u22 22),Z185,Z185⟩,⟨Z1355,Z6030,Z1355,Z1355⟩,Z2279,Z3467⟩,⟨⟨(R u65 Z440 65),(R (R Z5057 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6386,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2466,Z3760⟩,⟨⟨Z560,(R Z5216 u22 22),Z560,Z560⟩,⟨Z1854,(R Z6849 u44 44),Z1854,Z1854⟩,(R u113 Z2614 113),Z4152⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4631 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R Z5524 u23 23) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2164,(R Z7733 u40 40),Z2164,Z2164⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4904,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1407,Z6118,Z1407,Z1407⟩,(R u45 Z2312 45),Z3589⟩,⟨⟨Z486,(R (R Z5082 u20 20) u84 84),Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6538 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2502 49),Z3866⟩,⟨⟨Z605,Z5253,Z605,Z605⟩,⟨(R u45 Z1873 45),(R (R Z7200 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2726 113),(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4752 u8 8) u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,Z5592,Z1186,Z1186⟩,⟨Z2188,(R Z7779 u44 44),Z2188,Z2188⟩,Z3323⟩,⟨⟨Z295,(R (R (R Z4938 u20 20) u23 23) u84 84),Z295,Z295⟩,⟨(R u60 (R u32 Z1432 32) 60),Z6254,(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,(R u45 Z2334 45),Z3645⟩,⟨⟨Z506,(R Z5110 u23 23),Z506,Z506⟩,⟨Z1761,(R (R Z6602 u40 40) u44 44),Z1761,Z1761⟩,(R u49 Z2524 49),(R Z4027 u8 8)⟩,⟨⟨Z671,(R (R (R Z5321 u20 20) u22 22) u84 84),Z671,Z671⟩,⟨Z1960,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1960,Z1960⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z4280 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4776 u8 8) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5796,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z7836 u64 64),Z2229,Z2229⟩,Z3412⟩,⟨⟨(R Z348 u103 103),(R (R Z4971 u23 23) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1487 93),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2393 45),Z3713⟩,⟨⟨Z536,(R Z5166 u103 103),Z536,Z536⟩,⟨(R Z1817 u103 103),(R (R Z6764 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2557 113),Z4088⟩,⟨⟨(R Z772 u80 80),(R (R Z5375 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1995,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1995,Z1995⟩,(R u126 Z2989 126),(R Z4351 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4560 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z5465 u22 22) u103 103),Z936,Z936⟩,⟨(R u109 Z2116 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z192 u84 84),(R (R Z4819 u8 8) u23 23),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1359,Z6046,Z1359,Z1359⟩,(R Z2289 u124 124),Z3495⟩,⟨⟨(R u65 Z452 65),Z5061,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1565 29),(R Z6422 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2473,Z3764⟩,⟨⟨Z565,(R (R Z5227 u23 23) u103 103),Z565,Z565⟩,⟨Z1858,(R Z6863 u44 44),Z1858,Z1858⟩,Z2628,Z4163⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4733 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R Z5545 u23 23),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2174,(R Z7742 u40 40),Z2174,Z2174⟩,(R u127 Z3245 127)⟩,⟨⟨Z281,Z4909,Z281,Z281⟩,⟨Z1411,(R Z6138 u40 40),Z1411,Z1411⟩,(R u109 Z2317 109),Z3616⟩,⟨⟨Z492,(R Z5090 u22 22),Z492,Z492⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,(R u113 Z2508 113),(R Z3975 u8 8)⟩,⟨⟨(R Z612 u80 80),Z5279,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1920 u103 103),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 Z2769 126),Z4232⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4756 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z5626 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u44 44),(R Z7793 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3335⟩,⟨⟨Z315,(R (R Z4946 u20 20) u84 84),Z315,Z315⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6278,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u109 Z2357 109),Z3656⟩,⟨⟨Z511,(R Z5119 u103 103),Z511,Z511⟩,⟨Z1770,(R Z6638 u44 44),Z1770,Z1770⟩,(R u49 Z2529 49),Z4052⟩,⟨⟨Z696,(R (R (R Z5330 u20 20) u23 23) u84 84),Z696,Z696⟩,⟨Z1965,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1965,Z1965⟩,(R u113 Z2927 113),(R (R Z4313 u22 22) u23 23)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4786 u8 8) u20 20) u84 84),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1327,Z5838,Z1327,Z1327⟩,Z2236,Z3428⟩,⟨⟨(R Z352 u103 103),Z4979,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3719⟩,⟨⟨Z544,(R (R Z5196 u20 20) u84 84),Z544,Z544⟩,⟨Z1828,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1828,Z1828⟩,(R u49 Z2579 49),Z4099⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5419 u22 22) u23 23),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2001 u40 40),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2996 u124 124),Z4423⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21120 ok21120)
