import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 127554490237064) (lf 117661166649416) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455598217) (lf 1130512371275055172) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 7674737338654227218470) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989884648439812) (lf 12080930868) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473473078771788) (lf 15973179502) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584194665) (lf 13959528528) (lf 7584194665) (lf 7584194665))) (node (node (lf 114358739894408) (lf 900827139401121836) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564827) (lf 963886874261880910) (lf 1564827) (lf 1564827)) (node (lf 118211661586583) (lf 118756383326216) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338862825560)) (node (node (lf 1288063580369010710) (lf 98966650126366) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 23623114840) (lf 114359142055956) (lf 23623114840) (lf 23623114840)) (lf 3473695))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 7315234859) (lf 123159530176596) (lf 7315234859) (lf 7315234859)) (node (lf 15772262603) (lf 16845930564) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 12348915768) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 13691805772) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 963864884029276204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 6051198663690790535176) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 16509747308) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 878307492533633076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499765) (lf 85221278842888) (lf 499765) (lf 499765)) (node (lf 6510288983) (lf 90169349013516) (lf 6510288983) (lf 6510288983)) (lf 140204310388959)) (node (node (lf 319523) (lf 112161729380396) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 1130511268676403222) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 101165136543766) (lf 1990885) (lf 1990885)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 7895990175650529263644) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1130531063778312272) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 8560262135479863541828) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11611119757) (lf 15033983072) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123407757334) (lf 954858784151945262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308436063486623812) (lf 8781388844198808289288) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1103514964915290292)) (node (node (lf 30238650327047) (lf 963880284506996808) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309023) (lf 1130517865075179532) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 6051207674188580175886) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 12148056197) (lf 131953073193006) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 1071946881670430756) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 6789149506826970382372) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (node (lf 7583834157) (lf 9371756724247253647390) (lf 7583834157) (lf 7583834157)) (node (lf 12322785372643846045710) (lf 16846094424) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203773485231) (lf 8560262136579375169606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598982) (lf 85767142006812) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543157) (lf 8265105215404137693238) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 9002893888271801679880) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365782)) (node (node (lf 1269787) (lf 86871887822876) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 1130504671069667342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 114358739402766) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 12282290311) (lf 116560447045686) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 1130537658029604902) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 891802893421166628) (lf 7449944167) (lf 7449944167)) (lf 3408201)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 13690847308) (lf 3154485291) (lf 3154485291)) (node (lf 128107668971721) (lf 1130522266879852612) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 972868786225610790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 145140366778372) (lf 12214362166) (lf 145140366778372) (lf 145140366778372)) (node (lf 64325255864341) (lf 9371756731943835041836) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 16846323828) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175186152) (lf 135253889826896) (lf 16175186152) (lf 16175186152))) (node (node (lf 3422740499) (lf 107213927071788) (lf 3422740499) (lf 3422740499)) (node (lf 2056371) (lf 1144037459110920270) (lf 2056371) (lf 2056371)) (node (lf 135804653068439) (lf 9127690248) (lf 135804653068439) (lf 135804653068439)) (lf 2089211)) (node (node (lf 14966579351) (lf 112160789856286) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 891797948303196180) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321433) (lf 1098959680724369428) (lf 15101321433) (lf 15101321433)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 131955757547606) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 1044943975603830854) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 7674737355146901635140) (lf 7584194667) (lf 7584194667))) (node (node (lf 24740957888523) (lf 1597518) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424645268) (lf 7379508373079091216430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 666607518889443336) (lf 16309199059) (lf 16309199059)) (lf 7852679253)) (node (node (lf 99516339626117) (lf 878307492667850806) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559221) (lf 16845438984) (lf 12953559221) (lf 12953559221)) (node (lf 5973385289) (lf 8560181039900245147660) (lf 5973385289) (lf 5973385289)) (lf 1148555359906676926)) (node (node (lf 1368227) (lf 123156845821996) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 108861718052886) (lf 1990887) (lf 1990887)) (lf 3195187))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 7896071240443822080028) (lf 131403384971431) (lf 131403384971431)) (node (lf 936861435992506508) (lf 1130534362313244752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324303) (lf 127556503011396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 17046683683) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 9371954891426951331886) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771141) (lf 7674593206973476683784) (lf 134704738771141) (lf 134704738771141)) (lf 8523800691)) (node (node (lf 100615985488019) (lf 112155421147203) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 85221547278348) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 7231862345302922264590) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 882796796832153638) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1130537662458789992) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 127556637229126) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222791) (lf 878296495940796446) (lf 11745222791) (lf 11745222791)) (node (lf 12953526453) (lf 954868679756595264) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (lf 1144050110474928310)) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 1130512367651176462) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 9530343438) (lf 14832738461) (lf 14832738461)) (lf 3326229)) (node (node (lf 12416508069) (lf 139650191573046) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 1130511270958104632) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 114360215797796) (lf 7986864231) (lf 7986864231)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 138001863508036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 11140956198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004101) (lf 12885450816) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 6051162634893771505672) (lf 16174948557) (lf 16174948557)) (node (lf 16175136976) (lf 14496399448) (lf 16175136976) (lf 16175136976))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 698139315229851656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061571222) (lf 135249057988616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 208914994790460)) (node (node (lf 1581215) (lf 123155906297886) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 1098963531162615828) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 7305649325995941199894) (lf 15101272273) (lf 15101272273)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 139654083887216) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162573) (lf 1071965573368102982) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 108864805060676) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42334217805837) (lf 14228676692) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 8855256906177794457646) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 7305586267904576503816) (lf 16309182611) (lf 16309182611)) (lf 7852433461)) (node (node (lf 810733704834072708) (lf 107215269249088) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 738675560435449868) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509769) (lf 936825695555420172) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 10773132750418740527108) (lf 100067235512366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575462789314) (lf 1130538756467507222) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 972859990132588566) (lf 1925315) (lf 1925315)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 9371909845535072895004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806795) (lf 16846028880) (lf 61028331806795) (lf 61028331806795)) (node (lf 61029808201775) (lf 134153572876356) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 91268592222216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986667575)) (node (node (lf 118209782210711) (lf 1080976073842098252) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114341567) (lf 1107970729880502284) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 9002749776382260445198) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 30239724199943) (lf 117659824472116) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852101) (lf 1130517866820010022) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 828752498637864996) (lf 16443580645) (lf 16443580645)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 11543085091) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 1080950779504345118) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 130852286480492) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 134153707094086) (lf 1974385) (lf 1974385))) (node (node (lf 14026924173) (lf 878307491057238046) (lf 14026924173) (lf 14026924173)) (node (lf 11584834534455200006170) (lf 7896161332227578953792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12618104419557713690646) (lf 7969930263337716285448) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 7986913337)) (node (node (lf 1279055281468424212) (lf 10469621788) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1614019) (lf 1044920335231418382) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 8560027921910960783380) (lf 15101321375) (lf 15101321375)) (lf 3375389)) (node (node (lf 15637880999) (lf 116561118134336) (lf 15637880999) (lf 15637880999)) (node (lf 119311039013063) (lf 1130531062167699512) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 1044925280752042020) (lf 7986798631) (lf 7986798631)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 15033172046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1130537660042870852) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 108863999754296) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 13422362691) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 6124958618387998687240) (lf 16175079633) (lf 16175079633)) (node (lf 7852679219) (lf 130857453863016) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 918841538044854318) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575901) (lf 891797947497889800) (lf 4362575901) (lf 4362575901)) (node (lf 1777753) (lf 7305649320498383061004) (lf 1777753) (lf 1777753)) (lf 210015244697710)) (node (node (lf 15101075613) (lf 98967589650476) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 738675561106538518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 7305658333195195957270) (lf 843843) (lf 843843)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 1130538759688732742) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 8781587035567761784900) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472331) (lf 14362894422) (lf 13758472331) (lf 13758472331)) (node (lf 65424633159703) (lf 900815588220796974) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 82472499068936) (lf 64327403610181) (lf 64327403610181)) (lf 134705544077493)) (node (node (lf 954862087519248516) (lf 1144021520621748288) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 123159866687688) (lf 1044912086612508684) (lf 123159866687688) (lf 123159866687688)) (lf 3293443)) (node (node (lf 88255274414894044026257412) (lf 11677581358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 891802896575283236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1098960780235997206) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 6641611579735509680158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 1130537661385048152) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 936857581392625734) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863667727) (lf 878297595318222876) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 8265096207105371308084) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 7674728314962298044424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 135805995245751)) (node (node (lf 963870386419851410) (lf 131954482479182) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395)) (lf 3244301)) (node (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 91269867864102) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 882795694166409252) (lf 16443547813) (lf 16443547813)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 1269868) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 118761215164496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155209) (lf 783720904101576748) (lf 1155209) (lf 1155209)) (node (lf 1548443) (lf 8855446071655795523656) (lf 1548443) (lf 1548443)) (node (lf 135804250415303) (lf 9002947931467330224136) (lf 135804250415303) (lf 135804250415303)) (lf 7852597337)) (node (node (lf 14832345237) (lf 131951865233436) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 1130534357884059662) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446814) (lf 107762072190996) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3522845)) (node (node (lf 15637717129) (lf 139650862661696) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 1130537659237564472) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 127555698213000) (lf 123158724870216) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906181) (lf 936856485035114564) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989884648439812) (lf 13087703092) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412501) (lf 810742496161595436) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716473473078771784) (lf 16846274670) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194641) (lf 9076870055333542608976) (lf 7584194641) (lf 7584194641))) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 1008922871206674510) (lf 2056383) (lf 2056383)) (node (lf 135804116164759) (lf 1044909887589253128) (lf 135804116164759) (lf 135804116164759)) (lf 1693418338862825528)) (node (node (lf 1288063580369010702) (lf 100066161770526) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681115943859833552900) (lf 1130494775867523092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 23623114832) (lf 972858890620960788) (lf 23623114832) (lf 23623114832)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 131955623329876) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 936857584546742342) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 130854232637496) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 639011) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 1008900880974069804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 6124985639985762959368) (lf 5839151123) (lf 5839151123)) (lf 9224480056519836713138)) (node (node (lf 99516339626131) (lf 900827139937992756) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 137997836976136) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 828739304498331660) (lf 5973401673) (lf 5973401673)) (lf 1148555360443678942)) (node (node (lf 352291) (lf 11543363628) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 1130512368188047382) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 7674728322658879438870) (lf 1876163) (lf 1876163)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 8855220867485170778140) (lf 7449468943) (lf 7449468943)) (node (lf 121509793800333) (lf 114359612047440) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 972885278900027460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758603405) (lf 16107044899) (lf 13758603405) (lf 13758603405)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486623764) (lf 9002749773083725561864) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1103514964915290292)) (node (node (lf 47830836371463) (lf 1080973874818842696) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341879) (lf 972862741059141644) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 82472901722126) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 15369412773) (lf 139649654702126) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 11007123492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 7305658340891777351716) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (node (lf 167133283991596) (lf 7379517371482252951582) (lf 167133283991596) (lf 167133283991596)) (node (lf 12322920481182758551566) (lf 127553751580776) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773452463) (lf 972886378411655238) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 107212853329948) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719541) (lf 9371954895824997842998) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 107761266884616) (lf 65426915254295) (lf 65426915254295)) (lf 1144050111280365750)) (node (node (lf 237595) (lf 94568469331996) (lf 237595) (lf 237595)) (node (lf 12953559225) (lf 882790748645785614) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 972855592086077454) (lf 15101304989) (lf 15101304989)) (lf 3178773)) (node (node (lf 15503515783) (lf 117659958689846) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745161) (lf 1130538757541249062) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 9002902910864219226148) (lf 7986815079) (lf 7986815079)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906121) (lf 1044942876092203076) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 118758396592166) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 13087719478) (lf 1122439) (lf 1122439)) (node (lf 64324987297813) (lf 7527091331768779194412) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 16509747227) (lf 14027432137) (lf 14027432137)) (node (lf 132507124957392) (lf 1044953868054364248) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570224147) (lf 954870334929666092) (lf 5570224147) (lf 5570224147)) (node (lf 1400987) (lf 1144046255204073550) (lf 1400987) (lf 1400987)) (node (lf 135804116066455) (lf 9003083039456151584776) (lf 135804116066455) (lf 135804116066455)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 10603839518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 1044920335634071572) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321425) (lf 9932996628) (lf 15101321425) (lf 15101321425)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 139652339056726) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 1130531063107223622) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 7969885260326791331908) (lf 7315742797) (lf 7315742797))) (node (node (lf 42333143932939) (lf 14227767331) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (lf 7852679221)) (node (node (lf 117108525670533) (lf 1144021519950659638) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 698136016963354636) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 891789699281633292) (lf 6510288969) (lf 6510288969)) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 131952938975276) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 137998776500246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 7969930271034297679894) (lf 1892547) (lf 1892547)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 8265042150715703230492) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769868) (lf 1130537660848177232) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438324271) (lf 1098986069003436100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 9372026949020989390894) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (lf 8523800679)) (node (node (lf 118208171532435) (lf 112163272900684) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 1071941932861472780) (lf 12953575607) (lf 12953575607)) (node (lf 1827027) (lf 7305649321597894688782) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 125906229436549) (lf 112162266251316) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 1130511269750145062) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 7305739405685070168100) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 7822284265248361283614) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 1130538761970434152) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374702) (lf 1098987168515063878) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11745353871) (lf 783713201077731358) (lf 11745353871) (lf 11745353871)) (node (lf 105565532897460) (lf 963875879145553984) (lf 105565532897460) (lf 105565532897460)) (node (lf 12618104419557713788998) (lf 891787500258377736) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9372058511608756486326)) (node (node (lf 1269907) (lf 105563585773596) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 936833944174329870) (lf 581699) (lf 581699)) (node (lf 1008927826794610844) (lf 135249460641806) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162391)) (node (node (lf 11208532105) (lf 109964048269376) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125765) (lf 1130512370469748792) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 8560262117887677497380) (lf 7449927751) (lf 7449927751)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 139651667968076) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 1071964473856475204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 882806689282687032) (lf 16175145191) (lf 16175145191))) (node (node (lf 1646729) (lf 13087801408) (lf 1646729) (lf 1646729)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 630578721870413832) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 130856380121176) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 900815587817930787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 78074720927756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25502318652)) (node (node (lf 1843359) (lf 131951999451166) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 1130537656821645332) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764496) (lf 7969732112650693017622) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237196) (lf 7526983236581629083676) (lf 103365704237196) (lf 103365704237196)) (node (lf 59928551661581) (lf 1130534361642156102) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 7969930296323065118788) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797112474035109892) (lf 14362001443) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508519) (lf 9371765740242601426990) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (lf 7852564533)) (node (node (lf 954848892909928580) (lf 954870336271843392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 747682759690207244) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 114358605185036) (lf 123709622493385) (lf 123709622493385)) (lf 3219847)) (node (node (lf 10773348927599370608674) (lf 105564793733166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 963880284776317062) (lf 16845553686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 118757322850326) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 7084324430306089467934) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523139599) (lf 1130531064315183192) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 135253084520516) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794827) (lf 878288799225069596) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 828737105475076104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975031351)) (node (node (lf 118209782145159) (lf 116561319460942) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 1130538755796418572) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 9076536752677232869390) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 10846928735012479320070) (lf 123157382692916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1130522264866586662) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 9372026940224896368670) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 138004682096748) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 135253218738246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171593) (lf 900806791725080606) (lf 1171593) (lf 1171593)) (node (lf 1564861) (lf 9371954901322555981888) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 8560226073697495678984) (lf 119311441748167) (lf 119311441748167)) (lf 7986815065)) (node (node (lf 1279055281468424204) (lf 116558702215196) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1630403) (lf 1130531059349127182) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 738671709997269012) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 15637733513) (lf 117660629778496) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 138001058201656) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 9003056033251550101540) (lf 6912794663) (lf 6912794663)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 16107044942) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1107993270875504708) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 936849884811231288) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 103915996881045) (lf 8265060173910305767468) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 7969633025762309292040) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986896979) (lf 135255500439656) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465157) (lf 963877534318641198) (lf 29139004465157) (lf 29139004465157)) (node (lf 532541) (lf 1130512367248523272) (lf 532541) (lf 532541)) (node (lf 53332287348821) (lf 7969732107153134878732) (lf 53332287348821) (lf 53332287348821)) (lf 210015244697662)) (node (node (lf 1843393) (lf 100067101294636) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 1130494776001740822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 7674593214670058078230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 3154468879) (lf 7527046286976412385308) (lf 3154468879) (lf 3154468879)) (node (lf 114912724082885) (lf 13288824902) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 9002947964452679057476) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093899) (lf 15033172003) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 8855337970971087274030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 6125057697579801018376) (lf 48933972254741) (lf 48933972254741)) (lf 134706416615636)) (node (node (lf 1237015) (lf 918844280247222339) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 891797947766325260) (lf 4362592287) (lf 4362592287)) (node (lf 123159866671304) (lf 127552744914956) (lf 123159866671304) (lf 123159866671304)) (lf 3350935)) (node (node (lf 12148121765) (lf 116559910174766) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 1130512369127571492) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 10067214358) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 7379481342685233922078) (lf 4362461229) (lf 4362461229)) (node (lf 61028197556239) (lf 1130538760896692312) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 8781587036667273412678) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448981879698046982) (lf 878307490923020316) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737953558581) (lf 8265006136212335362102) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 7969876220142187741192) (lf 1761367) (lf 1761367)) (lf 140204310323415)) (node (node (lf 963870385950048390) (lf 1008922877850550356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 738675560569667598) (lf 17114325167) (lf 17114325167)) (node (lf 1663131) (lf 107761669537806) (lf 1663131) (lf 1663131)) (lf 3293453)) (node (node (lf 12282355879) (lf 109963377180726) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 137999850242086) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 107763145932836) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 2056300) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 1044949470007853136) (lf 7584211049) (lf 7584211049))) (node (node (lf 14026907785) (lf 878297596391964716) (lf 14026907785) (lf 14026907785)) (node (lf 2056381) (lf 9371954905720602493000) (lf 2056381) (lf 2056381)) (node (lf 119311441649815) (lf 114358336749576) (lf 119311441649815) (lf 119311441649815)) (lf 7852597305)) (node (node (lf 14832345229) (lf 139648446742556) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904130) (lf 1130538755930636302) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 15637880969) (lf 112163608428616) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 1130538758749208632) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831)) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 127555698196616) (lf 131954818023496) (lf 127555698196616) (lf 127555698196616)) (node (lf 119310502109321) (lf 1130517868833275972) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 936839989206581286) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188989884648439812) (lf 12214255651) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 7896017206044386557996) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 1130538762775740532) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584161873) (lf 130855843250256) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1080980466318344270) (lf 1466539) (lf 1466539)) (node (lf 135804653068487) (lf 127552476479496) (lf 135804653068487) (lf 135804653068487)) (lf 1693418338862694456)) (node (node (lf 10551816850382935736334) (lf 105563719991326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 882790749048438804) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556769360) (lf 9002983966861419020308) (lf 193520556769360) (lf 193520556769360)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (node (lf 1053954476615417994) (lf 1130517868967493702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 134152767569976) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 1335374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1144008871808450604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 7305577260705321746440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2007157)) (node (node (lf 117108525670547) (lf 963877534721294388) (lf 117108525670547) (lf 117108525670547)) (node (lf 499757) (lf 1071941932593037320) (lf 499757) (lf 499757)) (node (lf 53332287332425) (lf 101164465455116) (lf 53332287332425) (lf 53332287332425)) (lf 1148555360443678910)) (node (node (lf 417827) (lf 116559775957036) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 1130517865746268182) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 107762206408726) (lf 1876131) (lf 1876131)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 7896017197248293535772) (lf 61026049810447) (lf 61026049810447)) (node (lf 990906280989769924) (lf 138002668814416) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574767) (lf 118760409858116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758734477) (lf 16107044931) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 8265096203806836424750) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 90169080578056) (lf 119311307530437) (lf 119311307530437)) (lf 134705476960436)) (node (node (lf 47832447049751) (lf 1144024267454660680) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1130522263121756172) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 6125057700878335901710) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 15369281669) (lf 100067638165556) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 16845668388) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 7969741127546529169444) (lf 7852630117) (lf 7852630117)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (node (lf 1369155863667130412) (lf 819741998834958366) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12322920480632667160590) (lf 138004279427176) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144046262788374758) (lf 118760544075846) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 7896107289032050409536) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 7674737322161552801800) (lf 65426781003847) (lf 65426781003847)) (lf 1144050111280234678)) (node (node (lf 253979) (lf 95667980976156) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 1130511268139532302) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 118756785979406) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 100617059360903) (lf 123157516910646) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 16845684774) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 9076689887159191650340) (lf 7047274567) (lf 7047274567)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 117661435084876) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 1130531062973005892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584161865) (lf 1044926380263669798) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490004103) (lf 12885426211) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 864785691690139692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 16510050422) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175186128) (lf 127557845188696) (lf 16175186128) (lf 16175186128))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 9371954913417183887446) (lf 2056363) (lf 2056363)) (node (lf 9076798002144061571270) (lf 130851011411976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056427)) (node (node (lf 1302685) (lf 116558836432926) (lf 1302685) (lf 1302685)) (node (lf 117111478853765) (lf 85222084149268) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305049) (lf 134150351650836) (lf 15101305049) (lf 15101305049)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 131956428636256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 108862053908550) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742765) (lf 891820485607211076) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957888517) (lf 14228414548) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339772796951) (lf 7896026214343152943150) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 81372987424776) (lf 16309215443) (lf 16309215443)) (lf 958549)) (node (node (lf 117110136348821) (lf 900827140743299136) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559197) (lf 698139315498287116) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509781) (lf 108861046964236) (lf 123709622509781) (lf 123709622509781)) (lf 3162371)) (node (node (lf 1466531) (lf 139649520484396) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 1130534358420930582) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 936831193113559062) (lf 1892515) (lf 1892515)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 963856087936253980) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 1130538760359821392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 13154222148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046286980775231620) (lf 17046683715) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010591510958326464662) (lf 7822239241346715402292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 747672312182259720) (lf 134704738771093) (lf 134704738771093)) (lf 8523800663)) (node (node (lf 100615985488007) (lf 954875284275494988) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 1130534357749841932) (lf 12953575599) (lf 12953575599)) (node (lf 1827019) (lf 7969732108252646506510) (lf 1827019) (lf 1827019)) (lf 3227913)) (node (node (lf 8412526040113556504708) (lf 12080234548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 1130512369261789222) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 7969822192339821985828) (lf 7852564517) (lf 7852564517)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 7896071241543333707806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 15570526312) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341934) (lf 13288439878) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783713206178758790) (lf 878300893987373086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516147) (lf 1008911876090347584) (lf 516147) (lf 516147)) (node (lf 12617969311018801217558) (lf 9002902895471056437256) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 7986913385)) (node (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1130517865209397262) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 82473304375316) (lf 15101321431) (lf 15101321431)) (lf 3211543)) (node (node (lf 15637733541) (lf 112163071557696) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 1130517868027969592) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 972867686713983012) (lf 7449927719) (lf 7449927719)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 14227767374) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 1130534361507938372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 107764488110136) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 13422362659) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 8265042159511796252716) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 76974940848136) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 135254426697816) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 900815593925050414) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 1130493675550572552) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061472918) (lf 82472767504396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25502253116)) (node (node (lf 1581213) (lf 139648580960286) (lf 1581213) (lf 1581213)) (node (lf 8412670172896167502018) (lf 1130538756333289492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 8560027923010472411158) (lf 843877) (lf 843877)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 711654508266242076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531386436) (lf 1098987171132375110) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 8560226106682844512324) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 14362632278) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508503) (lf 7896071250339426730030) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 7969669054559328321544) (lf 46734814781461) (lf 46734814781461)) (lf 7852433461)) (node (node (lf 954862087519248530) (lf 963877535526600768) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 828747552983023628) (lf 1564735) (lf 1564735)) (node (lf 123159866687700) (lf 972854492574449676) (lf 123159866687700) (lf 123159866687700)) (lf 3227907)) (node (node (lf 10773348923200854310916) (lf 109962840309806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 747687708499165220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1044917584170647574) (lf 1990851) (lf 1990851)) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 7895981169550786134046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806791) (lf 138003205685336) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 7969930297422576746566) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 25840603750407) (lf 774708756574732316) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651826838) (lf 8855337974269622157364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 101164197019656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310421719)) (node (node (lf 819742003734659206) (lf 117653516173347) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 10403020812) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403)) (lf 3178765)) (node (node (lf 10847144912193109418018) (lf 131953475846196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 1044926383417786406) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 7305793448880598712356) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 6641611587432091074604) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 134150821412972) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 8560262142076933308496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026924169) (lf 900827138461597726) (lf 14026924169) (lf 14026924169)) (node (lf 1548467) (lf 8855355999663247949896) (lf 1548467) (lf 1548467)) (node (lf 135804250415315) (lf 936823496532164616) (lf 135804250415315) (lf 135804250415315)) (lf 7986815033)) (node (node (lf 10478020865789331144716) (lf 117658213859356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 85221681496078) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 828743702544842772) (lf 14967038111) (lf 14967038111)) (lf 3473693)) (node (node (lf 12416491657) (lf 123158187999296) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 1071957876786708536) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 17046683726) (lf 3020251173) (lf 3020251173)) (node (lf 7181295691) (lf 1130538759554515012) (lf 7181295691) (lf 7181295691)) (node (lf 16175145161) (lf 114361557975096) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 13690830883) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 8855355984270085161004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 639585921125171208) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 15972810860) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 1080959575597277230) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074925) (lf 936833943771676680) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 8560027917512914272268) (lf 5973401685) (lf 5973401685)) (lf 210015244632126)) (node (node (lf 123158188507292) (lf 105564659515436) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670172895966150788) (lf 1130504671606538262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 91269531746326) (lf 1892581) (lf 1892581)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 7895981168451274506268) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 16845946950) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 9076734940747651481668) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988677) (lf 15033720928) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 9371846805035894243374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 7305649318299359805448) (lf 64327403610133) (lf 64327403610133)) (lf 134706416615604)) (node (node (lf 30238650327059) (lf 918844288233209928) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 1130512367516958732) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 1098955282677858316) (lf 680011) (lf 680011)) (lf 3416479)) (node (node (lf 11611185285) (lf 117659421818926) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 1044925283906158628) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 134150485868566) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 7583686701) (lf 8264925058224903012382) (lf 7583686701) (lf 7583686701)) (node (lf 61028197523471) (lf 14496235547) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 9002947965552190685254) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961593105863866925062) (lf 900827138327379996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825655861) (lf 7896107283534492270646) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 8560172030501967134728) (lf 65426915254355) (lf 65426915254355)) (lf 140204310323383)) (node (node (lf 963870386419851398) (lf 1080980471888609364) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325151) (lf 747682759824424974) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 8560181040999756775438) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162383)) (node (node (lf 11745419399) (lf 112162400469046) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099005867796758692) (lf 7969885242734605287460) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3342663))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 1130537662861443182) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7584211025) (lf 127557308317776) (lf 7584211025) (lf 7584211025))) (node (node (lf 1712269) (lf 810742501865848876) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 1008918473160114252) (lf 1564851) (lf 1564851)) (node (lf 135804250415255) (lf 8560262102494514708488) (lf 135804250415255) (lf 135804250415255)) (lf 7852466233)) (node (node (lf 8117414155484147122316) (lf 94568603549726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 10403037198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556769360) (lf 108861583835156) (lf 193520556769360) (lf 193520556769360)) (lf 3408159)) (node (node (lf 101166211170440) (lf 13422411848) (lf 101166211170440) (lf 101166211170440)) (node (lf 119311039013061) (lf 16845832248) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 7674728331454972461094) (lf 16577847527) (lf 16577847527)) (lf 3293523))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 972885282054144068) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959))) (node (node (lf 145140366778374) (lf 12215148598) (lf 145140366778374) (lf 145140366778374)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 16375832692) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 134154378182736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 94568939372588) (lf 5570207763) (lf 5570207763)) (node (lf 1466523) (lf 1080981565829988430) (lf 1466523) (lf 1466523)) (node (lf 122609976533143) (lf 1098953083654602760) (lf 122609976533143) (lf 122609976533143)) (lf 1693417238545760312)) (node (node (lf 10671546511) (lf 109961766567966) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 1130511268542185492) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 1044916484659019796) (lf 123710025179345) (lf 123710025179345)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 4094009357) (lf 123159664394326) (lf 4094009357) (lf 4094009357)) (node (lf 1679437) (lf 1130522267014070342) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 135252279214136) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 639043) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 7674512142180183867400) (lf 14430150867) (lf 14430150867)) (lf 958579)) (node (node (lf 117110136283283) (lf 1144021519816441908) (lf 117110136283283) (lf 117110136283283)) (node (lf 499741) (lf 10402988040) (lf 499741) (lf 499741)) (node (lf 6510288981) (lf 107761535320076) (lf 6510288981) (lf 6510288981)) (lf 1148555360443547838)) (node (node (lf 1351843) (lf 117659287601196) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1130522263792844822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 7969885235038023893014) (lf 1925351) (lf 1925351)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 864776895597117468) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 1071971070926241872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 1044942872938086468) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479093893) (lf 16107724912) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 8855392014166615818286) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 7305658325498614562824) (lf 121510599237829) (lf 121510599237829)) (lf 2023543)) (node (node (lf 10256777044238822162438) (lf 1144024269602144328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 1044920335097200652) (lf 8523341871) (lf 8523341871)) (node (lf 2056413) (lf 6789140487533087719438) (lf 2056413) (lf 2056413)) (lf 3383707)) (node (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1130504672680280102) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 8560036937906308562980) (lf 7315693637) (lf 7315693637)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (node (lf 167133284139054) (lf 8264961087021922041886) (lf 167133284139054) (lf 167133284139054)) (node (lf 1712209) (lf 1130534363923857512) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 1044943972449714246) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 12953526455) (lf 8265042170506912530496) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003799) (lf 7969885227341442498568) (lf 65426781003799) (lf 65426781003799)) (lf 1112522164304265398)) (node (node (lf 1286299) (lf 98966515908636) (lf 1286299) (lf 1286299)) (node (lf 1597507) (lf 891797947900542990) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 127552879132686) (lf 14832803997) (lf 14832803997)) (lf 3277077)) (node (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754491495030974873608) (lf 882806692436803640) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 107762542280772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 127554489745446) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1122437) (lf 12886237248) (lf 1122437) (lf 1122437)) (node (lf 93091568025198314593337364) (lf 7896071249239915102252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 16846340214) (lf 15101206733) (lf 15101206733)) (node (lf 132507124957392) (lf 1098997064119713880) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013723795) (lf 1080971124496269356) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 698134917183275016) (lf 2056347) (lf 2056347)) (node (lf 8191327264458147414166) (lf 134149546344456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 25502318700)) (node (node (lf 12953313437) (lf 117658348077086) (lf 12953313437) (lf 12953313437)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 6125057705276382412822) (lf 15101305041) (lf 15101305041)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 103365704237220) (lf 139653010145376) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535388872717) (lf 138001997725766) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 9002902928456405270596) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143932933) (lf 14227767363) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508531) (lf 8264961095818015064110) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (lf 958517)) (node (node (lf 117110136283269) (lf 918841539252813888) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 698140415009931276) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764553) (lf 7969930265536739541004) (lf 119311441764553) (lf 119311441764553)) (lf 3187075)) (node (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1130537656955863062) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 114359276273686) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1144000075715428380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990906280989720716) (lf 13959913552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438291503) (lf 130855037943876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 9002758780282980319240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 118208171532423) (lf 1008918479804039244) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 1098963530625744908) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (lf 3260681)) (node (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 936839992360697894) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 8560118002699601379364) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 9371864810638310735902) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 16846225512) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 130855172161606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171597) (lf 819744752982736926) (lf 1171597) (lf 1171597)) (node (lf 516123) (lf 1144019866924728384) (lf 516123) (lf 516123)) (node (lf 12618104419557713788950) (lf 108860778528776) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986913369)) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1130522263255973902) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 7305649324896429572116) (lf 17114603743) (lf 17114603743)) (lf 3277079)) (node (node (lf 12416508041) (lf 12885540928) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 1130522266074546232) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 118758262374436) (lf 7986798663) (lf 7986798663)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 14362001486) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443753096) (lf 1098986071620747332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 891813888537444408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 13423108168) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 8855337969871575646252) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 6051171642093026263048) (lf 16174948553) (lf 16174948553)) (node (lf 7852679251) (lf 15570141288) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 900827139535339566) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575917) (lf 882790748243132424) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 6789140486433576091660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 1843357) (lf 95669054717996) (lf 1843357) (lf 1843357)) (node (lf 7822338331541218279556) (lf 16845537300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 90170020102166) (lf 876647) (lf 876647)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 103365704188044) (lf 7895918118056491204636) (lf 103365704188044) (lf 103365704188044)) (node (lf 12248998395249496195084) (lf 1130537660177088582) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722466349) (lf 936856481880997956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11610988683) (lf 14362001475) (lf 11610988683) (lf 11610988683)) (node (lf 65424633258007) (lf 8265006131814288850990) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 675614718144200712) (lf 64327135158293) (lf 64327135158293)) (lf 134706483601589)) (node (node (lf 954862087049461892) (lf 1080971125838446656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 119311374647496) (lf 118756651761676) (lf 119311374647496) (lf 119311374647496)) (lf 3260675)) (node (node (lf 10773348927598900822020) (lf 112161863598126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 882795697320525860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 127553416003606) (lf 1990819) (lf 1990819)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 9371720695450234617886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523106831) (lf 1130534362850115672) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735787) (lf 8560226107782356140102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789794823) (lf 878296495806578716) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 1144013269854961716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 7305793433487435923464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421687)) (node (node (lf 963857191810515078) (lf 117660831105102) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325175) (lf 16845471756) (lf 17114325175) (lf 17114325175)) (node (lf 1728667) (lf 91268994875406) (lf 1728667) (lf 1728667)) (lf 3195149)) (node (node (lf 10847144907794593103878) (lf 139650057355316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 1130531060959739942) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 8560172045895129923620) (lf 16443547845) (lf 16443547845)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 138005084799084) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 972891875969794128) (lf 7584211053) (lf 7584211053))) (node (node (lf 1712271) (lf 918821190502998046) (lf 1712271) (lf 1712271)) (node (lf 1548459) (lf 963880277192065096) (lf 1548459) (lf 1548459)) (node (lf 122610110881991) (lf 8781587002582412951560) (lf 122610110881991) (lf 122610110881991)) (lf 7986683961)) (node (node (lf 10537312397) (lf 123155772080156) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 1071941932995690510) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 7674728321559367811092) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 15637880997) (lf 131954281152576) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 1130534360702631992) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1098968476817391652) (lf 16577798375) (lf 16577798375)) (lf 3244369)))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 3020251149) (lf 117661971955796) (lf 3020251149) (lf 3020251149)) (node (lf 5302214667) (lf 13154607172) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 118759604551736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 13690830915) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 954857684640317484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 9002650693891923230728) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 16375513196) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 1080971124630487086) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1130522262853320712) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348809) (lf 9002749775282748817420) (lf 53332287348809) (lf 53332287348809)) (lf 1720444884563640382)) (node (node (lf 303139) (lf 109962706092076) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 882790749182656534) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 9076626829067826954262) (lf 1925349) (lf 1925349)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 6641611578635998052380) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 1044949473161969744) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 15033172035) (lf 13758472325) (lf 13758472325)) (node (lf 93696104703966975552176150) (lf 9371864819434403758126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 738665112927502344) (lf 64327135043605) (lf 64327135043605)) (lf 134706416484532)) (node (node (lf 47830836371475) (lf 109964249645128) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 936833944040112140) (lf 4228309039) (lf 4228309039)) (node (lf 190221015138330) (lf 6051198666989325418510) (lf 190221015138330) (lf 190221015138330)) (lf 3449251)) (node (node (lf 15369347237) (lf 123156980039726) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 90170356236324) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 135249997512726) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 7583834159) (lf 810734799580200990) (lf 7583834159) (lf 7583834159)) (node (lf 12322920481182758551622) (lf 14496784472) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203907735727) (lf 114362497499206) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593105864873598986) (lf 918841536836894748) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543159) (lf 9371846809433940754486) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 882780301003620360) (lf 65426915254343) (lf 65426915254343)) (lf 140204310192311)) (node (node (lf 7896026205551422750854) (lf 1144031966183538774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 1130494775464869902) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 108861181181966) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 15503581351) (lf 12214452278) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 8560181053094384680996) (lf 1892455) (lf 1892455)) (lf 3375433))) (node (node (node (lf 145136138895364) (lf 12080021539) (lf 145136138895364) (lf 145136138895364)) (node (lf 31339638579221) (lf 7379508371979579588652) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226540220488) (lf 1130538762373087342) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695761) (lf 1098992666073202768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1712265) (lf 810742495423397932) (lf 1712265) (lf 1712265)) (node (lf 1564843) (lf 8855446073854818779212) (lf 1564843) (lf 1564843)) (node (lf 135804116164807) (lf 972852293551194120) (lf 135804116164807) (lf 135804116164807)) (lf 7047159865)) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 16845488142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 936830093601931284) (lf 193520556769360) (lf 193520556769360)) (lf 3440927)) (node (node (lf 127555698213028) (lf 116561655005256) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107132035269) (lf 891820488761327684) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 107763280150566) (lf 16040911047) (lf 16040911047)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p29232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ee114843301691ee62658fde8edf21643dc82f08e9f1dbc41d874e9fdb17e47f64fdd83423f727ffc69d0dc13ff62f5845d074d16be2d786689ff70ac47f043b586e617e41fd83b489b33ef406e44d589aa150c26c44df80ca137a1cdc37107353fe61d38ff781ba1d843ec4ff58b3e19a27bec43304522682133c1d704ce1e467be87908ed721143b54ff385620762163c4fd058e056226fc4df1fae02260d080889fe3188431e4fef820a051a7ddc5f906e60fdc7dd4fd79fae1f6a3e7c7cf108e1d2c0424443888610fc2ae4fed8ba63fb227fc4ff0ab93d2e1b985f707ee3d2a7c8c05909bd208e42388230b3502262f88f90810f021c00080889fdb0fb430f4feb86d200bc1c04fdf86e23f7a7f4c21506213f9e16f89e69f033e043e74fe5805e3f327f1c1a10be20ae40ec4fdf80963f7a7f0c1a10be607627efc40307353f7611f81d69fb708e40764f6782ee010c7b344df86d617bc26f83a89fb3002c00d85d709920e6a7ebc8150f313f562a684449fa717f437585af0cdd3f467b888289f9f09040eb4fcd86d2172c25c83808a2b1b8c33085b88a27144c2a585149e4b01e47924fcb894e14427e4c5d709923dda7dac2b91f693f1e2708a009f8b17bc27483a89f8720b47e0c08505fb20543a842d58c0601b41db42d385a60bf416a4fb583423ed27dfc1a1047e075c06d8fbd8f2a1d8641f87609f7713ec1db4fb9801e002c0aa4fb78016055a7dac5e700c207621d8c37307613ece0d08105056207647d8c1470f2e3ebe41d876e9f5b01cc1da42a9838204bc152c2a905ea0a927d5c16506921c6c75881808d8b13e41d8415d87fe174c30f415982ba005c0ac46bf8d8a168435f4fa9890e15842274fa78bb607327d2c69d0d793e8e2eb86bc9f4326144c082db13053e7e1a982cc9f3b04340ab482f8f7e20ba0dac19f006608ac0da46e9825a0a8a372c6e50b521ba27cdc1a903cf18140f34f9990be1ef617887cb0f791ece42187b29f2f1b4436689e89f2b1b8c37082cb0a1d12a625486a29f2706ac10780249ef301647bc4f91856607627c7c2390cd13e3600c85b89f1717cc1d3c36b074d3e261b5806507513e1e02b806519d93e160d486010b713e0e33687488f0f020c3c38f81908e1d2a3d2c83f0f493dfe30781d70cda20a23fcc8150ff13df642287a09ef73dc43f94f7986d60e9c3ebc0830fae21143a444c18982213c400c84310013dde1b8840500820e6a7bac5b90e161a7c2ae484b8806187a0dcc19f1e0206e2387c70f0e7b212c39e8f7390321602420c31906c11c1642787050e7f1cfc420437f86d20dfa7b8c8450fad3dbe0cf81b49edb17d430f4f6b86d217041e9837e9ed31d643c44f67821a04ca7b2c57706ba1ca27b1c565070a111a7b0c7090ae61b7c3934f5f82ca0d1406c81829ebb0c9431d87149eb7206c40e87c69eb31c241a8872882e313bc404877e8273058c2c084bd02e104d609a800f02711cce02583968e6300243998730877301dc1dc4f578b063d5638e8f5390ae205a1dcc3730a16180c1dc4f5186b61caa7a7c5d307293d362e181b49e070dcc7814f4b89f20eda7a4c56508953d1e13782ce9e8b012c09b4f43803a055a7a0c10d02b51cae384872a87670dcc1d94f3f86e2069c02680249e7b129c2ae4f3b841a08b23b2c8470ec92dde5bc8b770ab93ce62ed804d07311f4e40a87d29e6f211c3c343b389f60fc41d94f3587e63cce2fc8f2e9e0713ec1f883b68f1f012414e81368e771cec3c747698e761da2052c16d01491dee781877a9e630dcc1d94f2f86e60ed2792c3731e493c7e78f877a9e5b18fc12a4f2b88c23ca63a087809e4f1c240f386010c0a1caa792c60707693c8e0d481e69e4304340aa4f1f90b2205a095c12b024a009278ec20d04a91fae2b284d08e8f11843a387ea9e37180c78cc37307713c5e78385829e2b0dcc30383b89e2706a430381e69e23158424384469e1f129c26b4f0d8fa21d6641f87589e1721643f5476790761d9a41ac83f10691ec634e86ba8e8b1d143d84f09908e1f3a003c0070002171c31e837f106a20fc3e8480590b220123f8c77310311d063a087f08e8f1d1c40b85829e0f3ae440c4f05900a3c0e42c88489017207440548098e7e2022780c7d3102a1e3277fc32b1dbd3bf61068ed48e4b1c243924efb8d5e0c843894ef98f5e210c4274ef7841a094277ac5f70c3d3bce2ce86e29de316a42d786649ddf16742cf86649ddb1d0c4294eeb814e3b7a774c5fd0dc53b9e1918eca9dcb215c4244ed9863e3b62771c6af1391096616b830504b13b860d581ad06213b7e10682329dbb1e4442287cc9db7108c2ae4ed98d5e1c4a76bcec306c11e763e18773909a1dca397c72f0f3a082a76ac1bb065e08b23d6c84d0f593b4e1ba83770ab93b4628e849f09853b3e24f84ee9d9b045435284d29d9718d438a4ec984de3b1e106832f06213b160b181709d873ae43e14ec185c2272275fc26b05793af63c2866d908a1e42335c66b0b4e19b23e4c7450f91208639788210b353aee25384d29d7321344254eb78f823ad642c877a9d67059432183490e3a060c758c85d0f0720743c1485790b2215a757c0a704653ab6197822e8eef215c42c87c08e871d0c3bb4eab88e6160a754c163063205c2753c16506760602752c42108893a8e313830b0ab9) (ReplayFast.packedGroup 6 0x346c04b884708ae379a6a6c5e70be6377a68ecdc3078e371a68dcd1d078e3462423c23f1bb913666f4884709b23f146a68dcf078a352a423c06b108a07cc42344d99bd213646ea81fb108d13666f482271e4e364c6e5805b01f2346c04b8de7078a115c6e2823f09b22032793c06d10863c9a6c7cd8f00ba3db46c84f4d8bee3ffa39ac7610e6937ce2688553088d37963fb87d08e63025c3984dd580da3cc26e7c06d1085346e68c83c51a3537362bb818a9b97372c1e28dcc9b27364c1e28d909b83108c0524bbb97722eec2ae4d959b2a0f1c6c8425986a609626b7c7390f313526217837e90b30dfc2ca83a6907b08a46f044839a960ef46a442c780be40c43ec8761047e0382113c0691bd235bc798822703e607ec6e08d471b9617cc02e823f08ae3d32113c0691e6235bc6f482c701f2089c0f78d471b96099e22b89fc844f04ec2418df31bbe352c6e188591a32179c02e823f207a025c1338795107a0cec3d2818104c63ad411387c106c121366ef8d4b1b8621642f3903d0cda20a430785bd1bc10b1e0348f311ade37a442390351b9e07bc07c884d08ae377c6e18d1907a6179c04b8dd5107a40040bf8de3058e1bb46f24f4d83ae1e543b080dd012e03e468b44839e9a120c7ca857b0a723dfa7cac4831f171484500484da06a3d341e390291b8e3e5468e44838906353c6a58d450d0a40247c54483909a120c3f9866d1ee241046ef8f8b1b8d410681e8dc3205240fe2f283a6a07b017411f903b8bce075a426c8590d0a371c2f98fbd109a401281cc7f7090540de2e0860e9b9f373c1e38dcaa06b353c1e38d4aa067353c1e98d48a04f179434283a720133dec2414fc59a9a0f746a74fbd80ba08fc0eb8fbd01c135be6f48fc51add40167c58ffb9fae3f827e2c0691e62379c6f980691e6207cc6f390291aaa03e40f98fc49f7f08fc7df8fe09f8b37242f9823f03ae3efe3ca876101ba025c6904f95847e025c2f98ddc843f087c13f82f09e9b352c68c80971b8608fc02e8f4d01ba04343b0815b0f2a0aac0e94d6f80d23cc46b78de713fa37ce22b8d549ae310bc7b54d6f80d23cc46b88d6f1be60f1c22b8d4e9be7211c6ef83d31baa3f2437d8de29baf064c4e94d71908e3e740c985389adf0b640348f31108e35bc1e383bd1ae2375c7e482a51f2a37ca6b7c0691e62211c16c8ddf1ade0f4c6ea8fc9054a378c7cac28913993dfe8148d4d1b8a3db62f9823f0f371e6c7c54f4d9a96370c6b78d19034208fc02e8031012e03743af87610f2a074c0eb82ab0b32056c08187309e4f07fc42288469d473bc43704deb9dde3db26eec0dd1f7a075a423c8471bba0f1c6f5479b8fba1e6c0eb48598d0a377a426c17f05560562425c7670011211e1ee83c51bbd211630383b6908717e41db45158bfa145241fc6051f2920f602e8fbe904f179c7bf48258b7a402240ec1a91e4d206e3868ea2902b0dc481348138cee4012408c0571fb9203e1b58fc4901b01947fd47ff833e3d323e5c5d31095060e0b281828367067c0d941b1833e06c20dbc19f036d05ce0b1817282eb058c0ba437b86d20dea1bec36906f90e0e1b48382830b05940c2418182ca06020e9c1a103a50ea61b583a883af06840eb41d5834207521d5c36b07551ede3e587b68ef31f2c3bc47bb903a1eea3f4c81d10351efe40e87e88ea71efc3a94737902a1cda39cc8150e711f6e40a87da8eb720543ad47e7907a1f9a3d7c8430f5d1ea642687a885e3213417847e5909a1f923fdc8590ff5082e41f820a8fef20fc3fb426d908e09b23abc8470ead1e7e422879e8e5b2114396459b904e166a3fec8250b3514fe409853e8ff7203429f47bb902214fa3d4c80f0a7d12963ff84a48f3f1fec25247378ffa1292178c7bb05e109b63d4826c84171e7c10540098e6e002239ac73500111cb639680088e731ce400450318be6019422b83a6a05f17fc1d84ffd80be3ff27f0c0651fc10b561b982d49f230f347c84fad86e63eb27d3c1a71f4d12a638584a8836b17240da4f8b80ca3e2a399c3710e650ece03b83b29e9f0dc47a74f0380ee3c0a089c16b02251a8e38586a2843306ac10c47238e121c8a393c7090e4d1ca63848728884b0dd4212417d82ce05f20e6c1a703990e5e1b88396873b0dc41ce46278e1a189a1dbc373076d09ee0d6827a831705a40c5502d864e1c4a1ccc37107310e561b88394a00f180c803502b86ae3d827b2c7091ec93c4e03c8f129e730dc479c502980be01946a2502788820e62812c6710cc908de0718024846308c417b8236a047180c797502180da3cba80fc06d203b17fc797501b87f20dcc27c82d49d930d4c764479b8f7e1e6a7bfc1a1048219ec7bf5019874227327e8cfd10c1d405e20b8f2e8d8b180c3625015805e0212808c36b20210e061b4838083b306840ec4ff38342179c7f941e780ea06a416581e6a02700ac042501189c20ea27e7c1a11f9d403e0398f18a01b17042f0867b0c1d3c5603c8f14905f1d4c417860ea01720bc3a950098d02183a282cf8300fd13fe28284fe8ea301fc114875104c620543d34fbb80ee3eea803c37300ee142c1db4fb380c23eca419c84710651d76422875ca00b08a42e384331fe13ec602c81051f61400e3c882629f630ae42748fb11fc1099e0d08266a003132429b47b98ba61ee27efc18702ad)) (q (ReplayFast.packedGroup 6 0xdc42198c1ea21f016482e510d86e60dc48868229120a10cc2188c03176e2ffc0f581ed162e302c1e786811202125c487510d966e2cec59885c703d607b45878b47005e0f6c02c868122171794814510996962d242de82f9061608cc0b5830102da2ccc128824111f2089459881a71e7e009459b8373167601941e0882691f305ac0b688fb11f20092883c22516613f060b6816b1e7e2cdc2f081a9220a00941b98b3b078207ac3078b0f105a00bc02c8fc0a20b05b40b58f3f166e00fc58783db219340c430747c5816205ca0e2c61d0402069c01281c50b711dd623580b102e61dd486447b39dae1c5215dc33705760d843d987c4a2071c34311855ca20306ac0d4824ea1ff052c0a78024a1fb058c3d450fb8426095287cc37106ea111287bd06d1ea6160287ac5a90b3a1b02879c7f10b0543c630883ad0819031e063817ca1df060c876cf1f0b0143ae71a8cf30786395a874c1db04a5426e17b82f303ba426a12bc5730e4d094e12b82ff04a5439e8458f5ca1cb127c3fd50e38cbe4372401c8030e2943862ea81cca1bf15bc86ec35b0e51436e75c9072a1b312bc089418586921b4c0c248019002213a86bc64521ab0d2438e50d38ae63d62847c115211d4346382902c830b051438f8eb10309429606c90a49e5b033c79650cf90ae41b2866c1db04a1432e293857ca193106c21c50c7893e147427748019002130a862c7390b35430e19e9094a1830cf438d50bf90aa41ca85ec3210d6a1c4a834c3490d9a41a483950b3817a42ca85dc20d06b6095285cc349212d42de0dd829ea16b191438e50b3816e0092858c1bb03f942be2a6844a90071eec42947458e8a200a856c6c702760b4a855c55308951efe3df8434a153106c21a50a784d63be61908ef90e2542961a081450da2061415e90a38f661dfa850c65f06b609440388254a13f215c38e509d8956044a84dc0e9049d42663bc8802a12f190c38e50958d9a1c6a849c1bb05414246253850ea11f1a94151508d8836118a845c8530fd215f2844c0c50465421e79484629f331b4c1358f98a10b14842c2508386921c6c840ceb1030541fe30183b0a0fb194c38e4ef99df20a3a83dc85b20f33ae477d5077860a08ba0bac0a702e941d63568712a0e71ab481650719dca1c4a7cccf990e3d41be369871aa0db0d0c367871aa0d709ac3b750699dca1c6a3bac7e70ee9202e405885ca0cf180c81047bf8f7e214a832c4250ab9418e26686be9b3304ec36382d0998f076c1274cb180ee3cc2657cd99196201940318cae9963366466380611961366602a805700b236626e7c5cf1f7d0fee1fd8dce9c9717442e98e4aa0c3014c03f4ddf821a010c6ef505f8be6075a82ec7871f7d371e0388dc69fbf01bc7ef505b8d0a183a82cc35d0aee1c9a82bc56f0e4d4156039901c82bf061c0af4483897e120a829c5db07fa2052828c27d036d16be2d485ae8f1700ac1ec878aa067176c819504f89f63c620aec68702b9412e2e6828b209541360228100a09706dc80cd0190f19412650d846b1459411e0238396858f0fac16350458b863efa1cec5db009a0e72821c7a504c541062f283cf005a170c81442198c4a0862793c5c30bc219ec7938fbea07300a40298082a06b13ec1f58844a06701341cd47678ece06da818c82d05fa021a814cfc30c1d3f162f0867908aa3f12813c5d307fe205602388149f9f17b47e75009850e402280cc2fd00fd404e03b8f32a023173c1bf43f38bf20fca804c5cd036d35262e78d488c4f1084313500584de0b423b3c76702413ffe0418f8303ad0fce1f98fac9fef1a141e3860e9fe71cb43aa80b49fa3136c2c885389f8b3f441d344d980ba13627dfc03304463dba7cec061056207627cac4fb1ba93dfe2ce8f2e9edb03142244f279e6e20ac3074f0d88ae409a751c0650be63f3a3c5c4bb07010ed603683b48ecf1d9c3c54ddf899a04da6e9c01d026d113e02b9012889311242a2844e9b9717cc032824108aa1e6a6e3c24d1b8b18047914237821a08dc7ce4dc380c6404242cc34b06c911fe01a842f08fd1fd62c087a9103111fe23f87f50fe63c247b88858844f024c1134d9580be3ff41218ff69b27148450b40e1842a16e206fc0e10006037a6c8c2c302b1363e2908a289ae317f47514d538b8e025c01a8229016a3c341bf4d5182fe353e2bd819c9a9b133c09b4d4b8eba036a6a3c42d1ed535162b085929a830d5c1884d3f8bfe3c6268dc0611fe521363fd877085ab0ad427189e284cf158422242279aaa0b54113806b108a37a41338de6908f049c0894735806a35c2113cd5505aa37a413382268907172c1c04227844e373c6f34227844e3552163c4cb0735089e6ea82d5044e37a4163845710990b1e241805b01f21cd4500805b09c23dfc1638dc70bca1a141d385390fb215ec81c42c7a00a051416347359bbe370c68c85e709b3025c42344839b22115c6c742d59bd21cd416a8d4500d621140f9903485ab089c39a8d411bd2136416a8dcf09061ee469f8fc91aa2352c2f981fb1a8e0a9414490191f650b5681a8d4f20660b547e48d530dda354239acd1b03e6346c03588451bd2379c1e38df481bb1cd406e4d1d8082174c1cc4d1b9b92346c0fd8dd31bd237546f38457044e365c02d82b11bce03e47df4d1b9baa37a468e8d4d1bd2089c6ca805b01f2) (ReplayFast.packedGroup 6 0x2c4c3498205177a0b0c5cc805500fe17842de86770ab615442a485570e9a0bf43d2882d106e183c5ad83bb079e1dae7d68bba8d27177c30385fb17722ef402c85bd079e40a2327c0ed16b5071600882f9061608cc0b084010b66242433b81b50f121e9441b816d02d203b45be401191f20be4185823302c210042d989090a9215442ad85571036009c5988b0f0b923dbc3c2866d00222ccc0cfc0571f9d00463108677166217240138f6f0f1220d431e8f3710561e3417e87850ed6067c008801305f20c1c4868b470bf607c47918b350c9e2cdc2148369038a208434985b90ba218645a782a1050e2a1a0e2c5eb16760fcc0e2464f966a2cc40cf801100260be4183804b0ba62cb414f85b9050a1a4c47f8a75104217a43278b510dae2a22486c5e10c1e0eec1ed83cf07c62cdc59d8b43009640d44228f13165a2cbc26d82ab120f01547f748f9811e058241bc24304c516ce4848bc11696009c0da878d05fa16cc0208b250ab615442a4855702da05a483080ed16ed16ce5a5855b0a92113460984331341100617c830b0466156c0b5854902da3cfc226840118263df45a544018a92156c0b6816b1e7e11340b082f9061608cc33b8049007e05b40b58f3f004e070420082290b662c5c41b8bc90f2309042f6805704c61e440eb483782da05ac79f81e903da302c2f0883711cf40c4412483786020c1c1dd83cf07c20f8c5ff8c03180e3c4c42286071e0613e416845b38452059c21985c7102629dc51d8a81106e09043e9837f0706047c5c08b1103da0f6c5c544018cee00fc0b6816b1e7e009c59b8b0f0b8e100459981ed168e1784882440182da05a412085ed00ae075c3cc82fd01da07168308b2a82c30be418582330ab605ac180854902da05840e281a7035e3cfc012844d06e610042d98229221a2d2c59b8b3b16664424128867704822d1c48f81f90c3a2c3c1e189168b670dcc2a4855b089a0c2c0b38301169231c46078c2d0b6609445ec8241123202c446c45b38bd600d40f581ed1642318c1e18059010619ec805903688030be41858233038a05b40b585490ab63cfc2268161060216cc2008b4918e2303c2178c4311ce23e407b825491cf090c07b8b7488030be418582330a92156c0b6816b038a3cfc22681a7004a06bc0b08301221a094420041c582c20be4185823302d60c040b681c5121216cc486825504a206a4012837111ce24240b388d716922efc0578906921b24240b5816d11f224342008c71177e09040198bd903520094483d115222e318a200c8f902da05a4076816b02da241c0d4802506e21002486c8f902da05a45a5824301da2caa484c909220e2d220e2c16105f20c2c119855b02d60c042a4816d089a0dc401281a904a223a448388f9121207145a44909844608a45df4907920e090c11f8bdc920f156c2a885490aae2d741208b7691d305b40b480ec838b2ccc5958b31047e089447c416182c20be418582332222156c0b5854902da071411282291662069c79f8025089a2cdc1b98b3b11d210a459f8683077a254449e80931207187420848e984520dcc59d816d02d608945988f3f166e15242ad844d16660c2c18088e9049e2cac11f863b123123a603285f301ea2c3c01783c307ff05b40b480ed04723ffa0e2c2f9061608cc8888161038a15242ad844d07fe16cc473c0f7085118c619d83608b6705ac0b68903120a0092214c429086210b459b4429967e10cc60143ff861605ac180816d02d2093c47c8401004a241c47383ff120510060b48909120a23a41ffc0d916c610cc59541c582c20be418582332222156c0b5854902da0dc479f80250b5a241c20083ff0896240c63a80930776059c46a85b30b5a16dc0b5816d038a2434318846d167e2c746f48c23015e443a200c2f9061608cc0b6816b06e200942d291110ab615241cc844b02da05ac1b8802502d2239c4838f3f0602100410080f5220223e406c8b7c880316cc2d6830b06021a1c33480f7049d058617c830b046644442ad816b0a9205b45a48bd902c200940d385a50b5a2efc1118b8d181e31d4616890708020e6422584290f263cdc8228c630d0e187a200c1a705f20c2c119855b0a923f6c481844b07ff0ffc20082009fb716cc2d685b7034e05ac0b68093040207141ff890d08da310a63acf2f07de0fb41004b8d85f20c2c1198bd9034e2efc5a482230b5a156c2a483791b9e11343c289030cda10bc6218429185a3cbc79a88fb81260802214c16d02d217cc032842882c30be4185823322222f645a4863f02da05a41b88373181e30b401a85f300ca05845df82230b9e3dbc47d878482c32f641b98c2d00ca17cc1b88c0f006a168c0b68169039a058463181f916420f0c041874911f719b4214cfdd03ae3f6c5ba416197b20dcc61680650be60dc46078035061605840b38301078217045c68c750fa61f6c1c0837f0e6a0e9c1d48429093e1ea43f68463019e08fc12788d9016223ea63ac5f30f3220b481e8ff716ea03d46214b8d86e2303c1b98c2d0782182c5ec8065006a2c8410182970532020c5c68c750e963c24241511182d605b40d48025222231e288bc371181e173c01a8373185a07cc59083c3221d44561b98c2d06e2303c1e087ff12021e3404982fd1642444e02c8082a22315242ad8371089a44342a4855b06e21134112890516aa))) (q (q (ReplayFast.packedGroup 6 0x1cbe0d1872e8417068c10547c586461f125dac34320dd2e7e1938172973300ec8084b9180ca417a5c6c3d91fc9120e01c8482858f012c16346c586e61b12407c063101d247e1b9891e9717101c68e484580f22112026c04d1f4d2e061a48eb510ae2e025c2d0b91ea63aaa5c0cb6b03021b1c09d851096fb11e42c14b7590923ad442b818316e3090c86a4b6b86921c6a5b3c3270ee63ae4762908f20592d8e0ed8f9e96bb15bc1ab872696b71584246859296ab3ad442b8181056a1c6a5a8d0ed1d4d2d3e197816701823b242a3817c9697197c7b2417182e20602417c097006220ba5a4c0cf03052d1e2c08b439ea61c6a59fc51b1d9d2cee1a98cc6966f0c1417a8b35837608ba599c32f20ee424a598c31b20e92cbe17f82f304652cb61ad865f0e49139627287a885830d746e642bf85820bb415f4b2b80ae40ea593c0691e812c966e18fd71f392c862ff8664963b0a2c0db4b1780ca3f12589c00b1e5d2c467ec8f2e961f01bc076479b80ca1e6a54ec5f300ca19b47c781d6953300ec2e78f6e9517006c7c64a8983ba093a3cdc5f30f3520462f98810950f3c5c38a481382d605b44094a8181f2000a53bc5fd0cd11d9e2e6828b0ecd29d62878fc68c9f175c3274a3b9d7a3dba4a1c3c3074d247e0b5816d035201e401249198b9e00ec3c3c7871edd1d7612385ed08b237722ccc1a10eba19b40eb81d301b6166409e872c922f37941bf490d8b7a183a484c07101d92406180872891ff0c9c38a48f99ebe23a675b836090970f1c786483b805216ca41bc24120063f3a417c84b02411e9e01d85cf0f4e373a40dc5111ba9204e2d185a500491e9e780837e8f4b411482187888f23088c6f4478b87de41523b5c16b02da0dc402080248ea317cc7bc4081805202021becf8106f9193e1fe864e8e9b3da405a46c1920224b413089428d2701643eb8f908c9f13241ca45e180b241022adc065104d117604b845d1b29155e02f8ff88a9301641d44429838e08b2001c00318f10ffe1f8901c838b015403f4161812e02d2001c2f9061608cc0b08003164e2d542ad85490082113407f8041045210a44d040498faa001e3a9808680072d540038161004e0be41858233000601240e280590aae16cc5b888e9047209345ea85f303ae0ffc3c983c31e6e302c0da804d177916ce02c86810b7a0f3c885455780b2009c2a88557181601345de90190369155e1e180108aa31a042de83cf0bca20bc81c41c5804e07141148c290d0215443a587a304c608e4474906116cd15462de855b02d615442a4855702da3c2479b81b517763cfc5ff843307b60dfa0e2c55b0a9217fc79783bb07d20fc422681c501ee08a45b18b7108661a0424b8a9c838b014c0088c0b038a08fc81d8f83207107160298c0b1792301c2de905d176e07a437f8be68093000c1148161004e01242188429187e01343408de9208a1e243c687a505fa098c11c88e920c22daa024c0490ab61524225800300fa001c0b0802705f20c2c119816d02d204040e28c3f184641541dd80ed049a2f3c02b85e707fd071611485b28093156c2a4844b000608a40b082f9061608cc02481c50b671a0c3488a9c838b01641cf807d02d605b461f868120820f3c6f48a931e7e1042024c059086210a461f804d0d0241046f44003800e058401380490b923efc3c682fd0bc216cc2e48fbf0f1a0bf43c487590452009c32783bb00fe000c02980b508620712327c5c91f7e1e3417e87890eb208a482e9039000602d4218842916d6308c1f690548bc301240b08f350b923efc3c682fd004e30ec2d9c05900fd07165b590551845012600385f50452058401382f9061608cc2ad816b0a92155c0b681c517863cfc02485d5038207dc22685b3134210cc2148be717921a1c02b807f0e9219b40448c1b0d3a1b0430f840909a116ce2a4855b089a059c2ab84d70b662a0451d8a990d6a047c5c845b3886610a45f38c17170a1a1c1448633150d10063e7837e838b07b45e140118866354a003c011047205840038027038a19dc2008b0f008200fc59b89091662171c1318f6f1e6e1e8a200c6770452098c3d188331e6e204c0da8401009a01045894401962e00fc5db41c5811e2c92003c30b060200441288255047205840138007121207142e48f6f0f121e9413186771901001e18583010022094412a816105f208cc2ad816b0a9205b479f844d009205b40b58f3f0472009c00384010cee16cc3a88b37078617822d9c67702da05ac79f80830e9a1e941318229166e171c7e081ed168d10065a58c13045210cc0e081db03d22a0454582dd17e9001e0b6816b1e7e000c20080870e961d3478487570f4a001c5a5883b1825001e02a80590cee001c1318229166e2cb459d85c70f16181c1bf8b431e0610a2003c6770c422cbc5cf82290866001a200c059077617842d98401186117861dd8401167516ce33b822904c61e8c419881317fe10063038fac838b009c2ad85510a92155c4848bc10cee1a4c13187a705fa021c03f83bb00b21daa008c16105f20c2c1198401121216cc33b88f9038a2c4c00887911769004620088f9038a004458982f9061608cc0b085b30cee2424013816d02d21a4c79185e110361d343d288370c9d206e48480270ab615442a4855720c201fc5ad805917760fcc2258de9086226822f0c0270cee) (ReplayFast.packedGroup 6 0x3da28a4c343229146ae2ba8fcaa2ef0d4c8bb4ad98d5a2b62388c6350e2146a642b871aa34f0c6c38a4f758c063dd28d2c77d2347082418e82f08e231abc388504386421c426e9c115051d2bfe0068dd2954f0d4c0ed834916c6410c1674a9b954e18cc54d4aa795fe2a9a75bceb722d1444e30c9112a343028c212443f8aca157421f84d6a0d70cfc835519f837e08c28bac2f504652b4e1a6832b22e92b3e8cf8ad305be2b3a8cfc2e105ba2b6a13bc277059d46760ed83532201466e135828c9def076c1a98ef6a08b0cf482244b189621a8a15dc26b057546668c7871c85770b6c15d51979d6a215c7965195862a46228c9c32117fd46468b68eed2179463e193885b10be46361258c22837b069c0d481fe819306f406482309587190c561518b8bce07628c4c33d230f0b841b051858f82215c84a51838912460630e8690a0df0d5c837517f90b62daa8bec11f0d620a3a898c5f90b710d561aa9130a2f7033c09d916596760c145b1424b864e4592050c24b014145e60f2824ea2ef3ad442b8d99060a3cb28bac20d1dd6216c3be8f2ca2e73b647729094a2e317541184fdb89123f6a8b7d14b0aa63d8a779cef31db145b618f811f1d8945ae3e19169866e0d82775c7731dd53cb61a48f2c98170d04605516790923bea775ceeb173d41ee83d906ca2cb1dcc75c8ec521470a2481642bd828a0af48518180961b174435e4ae386ee0dc42674045808a010c14f4ae1961a2b845714b0d8d9e1b44586513da27a1f0284bc33d212d310e3308c42a2c7053416051618b8606da8afc00b026500f601e81fca2bb1b947134b5586862d543b8515b869206028acc34916a9455e1a481828fd70e4409787eaa2ab1594226855309ad454e020844897330eec5cc5151944214a45014fe59fca27d257fc63b15fd0eb61d684148177084c05d8dc0a29f18fc0678252a29b14bc253914b870a1faa822d0450e39420686a834921014526369871e9fd31c347f45135869a44d28a3c4a70a5e447e2b28385099d433e42b911f0682059475a885703060adc067876f040e095279ec14d0292009215bc34316d60adc0c04ef3a19e2122767c70b1d9d08662b28f3c8143028410c40c78ad20cc4063469d8d3a3bcc35d480b901613aa8a2c4af0ab936661a48eb510ae36628a1c29f0bb20a8a607c26f181d45061929074a27f217438f513d90ae2daa89dc575031544e6761902ca26f0ca489050af84de42ba89ac32906c944ce2b28444a26315d40a8818aa25f180c371512d82761b7c802512b8e862172313c6570c4d44462fa9110a2531e741b051278da205c624f81708c2318443455125869a0d92891c5ab0b621992890c35106c9410e363813b2085447e31f90d4a23b1b3c713511b864e3b12820c34920824352570c6cd15c144661e08ce4a2030d24880511785d20d9288ac26f05993cd61938f34a20f029c8835035864e40d2889c6130b7144462fb872aa21f045414f510d8bee1b8a85fc3271d8a1de485f510b86922ed40a29040a2130d1c84a4b098c8e2c22149c2930621441e3a18b9ea20b01a40ad5101841a093c77b80cf0c7e44040c14f9b840a07fc0358f9a9b8b01ac6e251019d62435285ac3591d8d42be0a882d098c7159c631509388621c52847c20d166b0cbc59a4f359d8a40b408a8f349f3f15dc1ae8f9ea0ef0c6c389506f8dbe1caa82fc13b030141760dd8230a097198c7a84fc1814e05ca7cfcfc11f3e31c2822cc2310bd410e5b590419d6206026cccb6b1b32060281dc5430aa6113281cc1ad1ef9404619e90109e5b43547968182a06b1c547768b9ea0531504857501d8e1a0844188501190922154801cb5518453da60658f689fff1a945df4ff9814e3d227fbc16b04e23b1a094c3271fee3b12063c129018d1ede3db88549fef3bb48164ff589a61a943894fef824604a40124fe585be27927eec5651a393f6e1c284489f8f1a94374c3310dd13f1675b818294bb0ce419d8a5c9f83079c40e807105813e9e2ce8ff49f3f371c40e80750315038618282f7061603827c7ca27028a26427c6c30505ee0a827c5c2730d452a6e31a8a9a9efb09c40124c038aca0e1460184ce9ef33ad40c14f698ad205f279ac6a5054d30fe36e8c3e9e2f0d6c38486dd0dae038677080e10621299e19d833714cd2abe19c8aae9e1b3ae45984aaf866e2aba767c273062117761c586b90bb93af62d0859d0dcd2f9e5f382a69bbb0c4477082110b7132061978c809b9b01d440e4d95839208c26a9c01d02b5352634f85b89a3b0e142224cc7838e08c2640c22f18eb0a441884c718aee0d743954c63825a05f2621c6630b7130fe36b85b8985b08443134c29866e3b5a611c7c906c1306e81681150d4a135260bc33b0305304e19980cb0465303e1aa8310981705140c04c07865e06ec59b82a69807154c2224bff8c661c525fac26f177d2f9e182823497bb0a4c11a4bd9865e07245eac20d045d196632c865d0b712f3e01b904a88ff0ef423f4b258be62c9258bc3c7162d1d7602e875c921b179c48647b386361eca3bac3230ee92f261e691128d270f343494bc18bca3fda58ec347216917362e68b1c928701644a141c5805607125dfc32f2125113e1f1844e977b00cc6a44bbb8a563e2a5dbc05d1fb91cde1b787368f3f0dbc3cf44a586de1292136c1a504d9)) (q (ReplayFast.packedGroup 6 0x7ac934866d000203cc3c58bcd00be2d7a3c5d03d00ca2da2000c0f3000107460499054800300040f5830d0606093c0e88093136907460e88d4680030c2418181eb03ea0b3c00092690cda1c3418687090f16093c9398d47207a09049388b789a8f1c343848b5f048649c45ef478b86120c0c0f581f5059e49a4333882b1e1219b4186926d03aa49cc12890550f160fd45e58bd11a8e2f6a939c093155549b60f5870d0e1208e49368be3048231fc938c5ff0cdd49b60fa926d24df1bd43798beea4db0fe47ca526b81e6093a934c1f903d607d4414866718dd499e2fe866ea4cb1c3438581a706e2176c2dc437b8b8a12e4216837aa4bb08e4337525997ae0acc18683030bfe0944633824113612c861b98bd717e21c3418685590e160c3c2a783030a8e0c240d385db07de3dd42dc8c6b059e17fc159825118ce090455546678e1a1564187854f0a8e069c33383731642176c7ba92590df61bfc37a8c5b1f92321292ccbfb24b21bb45f78fc917f12c86386870924ba2f1c5f485e7201a40dc5fb8671164149761b9870d0ab21c2c187854f0a8e069c92e8f750b7217fc93286f51839499680686f518fd498e639900d182149762ec90250bce495637d8be0a04b20946e5c6fb18ed199e01f870d0e12372c92a92610cce08e45fe925d1796496c81b85fd2049497661e8b910f321f6c7c484db18421c2481b86f50ce235c46474667a4c21c243338be924ba40da930c5e50bce2f32333c70d0e12497c2fe86670ce240dc610525f8dea323a92ec6710cd5496e37a8be2a4ab1c3438581a706e2176c2dc85df0bfa49544128bdaa4ab495492c88251d42137c61752598de62fea92ad25517de2fec7e492578dda2fe292ac8250df631547e48c769b970c3418182511b962fac619900d0df61bfc6008c371f92309a6e5cc830bca19ec806860f0b7616f42df8c210cf649540328dcb04823f3c3cc87db1f12136c5f986ff18aa10147e483991576312c2468538a4ab2f1c5f086ff1f922f4a3cdc2410f35494e7b8866d207a2f7c7fe8bcc922f17042df8c188b8f10b42e38917090949461128f6ea49f11e43198a868c0317d43008200a27f0d1c7af86530f0644fa90dc33d243549362938580a49719147ab5249864a18d4543524786563baa922c7731d721fa409cc1392059490e16f9168a4770d4439350c591fe106c84980ab0c56118c22f805f074643120dcc5cf037148de91b923b19dd48fe07c8d328eb700cc1118161247e1d6c2ca878d1f7d490680c9008a47f2edc0b087958eb21e5291ed23d247e39941e48e78a47f0f341ef8e5ea47b340467d83c519dd48b69168e5f1c620f447324d8d850a0a1c6c6523b9c620f64732523989221a3291bd2371a020f0c7225237877e0f34671522da45a39141de8e78a45b0e7c1e2922ca46b030c22452338842112a003c0070fb948c611480b4a45f015c0414f898be63e22916ce3f077e397a915c225153147ce8f990c099ab33548108e18a453157c2675227942226ac0588978a44b1f4c1c152238aca133a0dcc1b90705457e00b915ea4430314118521f80764024780cf01070548763f8857e9d77157c2968eba97cf0cbc0dd8be6a4370c6c2c08b471032207c75c87c9243341dc37883608e0b1c1483b52178bf20ec290ac3492129461e18a9186a427036484348018a42160235ad0bd0d6a2002908c31f1d8941f61a38b469097017c4254bc9805a2f222e6c34720f912c601b85cc84f309e4258520f86160be4119520d805a37a22ccc05b0b31200e18d88029f330d0c7cc423780de08da894c31922512dd619c8b749eab3d542c043b789f60eda905ca070a3e28aa904ccdb07a633f2903c3250e2548161918172a40740447ae5129a25205ca8f7c5d323dd480626482a29ddb3bb47ae51ff8ee62e7c053832f04660c145b34eaf96ce2e7c1828eae90830cec42051fd9032160a1dbc077076d3c7e78f8582a3f7181c2dc51f9808e0e628fbc52b140d15162a9854509a547d61918ec4a3e7474442e4b439686160a8f5c1a723d5476e19e8f5698c70cc46314271895609c2139c27323b547c61ed8e32981f05a460751ef808e0e6a8f6c31902e547ae0d5822ea3d340cc2244d318276144a5a2c34921dd2c7e11282231a6120ee6138b45163e315441d8c52a3cf17442ea82a0a3cb174c1cd51e38382012c15251e18ad211128ecc1a723b12b962958ae4a3bf02fc012484784de0d5c166427184e2211a8eec0410731476e35b84a89bbb0cbc6ee51d9835207f28ebce551cea0f3c6784a9388662a4a78fcf1f030143b687681809f8b0cec7e251d58a4e25ca63ac5210a4e287a14ac29518e93506384826f1a814456290852715e101c603780712229474e19881671efb3b847be8310a3a31fa42c145a98b52167435d51cf8a4e26328e6cb3106363b5a8e5ceb91eb9472619d91c78b063c7c0c151c58a4e27c28e1c521134d470619d90ee8f6718ec3d94d53802a354a8dfc5b50b561b9a796c8571d6a08341a98f2ca36705a48d9818aa37b01d428751bb8ee62e7c0538230a3732c747728bfea36f3b9438a4dd38d4a374a7c7cf8f13c946d62ec86bc95b31abc56c51b384f60c428d8c56709a109ee164827aa35f15cc3944d499da635242ae46a18ae6437213dc10f0d4209ea8d6c26b057b0d0415e4f698666) (ReplayFast.packedGroup 6 0x1c243a482fd1ee220b47c4866b0ce2183c36885bf01e232120afd2650bfa17fc3858c390dda30dc078c2992369020602b8fcf168240f49328609105a0bf40408b4d0bfe057c5b480f11679057e9328b410bce40f402b8fcf0c1220a441682fd01022d342fe85ff1ee2076415581f503ee00047c4815f1076414c3688b52907740f441d80f116dd057e7c484db0bce370c2278f9117622e540af8b7a969b2de40788b4c8c13015c7e79265168207d40fb890d0c1217f46394609921a015c7e7926518e617fc304490d8d022432304d265165608e438486090cd619c44868c7a96c30a5c0264b5f8e1a0c3418187090bfe4154127866e96b3414c1194b4183ea07dc63748378cee20da0fac00103ea080a0afc06f021a057a495c70b0e121b8437184db05562d020facb2117fa000417d8303061224ac2fb86150bea0b3c0fa836505a91e2e3668c8e85ab276c16f89ea83eb0c2418182cf034e1754555854f0aaa07d48198b5918720b5428686f10f152d661e683c9061a0bec1848c6118a21ee42649027054608cc026492b834e17545558b2117fa1c3438592650b7230f461083c316b2323c1848303059e1c245f282b312561b345a04b5998420f0c38587090dc21b8c26d82ab17ca2d067fd8f88964300045944ab389fa1b82555c70d0e160dcc89847cf8f9e3faa40dc6ff0df631623c5c4c9186d1d7603b84fb07d63cc2333c6ed24de2fe42d4c4c90b51137e02b882d05fa0dea1facc271812315c2ff926486f70f6c80a42d5861a0c0c1288709179a30cc1598241155a1b3455941f5987a018e61083c3165100060f581f500020eec031837b07ea419c16a830906060b342a787090aaa143c37242d5877600fc17d83092036199c2ed90331f92132c15181cd05aa137c5f542d5a036199c2658fc924c20c2418182cd07760c3417d8709078e1b9426d875d05aa2fb23aec6fb17c22e4c7d98bae8ccf30f41e08c208bdb133435d43f580c600040fa85ed07ea199c3ae8c3d07821bd45f4475d98720f0460e46679f92199c5fd86fb1909199e37a925689bf1bec61b43f587ea137c61345ed86f600041dd854f0aaa206c1bd8063000207d40f580ff00da0dcc01f870d061a15641818709061215540d380f901e6093c05280250206044c2f6875d24e2199a3aec36907a62e945e88bed16822db40308d1b034200d404b8d6e8ccf2f2c59c8c0516ca305404b875c8bdb176c16343a9a4be2ff21bdc00107760dec1d4848389f632c21d4c00107760dec803806303ea120c1d483d707ba03fc602448383ea00041dd837b200e018c1d481eb06f649942ff8001077607d4803806303f20f7407f848289bf1bcc37f8bfa89070c34181825106120b3c6268bd117da3124159867b04821a2c558437b80c60dec00043f587960ea65f786f518b50dee61e83c703a50b5640a823283a703fc62841d18b7a03d62df8c7680c707e4637405d8e1a1c24938400183ea07ac0fc8303061249a4336800117e22f5c0318ba901ea30ac02e901b07f231ac1679259076d03d600081f924d219b40f58bd71ee21c2403285f317223f847c48fcf176e08e41558b6109b63f4c633405d800207e4934866d03ea2fc40f58bd700c62ea4385870901ea2dcc11f805d176e074c04485df05562e0c63540f583f207ac0fa800116420dcc934866d17e22f5c386830d0ab20c3c2a783030a8e069c0e8825118ce03fc2f6824103aa03d41598f7518d503d66338c0d18a6151c2aa85d918ca31a426784b90cee1a2c56340638e1a1c240308f9d05623f3c2ef81d324ba319a000d2691ee219b40fa81eb0e1a0c0c38483090cce20ac7848001059a018c2f3903d05aa03d4385854f0e1215545ce8b59174e019c1d48bb106f62e8c28780650dd63f3c2fe8bac86f71c342ac830f0a9e151c0d383730c063dd493285d917422eac5d7837b174a0fd47d643a9974e153c2aa86c70566137c28881d51746090469f8bac85ab40f42f382d5173a2d641d48bb105663f840ea8ba304820fe482a8bac87531c2480d8ba300ca2e447c48fcf0472136c7e98bac85ab179c386870901eb01847ce8fb503ae3f3c5fb8bfb0472499a031c1eb06120c0c0fa8001059a49a47b8870b0e122e6c16a9261179a018c40783a9074e2f8c26d86eb0bfa494c5ef8b5f08aa03d45e842d5800207ac5cd81f5178e0c2418182cd061a153c2aa84830c0617fc5f1825117be0ad43c58bd30a220b523c5c3f91556090c6a3448386e61c3438581a70b72176492a400183d607d4333882b1e1200042ef85e709064982000d2690cda1c2c38480010f1640f40ec82ab16c22ddc3018b838a161baa5bbcf710cda3f3c0ec82ab207a1564385854f0a8e1c242aa8b830dd617f40798b769707136c1d480f316d12d860fa8b8301e62d825c1d2690cda02240798b7a8f1707ac934878b17b62e0c6a6c70d061a0c0c38485fd24d619ba5edd2531a8d2e0e0f581f524b62f1a3c5c1eb03ea2f1c333882b1e121e2c92d448386120c0c0f581f50f160b3c1b9803f0e1a1c2c2a38555034e49942dc8bcb0bb2070c5f0848317062c9c08684fb1a991e2e1b9870d0ab20c3c2a78547034e180c80d90071eea49945e983f50bb22f2c5e88bdb06f62f82000c0010f16024c803478ba4d219b493680f30f1549b60f58bcd00be351e0798b5e8003)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc21690348e431dcc75c911b097e40b237cc37106ee157c37c84d10dff1a9408a81288df30dc41bb92288deb1c242b78ed28d87029c81a44bb897212ec094466786e2307c610858b1da518261ba83712265177e25f83828bb703fc07c87911a5d165e5db85970c791766159824103a9165602a85948b7f016401687868b67170c3074595805a0212269c3251d9511fe21787a6888b1c84332438180760e02209cbfd0dfe31ba200c3271dae23fa1ffc3ef1ba90fc62f386851679017611c805c86f73c945af430f80be115c23f42c580be115c81f4299805e1f3a0d0c0ff0825057e38587090c0a0b14371408198de01263768c88800f1884339863c8003020402483bb1e4a0124003808103da000458d8c2b07c20f8c1ed8c25184e06846004049800e012461e408780aa0dea024c1a70102137c2ec8607061e0a6459081e903da01242008087010207b40f48b210532069c26f85d9061e181c0248401037e16ec0178c6918ca2ea402a80830e963c241bf8b8d084e314c1f885b2810f01e40438bf9173a01540af900d0df22fdc1ff8bee810f1bec04382fd105a403437f8c7d07fe3162024c049080331045f686fb189501267818401005e31a462980491f99100640d8bf90df22fba187c401000e02040f481ed034e30045f48c0d09be17641874401800e02040f481ed034e176c93284df0c0a2fac61586f518710a660d380810532176426f8007185e02040f68007034e0a642ec84df18561a1423380010e1a15643858547080211142088c01085a24f457a8f850d1510065908081000e069c14c85d909be07b461592650bbe239a14ccb21010207b400081a70532134c2ca860709be49942dd85bf080219fc8644401981a2ea4017842d00aa10022dfc0790c0e413c233860700f2405a2d9c9fb0c76267a2cac2991642001c04081e903da2fac2ca8c2a89a7134c14c8b21010207a45f98595a062409226fc70d0e160dcc8fd4299964202040f481ed0bbe499414c8c65010207b40f48b210bbe499414c8dcb17e5134e04081ed18c90a6614c8be9181a0c3e37d8c1885331654017842d00920dfa003c001000e2ca20d0c08103d20bec18483fd034240ca0fac4cb2401068626484cb0546137a003c007010207b463740078102001c932860524be020400392650c0a07a43338bfa82bf00bc7e140078342001c64480590e1617641bd874b1e121aec25983e8800f0f3c2f280070a92136c0d08c1901020f3c2f2805902be2e840e88c1d1f2230240fa8b39053220b417e808500562e1c14e8dde8533209460841f5805216cc60841d18e161c2430282cb0dd5057e26d870b0e12203c0af8c1c834302040f486fb17f9057e30286e0810302045f240f18e161c2407840f58e161c2489740818002020459440f18c0613e43704081968207d404087931e1203d414c8b41010219b441480f1079e03d4486891702be1bb463b415f96820204336882901e20f3c2f3860f0ce2015c07a8827121a057c75085fd24c5057e38687090cca24ac63f40f583ea2d0404087990cda20a407883cf02be1f6c7c484db121a03d437c8c7681eb2d040d080f518a906865a081f50e120b9430486e5169903d626f8c4501ea2f02078c0810cda20a43cc82fd0f263c245a085e703ea1c2c0d0830f09a603c42ed8371034e0744595430f861e134e14c805706f6306437c8c0885331c2c14c85d90d8612cc61083e98b820f6c7f5430f8e1603c418783bb07d220ea187c5db061a0bec2a3855520662054269823316c10686040866d10521e4c5a085e703ea07dc16c82fb0a8e069c28c815f0b7e0dc42ed926503a22cac26f83fd20a60b9414b817d061e06845af85fd186e1bb461c41a18d02179c0d0830d06061c24128868916a60904310891d1596290c55888230d9e1a9c868430f8e1a1564187854f0a8e31dc6178f75169b1bb47504b2b96560f8482d4b2b8e1a1564187854f0a8e30946258f750dda31322dfc1f502be020433688290f320bf45a089170b7e2cac1f083db18092cae2f3860f16561a146024b2b80ae40522dfc1f502be020433688290f263c245a085bf07760fc441dc90d185d16fe48b8c2107b63fac25983f58b2214ea040c057168207d404083bb07c20f8c1ed83cf07ea057c5a681c30b7e30047e7883a8b7f015c595903d1f9e16fa595cf3906e2015c59582390e12069c7e78b53092219aa5a9c70d0ab20c3c2a7854718fa30cc7ba86ed18fd2d3681e8fcf0b7e137c600883b96be305226fc4df009916fe6248c2520aa2db226fc30d05f62d621facfcf07e902060fa815f168202042df84df00ae2d04040882d05fa20a47b88fcf207a179c0ec82ab165608e460a8b6510763ed45d0806f00ba30047c484db1e82020c0158b8690773054386870924ce30722dfc91700ae3f3c2f381d905562cac11c860f0ce216fc376883b005e48bc3a58f090d5a3faa41dc70b0e1230747748c148b7f1c243358c7c82bf1c2c078408180ae2d042f381f51f9e02040af8c490d0a20ec14c829718fa2e3c2df802b167b183c805922e9077015c7e785db06e2179c0ec82ab0e1a1564187854f0a8e1c240d3883b18fe3dd461980870e923dc47c484db0dc920ee02b8fcf0e161bb48da8c7c8c130a6463b415f968207d42f3805703b249942fe815f165608e404385e70e16) (ReplayFast.packedGroup 6 0x224c0ca802300260dc41bb895911c604c449284d691c7224c0ca81910036007c4ad87250cbe03b446988d991260654407836711c6236406c8d6091a70d9c4694959912606540c8880f0a8215947ac90e30c7e1354476c32910cf0ba489044d58b46008c00985b506e204c435e84d50a3215fc40c8eb912b2234c76c88ec8e4b0d447ac87250ae646fa407c80f11260654433495b85c644da4acc8a110fa22a47af841b01b211ac843495381823b7a4a8c6b11da1130e8b690990985253e17086af06363bec77c885505da308a4a6c37506e215a424880c3088d249e0618c62924b168c2da86bc9247197c12a491d9d8618c2487c569018605f2482c33d120924361b8837723612166171885890c30ca44304905862a46148c442bd84d60b7436882bc91eb2cdc5df479d8f3a3b120bcce4d097e05e46c5486184de0b8c151483b88d6439a390c3471ea9074e0e98ed302ce1b061b388668a2710b4299883a83a71ab428983711842172c39086c103a60dc46108001178a00ec47a472186e230840008bc50076172c17d830906ee135c390827d054204b443083bb11eb0e043ea873b036d218641d8373187a0dc461083c100c607ec63747218d5e1c8429781d312451c8638489270b5616d4370878b1249074e1b98c3d06e230841de81d300c51b060008bc50046004c13e828b026e2e5a289c37118420ddc267872118c113661ba8377190e32242ae445d82761b1c289440d89b223920d0cf530af904ce44181330c3a0682099c1330e12006c22e81330ade18242c988f510c110260b385630de904ce2d885ab0cca182420686c10266241449f8947127a20ec321846d0ac6312420449058c12103447ac37306e2235e049840e82671824099819711c91b0630488e7081b006c206845d91621172206c001061a0bec0cd8495045e1b020d0c37106e6220c0d0840c916303f400148838c12226a430c56310770d9c46e440990760dcc76985711d0a1024737483b86e605a46238409186120867728b308f7f1efc4a8863b121d1efe319863512091e1e1b388da8c1318243c347a78b9249423c3c37106e648b2304c0ff0c1106e601d81b88e4312e4458460986e20dcc91b445d86ea0ddc22e458f86823c7a2c5c4d311ad136623988e28813251c49f88f508ae1154840436788120d9c216c42d06e60dd41bb84d9097616242c683bd187630f42ae44d9885a0dcc2c584d918be0efc61d458b885a0dcc63083bf187913661b9837506e20ddc916845d8b1e162c2ae442d86e60dc43048467245a0dc42c4858d1842307c769436788120dcc1b88367085a1464916442d88120dcc26c845d07aa10b41de8cef07a60ef41b9872103f239a2390c3bd07a603cc07c83730f4e00ec2e7872103e61e1a390c3bd0f4e1c841b98e028f4f0dcc6f34721877a1c823c3cd5d1a52025c111874d8e9a3efa390c0f301f20dcc37ccd5f0eb634b222ec4d906ce1174460469387b6446222ec3710b0a20643b9845d107513661b383711c7e0dcc1b88e3108120dc41e483c719c6392407c81f301e6349c6ff8d5b0be6115c26c465184de0cbc85b436786ce2302292ceed0f890d9e1b3852508120eec24d80fd08ce47f41b887731d72446c81681150d4a4554458436788ce12441b388a108ba47f21b3c49101fa1494233832702c60d9c43088a91142106c2c18551102e206431c863b0c563c2c3fd87731d7221d488d8b9f205a00c408386971df6220c0908efd0ec621f4410879f0ca24312333c1a3034a0bc2292c8a908ce102446085250b0a20643b9911b1d7240b425b88172322058c3fd841b0cce119c2c288191d721dcc5cf80a71106228477e849110ea134c463466790fa119c20488c10a4a161440c877322363ae481684b7102e058c3fd841b10ae3ad47af85cd114216c42d584910cd221bc7b288ce8aa31efc47f4409888a2304099c133081212ee2c885890b1a313c6288ed2881304cc44d84951cf2154420484bb1161154644d85510a661be22a8c8c1088b04cc2c184451142226c1b888190ee62e7c053848b089111162048445103211763b98eb9173e10cc47f44458266160a204c13306e238fc09986091182226c1b88c1f1842199c769858310321dcc75c911b173e23fc018837106e638c42d885ab092e03fc07b8ce31ab611742a88e4f1c9211142048e530d263912333c37106e638c409986091182226c0b7848b01fa03fc07b856b1a4e338c6ad8e4d0aa23924204878723f91826304858f0ccd18261b88e3e8267226c30487a7116204cc390853311811e9e2d185b509661aec1b886ad1ca11c863d3890d08ce253a304c89b026610b42338721123a18244a68819129f0dc43b9883a929b14642c0491d8266119c29988e7129918264ad8609129d1c86216889b0e42243640c890d026614642c088c0921b119c47388a08267119c48688e7026610b44504133921a1be40b780230026119c1b98371081e04cc2da85a30d7639147188e511af203cc25e8d5b08ae254a48bc33d06c1243640788c091cf158487c48b9918e228423688a8901f119c1b8880f10321dcc40d883b973e029c22488a09053148445c48278a4e22c240dc3270ee63ae48498b9e901f119c92688b10c121f3e45087a788d622a23c8c791129611e44ac479188d611cc4a847878ee63ae460d911a885b)) (q (ReplayFast.packedGroup 6 0x323a11ac1cf1a99017602e8c3d0be62edc0eac0f316fd01768038c8f0be20acc2ec81d500ba320a038cc2118f600045e2830d0ab20bec2a38b57046a11341158a92808b00441a9820d04de3b247fb816d241e0114012807122f1102618282f7053d0df611187a486e7004405c91de86cf44544fa4343805e0df404142ef801e3eda0e9c5cd1d623d7a0bcc2d922ed04ce3e480238632490a008c8d30021006e07583591e39004600d870903a6235c008813302ce10242b38ed3118215cc26a88290046220c3c88585102e3ad4449886f1152231c19d8f5f04c2060c43e8875019e42ea011c023113504ce0e988d7033a144c099402380361c240e988d70c1210b40ce81670f0d006e0e988d70022006c01185190a5e14b4460819d119e05e42c288171d6a215c1a1886f22ae41b406790e9111505e623381790bd9008e467886f11ae04cc0ce88c10c12006c1b988931136008c40b88830f9d008e75a88571d4e1174860401b90de074c46b80110036255c1b38519004623040ce857902ce159c76982ef06060c3406780d904aa246a011c533085a250200dc36703a6006c4608533085a226a00dc0230036055c0e988d70af606742bc81670ace3b4c2d583730b6a1b8461e8bb309d2323a1b3c1d311ae168c2da8133033a2434571812d0d79074e25d88c106ce13540e9849108ce125c272857f102e215c07e80f7081a0d0c0088edf05e63c72206c8c109ca10322c6c4591ea9074e0e9836689770d9c00881330b221a321b3c01106ce12ec099858d0b12240437a44bb91820d9c41388d70022224c46384bb10de470406788a901b221f413090bb10e912ee3df836786ce064c467813300220dcc463886f1152190c25d8eb308ae39ba1b3c8c11142235c49c8367126e236c0c688f1170a24c2450c8d31182235c0ce88c70636493c4ac88a0917347041218f54916315bc39147cf8f9e160a441c48b02f1216618c89168f7f00447b246c186ae1ca226cc34b09b11aee1a3924a8b17030411641a1834241b2272c519110513661719004881b2284873887486e33bec290908a8687233c45485cd10f90bbe5a2895e83a700443464199844a31ea00fc73d0e29004600f88c10d8206640088343003e2304360856302ce0bbc76981330b460dcc2da837103a6308461e8c51077a1034496434386860bbc00f88c10d82158c20481330b4616d4216894703a6103629986ba86870cf4177801f11821b042b1863f03a61a9483b909f10910bbe00f88c10b1204ca0e9c1d309b1004600f88c10932004200fc58b09ca18fc17791db003d0bbe2c584e50c7e103200fc01f0b16139431f8f570b060d241a3834305de23c4488871981d60d522f6c5ed129611d449f45ed88d611bc49e458b803e1f3a2b4c5ed053d139600884d5119d0d0e19e834312510bbe31f88171032215c785871d0e320bbc19e892f126a24c420d84e508bd11161948858881b3d5c1a488d886eb0894690426786863d5a00fc6c1129a0042009d1b721a900461b3801f1182004c0088467081a05e61ba837123c1007e008846711ce004e45c8011888a448c008801306ea0dc400f8179081222c4066848f04cd05e622280110a3223042c5801111ae448c222837506e215a40b388c10e121efc74081791da615cc07e853518c624820bcc5a30b6a0dc42b386bb1d3e05e44ae893304c2242a2c5c58510323ae447283670b15235e0ca86c091631c242b7858d06ea0dc4769844d0f7e31e23c3c5671da615cc29c45b1953a1e149154445888a0ccc2d885ab12a619a20bec0c102f9111689180110b6216ac45888d7088a0672349c0cf014e0402222c8dd06560834891835b0f0e235c1b98371088a1a4c20888df01de093c0f68bd491bf0cac119469381e60cac10688de888b0cac106835b118216ac2d1861f088a1a4c07988df81f22b2c12748dd8b6216ac33448b186ba19a410680eb0582093c82c84fd059646fa3c3c5b10b5622c433488d71182122c47280110a3215fc40c8eb911ba1e1c1b388de91bb083419580fd046522c646b88b122461c24008853b0a7215cc76985650935111622288dc95eb32041b24acb820207ac11648b1803622c246bc4bb00211dd6191822902e5004636085b10b560044332437780020c3417d822e802304cc460877506e60ddc07b80fd031a0044414857315961432008c60906e235947228d3700223a423bac37306e2235c44146378c6e1dd2571c56715c52b2e09988c106e6008c00d83771052143c36f815491bf237c558c31b17fd290e75b8c0a92431b04521831b06422482521c959118e493c450495986ea0dc42b4c0c30ad21132492c34102e305140b848e586ce2392491c33312a51a4e1b983710d2643ac1e083cf19b11a4e1b983711c521a4c72b44d58d82253426a818d10dd135645484d5114211ac8e48583019e036440c887d1d72197c85d8f5d10e9238e75c907691a70634360480f86b6248a392cf5b06c115ae235858289ab1c9424b857b003622c426a85730a72220a26ac8e302fe234c39284911126065440787090af63d648718ed30c7e13542b548e3912623660c8886e91a723b444947259126238c0ca857b0036007c0c888d30e4a14d42b990e311b11c964498191101e1c9481588291cf11c96449819511a6006c00f87250cbe236607688d891c7) (ReplayFast.packedGroup 6 0x45e285c3079e24ac2fe8c83162e31440338fd10a91019e0008bc50fb620b42d9867318f501260248b29000e30f41e785e500022f1403381d10b65019e1e78001178a01640168fc28093323c02480671842054c62880fb00e1019e30580808093001c61e860b0782020461040078022019c647805d0e1a1c2c181830900d23184035800718de17e47dd85d3176607c42dc8be505ae0ae4443400780d601a46308067191e182c024800718a20f8459480819f920202003c06918c201ac0008bc50b8602145cb80870f1220d40338c8f06f6320c0788441000e2d5a078c60b0c9e0202003c001178a170c2138c7b0456001a042c001178a01ac0348c61058e132c2ce873318f6109c0428b57006608ac0da8fad0f122dfc3ac8160810b01ac0348c6109961ccc024844118a20f8407c8b28809300045e285c300d601a46308067191e15642a3808500922ecc0788087172e132c399844b01f205dc5948135005a4142078c7850cda3ed43768be5191206a42eb84de810f00045e280370e1606dc258827d1f463222024c06918c201ac0338c8f09f64004024408588ce019c64785e300d231840008bc501ea2ca40438bb300aa1644016808514061d2c17e8f37105a1ffc92485b2810f01a41d98c6080d701a46308067191e3084078806b165207540cc8c6f010e0ecc5d94087810e00045e285cf00761d2c7848f37070206dc37684b304fa1afc6444199800206645e241d580d62ca40788001178a30840348c6103aa31bc0cccfbb176601540cc891883ab01ac5948c5101e200045e28c210b9e00ec0348c6100ce323c2f183f10d0a40dc5f2882d108a0bf427d808300aa2eca035c0f1184201ac63780f518a2054e0008bc508fe075207ac001178a407c07d8c831e4e2d5a078cc2100022f140788c6f07b60f4c5948c51203e320c07d8b572042181c5f2867b04820df2078c001178a30842e7803b00d231840358b2907aa314463d922b0f1a1f4c2c8853b09660e0c21980fd16ad01ae0fd805c80d3019c647854f06060c242aa851900d230840358bb30a22138c4228be505ae0ae456e83d707b231bc1fd8b2880d7019c64786f3202631ba034c06700d217e403540798de6323a035c06b191d01a60338c8f00d201ae3798c6e80d31c3438585d315163cba033c06718de1174034805d0e160b945868ee3191101a60338c6f01e2318430190230e1a1c2c0368a8b1652174c1ec8c2080cf180c03390211651019e8038bb300ba03c46308001178a00b402a83e3010a1d24336815f01ea2f94155918a80bb01745fe806708ba323c37886f719121334630406797fa000438582fb0e120c2463784130df60ea46308c890dc61a742ce840c80bb01a40358c3d108a01746378413075213e4630405d80d206a40358c3d09be181c0338bfd00022f1402e8b29005a0c0c18485d10ba6322461090090f1a1f4c5c68c611e960edc168406b802201a40d4805d17fa00045e2870d061a1c2c17d830900d631bc2fd85b90ba2174c8f38c8900c631ec1178287044a29fa035c39f00d22ff40008bc500ba2ca4016870b0a9e0c0c38483090aaa0f3c2e1806b17660b442ca874b1e6e20fc15981b680d701a416583a880d30aac5fe8001178a0174594802d06061c241848be5059e0b348038c3d1fc21e4c3cc8f3705fa40245e48c8918c20acc27e81b71e9a170c637406797fa00045e2805d165200b418187090612019c155806900d62f94166815300ee30f47f087930f323cdc17e9009179232246308f4d05664584637406b83c2019a034c30306120b3c03a82d080cf2ff402e8b290e1a1c2c2a7855500ce01e403a8c3d176601a46478517056a13a456e81e300c60f3c54585d318dd01a638587090c0a1b8a033c067191e01a407a8c3c80d3019c6478be517fa1c3438485f300d21e645c88f9d04722ecc0378b7f048e499c641406997ca17cc0338c8f17fa00045e2805d165200b4385870905fa1f4c5e48c6100d2322480487850cda2e447ce8bb300de13f45bf86eb048e17f464140698e121a747ec845d096630841f48c6e80cf2ff40008bc500ba2ca40168be500a21414044405d97fa0c342a783030612155402e806700d601b40348b7f049e2f9461e8bb3059a08fc158842d191e145c2748aac80bb017411a84bb03e61c2c181870906120b3c16685f715651336000870b05f60c2426644bb846a017400082fb0e160c2425d84cd8ba215a458644bb88ba323c5fe86f1191111763858709221908d65fe805d056608d2206cfa5099a0a7a159c001178a09f414382851912418c5cb423598de017411a901b187a17940008bc50b860acc7e48c2100760f040db8f371056209463d42b398de2ff437d8c88846b0ea463741d18d0231ea02ec05d17ca3c94385854f0e1215540e8883f0a1907466308c3d046a10345fe81d10565103661e8c610a9e155453a8bb2846b00440d4870d0e160f2c1df8c6f184217ec2e985b880bb31845fe805d176608d461e880d164a1e4c79b845c846b0c0c18481cf059a03d40e780010a9e1554288884303fd01766308bfd00ba401c15941d581f22d5a02ecbfd18c201743cc87db0f263cdc61e840d046a320c22e8ffd03a911760008bc5078a0f2c1df8c5118de30848138b57036a31ea216c0010e161c248868f9a881b31845fe82b38dee))) (q (q (ReplayFast.packedGroup 6 0x157c166440d8aea1032327c32b224913561ad84d4858b0f1c16240e185fe0382186c31d0e210aee18a82ba852b000414a40e1861a0382304c57307f61c9a2f6c20d182506ae3928580834f06ac0d391eb04623ab41998881014e218c5cf877910aa3bea120c2411ead162e199858a8b5b16b431845e396e2455a2ecc6cf2351175e019874c8b73029c89445b7823e0b841bd41bd8d4a06f22dad1bb0ef9133617284cc85430a8414fc6ff053d0ece19e83b28b671f2442c45b18abe14b42b784990b2516b63e08eb510ae06a22d5c2db0b4b0c6c61487128ad31ab428e8704869f0c6c170891d1df50bee83b82d39e0e2002010c52121d9006601085a50b6e1af417d888f0032008416982e5031a1a9416c831b069e13b61b088e30f850b4e01086a500320b6417d888f063613b444382d310c513b62d285b705ca1af223fd13906c10b4e89c9168835b051423f41a9a2ae453c86a4021804206b40d482d310e50d3e19d833711dd06b6010801905b221cc18b886b067618c43e18eb9069e473483b88ad09da0cc40d6434f90e60c5c43586310f861dcc19d88630eea1002166c56d0a5a164a0dec1151d7506b60d681a7025a0a9a0d4c1a903560d642ca4157891a1a42010c2fb111d006600c91d90126225a00cd1d907760bec447887302ae006445e91d901e600842958317110e490c3e387e9069e1612010c1ab0b5500668ec801901e616b40de85a50c3e06ac01081970326218c43582cd0b560552166c1ab059a15a416f88870b572cec16945698d8e15a436f88cb0b4f44f442c45698b5a16dc37184e505a7096c43c42cd83520b4c44382df04b621e4129865f223a232a0abc0190b5a00842db88b50ad2064c0ab886b059a221c37382df0da205146cf4569916a148c1dd81a70a7222f42ed834f88de229219ac325249d0bee17d835111960d3c17481a705f60bcc1a781ad05421a942b483350d9e1c6c42d8eb9240e21ca2b4c2fb0696221a2acc8570ede08f438e4557864a18d42ac434f85f60d3c435855705f60d44465455785f615a417d834b0b4e221c19a888102ca155a2d3c1a905f6216c19a877d0306033c19a82410e39061632980d9030915a61a688788483090c1208d568aaf09ac8d188728a0b131422143758c7e1a32196c4891a390bee17d84ed05f616942db832d0d7a322217dc32d05f6445a196c32d0aae06ac00c81ad06c615a2196c5570b4e0dd419485a50b6e1af4282832911fa0cb446a81a7025238946fd81151b19169e0d58019035a15a6540831086eb155c2b480f9034e08a41ba45a38452089468f45578aae15a42d281ab0b6e06b4188836505d21af40d38bc3190e0894282456998f215a4770459581d6093a2bccdd10446348a2b4c5570652066c45e8093112e13b4295870e8ab735d46c482871ae5156623d8a868aaf06a40d3836303f9153e8dd916a8a931f0c42c4515828a1172289c4870b250b362d681a90b6e06b416682d306ae1b82282c6af11f913b6357888089cb15bc87144df88da423226ac65f0e5513360ed8f46898715ec26190491421130e2398479141112ee0a282dd0da20d0475f447f8a3a449a22ec8e9030110b62af83851e2214cc2a984d0882718fc7ab440d895e052c28843fb8db61b5403c43e9814e3b521d9d0950eee21621d4c73d21790e062b7923a86f70c643ce885886131dcc75c911b1d9a1c4a181d2131ebd0ace08f84c283b300b402b8a3b03b10ac60398f30855b014c014807e84db0424156826d0eda051a128c85b10ba1dcc3c18183046f446c4178b9e846b127c27641e38dce35043704011802237720ebc011207107560088f7c83a300448e941b580223fba0d9c0111e7906660088c4281c300440704161802230fa0afc0111e2d054e00886588257004487f40fb802204aa07ac011216503c60088236810f004428a408580223e4a040c0111f0901e600885b8804b004401240719e5e169c212406b89963d12034c4570aad019e42b85cc80c70b6c8b4405d80224764889404980022c541128b22800f019c0248c6f000e30f402e806300d23182031c05d000e30f40248c6f03e22f942f98007187a0194033804918de01740008bc50e1207ec5948063005a0f242e987b918a220545cb8b57044601ac3c2866d03ae3f3c11c8c830d0e19aa035c001178a1c2c25881b1191209f435e4069879a07ec5944067809231bc02e80690022001c61e804918de019c386870b0e1201ac64185f500e216e44a284db0e161c24370878a80e317d40008bc50e1a174c30c8c210b6231ea035c0110c7e073c0248c6f000e30f4386830d0e160c0c384825104821e6c48a8abd0c86444c55d406983e22f92033c04918de001c61e805d00022f140f881fb17ca2ca47c4802d0fba1d4c91740498092318403c805d02be2f940038c3d00ce320c0248c61079600045e285c30ab5019e0038c3d00923184385854f0e1215540338be5107e012403c8c6080cf01e41e585fd125501260038c3d00022f142e1860b00ba1c2c384804902be2f940338b2900d20f046108fc9191231ec340822500d63ba41558fe10f263cdc35781b280d700045e28c7b044a0c3417d822f17ca0c0c64182510d12090453e406980ba01240af8be500022f142e18007187a24ac2fe855b1905019e02e804902be2f940038c3d0bca) (ReplayFast.packedGroup 6 0x372128c36904a108de1b4823680130da400447fd86d21ff22cdc3690b35208e1b488228e730da439c489f9d6a210a065c0cb2051226e2c88d0091331644722489781963f6a449c0cb04610f9e1f3911a91230e142a2c5390a89078e76781e290cb0c84927480d901a1c4a323c2e310c9137e32380d91ebe3ca426f42a1865e06ec13782a0911f06ec8dd488b841a3bdc59d863f019e137a087c10f110d222683a8f072499221e03a815a910711ac440c65323b521f63c8887b8cee476a43cc4730c86476a43ac473249121ae3b98eb910d521ce1a2847310df03648e346fd8f82205c42483610dfa1602436cf5d1e0e15aa435c369064e446c0b98bff020a00c47f942b78692059475a8857056e1dba432c32904de218e5b3852890c309bc1728aa690b30c6c8368777248521361bb8ec890871dc4424882f8eea23fa3ddc12522951e6e17491348edb0d248948b5523d91cc617f8d988a7f0da4357805b1db204a4429810502361d0c0a38b9f0e621db2294c77d10b62dac8ad84eb8d8e04ec26c436d8aca0dcc1c88df286d30db41b444c18c0620ba1c0c3fb0fc10da6260836902c613aa1b7c771102e21245cf90930b050db629484c102c60db41b787bb10a60e0429f86a520590e0608a83808a7f130419384c106d20db41b781630a7e1de40b980a70a3215143cd88190b06119c3dd88531e9223fc260836906da0dbc0b1853f0ef205cc3cd88190b0610c444f45298a520da241fc6170d2120be78c83b900e60b02415c2e322690e06260816306de0db41c0451586321452414c33b225112b62568f8a8fbf31c4253857705821f7c288480b8dbe1352403c6ef0e25200e19d91cc82fb0ccc0be47ed9e5211923f1c5750256062a260c4c110c91f6e09d90908a53149c45744c18a5213043ed819511211f862b984a706ba04ac638818b23561f7e28b852f20a914a643283690a5213023e7c35d0dbe42ba1b4c369117d1dfe18d92428b63416427e850b1cc9154607380e3004914a60b284eb86da0dbc3fa44c1831a21b2169c2d31df50f9e08a886086d3066c1b443e5a1aa11648ab436986d222421cbc42100f10e06426911a86d7444430f41bd9d721dcc88d81bd20590da61c08899032621b4453839706d21544462848d0a4614a43e74369872e13041f388c502ca0da43cd87e086d30da41b5860d08e20f921f3c48f07ce233427284eb116e16c445744eb86de0dac1b6887b1ebe03643c0877f0e82202423284eb0c7e1b1c45843e786760f9c3e747058ada1c123e7c8b7059a22ba2a8c16506de0db43f6880289c7138c5b54397872e227a21bc3b11e6216740058398872f15444628193072e15bc871882b105221b4453887b08d2201a1f3c52310150e5e2a888c5032623341c08899072e21243b883e708d2065c18d9093173e23821f3c3970fc61f7c1b4836d086e029c0cb849907ce058c0b288d087cf0dbc1b687bb0f5221743be886d22ae033c1b4836b21aa18fc34581010c1601f41f3439786de0db43e7836f06da065c3fd816311a10e561cb839500163dfa415c339067623aa3e7c1650ff515462a8816f0f9d20a61c088988aa320a40bf84270aa1201e06c88068aa30e042a88381105618cc49d89490fdb05941b7836b06da11c43d487ed0cee117a415c16506de0db4401455186d20db447988f711a211dc2a84829832621b21c0c19307010ace35882b290170dbc1b586cd10164252413c385101a1e2a412c0a722dd205619e831b06f606f423f480d8d4a300a1c0c38110d9201e1b5836d1e56060a3ffcea500f11f7618d863087030e043ed87dc8a27158428947dd833622423edc31b02ca0dbc1b687fb0f82212431886fd8dfa41da3dfc63311fd0e061c087bf116d1546319855089830da41b786ad09822cc23dfc56d0f7e1f6c24a85928fb71efc0b2836f06da15842b1853f0f76227c432877910a612540cd8891234e47b42188e788f9f065c432438182ca0dbc1b5836d0f521eec3e1880710a613ac36386cd119a0e0444887c786360cec90c47bf8a3214c429988b7115e06b4444816506de0dac3df84eb0f36201a3dfc6c70d9a2d7446647a58efa3d7a0ecc2b903b1178e75a88570bc51e76106880f01de08ca3cdc36d06de1ea23c8c327150d1e2e2b28129205a045442991071be51bde16f82dd138d1b8619e831b24360d8437b86fd20e24302351c0eb04a512a635184a90a86154c225839c803300643704609803218221fdc01907f5011600c804486e700641b9478980322aaa3c3c0191a9106d600c81b4836700640d94199803206620b0c01902c1054e00c81528ed700643b5412b803204aa07dc01901f503d600c80f481e3006407840878032021a03cc01900f1009600c802480c301847f146eb93b2266c12d89b0834f00dc3754019834e00623a9c52b08de422c77d474d8c3a23ea3a4c7e91d55175e04b85c90bad1cce04b85d68e5b18cc200470f90ae3ad438781808e4b0cbc6a04711a0e24852387d0ad16d51c16253852d0a211bee1de8bbc8deb041402d872c81bb016c04b80dc8dd704143b3415d8bea0572371c00f0016056a370c16b01ea483a35ec20d16751a7619e91988d130d6c393468785c206aa28dd0770dde4302196c565065908d628d8234835b0d040d6467b823e254232cc1692169177e01c85de859b)) (q (ReplayFast.packedGroup 6 0x15740148751098e239a0f4c1e903e207bc6f48e7d19f6170c1e785be8627161440c8eb906260cac5ff8a749203019c0ca81911202161440b8eb514d23d7c2f18a1c9203161440c8eb9120228e43df8a72953b14ac4c3858f13b52a4e2bd849a951727347af89809503023c0804a7f8f7e258a53acf5d135529a62c28a5990323ae44a2493f927e1612117c475045d1aee51f91f7068e3d5c32986ba947f14ac4da41e783ce1432209c347082625724ffc9710f8a268a4aec61d0d1d255e1a3897e92a714ac29389fe91e720fc49745158682145246ec46b21190a6e27d88dc80030a6c00042d7865e0b5a3b3c33b11e513361a984cc8bbf172c2ef45d9867e176223fc31908fd117619d845c806f00dc3b34045865e01121f8c3e107e108ce19b89e680cf254c50489530466019c23789fa92a708cc23a8067045f11ac4fe4067845e28244a98067045e262419d89b71ebe0c6c324ceb50df9146e2f188168a230c6c0d5422f92a6019c119846b098626e44c5825b13460c6c4dc83390dfa0d3c4448eb510ae273450a8ea7027608bc50e8b750a36486a117c52f094e15cc117851080cf25744a98649141228ec4db8a130636019c37e464992ba254c4db831b1112282c0a889dd05be169435789cb12ae192251dc339067a2afa4afc319035525760c6823312a611ac4dc897106720c6c40d87c3230e1dfc3708361139a277c50e82d90f9d25667ae899c92af02dc0e34953846625464f6846b13dd253626f89ee9297206440f8eb90f921f1a4a4d02d0d2a235e5cf88ff015e02ac31586390e711a660608c6284db074c504423391ae08cc1368583103e1f2440c8eb9136e0c6c4528713132e1a943ee82d906360d3c92189af17ea26c2136c8d70466136c19d8583102e3ad40c0881f0f92206475c91c901aa059418d87130fba08ec3de8699050209b249dc10501b908ce1198989046625fc46b823304b625f426d898b0ad61294463881912c2263475c80c11df6318c4c048d7936608cc4f7898510df0d14437488184be08f23b4c9ed114a267234dcd61047e381a326c9b10d9e2d0a11ec25b135508ce3b48233110208cc4db82330ed208f4324c25b134108f611980b70b06206475c8231031a06ec4b78ed9139508ce3b4818d11ae08cc49d89468467235c26d823d12ca21dc4dc89c302c6106c8ed91f30ad61924326881710321fec3b98eb90d363aa48d39077020e18e425b823291e3223c40c423d867208f419c88830ad625ec40c881f06361dcc75c87c91d5247b483b8361022a029c352828917ce275a46bc8d711e2251e4cb852512c923c626d893504b612944b148d791ae25c405b88f1142a05444ef82df0b4a1abc0e389cc928b25943df89c092830b6445048d789b6235c499c4a512c9235e2b588171e1624cc40f87c90672206475c80b709b6461c46b81c7094a259a46bd05d11ad22064db8a091102284a49fc8190ee624f64cb87c512c924ee49a888304b626b211ec971143a058c18c91db0b0608f440b8819103e1dbc3b987c91d5247b41b080a704fe24e682e89cc8d77286c35d8a1c926f097c518493584b6268a099c133103d0e0612f897884671cdc2cd40b786ba02f405b80ef0fc5071e19782310466071c0e4820f04220e02499c57520de0d5431f89328ed306344f789ed09b625ac252c163083623c42b5881710321fec3b98eb9173e446c77d902d015e041c09086a70ed21292463cb311e0e231a499c0cf21191f7e16f89b082a3054436f87de9263228440c46d98c8a1c8213bc6d904ed07662f881d8925f195c494492d8d023a02495c61900f117ce2f983aa86ef0ddc1958af492530d44304492193be41b450e42578cd629dc12b491d8c8626e22a0c5411fa9021618281130109246e2048ed491bf237c33449199df6296248acb9f12c9244677d8a3e83cf079c28748eb840623ac0fe460184021804791481d8ae6207478991bc921b288c4ea919112f104e63be8eb50ee63ae440b8138921706ec7c68ed4920325fc35d899283633cdc0d843d787c60f5c66c48fd864e216c922885c856b1c0415a87068bbb15cc871422f865e06ec30e822f0bba08441fd48fb8422189a468c6b911a123de253850d00ee3f2a479c33d066e29a2478d0730a4e422a477d1470dfe4532405c5731015235e46b907691d7175430f48dd89f22372474d23d008248b2339ce7d0ce63a02473c3c31c7d23960b5914491c70cec8c348e18be2173c0ec48df842208ca46ecc7120aa0b0246dc5271375236631191a08def236437b89d891b31bdc17089c491af3bec18d86ad24862b32105c33d102e400c40f409b848a026c10542d7860a2f72149c26f05ad0006000829291ab27a416d89d691a70ce48e648d1871e488a467c01d095e4192031c31500c523362938a249197149c50a43af875e103a463c46b219504de00b800b026d231683689e2918331d451348bf82a61a3245ec487070a14cc20748b785c2274245ac25d134d043e087824e8013051c7d780088f7712ac3dd48afa27a008a2a7c2df0a9d22b618d824b0c6120d62e288348b67206440f824b0b6522a618f8172914f3b9485c43898712112241ac8351fe11ce639c859a914b160c7838f5c91431dcc75747fd9db21dec7af420b84161ff241ac8350ff91bd60b0905886d30da437a40dd86d2) (ReplayFast.packedGroup 6 0x19c0e4835901d60d540c8818d227604ec0a5814f040e081410680b706b203ac1aa8ed5217619840c886f705d606fa102c20510d2099c2b588190ee622b443c897b0c6e26b2103c1c900ce0d64075913b029e052c0c6819106aa2d2c09d820510d222941034267a1e627fa12ac7c51231081e4b1899b135a268c0b18319066e099c8f9856b0c7e206440f82550f92081c48b82af05e121a61068f1d01ea093c31f8ed5039e476c4eb82bb13d108164fc89d912d627bc133856b0c7e206478e87730f8a26720dfc6091c3a45c40df80ff04091da624e87fa8483024c08041c9848207243b48868929309844be48699326019c2bd865d1289090612085dd00cd09060e480670ed22654434897d04822292434c985063621a4927899290d32614120867104360c6c434823923e6476c2c185e910323ae438987150d2a18e431588230f46098a4a2c97d126721d44c548f3832a25823b4c067039209042c188a5103225f40ca832b1dd62582120c46b1315072612089330392130c4798768927f258c130896a8ed3160c40c8eb90ed22ac453a492993ee279c011897891e7019c1208933039223ca32ec9230339072626181c90b06206475c865c8393019c2618195041a24fc350866112520724756493f8b0620641958eeb12f221944b3493380ce1774120491992d6490c4b4477f8efe266a456c9ab0f8a25e23d9d1a713ed197653a8195114a29fa120c24100ce19744fc87b308d628723d9c583114a206440f89ad0f921f7416c892312f622b48ff89d68cbb1974235891913463d74192884912a21ecc80889de9233019c479c9231a9d1ece033865d08d60d248bb82d912a21ecc4d1465d8692019c2c18b43102e206440f8eb90f921974479858306923d5c5a191c7102e3ad48ad805b1246205c75a915b10323ae43b985e9129625ac44689d9027a252232ecf2d22ee1da418d865c91e71f1c3b4424180ce090447988191d723d744d6832b032a3bac4bd424192320654452846b0481246648c84db126606544b1493390e20d34193836f219e3ad44cd915b22ae45dc29f82e3133124661a6820d032a465c40b856b15a625c232ec2d9122d184624b865d0c21162e106858a922321247ae4901969e00042c542f3a32e0bcc77548f38ad628721b7c32706dd239e8cb916691b3286c4b8832723711a6e295857c84db11ac90e41e9864a2222033c1e9136e09b40f480670d3620760c889888d370d14261869a8f3f06544b7461786520654171826f16ce28ca136c1e9136e019c0c8806703d209b45048a130ae63d6449789890f3e119c23786910c2e27ea3cfc3450d37471c06c8a0884db019c0c881e904d91296329846f1ead09b6136898883d312940f485bf88d626e2252c4a5098607a2252c06703d20654252846b06251296252846b143a16162b988d91eb112960ca819108d6262c2358971068e1c5c23584db1036216c3be871b20da456c8ab892111461b1c09d853f09b22a2a209c52713490c4e4d182418a4a25c20f4c067032a07a4033819109b62584252898a83d3019c0f48241062509967ae89a28483160c40b8eb51ebe019c0ca82410652160c40c8eb91eba268c17488a112e10906488858283d307a4033824108260992120c06703d2104c2c2824103221e7c28c8497239e2654253857306a23d64497881d0c2e0e2c34d80f3082d161603381e90b7e104c2c288191d72125c4ae8191132a28e446cc945125d1e7e0c8834b1ec226522dfc06703d206442c2881710ae17344c584138826136c0ca89331371104e2c188171d6a125c1a28f5f238e033c2df84130a32232c2538a1d20560d4440e869a8b7f125c2df857311e63d622dfc4130f3e160c40b8eb51ebe20642228eb90b7d104e24b84128fb724744e04313832a29642c14265832225fa120c3471eae194c0c8898a83d3019c132890100ce07a41328a3f04820d142c191c7102e206406c8eb90ea215cc1a88f59125e0c4c19491168627251418942418a3240ac0c891f70d760d1c5a18583238e1b1c40b80cf1d6a09048ad864d9e4a34c2132c06703d209943ed819112fe2364194864d10ce270a46cc91911b2239a48cc5731eb206544978945127d236632689c28fb7099403381e912321f6c46c83290322219c4ca48d992321f6c2c288191d7223642b98f59125e25140c88a399eba25f24a2c1bf0c3208c407e869091b3161440c8eb90322236248cc9190652219c3cf49198b0a244640b8eb51ebe206434bceb90a373bec4e642658b0a206475c877300ce07a4338835f09b611140ca851b11ce24440b287c511fe446c5cf902d085609943d4451b83221114815858510323ae440b88570a3623642e686968a3740ac2c288171d6a3d7c50e851b0b0924060c886ba91cf161440c8eb90322246246ccefb14c11f6e2c2881710ae17340c881a114c919361a4864c8f3f161440b8eb51ebe1d4642b89208d7714ac4c346979df6297a2dfcefb15ad131e42b85cd13150c4e7ae8efb1505099613284b70d2e041c3cf87a083d315ec033819103d214644a98a3f0d76129c2b983511eb240ac40e8a9d0fb6415424d869a83d3019c48085731eb218fc1a881950e4e161440c8eb9102e3c2c003857b06260d944a28a931cf2313c29d84f509f2472c72f81e90d36381c06780ef01e6236446e8d3319f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2844099889d0856065c4b7834f139601140a144b5820a08da022c32f1dd601143e182d90fb904ce44e8133085709844d0414384be26da099c19712de277418d9243069e12d43e14107859211b409981070286064c4be8525032e25820a1c197028610ac4e08979067219444ea872d8d5e0b8423f4651867209bc18987c310a110ae12f877e82870c6c0c9899313162ffc4248f0b1115041e0838143085608f44e0442b84c2097c4cb41438e5a0cec18d8bff04c2212475a834f1332076c172905f108d041e19d81650636065c40e8651118625e41a789d504de21443e087c31d6a1dcc75c8ec502e61ecc83a842b144606f451487fb0302060c0838143046d2146197831b06c20b645df81bb053d194619d831b17fe214c42a825f0e861f244b28ec506c20d3c08a82d90ca226ba40ec33b0e1220744bc834f13aa3b24022920f05b216e240ec33b06362ffc4248eb5103904ce23681330eda065c4bc89e7066e24a416f87c30a2a473451481bd14451f9e4248eb51ebe286a396c9ab0a4a065c4bc413386362ffc42988550e861f2412f81330e5a1dfe0c9897e8e5b064c4c1916904c23e844be832f0376065c79d8fc112c104ce42a87c904be214c3a1831b04c21f7416c81331362265c443806312ca24544d78ec5014e06ec08a891a826721543e4877f063621543e487dd10a61d0c0cb820d05be1bdc0998968896b223c4e5446d93ea27dc0cb896b114e27b419387bf10a61d0c76288510fce21243198525133a058c39681151e163ad44f7841b08da42a43fd8379093a12d44f8855f09a214b44f98c0b11162762396c94d13650b26164872d032e28ba396c2c90e5a065c4fa472d8e5a0b244318197141d218e0c6833d04c20c6c5ff884904be21543e4836105b221a40cb899110c62792434c88710d245dc0cb8990910f065c4df472d8592065c51642c985921cb451789f9142625ec51887bf0a4a21244d68eb504be270c0c98995067620765a486bc8e5b0b24396881d13ea27b44b587bf0a4a21244ce8887114f064c4c2488790ae3cb486b89b2903b207450782611342221c44ec1931311221e12f919d136d207618d833d0c662ffc130884910a6215412f88570e861f2484b836105b221a440e8961127e21be8ce8964903b40d476280af103921a6434819301d61af44d44869832626fa40eceb5103a45dc4c5481d92fe21dc8ad893b22ad1cb61648a11145a1cb43b6c19313251cb64bc8525135646744e081d311b10fa609d870485930b241f48193141d0fa61f482c90e5a064c4bb472d8e5a064c4f2472d8eda1efc42a87c90e5a18cc81a80a70a4a097c0c989a91dfa26fa396c72d0edb064c4fa472d80c6375a1f4c2c9032628b2164c2c9103a0fa440e872d0eda21a4515897b1462302c3bd87be8e5b2074396834910d2278c4f3888512d227644e286331562463c81a884916ea42e40578eb522b6455c09f80dc90d3442c4f98863145120764c98985132a2584319833d0a4a40d4200897d04be029c7d08efd12fd0fa640e83e90edb279c4f4896913b218cc3df8525206a2dd44cd80a71dfa26c21f4c76d12f628c450e85250c66137c4d69035138608341f4476d8eda218c4f7896b21723b943df476d93ee25e450d85250eda074c4d580a71dfa270240ec72d069220744f3896913be27644e2918f2171207640e8a2d10c627d240ec81d10c6271c4f788a72325218e18d9011156120764fb897913aa243416d88148ecf28b455889f48e5b27e44bd8a310ece235439642c993da284c42c89dc82bf0b240af480f901e0b0239ccc6301de43a21d1c3a3074a1ce2189c26f03760cbc18947758ee61dd2407c0f70d21201e3c1885d22911e76214813b09e11b8631f842908bd191e2bb84d50cbe03ac35182cb058118de1ae81690e1208347fb80eb1d920b04443824e84ab095422f46178cbe006a214c3a50746235a153c1bb054d0756384835b1fee0834197880f2142039400c80f5085207522c6c46b10dd14fe195879c86273ae43b98f34854f1c241978c0f041e0d5c1378169203a0c4c15386b70d7200440b0865b18e10c4e09781270366154416042af81b22baa133c0c105ca06ec76a8409041e06d404581e1216109561d283a30942235a099c3e902e5035e046810080cf099c0df8a1101ae27b4033813312de098449189a0826706fc12a82671422035c4f6902b141227740998eaa84cf019c2ee8255837e284c0df80d7040a27b2110c8430636404415b822111fd081618d833d24361b8437e87c310ae3ae440390c083930cf419d8a6e81af035c2618195037e07244d080d7249228420e4c1bf12de019c06b832b0986160c775881881af06fc40e81bf0f3e06fc50481bf00ce177450981c9040a149c1a481bf113a136c12a89dd20f641b436790831f56035c09e825084ab2274155822f0c8e272a120c26f05c6218a117ced910923ad48ad853f22ad081e83c8818840b0d242c690ee8393019c2ee81bf0322284c0df89890692019c2c18b4310321b3c75c89dd1df6272c40c881705c645dc30b41bf837e11ac23381c900ce0d64075913b029e052c0c6822f062603d412041bf840e072403380eb031a06441aa81bf040a15ac40c881f0ee61f244568267055e0c5c12a42af92c6008c4cd426792d618dc4ce420593de268c1308a1a837f) (ReplayFast.packedGroup 6 0x13422445e38bc62c2456446458126122c08045e38c8a2b0a294c67b0e8a14a22ecc44908960e4421180248013046400445b58ca63e622c2c3050e6114a618f917c89bf1dec60542b3893e147415941a5834606943b744a18d9a431c782907489330d244ab44938d5e0c84388446392c205144b44175822a05d2230c327064a258a184c321064e259a058c9710162268a181c33d10424252155c6cf13c508f6155823d13ed0aae12f886882f309bc7ff90768213277c3698a16803300640cd82aa820f1b344d340458d9a26f200cc2ab008a041c084817909ca27e40c98197130a25ac00c89d920da41ec42d888f138d0066106835311ce44044e381e500322132179c807181505e610684e50326065c181833d02f225843968b35130105e62728193032e0c0c106919d02f22cd437b87dd0f820bcc3e14303932a25ec19d872d211e275a0bcc85912d104261558107021227b4504819712de26dc44e83390e5a272c7af81bb0b6904261558045021205e2164c81d13f10a7e42389f884870c9c1844179914e05e44d941b18ade12641ab8b5d0e521b5c36e86570d2245c403c4179893227bc20d813302f227aa084c2ab008a0424083414392ca074c4b841098286042418d833d03621cb414f80a723da44a43bc82d910aa1c4c35288f504850a7e084833d03621cb482e824284a306ec76a890b0dfe1022121c193130106c60cb88628213065c0d88109014e47b43b887730ef2215c3e188550f8e2daa084c859069e04244d889af05ca09bc19781bb053e242a084c34f06362dd4230871316623aa4352811520ba21fc4e781091d7627420d8c859069e0c6c4b2896712d22dd4172826f1ffe1c4a0a1c1b110a206c40cb84990286029c0c9897f12c20ce489482df0d1a1a444c186570c3207260b08b5c828706c40a183390efd050e0cb849910c61cb4099868d0d224174118865722e2072479c81f7028507264c086f50ded06c60cb81b1069e0cec0bf831b039247b489487710ef20b6475a88550e261a9447a8a8b135d072619d831b12ca25c44b38f5f03761df475a8eb90f821c4c1b086a505b22cca0d8c0a70636065c24c8671069e04cc49c841b036203647af877d0f023ae43a0909306ea118a0d8c21b12ca26d44d78263015e11a40dd87a3036237a20bcc46906ea0c0a083c2ab008a041c121413389264602083c107134213945098193131227b40e4885913ba04cc506856d02f2282c253852d032e2e04421896e82f32cc48e68179109104ce42c89dd120a21844e541078266267429281068267064c2728133135a09444be42bd89be0ec2128c34f10b22664430899a8267064c0cb81330c76469c292884912c23ad442b86990352076c4b4413389ca04ca0b8c1711349090e25080450556064c15e8243132e14940cb896484870b244ce8871135a25f45ba834f166241dc4d2819712c604244d38815037a1bc48bf410996ea2cc40b2831b06721b3484a908310b60354121823b05e2094408490408593096c4c289f91eba178c42442bd832612840cb8499128e0af44ce82c913090af619c825b12fa258c29486eb05be473428a89a5059a0af2294c56f06ae1ca44d1863f08363d7c181881b0ef912864f689a104b626da236c25b12c511862f18770859325ac3e287711d6a3d7c4f742bd93e6269c12d89bc8557011432e846d055606540c88977132214fc5698a2e855719740c889bf141e1974022846d055626444e982bd13ca22ec1648a2f20da1b3c42d885d21061dcc75c878301aa456c09e819512ee10c6839823685930cac43342bd86560b8c0ca895b12ee28bc4508528855726fc4c882ab13ca0af45138585145e17648b342ab8d5e0c8445d82ab086228bc388822f059110c60b288bb205606545138a1912ee106c7af80d90efa1e043b98eb90f521d0445490430942128c05780ab086218e431583a308c111b64d4865d08da283a46acbd9065e3b3c0a9801a8d330c5c9014245848a0ada32ec045141e27d446a88d9041a19740758617145e0cf459d869891b323544fa89a9062e18ec2928f5d18f225dc42488550f92490c4f28353031a26441a787dd13a60b6419884cd04de45dc0ed8fe9145e05840e1861903fd23564fa89bf0672236446a89a906361a640c6890d12ee28bc39689d3065e286432985cd208a250442d469993ea27947f286990b4a1abc4e9490d93ea0c6c0c689770e5a274c189832f04de0a9c0dd87c314420d8485f82d9221d23664fa89bf0672264446a89a9069e274c46b869993ea0c6c4f28fe5248647343e18a21111e1a644bb48d784ce067246ac9f504b626fa457c1610e55222e322891c910f21844ea486984ba2672431c19312c121460c98994908f26cc40ec1d313dd1f7e36788ae80e30e64006800b00e11ece71a8e7507b233ca26fc2b109bd1d9e4b5865193e2047c4e3458b9376097c4f844df8bfe3c94129422d8fbe26ca0a1ce151a4a10bc70e40458286283c022822d135211b629282c9832a25da116c143141e01140c88991145a18cc0ca8977206a029c77f89bf09be28620a1c19b008904ce292897a820f065c4b5404588da01145168a0f0ece212442a8f0b0f92041c50c825f137e098444589a8820f097c4df863313ca018c13089d3135206ec197820d0b1608b43618976808b11b41648709020e)) (q (ReplayFast.packedGroup 6 0x1b7c34d449d893a26ea154c57b0982019c4d989bd12fe02ac5a881450552235c4d844c18e2213022bfc9271a9d13064d982a9938209b6130899683c715941c284a7228e43c446886b70ffd02ae26d822c801f02ac00781911365003e0c8800f0156271a0bac4c11a7e31c2007c1750156003a05ec96304ba25e2007c191031a25ac4f7800f017a27cc29081e313da11ac478857e83c706444f7800f017a0cbc0c6896b03c60c9c38740bd80ce02f4154400f832206344b5899d001e27cc290872504da27b2392c99d064608f4387c9f30af61244444880113e21c1e34d8818801f06440c6896b133a0c8c11e8067001e22244f8469b8aca1dcc75c911b173e40b408a80a70d4a112c2a8c5530d35003e2b284910aee1c240b4821908461544007800b0cf5154609582c104e2154237fc0ff22a51a9e5cf80a720751a6e2b2889109ad16be28c911f177515f6244883e842322b450841e386ba05a47b2905914ee17f410881e28a8b27c48a0899c895f148457242a78a421bfa0bac0ab02ea0644153426584ca2822196c5cd0e1d0a9e0c6896a82eb02ac153819113f20c9c2e6885b10ba1dcc75c87e920e61c4c4f886a50ad227ac2a2817500ce27b425789f282eb159419683851fb6154c0ba84d68a8b27e42e6885d0fd215122b4c46f0d35151675589f6895f11ac842444da0e627821c0d07513490a9e055819113dd0a6e0c889f884eb209c57b415d8b02206475c8f5502c60c9c00f87130cce20d2055c0ab02ba26ba055c15d01560c4a12bc2df0ad102be16f895e81570574153829b067205740b18319070221fc12b806713962744235841b0ad6148440b881912be20143b98eb902e63aa483b88c7015e02ac37886a70ff6128c09084290ec61d1c1b484f084af124418c833906be22244e78565089a20342c0895f10321bdc3b982571d5219ec08a827502924272226c3191112273c1af88ef02a2272437b852b12bd0e060ae89cc8627097c4ea429b85360574153c18d12cd0a6e0ae829b13ae272c44189cc8537057414d89cd13ae0ce43298f5523b61464233846f104e272214dc9cd13ae173447e89ce838f03148f4922082bb071c257815d02de019c11689b70b02206440f87730f9224f40118313136105760c6815d12c9095e0739162845b14844de415d84ae08b418c816905363d9482c85fd02ba31d42d78a770b021b9c31288191d7226e43928b31070105767b290590bfa15dc0b48565054e16bc53b85810dce1894311910310321c943b98173014e0e5c226815d098a3a3474882290d0229f214dc22d053631d42c088191d722cc44dd429b84ae12441168319054e160440c877302e6029c14d86d720b10a6e40f87c9004626c212bc22d0e0e26f2116c5450f020d74384857506be05a414d8f6520b20aa412b86c70afa149c356822d21a115f61c08ac085370a6c24ec52706db1cf4598429b8a8a12444dd835d0e1215d40b4856506da086428c852f053610842118f730ee63ae4754811520ee1a947878391071e12722a2c205138512be0c6896487032b1c43a8a78854f0e0424582a713790e0628c89bd104e0a9e28f89b4838f0a9c0e38380893b0fec25744758a4225d2153c1c7054e220424e858108ea0c4c40c449d80ce097c6c744758672257c12f8fe6854f071c23a82a70553031419790591eca17f446f42a79102071e19c8475038e0aa40c689750636222429081ab12e6096c16f8963054e25a2154c33900ce124403382a90f0206344b482df0a210aa60c685190a4e0db44b941c786720c644038545102a071c0d5858105b220648ff858110321dcc75481151d72205c4028319067206ac16c825b02c611d42bb835d0fc2269c43889a1111241dc137841b134a1a9437886a70fea0aa424e84a30f3a16120e3c545102a14842be81c71419205618c83391b2624d40d58581065e0b64498454586321244406858104b620643b98eb902e63aa4053811520ba15ec4449077134a1a947ed85451e91203628c8bbb104e31d2403c47500ce124405e84750f02019c19c87e10a32149c1b6825b13491f8618c835f03560b7c37547cf85be473450a457d80ce096c8e1447588ea081449b447586721f3c0c6877900ce1f844b7897b12ea4254290885d0fd215f423384750d2218744b647e180ce081451588f110011f3e12d82051359095e10c842104ad1f1e13089628f8b2a841308b06881b122c41341c788d623c42c140bd865e422410780bd09223db40628d9511f648842bb835d038e0fec3f19033095e15441f5840c8f030b943e7441384b6104a1b6c5770e1205a410c84230842129c46883fb0fc223dc206812f06d90e060c683808eff15440809105031512be3f1812b0a2e12bc2a84779865e1d162488741a1120844398d2390cde17d43484711818a4172387cb1d14351c1e2908581102e215c86189c28ad31b442b446ff8d9a2d1a37aceb9101909b613687c48dbb146438346d78dba1b5c1cb40d381a6016c435439788923d241c78396812302441ebc6f507ae1eca37ac3d107ba0f7c66e406f80de3d0c58743cb99e6475c1e58ce481234824678408d8122023401246d395b238922c2c1130aa2062a05ec0bd198d04c6005813083c33ad42c2870f22ae078406783731b8200922dac31d041216d234cc0e521f519ee1b985d88cbb) (ReplayFast.packedGroup 6 0xee40bf8239024e0cfc1bd8d8f10ea470a1bdcd651cca115c73c433f884e122c5dd8d651cca017c06dc0fd01fe34dc68080970052036c3af875724623a42093c27d002215ec0138f650a6a049c35c86b70331049e13e80110af6009c29a8539070a122c1dd84b3084e18dc7ee84490846154407c80bf024e009402881cb067e1f14575433f88e628a20e5ce3f068633ea013c0eb058241641dc8f650cc20d6411c806709fa140c1fd814f0296109c2dd88d106e609a43f180270726072c19f895309160234207433fa0b20b0427e817f0b62359469b8e451bde017c04b80db0ebe3c243ab837f0df602d42ed923682eb01dc0ba42fb946211cc50e42f188b2115c74985ff1cc909a61098dc082f3129c3f540d5928a264a008c0d5088a0042068c52101a104fe53a8a1080432d9c4b0401181aa0044055800f04d20bc41a28195027e12cc0bc814500410bc64c18995067e0a9a134c8ed01a908ee4c98989249e0c9c4794179910a25a4290829c827f136c63a813f21da206423181451d72113209fc4db18ea160206ac00f015600441bd817907020c6c25981650672148417d88010a22470487686a510320b6412d823b01aa04fc3b9866705e208dc13486e9177e258a1c0c33909b631d418d85810a22206416c825b1d720e0483b86a511e905e629083390b02144440c82d905be096c75c898302f225f21bdc0ab001e26141bd8010898344ac0f0437b868a14841bd44af93b2442c4fc44a98662243a23cc49914d510c64c28c0b13b10d9e13089a482bb15ec4fb899d249211e426989ed10a6249c3f483670b0104e6130899a8023057400780ab086200442bd898f027223045dd8245055f0abc5064245818a3f6a008c0ab001e00440ae84a9131e23b42578245141a12d629289a6848b06fc12244af82ba25d4254c195002110c6055800f002205742188a2908f218cc3c8834a886328a44c78a0d10e610c40df895501a110c60ca8a4c882722d4514434b832a25d20dfc57b0a3223042068bba82bb057421381be84eb2894839897a82bb02ac008815d00ce06544768275094e15941228519069625c4477852b13f90d2e0e98f5f12f6090c3be427584ea09161a290ef0b02036440b8819143a25c41a58721064e09144ef434b86520d2c13782e31b322d9c52743e7865a287213ac8cb03a623320aec0110156003c0ae41e380ce14648e781e30d750576476819500ce09d40ae91cf0d7623bc4b0415d80ce19c42c0881710ae0f9c209834720fa1c842e686cb0d92192c0ae8a3488271de452b43e78b02206475c8773102e215c90386a5132a43dc2e68a3507ce29921b6c97d03d2263213ac99304ea23cc4c5897d11e23aaa13ac9331325004613a80ab001e00444c782af8b1a285a008c275002228320f3cf1303cd0a7619390ef21da16043f881e084eb00440334139868a43bc06c8a1681830c9c09c401180220a7406080ab055e09d420942d1840a294213ac36d09220d1418d82d10c9214647af8a4d0a5609d2168c34521de144412d80d905b22a841688a4c8827104c21884eb1ebd104e38884a886db0d142bd8927118243bc2c080d910323ae45988b00855f004414e80c1015612441578a49064e22245788aeb068a03647af90ef0efa146437a84ae855f0d144939115055e43ba008c36d053a030405580110ef215fc20984a70aca12d42608f5f040a28722bfc331124e1d142094011801e02ac060829d00220db2275c31b068a1922254d1c10b02096c06c88191e1a2a7a008c0110826129c2b28927095213047af8934898314643be825b0486258a25ac25b238203641a288b91549104e20984a9a382036449a436d853a0304055836d0952003c2bf44a9868a47142c090ef102e036442b8aef21aa18fc91c436d853a0304055800f06da249c2b284a7095214644f78f5f0efa090c4b544a9868a0dea1b6c36d002300446a7436d868a0db406c91c521dd0db657481e915190a76007829c85ff003c6a7429d8afe0a7216bc489228e0e1435b90f10ffd0a764c291cf06da2632008c5730e120cc448780c30922059c47d908924423db46ca82d707f60bfc14e84a90022196c395449d9ebe1dd43be4499924e0672218c527160103461a290ed21de160402d80d110323ae4773886a8183003c0558d4f018208f21bdd0ef01b227ba060c0c120b9004e33e868300250b4619789310b010aa619d881710323ad43b98ea703063aa48f6811d023203720f0c05b096a3b12054ceb510ae4564753818321aa44a41bd813d08b20782004c323240a02a47628031001102ae05589ae845b265c43a89b883c300c406e414186920782055c00f015608b44bf819512ca05044e18499054e26f40338491064e22244dd84c121ee43b45a384eb1361050600780ab12fe06544ad8141137226c403389b708d626f40a2858e845b02ac4e08195028226dc52c8b7c828325940a08a3f11b623bc116414192ca02ac1948581103205044d8826f05c62d9a0a0c00f12fe160440c8eb90ee621dc1a090ed21de04f40a084308157003c4d982a900ce26f44bf89b701560cec2c088191d720bec2888f5d0d4a0b6447a8996855326cc154849112fe127419d831b124e081437e896513863ad4753813b09821c4416844c18a32209c51f42d18af614442c087e105b22064137835705a2))) (q (q (ReplayFast.packedGroup 6 0x160440b8eb522b6455c02d834910321dcc18d81ab04160b648bb81e280db065403641df935a07a451241a193c207a44cd406d84fa004403d85dd0b02206475c8275004e09f4008807b0bba077c2c088190ee6205c42b8eb509b6456c8ab8b6b21aa04ec02d86c709b201b422c81a103c725a44f088850012266a0efc961131a0c9c44441dd804e06720e1c35303ca0a4a0bcc65f247105be2c088191d72009c2bd921b14a60c9483a847882bb1aec24481e2827f0d240ef40b9895e27ca03dc07b00ce02e440088191d7205e40b7815d027e098455889a082f3009c2bd819d02df01ec01380b91002206475c80e5102e3ad4605815904fa20ac008415993ba3d744cd40e59472262205cc067141a28a419a89a681670cec1a089d8815f05e4514407b804e09f4008857b00f6249c3cd819c810f24b473e407b84fa004405280270af601ec415819d0662030c48781b501d2035c0f280e904a61334172808b0bfa23aa03dc0870af6009c0ac827d0022029405c819d0662243c0da80e90186035c074807a810f09f400880a50af6009c05c819d0662243c0da80c3010e0d6c8d786610c1209f400880e9084e15ec06b853b12a6070c057408784fa0044052857b004e02e40ce8331121e06d407480c3010e035c4a9408784fa0044052857b004e02e40ce8331121e06d407480c302de109c04581dd0c8a094c29d8ef11dde021c69b8d651a02382c74a8097005217c45db87950165035e24580d6817309f43cd8010814b084c072842301720292119c48b1ec501ee15e807a83bf0d044f441cb9d4a199203dc08b03ba01ea0c4ca2913e605e613089a682b7056c4d6417580ce0e020adc8a51425049e05f86fe81bf124434840db87923982058c543215502be6f78d651d2234dc11485d6810303ac1ac913b029e052c3f1837304d101de23d846f143500f61ac8169041a2352013c27d002203ac0138081169606340c88077007a136c3728f97015e148474a40af8dca15ec28c85390b02125c40b881f1d12215c3e480db08d6248203bc07704fa0044075803d815e03ac01e40778102124413e801101d62d2c01384db02fe08e42bd86e500ee09cc07a8bbb0a720af473c8e951aca39941bd80df0ec21f6405882c501f23a34309839680ef136c372857b0a6a31d46b28c5d1cf23a542c0881700da0dec17884531e321fec03b84e71b6503d6244857d117d00fe01f904c81b725bc4ee802313d902c66b28d0100a639941bd923d0bde0e9a040c27d002203ac0c6827d0022009c26d835901020b040c58389015e1b94058827101b6049c168820d065e3b7c54480f481b7136c2bd84088163136c2bd853518ea0cfa057c2e522c902062bd827d00221e6c01384db027600f43718d5301b612cc04087091eca416431b86610cc61b1c37386b7015e148406684c30b02077c40b88190a7220143b987e50776024c27884ef042214f40868633087210d40588d091d3e172c1d28298821b10ac4f640af89b61b9c34f8ebd09661b8c0c4857b06b205a4213856502f216bc3c38551021a2c9c0ad877f00a2110c26785390776072c0ba868313ee25e44f38233015d05d668483431c99020606d827d00220d6401384db007a043c6a986e302ea02042908c610cb203340efcd371d22489c11484628103009c26d827d002200f4372827306b2043c0b4857b0a720b44106832f00363b1c80e824f010215542a381dd0d720e2c7a084d682eb036c01384db04fa00442bd803d0dca09cc1ac810f031205fc0b4856502f205d42908c610712077c2108fe90aba426c255815a83bf08e46b28e951cca0dec02f85ef01be3ef43b08e0b0fb2077c1d38079071e48b20bac565007a1b94139853901260e141c484111d4a185430d807881b709f40088359004e136c2bd879b007a043c09d853518ea3184226865920b205d42c086c7102e20644028773167e036c108836713e1036e6b28e6500be05fc11c842701b63a4473c837b0d062c1201ec1db167605341728149042600f4012444d804e136c63a857b0a6a1b8c630827d00220d6408786591aa61e6c22680cd0b0234dc40c92271d721514748826108c718cc4d0444d804e136c63a827d002205e42c08c750af614d41c4837b00d910265dd8539067f36cc73284e91d290b4623084c30b0620643b98eb9042209945ff8875134105e62bd848b0a7205e201ec1c1007a1022087c305021d009e0c8802680db1d4440b402784fa0044013806d00ce28345a589f314560b442358a1685a30cf40758b4323b61b3c31f90e913c501b613e8011004e03ac2bd818d092211345a58a1705a206fc193858110321dcc0b980a70202118c6b28e7906f601b419f44638a6a3f6c29c42d185a22922226c0eb009f0d6489d814f02960dcc1348101011e1f8a013c027009e27cc1028a2a871303ac1ac8f150d46093c7788eef0bfe0382093c385024d0cfe50b82f11e3105e6075817f0472122c15e833e825f0cbc0628ede824f122c2a0404f84fa0044075835900ce44ec0a7814b06e609a43f1804f02f22a0421380eb02fe08e407f848b12a63594680805301b5013e03383730af6013c1b983890a76159433d404f80ce15ec07f848b0a7604bc1c881c1009d009e0c6827d0022009c31b81270703283425a8974824f09f400880270c6e285c07582c120b2) (ReplayFast.packedGroup 6 0x28ec1978a0884ff15ac4f78a1d103609fc2a441bf902e206440f88570f920da40df89f9066a25ea0dfc3210b9a25c40df89ee86d3207c3e48819064226cc4b281bf13850aa61a582a886cf019c50b846b04e90d2e2df89b6868725bc23589708553019c1b889bc850300440078980823b20643b98ea9102e3ad47538eb906760c64178902d023a12f409e411d86760bc408e427f8632058c13f82a90ee221248518ea884ff09fc1408128867f159405287731dd646ec12184ab0d4e426c79f433586720bc2197d18f0b990c8e13f82a884833de4120431d8d42198430442f1863e20648c6881e85af0ce40f4415982b21f0a072c32701c90b462488730858b0ce4155d1871d863bea154c3470ab1004e18d801310f62a1a14cc06713e50a4e2b285d884eb019c50642738922071a138c51907ad09a6261801884cb254c8a8401184fa0042120c31b0df908ee0b588ce845f124c105d07b045d02b6269820b015908de58f8de8843f390c6c184bf1d1d082e0e1884883d3148434341ab867a06aa0f2c34902c63d5c2c191c7102e206422d87690485078e3b88773017647f20dac1630b06206440f87730f923aa40da91ec83bf0d147af826b2349007e31d88490386007a0eec347094902ee75a885707c902b62c086d9102e3ad48ad88190ee60c8c8fa9205015a041475a81650692069405d41d5868a036423791c683873ad442b84e322b502a618c806301521f020dfc24b122d06d618e833d043e245a0d4c2251c35068e8b68773103249320d0cbb50eee018a0bac26b05ba14a20aec51f13e5051642488531d6a1d0c0a241598ee604f20a2c181027b3ad40b28183034a078203dc52100f504be1378b62825b0d2415340a98416160c19d80a903460ada08ec33b064e05942c091c121da206402d87731d72199c762817303c21c4c38a82a9023a025c2e284b706d221ac3d48831083a106c31e410b8cbe1a32072cfab210613045b540dd96d6456c0d486c70c9902ee5c2915b01ba455a03dc341028a43b2013c0590fae250a010c02104fa0044013857b00f620ac0ce8353041a059c480407b804209f4008892300f502e61558a2a80f715ec0ee802104fa0044197820d004e0d340ca80b921120754033807b0dca3e5c64683768173008413e8011032a0cbc013812f00ce130c2c1881710323ad475c80b90476302c4b489e70f7e277205cceeb12e901ee033898f12ea2b4c5154021804202e4010807b04fa004401385810176205c40c881f12b63ad475c87c901ca03d43ee8ea723820b648bd40f592b227b205cc521020d01ee07a8521017201ec0108067004e09f4008898f02ea28ac0968159109102e607a85210042019c013898f02ea28ac0ca8205017103d6010802700f612cc13e801101ea160440b881910ae3ae4072813d021605645098f5d1359056642b8eb506a6465c0d482490e7104b65068f5d134d042e0ba9215021503d60108067004e160440b88191d6a3ae40728159027e302c07a8a2a820f019c50689a710da285a05dc581102e206475a8eb901ca09940ac8c0b036901ee010806700f609f400881070cbe009c63a858110323ae409681a102ba02ea0dac067141a20ec4d340bb8342009c010812d00ce31d42c0881f0f92206475c80bb0a890686010806718ea070a0aec1df0a8904b60338c750af614d44c4898f131a262c24f841b18ba1fd2083c02100ce009c03d867104fa004411c8c75020d03d60338581168e205c7cb8857118903a64c7851f130d035e1cd806d8ba61a42010c02100f6035c493806d17761224406847480db035c010851900f609f400884a702ba234403691f70cbe15cc7a886d50db60fec070862680db01ec010851901ae0574036852b040a27aa036c0d7004201ec13e801100da197c2ee8f591776152c07a86b70b5d01b6010852100da06fc1a5406d804e01ec010852101d214ac13e8011069a035c2b28519094e05748fb899f064a01b443089da80db2254259827d002201b4867896d109204b47fa415d894e23442b282d681d305744c740d780420684013895304fa00442bd819d014a12a406181b501d2035a0d0c07b0042009c8e78c7504fa00442ee88cd032a09f4008834d0652149c8ea88ab00da09040d0406d864e1b3c8678fab21061dc40f040218af601b40138021093105be0b790ee83bf47040b7c0cf21d10086476857b00da009c0108498821727e4464897b06760a72010c02100da042c09ec2e304de09f400883290b02205c40c91771d7226b49038b670d4a1ba44bd410b896609f40ca858110321dcc09f90ed21de016c08590f7027a232411b897a8217221414e8968804315ec03680270042265447684988043009c4be832521ee05bc2c089830652206413782e31d7200847e3871280db01b403d827d002208e40138671020e160440c8eb90216070c2a291c1019e207c3e4865f21d202ea0e1c02700f609f400882390ce223b4083410b92fa45044c6410786da05942c081df10320d2475c8f55168e43b487785e9020e0c9400f87130cce18b42e286950b36208c41c865508b61fd408584e720ea1cda036c07b04fa00442ee806c8177068416f87dc80db136c013827d00220db42c0881710323ad442b8eb903be456c8ab8b6b0276033c363806d0a8a078c25480bb036a070c87b81a083c7)) (q (ReplayFast.packedGroup 6 0x25a2068c0d1047202f419081ab20b21b1c00d81c30d5e3bec170872d109e214c17687af0e7e1d0c3f4828d0e062e7c11180d506f9070e8c889f113de0b4c3a989f311de27aa068c0bd01a225ac162896481a306ac05e83210062070c0b18efb109221543e481df01a226720efc0230dd5070e8c880bd03861cb419c82d702a226ea0e1c9f102a227ca0d5c0bd1a9d03464d981ab13b101ee03d896a817b02f400d80d10217031477f40d181a2042c0d0c0211332275443a89cc81a3006c0ca810b01a20b4c0d081c308f611cc4fe897111de068c50a41c392f2286c8c88753144623bc50241a1934e28a443a8a1681ab3aac4d140d1840e160a05ec191032a02f408589c101563bec4298749137102f606a8011017a034400d80c50342260443989cc83433bec357884910a63ad43f48eab13163aac00d83450302160c2c081830276119c23d8519019e040446581a10ae642444b889fd07de1e2a0d0c975104e2802068c2d312ce260443f80d081ab004408589d513261f9c77d40bd8322042c0ca80bd00420354055899904ba275206ac0d5034240ac0e1822d1381070e18f81630ffa268c50d89df061a0824835884883430b5c16984128217065401081910216197c91c801a8217042c07a81a113a1042e07a810b0342263a085c01b023203d40e181df2056042a0efca41149a0d1406c847521dd070e00d849101ea06842bd81a3143e285c16b8f5f0d361df20d5c20920d506868698067125e12440bcc6190d2105be0798226817b02f44b24119865612440629221165e1a440fb83648217259c085896080630634169802102de0b4c01089cd05a6003c01089670612058c07a89d510fe03ac26d801b0af611cc43a8eab10f22a1c4cc88171032275c314862f100a1dcc75c82c1173e446c83b813b00621a940bc89cf0232439411a86a9083e0e8a0bcc77322360454062833f22aa0e1429c416f8322271a0adc40d140904b6096835f037e160c17d833d0d3a463c19687da825b25e44bd887912e1041e1308a3081eb006c248802101ea065416989670612008426d801b0af6041a085c16512ca25c44b181df12d103d6010801b05a6271c07a89d7021606344c0812d021a05e4055412d8a424702086c0d91399042e169802101ea275c00d849102160bfa083c88910021c1c4e740f585a600844e3833d054d02be14f89848153146420680e880f70d3c4b0401f848a27aa00dc06700f609d400d8a29004221944e8401b80f609d4057801f0036019c0838a170a7e02a203dc01f021a1e7c08680f51422007c03d89b704d2160c9248819248e268203dc10d01ea284403d801a821b03d4010801f021a275492781950611043607a801f021a0654134858310321dcc4328979248e0842086c0f5003606842c68865143503d601080f505a6272a07ac0af003e03d429f819500420b4c12a896681eb008400d82d301e902be00f801b015e019c515819500ce00844e888b3041625d2057c02100360b4c09689d6815316344de407b90e6282200fc021003e271c1698298803f008400d8067015e274400f807b1389007e00f80a9015e00844e5801b0636493c4ea865f00ce274419d852102dd02be1a7801a8153006c033810d00360cec01080a913960c540f440a98036008405480af015502a6054801a821b0abc4de40f58156272c057c58d1399007e00f89f90036019c515802113ae02a618a833b03d1007e01080a9138e0a644f6801b0642007c054801b0532442c4ec89ed01ea3cb4491836f12d502a601080670152272c4828a0c815303d4010801b00ce02a44e8910b06362714057815b12222662054c0f5120a041c03380a9124625d2054c2390036019c054810d06dd056e0e1917705b206aa057c0f5124602ba08bcb851399043679689e281eb006c086801b040a0a7a00fc99d003e03d2086ca131386163450e40af9aa2006e01080af0322006c01080af9302019c169898e803706342bd819d0042056c13f801b138e259c4ea89cb0632493a00dc2a900ce006c057801b022e0434508411790ca08443b988191001006e18a80eb06b2019c106801b049e18fc0e782f1065e0b04134813b0b060aec40b88191e161dcc75c8ec5022e0d0c19a886514510d0e35e89dc866b21944618a1b0836117c81686ab08510cbe00d863f062a0cd2178c96f10ca25e2154c9ed10ca27da0d0c8651381056e010827f02b6271c4b389cb0342095629289988343008400d8617139a18fc4eb846b23b5056e5a5825501d60c8415480670702068419a816302b60cbc5098a0913420cf42288843231e0bc438d87fb09ba16020adc15b0b66160a197c36708d6241450e41a180ce25d44bd832f034218fc874896884ab006c30b863f06420cd44f6888d053225ac4f7846b0ad6106c1b7881921fa3c2c3b98eb90946095219ac32f066a0d0c235869d14250d0e34e8a1c866b019c2c191db102e20645098a2b1192287478587731d72106c46e81731d8a1c54816845f012e00c408b862b0c721aac1d1432f92f60d0c8ed427f84fe0a02154c9ed133a14944b5427f855209fa16bc2d313790aa619780670b060aa416b89f3066a25d216bc58310323ae43b988171e160c8416b89ed111a25ac4f78ec5083640b408b86ab0dc23d92197c2d306cd09fe0df858306860d2c13f8a1313da) (ReplayFast.packedGroup 6 0x1244224427f880e01041cd426987aa09a2004c00914b909d600485e284e3002456c42698012171a12ac0091f1d09160048a9a84830024567423580123f92119c00914cd08b60048aae843b0024425421180122642105c0091351081e0048a7a840b00244df41e9801211f20f2c00915f9078e004848483bf002456d41dd801228820eac0091589070e00489f4837f002457341b58012274a0d7c009117506ae0048a26834700244f2415d801228ba0acc009145904b60048976824f0024501411d80122a8a08dc0091521045e0048a4a821b0024240410b80122c0a07ac00915d903a60048ab681cb002450c40dd80122bca06ac0091591034e0048af881a3002457d40c180122a5205ec349037a216c3be8b6b03021b1c1f440bb8a660e72056c33d225102ae36d904a81331c2c38680788033002400c409186b6415a03dc579044a08a468b405b805e17041f8404f86362104894847f08021f043e186290c661dcc88d811b05061dbc04c80b50eaa097c397403181a60602013c33b0632210422e81590f8100862209046803f0244138801f0f660f54720401f87c247c200dc0090d7e1b4a009c2df148500461e18026801f2b84004c021009e06440188011064e004c43f8981069200240a280e5053a1bbc8164009802626040188011001e007c00d80f5139a078c027810b133221fc193834d11fa03041f2915722b6160c02d8817219e0022027c00f021a03ac00d801f092203d4009804f13a101de0938100803f01dc0c8801e80ef00c400989d51302004c08b401f8026007c03d89c68023004c0088966803f007c4eb4031803e275c009c0bd0156004c0188077003614642068565001e02b4253824310b61df43e188190b06037405d846f130e1c640c889db00c627aa05dc00f13161c640c889df00c627ba056c01b0a3210342b280f5063e280450b846f0b06079440c881f131e092c3e48191122e057203bc01b015602f428c8031081a007c8fb4031803e02ac8c88a25006208144f84031803e02ac8c88a25002622ac07a819104160342009c0ab2322006c05e8519017615942068013094e090c40c80d500ee160a009c01b001e0474009851f145211ec2ab887d134e042c0ae4013823a003c5028a01006203a400980ad13d62b4c4cf411d803e482a05dc0ab2322288c50a801f144a006c007887510f2269408589f0815702f4008801b08ea0474190800f015625c477d87191092214c05d8960815711d408e91d512d209ac83682dd0a56216c055896c821b00446a740bd840e1602055c7ad229a374c8a340a99dba0e0a03dc9d510f22732009c0131409019e130899e8023007c0ca80210022275c10289c68023065400882d300ce01ec19e82aa80f7065400d89f300f627bc3a989ea80cf08148e283a913e100460ca801f13f20d3c0c68994801f00440c880bd015626f4033801f138626e4008800f136602a44b2810d132e06d423789b5025a23bc4dd412d815602a44b280110346003a086c0ab017a26f403380a9136604b405e80ab137a019c08689c10922460c0e3410d815626cc4dc801f10f2270a05ec031002102ae0558191002102ae05480ab0022003c086801b017a04b4236869d0ca624d2096c011001e007c0df858308ce04b40628f4908420b4205ec011001e02ac054810d035602ac008800f017a16040d7885f0f9246520d7c5cd119506ae05480ab068e25c432991d51ea904361a3827d13de25ac32985cd00363d5c7aa885b03ba119c28c877313d648444548115104a1d9a05ec163062a0d1c40b8819103e1dcc3e4921106460d82055c0ab003e0a6c00840ab80220b1400740a9831a0046055897f017a02ac008801b021a06bc4b080a911de06aa054c01b131e03d44c980a90db106be05580bd032a08144c241ab930e07744c5410d9302263485e84c7109102f608680ab835602ac05e40bb81764742055c0ab10ee06bc4b289b9170a07544e041af832a08144d940bd817a06ae0d581af03a600444e688a30386075607a820a8387074c00f83e70d2e216a0d7c1ab03a6004400f8971032a0b245ba851a835700440d580f5035e006c00f89d71456464451288ef140e075450e41af8022007c4bd89d7032a0d3c4fc41ab803e28c44398a1c823b007c4bd407b8186122c03d40d181a22602086c01f132902f64e1801f8042047407a80bd003e17744e840bd803e02ac14080bd0672007c0868240823b008408e41a1841a0d6c075824f05820b2c82c411d803e275400f81a10356007c08e801b006227440648080823b06ac10d801f035e02f411c898112ce273408e8eaa835f007c0d5801b0bda068205ec0bd003e271a0d5c011003e02ac189801f017a00444e3415b9482096c51e40d58036056c75580d482b7285420689fc81ab056c51140d1a322263203dc2330846453429783850f7602341d780fa803f01ec06883330036243c08a894f00360c8405e8efb10a622243f489f113de3aac2b4801f13ed0346068807b0036031419086af1df60aac170884f05da1ebc14681af0461034600d80bd038625aa03dc07b05a61abc068834f0b5606344c7902b1305034677d884f0f5e215435782d300f60c8413e80bd133a27cc0c6902b130a1bdc4ec80b302ca09ac8cd821d0f7901ee05e80d112d60b4c03d89750d5e0b8482c86df0b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x45c4b64075809e26d403a833904b6267c093819712da047c4ed811103623b042dc411f824e065c4b6872d05be44a4053905d1391045e08f81110376153c4ed404f809e0984093811700e9047e3968ad4809f01d40938197009e1f0c091898712da0c6409384e50c62047c0338a96823f423c760404f92da049c2728a050246058c4c3811f0676013a08fc067211e2722027c24b009d00c619d8031182d045e2728a0480eb01d4503411185ca0a8203ac111024e065c03a896c8223049c0c9898680eb01d406640d5884e0062068c18122f6060a066c31b067a0d843e0845d0f861dcc8e6872d027901d61af82d51d8221844da81d313f9007609681b5023e0772000c1ef03e20554000841700ea007404c407583e207bc000841504ee141c1498074815b1a1474b4075858607c40f78001082a01d413b85010a0e105c00c8443058607c43228dc701a901d60b48fb9123d00060f781f1019a3c940aa82c300ea3c8c0f78001022e04440bd80d105b206440df80eb0202029c056417b832604461618075000209dc0e7813b02221b1c0bd8a631f562b7a0bdc2d9057e1ed43c189870682060208bc2c300ea09dc08b81110a12049c4b685630b25045e0c9818d022d05560f7827703e20b0c03a83ad0c0e181406d81110aea14342a185750b26049a088c155022214342b6812681ab1a2c06a8158800309dc161817b03de00020bdc57300ea3e7c0f3811102a900761c38018800309dc161824900020072066cf2501b5000684781930001007612482c300ea09dc2b9835b05d23ee47908155003a371c394401d8e120d6c7fb801d0ae603340ce84a903a2040410a817b047503362b98101032e3514066424984ee0a6c2b982c306a23734384807506c643743938dc70492198413d91b307f60c447dc881285370b0c17542779e2a364413b81f103de105409142938b26158400c427783e207bc06d4267892200620efc1df0d9e037211ac857040f173407a4203822a15420f5c2df0a2a057a06dc207046a036c1338ce681cf3a8433b80e6839b197c0a9d2390031013617381db03d611141a683650c9e0bd417b819116c62cec86683b901e603dc2fe820303fa01342ea81cd05de09dc27e8153081e23aa0f5c2e703d508c60ca812c83d70d4c1b282f503b60b3a052c0a50031062e21787351bca078a06ac18b0ce619d433c8e9681a7184c49540b7816e03a41a380dc816f0cf419c80d4816b02d40c8812a816b0a6c10580b7016a0d64075820d0b2a034c062801881a708c40f58295020102de07580d305360a4c05b820a8527034c0d1829b052606d407582c102760d6415d81cf041608342ca429b84c20a4a0d0c18d0259034e14981a101a50a562458018852706440e142919462270450d81d3132509d6311844a84cf08d41e38cfc848b0e1c7d44235840e036c1ee83c519d1036e1f083df01b5085e0b082ce840f0f2c8eb83e3079a395a0f2c357115d02ee05d8f3883af1b1481788b083173a7474c867f1d0905060a089791446061c0ac818b035a0acc4ea8a3113ce075c43089c083af061c0ac818b14621b3489f8a1a8317062c1dd84db0a6e15bc0e0c01901b3158406c4199847a27020c5c14112f2061c5028a230632125483a884910a63ad43a18c1723da024c34941878eda05620afc9790283065c0ac412b8386097c102410f8c6a082a05bc2c106ba1c240b4820d1d8e3b5405b810e816b06440918671016a09d4335818702563a7491086811d3207dc0508e22816b08e41ac80eb031608341278f250032086c091817f084e031491081eb03da05046b38e691a76341402f80970052057c05a418b81a6070a0c3c187031504ae338849b02563a120c5c20704be046a0c3c25d04c203a20afcd4b0ea905063408e6d0d020f3c684412b88e211dc0f241238326049a073c6831d05038e247801881b3123c2c940c7840a036410840a185b208d400c81c305c206d4071816704ce0cc40c680c7124e12a4105821103ba048c8a0826104b621240ac8205028202840ae40e383860b6417081b5025a08d40ce80190182082c07181591086215c07380f184b60812073c0e70c8e1c640ae90950355039e19c833d040a191c0ae40e380320304069c261041503060628250814309bc32f81db16c61334405815f04a603c48a1400180ba064482c86d51eca17f411a835d0aea05a409580c12276039c07180eb01de03dc0508dc714ee167c311801908920e5c22587b10a86034c0fe801b23c600040eb858481a717f417582950c023fb43e5850e818300640608f9f00ba064482c814b030e053c0958f6506ba05a41b985fd0c8a23ac1758a770b3e189430f82950c01030602e819120b213f4285814b030e053c09586d51eca066400c83730c8a02041c9923701a606fc13080c0825701740c8823506ba15d407980f9011e062c09581c10102084c122824f03de38820e0d0591eca00646e0821714ed01760c8835d0aea01740c5814f029608d400c81c303460dcc2488337052647340ee405d81e60a4482c86d503823d9432b805c852f112400c4291830e203a0e0c0eb1f3e061c0c880f301c6039c175829b04020a4414b81c121b2009214dc61907f6195c7b24299872e006212bc019025a06ac0e181a304ae0c6c92181dd051b1a6c3e14283838a1d3c4834281818a) (ReplayFast.packedGroup 6 0x82c0d580bd004618d40788211032a04b426f88fe817b01a40d181ab003202f41028001042206b46058195092207743be869b025902f603481a303561b44013820b01ca031c0da80bd02ba1b9464585b4818f064403481a301ca06ac108818511da004a05ec709004e082c104806903460c9407281ab003209f413586af05ba42941088169031e15dc82c8f65025a3af47d2865b02c605d4373906b03ba1a7c3d585650aba080c147406981ca01a419482e304de06540268191025a08141088b670f4901a607281b50d5e01341028195032204b410880c7205a0d140344027804e008c07281ab032a02d40968211017a068c06881b51db21edc25d40d18e22006205ec0b504220654096804d040a02f40da82e323fe1e9205ec04d040a02d410881950ffa04b2013c1190031008e01380d11326044401187170522057c0ac80bd1446464444340d19326008c0ac80d113ee279c0cb806312f208844d5402381a2008a088c0d10222008e0118012822328a438b899301a227dc48289d50522442c43089e681a3066c0ac40238046061a013c19302b1008e4fb833b02be1cb44ea81410966008c51481eb004e279c16c8111135608f442189c11d6a0342011c33b0e5a27540ac81bd0efa1f0c3ee802305b2279c0c08357225905064fb872d13aa288c0a091cd14520b7c4f386df022213340cc40ad8d0602b2046c23d011a26ca097c12f13e627644c2892513e104be4a480b304c2269c0b8899a820f268c4dc825b13dd038e12e81588027004c4ca819302b9004e00c8013135a086c4fc833b02ba15842478197018a25ec0838a312472055c22585f50842038c3374107843627e40ae8013135a065c4bd8019018a0cec12f89c301c7083476a872d13ad004e10d89f9020e086c00982511385004e12b821b13f20c5c0718a2b04c6004c4f440e382ba0064246852d04d225ec42180e31d6a1f0c0974269832e0572131c15d04c6065c4bd4263843627e419d88430e5a3ad44eb82e501a1095e10d89f904ae096c4e14257944a086c4fc8b311092215475a87c9025f086c4fc833b0fba060409d821b13f20b6417082df13ae04bc4f4425184b627e210dc19b02b907a64a4898482471a0c09141a599c60554677409f813e06920e4cced029e33e20d8c1c90cae1b020d2c43d084905fe03f8f8300c1050e2b68218827f402c12741299ef607a204dc17722bd019e005839a80c7026c1a4806303361cb403340638136018c0cb897103a621ba04dc1970136259c00c80c51dfa050a04dc09b025204fc4e681d3233a26ba09fc327069205fc09f90450e3a0b648ff885a827f00640628efd0e2e18fc44592390521026e0cd817f0e2e006406280af1dfa271a031c717027e065c0318885045e25a2031c32102ca086c0d8819b00ce018c80882db0b561f0447f90450b4e1aac3598eb5034a0adc31085e90136060a0d8c19710b2066c4b54129803203140cb885912d2271406682d904a1019e0cb896b1db2464442489f110ae019c29689f3025227e490a9109130a00044d94129832615bc0cb896b232227c4033852d13e6146400c80c50d5e04a408a842d1db2213c39f88491d6a10c41ab81b10e4e27dc363813d0e01019e0cb896b232227c44468193130a08bc03389f881733e5c05c4207840e0372087c10f02b107860f081aa81070eec041424f8776183a0f4c3bb03d1078e1dd81e284970eec1bf424987760e9a027c3d9009d090e1ed804e847711c4027421788d2013a109c3d5009d07be1e9804e83cf0f7c02741e18a46013a0e8c3cf009d073e1e6804e837f0f2402741b3878e013a0c5c3c5009d05ee1e1804e82e70f040274155877e013a0a7c3bd009d05361f1804e82970f84027414987ba013a09ec60d009d04c61ab821680bb064c02e412787a6062a091c02f04d1047e07f816e822f174c13f40f1832602d2055c573015503ae19381e0802300bc00840db802e04c2052c3d1009d0256078820a80f7086c32e807a811f08942e4823f04c61e8c3d088330cda165a046c23d04d90206047808b004901de87a8f2e803f007c20b804e80d31dec0c1403f8742013a01ec03d1a320894695403d844620f200ec2650a761afc09a8271003a3612000c35901d6064c05a8159000244ec0a7814b003212441b98077010100060c980b502b2099c0c980eb000202d40ac803d0c3a013c15e811f0a7245940fd923c807b064c05a869102b1006e20a80db009d000608f8001196202940d9804f032614e44744001823e053407583590776000404a8699042634fc12782c3059606440c980eb047202840344001823e05240a68193016a056400081b3011a0e343088f19120500060c98535032602d40ac8001009e32c491688e901ad000609d8193016a05640758359023e191c00d80010b2a084c0d9803f0e99006e0c981910142063405a81591c3e006c460803d022d047e0c88193031a095a08bc15d08c212840ee400f801e4572034ce1d1c4e356470c85ef00d1019e03381c281c715941938773048605cc2a98ff880cf157c2b780e30b25013e027806713d501d686d877c80cf066c093404f803201d412f80750246013c52d811712da019c4898ab900621f7447182d901822aa2018c2610f821f0c75a8030822f065c0934075809e049c03a8abb0672096c18d8a97032e)) (q (ReplayFast.packedGroup 6 0x1b1475088e1044603f469e40a9808616ec30d85d10baa07ec01280392026035404f859d1e5e014c07b802f01520e0c3e687d50cda1cec5db85f11d421b146f684b11b9e06dc6c18d3504fa05dc06d40a98c3607ec02b8025008600e48098053096602a41fa8db08153010c25f84b30b76186c2e885d503f6009401c901301aa027c2ce8f2f00a603dc01785d3023202a46f68d7322be065c29d411989661e14336859900c2025c75086c5043e026c69a40a9805e16ec05440f7997e32dc6838cff00761b1475080610f263c2479b838301531ac40db4053809e342201cc09f00ae07ec2ea85bb0072331406a80fd044a1ccc64a40398152010c0178053004a3eec04f804300ae07c42ea85911b92365c11f803901fa1f3469080970b3102a6054804303f617542e885bb198a343c680803b04ad02a602185d50c36013c6f78053813e014c024409f8086015c01283f30c36027c0278d650c36015c01280a9013e07c47dd83f30baa16ec2c885391aaa355c6a184f9044a07646b540a987e635a204fc04300ae00941f981f103f617542e886190c3616742dd8c99192e327464f803b24561e143c6866d0fa63cbc06a805107063f3c25c81190442326a024c02d04b9010e2e98e4d0ba617540fd8057004a0fcc6718ddb005a1e9c3c682fd20c2356a012c61b0ba6175402b8025008607ec0ba8e3119c6376c01687a70f0a03dc33688111ab5010e0f88dfe804b0354012802f0c3605ec2ea85d10b7639c4021878d0d5a4892021cde7245639b2012c1fb0baa17442dd8025197a33b4675803b24561e343e9804319ce12e4104404383f617540128cbd19d648ac3c687d30076015c2c880398c3616ec01c402583e207ec2ea861b0b7605540128141199632ec666803b24561e343e980a9007314ec2598208804b1f343c2803900ae07ec2ea861b0b3e16ec06a815700762a6491581b71f7e0e0c0248cff04fa324c2598137026a2bfc021809f0a6e14ec2b180250b0e23920abc1fb19890506032866d17223f3c11c811983f618647d38d0c807307c40fd85d50ba2186430d8141007204641018ced199e341c3d38f870f0a19b45c88fcf04723e9c6854141994a328c6508ca900ca00ec3d387850cda2e447e782391f4e32aa08cc119097e07ec2ea8cbd19d60a2c11280d50371046625f803903e207ec2ea86190b7603541c187cd0faa19b439d84b1197601945c88fcf04723e9c66040a98b22015a03fc0650be5015e0f881fb023a17542e986190c3637a40af805701521e9c3c2866d0436186c30c85d3023a07ec0f885d51bd2046403f80570ba2055c0af80a90f4e1e1433681410f1a1f4c0bd8d7b01aa177a0a0ccd91bfa38a40cf8b91038e38e202bc11900fe175408e8de903e207ec2e985d10c3616ec7dd80571c6e33646fe8e3b1aee368c112810503b200dc71e84b309f214da02bc119073e01fc28c85d5023a37a42e8861b0b3a015c73f8141034e35fa02bc11d03e204647dd825900ae17540fd85d302be37a412ed0190f4d015e02b80551b35096608c807f0baa04740fd8de90ba233e465381a7196504660fd85d30c36046212bc7a709721e343e9820981aa0e0a0e4c1c91c6633640e78e2883930724027817b1ca90726672815519e101fe03f80188153082471b407f84ae175408e81fb0ba6057c6f481f10c32186c22480a91ece01fa054c4270b7612cc054825904ba1e4c0cf81c91f4e08e45c88e591c523c043d3425d9e123cdc1c187a71c6d02a62dd8cd90152086a03fc1f104ae07ec657807e84b337f40bd8e008393072471c421b99b23394664821b047b2e440e3c2391f4d01fe2e9861b04ae175408e81fb02be37a40f886190b76071c91a813504fa0ba40db823d0f0a1e3433682fd00fe33945c88cc884af3eec2ea811d03f6174c0af8de903e2186c2ce8019084e112490b8f2f0d8a095c2dd853b096609641128e8084b33dbc3c687d3070633646fe8da303b238f212bc7050135094627b83b0834f12fc0d34221a42e13dc36283f303e2094c3448dea8437086c6728cc91d4633da10dc17b0392067c70042099cb205ec67a42039bc605ec661411d8c32047401141518426342208ec61b08ce17542e98019089248d491080a702a204b481a823b0c6a04720a8c5d50032488423385d3246a186c0cd81510d06119c361844882a308ec3e38a46802b16740a880151e5d07ae71f8cfb048639f20e4c17b0426396a0decda71b5606fc65a41ad9d0a343474c81bf242e39ba0ccd07f205e32c412c418f831e053c0df8ce2831f33bc1098e3082af055c72e8cf902f638ea0c3d02f20fe1caa0c2cf83055905d66848e6d02f639320b8c1711c86053472341718486013c745416382c633ac67f815519bd058e0b18e43039e38b20b1c04f02f6398a0afcde9241a00ec66c415782ae38bc0df8ce082af084c0e441518b3e0e3c21241419cee39641db8dac823304647228e790426340208cc1191c7e079c6714119814a013c67d4115833a03dc1aa41119f8a2102078c05d0339034671f8cfb02f6397a063c4a70aca1abc76c82dd214e213c08a873f229a134409e86dc80bb017405a802280bb01740ee8001040a064405088d30385017600c818d025a0c9c00082050922064405081c306720174146836080bb054402e40bd8336009e03481a3004e) (ReplayFast.packedGroup 6 0x123c21390df0026010c0f6806d0022393c7378df900b22e647c0802c8087002400c848f008601b6686867d19f5010e0048019091e437c00985190086004633e86410c8638fc0088e5e8087002412980ef019e02f486f8013032e000484081e9131a263c1068ed5008500e600486710032123c2fa87cb0892002400c80c5006219c424785f500021f2c04a866100d2024400486c70a6202f42998519025e186c0b04031801219c401885f500de006424785610cd2188c036844a806300240188671007101be0cd8008807301bc2b780388063002400c806f0ade064c0cd81970ce202340368245185a02740f2803104be024c4f7896b130a003c7af80750b1500c64dc8877136625fc4b289b1063600c204ec009091e0ed41f68101013a01cc07640a188aa17ac051408386b6020a04ac0090ac217d40e5406f8012004c0cd819300de097c057406f8012064c0cd897f13660984031899680db19c400c80c50119014e2ce839a809b064c004403b832e0022013c5910011003e45e8009804e0064007800902b200ec2f6812a807700240ac820b0076009e0ca800f825a00240ac805300da06d476c88491d6a009c00c800f042206bc8c8822f03ba05740728f5f040a01340d180c7071e0072036c27d025a0c9c00c800f042200240ac82e90182082c77386351092213c81a8eb50e7e029c0368205009a068c1a081810306051406784b30d5a1914132813d056901b600480e2806300c49214069804a187a01dc261038500761ad831c801300ec004801d21a6009a00ec0090076197c102865b00de0074007821101ca3d7c3be8069125e009a034c12d0ee62e7c05382670b420a6201dc15d00da01a404a803b025a06d477981a2807701a40ca803a812b01a401d8231012a082c050885b21aa18fc0a940a18ee63ae4417409580d2006401d832904ce2b4c3a0406f832a0022034c0690013070c00c835f016a0574078800904ce0d7c05a815d003a028406189270bda01bc36b82eb00f6082a037c0b502ba2cb4004c0ab0636099c1af80b502ba0074050800f00120d843e180190d3604b404a8267003a030c0078c13112e3da444988fb233e032c5978305041e14e40f08187024a0204080801b00de24240fb81bd02620952055c0b502ba02dc0558019016a05742b981670e12007425385670aba108c0618421012a05f4140919f01f6132c1fd88f6815715cc133801d0156135436a801901860e5a05bc35f00a502d61af8717001e084405a820503a6039205ac31b007601b405081db0b5901b6007821080bb01b48ee40579a123a040df8e6c80a7003c0ce403b8386068c42c8012801f014c02e8001032200ec05a815904ce05a405080fd01ba1874309800f17fa14ec2ba868d0cde188c10c80188077064402e8001016e03d4074818d025a015c16c8327007503a6000820701d103d602b818d025a0c9c02e8001016e0b6442f87c906c2070a06ec05d000202dc16c818d025a0c9c07e81f701ba216c42f885723761f24421836102350376029818d025a0c9c05a805d000202dc0ac826701ea1a3431f80dd06c244a43e182292376082a06ec0dd03be1c7a07ac18d01ea04b207ec0b502b203de133869081eb017400080b711fe100442480e9046a037202bc0b502b2099c029800101ee015c789801b1b8a1a3a02bc0f700ae06440ff81bb00ba0574000818d025a03f4074811b01ea173442b884281fb000404a403b80ba000401d40f7832202d40ac82670c3a184c07b80a11c3a062c0f38cd481ef028470f4057832206840298001038608b402b40a38252092204ec0a3013a3c42052c1e70316029466b40db804a3bd2068c18f01a102a62438561080e102c2c980f90a9a3c4201bc7d10fee078a002cbcf000a00da01cc083004a0d6c77a80390e45027e36384f0810700941b5406584523242029c05d00a5015e39681b480a702d40c681590322014c08a80a103860574096831906ea4112029c191031a028409681c302ba0ecc0d5404389b602f424f80430606271c32886b48087136c05e830312d500ee1b087c110ae057407285cd0409007601d801d017900ee02e80a1038607744018210803b0074050804300a6017400480830636015c01d88f900c9020e8e681d480cb4734085405780ba0074021805300120c6c05084ec80a700740e14043803a070c00e880b00ba077411980a123990076476801c80771ab44c6401d8ae600ec7ac892f003215f40ca801c807740ac02e82410422070c0ee80b3239900e62fa8fa70c3d00b60168082804b175408e80391bd200942e985d10c32186c2ce804303fa40847408e3f1c0e397c01d822500ca1e1441b866d047a3a12021c11d0072174c30d81f31e4a034201dc03b153206a480482251cfd00e607f80250baa174c30c861b0b76015c79280390936109c04f8163008614ec259805319a6385c0bd8e1280a702a490f80528153378465f817b1bb1014e7168cdf00b2014a04fc0390baa186c30c849b2442186408740398b2200e2021c5d11cd6392c0bd8d068073186c02b8f250ba6010c01c4057804a186430d859d11d5014e0169240808706940e7804f1c6100e644d889902f63992012c09f007208fc0124039807207c470840258c3617442ea81fb00ae009402180392026035402985bb01ee02a47478db91bee))) (q (q (ReplayFast.packedGroup 6 0xd3c52240b7822202c2059c077007e099c03d8101019e0134037922103fa0b640328963151e044452a4065802a08dc0df822500c9022e126890880f702e4023800f04ce022c05984c50992132c3b580f7004a184c5c581fb03f2026421f82a5244201dc01f80b7134e05bc152807b050a0a1c2d1855a816f01bc1338ad1150a22dc03d40b381f2099c14b40b18162073400c897f06721cb412d89810e2225f2058c013067a00644c791732186260442b8711108625f203cc0c500f100e68f780b0806300e4011803080f3008c9198078800705ac1b98002812b17e4034407780de01dc009804d017e027404a8537205627bc4c580b30f9e277a04ac01900da0134133806302f202dc06086f7017a031459780950d8e262c50b89df235a2732060c0190e2202f60e6810680ef00ec1338971009a262c05e806300ee285a05ec019009a262c011803b12e2099c50a80c1006201bc13989ef13461f7c4ef80cd166202f442140c1931600ec4b89069142d02fe04e8046817b2dd416c9177137102e629b8046816b3a04736814f1c9901de19381650d9a0d242499069242a420c42d885d0ee6199c3c180eb030101d67398e89037e3442039ce5f1cd207bc7184071842607bc682406b99c6052c72440679b5e07bc6db405d818236a2018c08d010600c2029c05d00e6014c0df8d0480bb39f472f81d119f5014e0d98072809f38c40d98e488097006406184488067030c02e40218186034200ac0150042015a014c021002a00a46758cf50366340a014c029029606fc73340299cf6074472c4021804e00546848e6d039e3a4200ac0151a1200a40278020805305447404021804e3a4200ac019002a00cc0108e4d00963c947068c79008e120c3628db51d420ae403087930f2e3cdc7d7805309b602342798087120e110c8198d871a7237c416380290b7616740db8f2f04fa04da029c0470d8a3a847928e0d090636d4030879905fa019c26581c51b0d012e7268019002a00cc63c92171e66002c8f280b50876018a019cc651822174c3c44021802a337c68185d30bf2008458983988043008c2e98b2318f2485c799808d00160e6c04380b5087600c200ac01519be011c0108087072a00840439033197e170c27d8cb709f23a84279808d164631e42218c931e4a00cc66680610f263cdc0db827d0dda341c7ec80768043019c26480bd1a0d005605c814b029a01ac73b8015108a3824658907f086e0ac46d88ea10882358c03081851a6900560a6814b00d639dc62a8c79011a008403a84a70aba10ec00a807080430e547928e09004234d404684db18aa31e4011843b0aba13fc2808ea11b620ae403087970f323ebc17e8907055a360c6b1804b00a63eb2035c14b004e02fc26d808709f213ec8198ea11b5a37a49068f2500aa170c70282b900c21e4c3cb8f371f5e06dc483814704fa35fc081806a817f009c03384c91cfe02f63628b4c80cf3cc41d8859d00cd02e60a5860b02e2009c71b4091804e045c348801080e739a40a58cee808f0064061804701f240a405c40478122030c0398101008e02f4819839b23ca1674065801a817b02f406180bf003640bc06c40bf817a030c90b80bf1cf234040df8e6481bb05ac2558442817b030c0314073818602f40398f3320aa03663458010817b030c05e80bf817e079c0e78e5e817f33bc0c58cfa817b340405e801100e6415479980c30d1502f673281bf018639e2048c091002102962e78223017d024605e8019014a023404840a5818603e4052921701b102f606180bd00310366061801f01f20a5a065cf2520420802063c5f500d1030e1338010818336940a78dae810b02148ba8112817f10bc39940bd8046111c2a68030814b072405281c9017a336c0a78ce6817b07240df82131c5502ee585904114e102a6011816d1db5002605480088173036400440b78362002205ac143001102be2898008815b02ec00440ab83ae002204ec1330011025682b800881232d6c004408d8ada0022043c52d0011020e298800880eb157c004406d8ade0022021c571001100e624380088063164c004402d8ac60022011c5610011004601180018012000400c848f015a021a007c589001100060048019091e1584338800f0bea0004062801104ea1992008c009003200442b780d880030024007802d002200c40008019091e19c40cd85130ade004c0f4809507da40a407780090bea19c400c85130ade199410a856d0c7e2cec6b880b92082062474a84e11ce5003e004802d002200c400c848f001e094c28990df0ada076c37280b901cd003e004802d003200e4079800f019e066c0088031000201b403a856f0026010c8408e93131a14744c74075801200440e0406d80120064008806c807300240088031003217e401c806d8ada036201cd00f1e2a094a016c0090ce200b42fa863f033600c401c8717000200642478561012a3bbc778866501c2188c22580bf018a03bc8f281e916760d2438e885d0f06018c0c482f3027210c2031c2cd001100b601680090062066c33880390002010a01cc009002615bc041402d8012004400c848f01b215b490b8e931d0a062c7374011801200c40008019091e00e4008819b21be004c0218e85047600b2021c0090c8600b64c589ef04c2018c4d14011801214c420183f70a66102c01c80190062) (ReplayFast.packedGroup 6 0x2640438003098a003c3dc800d001600145c48442801b006400480110ba6011c30984c5007613243dc839100de021c00185190186301c006801300f204047a48077009a033c20c9239016e18fc23287ef1012005400b808504f204ec04f40159fbe001a002c5d30022011c004861301321314007801901520e440438003099212cc3dc800b0886037418382f9186a020458c8005177207dc15190e08017002c0008011001201bc4ce8019008e01dc0618f490832021c0018101009a033c346897d0c7e1fb460b400b8012011c0088087000600f40fc800b0029004e06291f8801b2e2c0fc9220801708a469640098022174c02380c30a6e40cc8f781171e9e47949108101009a00ec037800d00161a3482a808b01da07f400e800912c6001c7dc82e5002626744d285b7133100260618065007900060008093008d0006079801b0012101420580c301f2000473e8e3f1ac234cc06a8097006a1704061824b0fa21d649188e808003007c10e8e491a760004187401f9ace344c03f8d5a803700241fc84050816030c72f8e311cd201fc01440098186001c7ca802b00120de40a7807303f2379c07980f9003d002601580071f2a002400d804e8013001c7ca802500460022012c0071f2a00ac01280f31c62356c02f8457005a04343f9866d1ee2009c03d84db09fa0eac2f78e52804f01a40fd80db0bf6009c72980891bfd00b6338867d018e393a012c42717160092015c0c3005638fc016801b084e2e2a015c0c3000e3e5401580f91a660de421980b4805b030c011801b01e607e40f980f9023e3584703875b1a6500ae0618e5f02e639f40fc8de90b9e48fc06182230e6603cc6b0402981f234b2013ce19029e385200fc0c31c62397c6af80a51a59001e00f8007004b03e4025401f800e0104061801f000e0094004c009007e0042012c04707fe008e061806301210026004801a803f018c06b80108037004406f80328013030c5c5811703e6109c03180f31c0607e407c86f9044d001e0238027008e001c30580530036008c67d81ef19c6182c029801f0a6e13e46888f2f1fb20022011c243029638fc3628e890dda2c44743401f80c60ec200dc0070c16014c02386030036090c0a58e3f1d1216a43768e868037182c029860319f634440f78ce30b5200263768d0e800f001c68280470012006400d8cef00463c9479992170d8a334402884db00c6344415c80610f2e3ebc0a38449020a026c656401b800e341402380090032006c0348cfb073e00fc0c780630ba600a48f2903323de015c0648cc5192a08ac3d889a50d5a343a00dccfb0bf617d42fc85f719a234346778075057211542748024800f011c004801b1cfa007c3dc8d810032008c72f80071d1200a42fd8fb11c0d00a601187cb007e023403180390a2d001e0038c4f0032008c72f85d301b600fc046806309ea110c8f290331d0234cc0648de904561ec44d286ad1d0d007e02380091c7e03440178f250d8a381c744805502fd006e02380090036007c06880950ce217e41288213183e00a410b8f251e66485c3628fad1bfe005c26d806309e6394c6ad82b908b2393c00a8283011e35e46ed915f026e1e3c01684ad2206034a014c0d100ee025200fc047001206fc01187b91afa00ac082805500ae01240e28de70e9640cc0fb87650966132470c8121051239c200dc019042601ac02980470012006c4228e0f056241fc81780ab1ace004c74d81ad08b2091c08481990089006e6368053000e023403184f909e6110c8198e9b1a7637d479280291c1e172411581d8801300240618dae801300640048da508ce006c00f85d3006236a40c581bf1b6632e47bb8fc900c636f401f81fb01b636843788dbe8063007c00d80091b4a119c011cf33242e002c03191e4803f006c0048da51b6e052c0d98149197236a46d98fc9203636f43768dbe8037109c0048da5006200dc6db801b19720ffc6d485e5003e03cc6a1401f80be019a00dc0310012369402d80af006e36dc2a6802308ce01f400d8f151b3a112c2f3807d0012369402d8db3003e36ec6b685bd0cfe04fc2274037801236941c2811719720fb46d4805900b602bc021806d08ce109c05090291b7603bc3418d4308ae01dc05d400980ba00dc00c80091972048c6dd405d806e0de4233821300ba0ed465c40378146020c01b40a39b6e01fc68a40838d0a36da033c457014500de07c846700ce36dc65c8019005e109c01b8f6a80ff1a14093405b880a32e41fe8daf07d636a42018db700b6109c1f58da9080636dc2f283fd1b5e36ec2de867f03c61fe4416824e80b702b46cb85e10cfe36ea00fc07f00b605dc305801f1b6632e46d7814b003200c41c2915f1e361bcc6df405b997236bc0a5808300b63c546ce405b9b5e052c1f5805b1b4901fe65c8295029a009c6d9403f81ee01ec1338003073e0342012cfe11fae01fa001c01900f6005405c8047004a184c04c800f007602cc28280c5000601dc01f807706160be4180830702d2029c03780ef151202f405882d903ea22da058c16900ee02f40ad8829016102f652480bf151d02ce05c8047001e13140128613013202a401d807b04ce0404037804d019e01dc346803f011602cc0fb80b7216202f44d340bf94da127455a40bd93e6263c4ba889f182d02de05b88b713e502de4f980b7146e)) (q (ReplayFast.packedGroup 1 0x7ac038806a800f011c00284fb000d001600080210007001400180c30002014a002c0470eba001a001c0470012021c90b80190ba6004402380090c26) (ReplayFast.packedGroup 0 0x404e8010800300040038003242e0012001c0030186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29232 : (runProg 6 (evenMask 217) (s29232,get4 s29232 0) p29232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h46 h47 h60 h62 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s29232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5015 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1857,Z6536,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z7597,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4070 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨(R Z2054 u8 8),(R (R Z6698 u64 64) u128 128),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u24 Z2853 24),(R (R (R Z7811 u64 64) u118 118) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4332,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1491 93),(R Z5817 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2230,(R (R Z6868 u64 64) u128 128),Z2230,Z2230⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4924 u12 12) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7271 u64 64) u128 128),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1099 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1905 109),(R (R Z6568 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7726 u64 64) u118 118) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4088 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5482 u103 103),Z1355,Z1355⟩,⟨(R u45 Z2095 45),Z6750,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4428,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6010 u118 118),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u60 Z2248 60),(R (R Z6958 u64 64) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3254⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4957 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z6256,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z5109,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z6608,Z1963,Z1963⟩,⟨Z2792,Z7748,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4104 u12 12) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1385,(R Z5559 u103 103),Z1385,Z1385⟩,⟨(R Z2157 u46 46),Z6802,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z2996 u124 124)⟩,⟨⟨Z529,Z4568,Z529,Z529⟩,⟨(R u29 Z1565 29),Z6072,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),Z7054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335⟩,⟨⟨(R u84 Z923 84),(R (R Z4975 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,Z6386,Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z7490,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3898 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),Z5246,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1999 u47 47),(R (R Z6652 u64 64) u128 128),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2828,Z7776,Z2828,Z2828⟩⟩,⟨⟨(R Z325 u8 8),(R Z4159 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u60 Z1426 60),Z5693,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,Z6845,Z2198,Z2198⟩,(R Z3046 u124 124)⟩,⟨⟨Z618,(R (R Z4904 u12 12) u76 76),Z618,Z618⟩,⟨(R (R Z1629 u16 16) u64 64),Z6128,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩,⟨⟨(R u84 Z970 84),(R (R Z4995 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z6440,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7534 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1861,Z6544,Z1861,Z1861⟩,⟨Z2626,(R Z7613 u118 118),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4075 u12 12) u76 76),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1323,Z5442,Z1323,Z1323⟩,⟨Z2068,(R (R Z6708 u64 64) u128 128),Z2068,Z2068⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z7817 u64 64) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4340 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1495 93),(R Z5831 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2234,(R (R (R Z6877 u64 64) u118 118) u128 128),Z2234,Z2234⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z757 80),(R (R Z4928 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1751,Z6198,Z1751,Z1751⟩,⟨(R u80 Z2468 80),(R Z7284 u118 118),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),(R (R Z5043 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z6578,Z1931,Z1931⟩,⟨(R u62 Z2736 62),Z7733,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z255,(R (R (R Z4092 u12 12) u76 76) u103 103),Z255,Z255⟩,⟨Z1359,Z5511,Z1359,Z1359⟩,⟨(R u109 Z2115 109),(R Z6759 u118 118),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z2952 62)⟩,⟨⟨Z502,Z4472,Z502,Z502⟩,⟨(R u93 Z1527 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2256 60),Z7003,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4961 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z5142,Z1187,Z1187⟩,⟨(R Z1973 u118 118),Z6616,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2801,(R (R Z7758 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z292,(R (R Z4117 u12 12) u76 76),Z292,Z292⟩,⟨Z1402,Z5580,Z1402,Z1402⟩,⟨Z2176,Z6810,Z2176,Z2176⟩,(R u60 Z3000 60)⟩,⟨⟨Z550,(R Z4591 u103 103),Z550,Z550⟩,⟨(R u29 Z1569 29),(R Z6082 u118 118),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2317 109),Z7085,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨Z927,(R (R Z4981 u12 12) u76 76),Z927,Z927⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4053 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨Z2031,Z6664,Z2031,Z2031⟩,⟨(R Z2836 u103 103),(R (R Z7786 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4196,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u84 Z1450 84),(R Z5725 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2209,Z6850,Z2209,Z2209⟩,(R Z3050 u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4909 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),(R (R (R Z7166 u64 64) u118 118) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3420⟩,⟨⟨(R u84 Z1017 84),(R (R Z5001 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,Z6496,Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R Z6552 u118 118),Z1867,Z1867⟩,⟨Z2660,(R (R (R Z7626 u64 64) u118 118) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4079 u12 12) u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1335,Z5459,Z1335,Z1335⟩,⟨(R u72 Z2072 72),Z6717,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z7826 u64 64) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z5962,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2238,(R (R Z6883 u64 64) u128 128),Z2238,Z2238⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4932 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1756,Z6222,Z1756,Z1756⟩,⟨(R u80 Z2479 80),Z7311,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5053 u12 12) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1940,Z6586,Z1940,Z1940⟩,⟨Z2746,(R (R Z7740 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z267,(R (R Z4096 u12 12) u76 76),Z267,Z267⟩,⟨Z1368,Z5528,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6770,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z506 u76 76),(R Z4524 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),Z6046,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2273,(R Z7011 u118 118),Z2273,Z2273⟩,Z3319⟩,⟨⟨(R Z904 u20 20),(R (R Z4967 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1812 u103 103),Z6288,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R Z7378 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R Z1196 u88 88),Z5182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1980,(R (R Z6628 u64 64) u128 128),Z1980,Z1980⟩,⟨Z2806,(R (R Z7767 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨Z1409,Z5602,Z1409,Z1409⟩,⟨Z2184,(R (R Z6817 u64 64) u128 128),Z2184,Z2184⟩,(R u60 Z3009 60)⟩,⟨⟨Z557,Z4608,Z557,Z557⟩,⟨(R u93 Z1583 93),Z6094,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2321 109),Z7092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨Z953,(R (R Z4985 u12 12) u76 76),Z953,Z953⟩,⟨Z1829,Z6420,Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R Z7517 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4061 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5288 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2036,(R Z6674 u118 118),Z2036,Z2036⟩,⟨Z2840,(R (R Z7795 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z383 72),Z4212,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5732,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2214 u47 47),Z6856,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z4913 u12 12) u76 76) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z7209,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3451⟩,⟨⟨(R u84 Z1024 84),(R (R Z5005 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1849,Z6512,Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R Z7552 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1091,Z1091⟩,⟨Z1871,Z6560,Z1871,Z1871⟩,⟨(R u84 Z2667 84),(R (R Z7704 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4083 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨(R u72 Z2076 72),Z6735,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2902 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4388,Z466,Z466⟩,⟨(R u29 Z1503 29),Z5994,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2242,Z6950,Z2242,Z2242⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u80 Z819 80),(R (R Z4953 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1761,Z6238,Z1761,Z1761⟩,⟨(R u49 Z2497 49),Z7323,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R Z1948 u46 46),Z6596,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2751 62),Z7744,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4100 u12 12) u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1380,(R Z5543 u103 103),Z1380,Z1380⟩,⟨Z2150,(R (R Z6778 u64 64) u128 128),Z2150,Z2150⟩,Z2992⟩,⟨⟨(R Z511 u76 76),Z4552,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7022 u118 118),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3325⟩,⟨⟨Z908,(R (R (R Z4971 u12 12) u76 76) u103 103),Z908,Z908⟩,⟨(R Z1817 u103 103),Z6366,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7389 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z5222,Z1200,Z1200⟩,⟨Z1987,Z6644,Z1987,Z1987⟩,⟨Z2817,(R Z7771 u118 118),Z2817,Z2817⟩⟩,⟨⟨Z320,Z4136,Z320,Z320⟩,⟨Z1413,Z5633,Z1413,Z1413⟩,⟨Z2188,Z6840,Z2188,Z2188⟩,Z3041⟩,⟨⟨(R Z561 u76 76),(R Z4636 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2325 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩,⟨⟨(R Z960 u20 20),(R (R Z4991 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(R Z6430 u118 118),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7526 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4066 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2044,Z2044⟩,⟨Z2846,(R (R Z7802 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4314,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1487 93),Z5779,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2223,Z6860,Z2223,Z2223⟩,(R u60 Z3066 60)⟩,⟨⟨(R u80 Z710 80),(R (R Z4917 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨(R Z2433 u103 103),(R (R Z7256 u64 64) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3458⟩,⟨⟨(R u84 Z1031 84),(R (R Z5011 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z6524,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5016 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1858,Z6538,Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4072 u12 12) u76 76),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1317,(R Z5435 u103 103),Z1317,Z1317⟩,⟨(R Z2055 u8 8),(R (R Z6700 u64 64) u128 128),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u24 Z2856 24),Z7813,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R u93 Z1492 93),(R Z5818 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2231,(R Z6869 u118 118),Z2231,Z2231⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4925 u12 12) u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1737,Z6184,Z1737,Z1737⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z7273 u118 118),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),(R (R Z5038 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z6570,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5483 u103 103),Z1356,Z1356⟩,⟨(R u45 Z2096 45),Z6751,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2942⟩,⟨⟨Z491,Z4432,Z491,Z491⟩,⟨(R u29 Z1508 29),(R Z6012 u118 118),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2250 60),(R Z6987 u118 118),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z6260,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z7354,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),Z5111,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1968,(R Z6610 u118 118),Z1968,Z1968⟩,⟨Z2795,(R Z7749 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4105 u12 12) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1394,(R Z5561 u103 103),Z1394,Z1394⟩,⟨(R Z2159 u46 46),Z6803,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2997 u126 126)⟩,⟨⟨Z530,Z4576,Z530,Z530⟩,⟨(R u29 Z1566 29),Z6074,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨(R u84 Z924 84),(R (R Z4978 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,(R (R Z6398 u64 64) u128 128),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z7492,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4050 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5248,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R Z2001 u47 47),(R Z6654 u118 118),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2831,(R Z7777 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z328 72),(R Z4160 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1440,Z5701,Z1440,Z1440⟩,⟨Z2199,(R (R Z6847 u64 64) u128 128),Z2199,Z2199⟩,(R Z3047 u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4906 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1644 80),Z6130,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2359 109),(R Z7153 u118 118),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3412⟩,⟨⟨(R u84 Z972 84),(R (R Z4996 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1838,Z6444,Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z7536,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R (R Z5022 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1864,Z6546,Z1864,Z1864⟩,⟨Z2628,(R (R Z7617 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4076 u12 12) u76 76),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1327,Z5445,Z1327,Z1327⟩,⟨(R u72 Z2069 72),(R (R Z6709 u64 64) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z7818 u118 118),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4344,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1496 93),(R Z5834 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2235,Z6878,Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z776,(R (R (R Z4929 u12 12) u76 76) u103 103),Z776,Z776⟩,⟨Z1752,Z6210,Z1752,Z1752⟩,⟨(R u80 Z2470 80),(R (R (R Z7286 u64 64) u118 118) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5046 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1934,Z6580,Z1934,Z1934⟩,⟨(R u62 Z2742 62),Z7734,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z256,(R (R Z4093 u12 12) u76 76),Z256,Z256⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6760,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 Z2953 62)⟩,⟨⟨Z503,Z4512,Z503,Z503⟩,⟨(R u93 Z1528 93),Z6030,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2259 60),(R Z7004 u118 118),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4962 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1791,(R Z6276 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2513 113),Z7370,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,Z5152,Z1190,Z1190⟩,⟨(R Z1974 u118 118),Z6620,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2802,(R Z7760 u118 118),Z2802,Z2802⟩⟩,⟨⟨Z293,(R (R Z4118 u12 12) u76 76),Z293,Z293⟩,⟨Z1406,Z5583,Z1406,Z1406⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,(R u60 Z3004 60)⟩,⟨⟨Z551,(R Z4592 u103 103),Z551,Z551⟩,⟨(R u93 Z1580 93),Z6086,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2318 109),Z7086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨Z929,(R (R Z4982 u12 12) u76 76),Z929,Z929⟩,⟨Z1826,Z6412,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z7513,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4054 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5261,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,Z6668,Z2032,Z2032⟩,⟨(R Z2837 u103 103),(R Z7788 u118 118),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4199,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5726 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2210 u47 47),(R Z6851 u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4910 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2381 u126 126),(R (R Z7172 u64 64) u128 128),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3422⟩,⟨⟨(R u84 Z1018 84),(R (R Z5002 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1846,Z6500,Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z7546,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,Z6554,Z1868,Z1868⟩,⟨(R u84 Z2661 84),(R Z7692 u118 118),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z4080 u12 12) u76 76),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2073,(R Z6726 u118 118),Z2073,Z2073⟩,⟨Z2893,(R (R Z7829 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4381,Z455,Z455⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨Z2239,(R (R Z6900 u64 64) u128 128),Z2239,Z2239⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4933 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1757,Z6224,Z1757,Z1757⟩,⟨(R Z2482 u128 128),Z7313,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z5064,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1943,Z6588,Z1943,Z1943⟩,⟨(R u62 Z2748 62),Z7741,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4097 u12 12) u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨Z2136,Z6771,Z2136,Z2136⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z507 u76 76),Z4528,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1534 93),Z6050,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2279,(R (R Z7015 u64 64) u128 128),Z2279,Z2279⟩,Z3320⟩,⟨⟨(R Z905 u20 20),(R (R Z4968 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z6292 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5211,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1981,Z6632,Z1981,Z1981⟩,⟨Z2807,(R (R Z7768 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z315,Z4124,Z315,Z315⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨Z2185,(R Z6834 u118 118),Z2185,Z2185⟩,Z3018⟩,⟨⟨Z558,(R Z4624 u103 103),Z558,Z558⟩,⟨(R u93 Z1590 93),Z6096,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z7093,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨(R Z957 u20 20),(R (R Z4986 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,Z6424,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4062 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5309,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2038,(R Z6676 u118 118),Z2038,Z2038⟩,⟨Z2841,(R (R Z7796 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4215,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1484 93),Z5746,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4914 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),(R Z7210 u118 118),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3452⟩,⟨⟨(R u84 Z1025 84),(R (R Z5006 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1850,(R Z6516 u118 118),Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z7554,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z6562,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2670 84),(R Z7707 u118 118),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4084 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1350,Z5476,Z1350,Z1350⟩,⟨(R Z2077 u103 103),Z6741,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u49 Z2907 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z476,Z4400,Z476,Z476⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5996,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2243,Z6952,Z2243,Z2243⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4954 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1762,Z6244,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z7324,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1151 24),Z5093,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1951,(R (R Z6598 u64 64) u128 128),Z1951,Z1951⟩,⟨(R u62 Z2754 62),Z7745,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z282,(R (R Z4101 u12 12) u76 76),Z282,Z282⟩,⟨Z1381,Z5547,Z1381,Z1381⟩,⟨Z2151,Z6793,Z2151,Z2151⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z512,Z4555,Z512,Z512⟩,⟨(R u29 Z1556 29),Z6066,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7026 u64 64) u128 128),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3328⟩,⟨⟨(R u84 Z920 84),(R (R Z4972 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,Z6368,Z1818,Z1818⟩,⟨Z2522,(R (R (R Z7391 u64 64) u118 118) u128 128),Z2522,Z2522⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),Z5225,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1993,Z6648,Z1993,Z1993⟩,⟨Z2818,Z7772,Z2818,Z2818⟩⟩,⟨⟨(R Z321 u8 8),Z4148,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1414,Z5658,Z1414,Z1414⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,Z3042⟩,⟨⟨(R Z562 u76 76),Z4656,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),Z6114,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2326 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3378⟩,⟨⟨(R u84 Z967 84),(R (R Z4992 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R Z6432 u118 118),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨Z139,(R (R Z4067 u12 12) u76 76),Z139,Z139⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z2047,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2047,Z2047⟩,⟨(R u24 Z2847 24),(R Z7803 u118 118),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z392 72),Z4316,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1488 93),Z5782,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2224,(R (R Z6862 u64 64) u128 128),Z2224,Z2224⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z712 80),(R (R Z4920 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1733,Z6164,Z1733,Z1733⟩,⟨Z2435,Z7257,Z2435,Z2435⟩,Z3460⟩,⟨⟨(R u84 Z1035 84),(R (R Z5012 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,Z6528,Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5017 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1859,Z6540,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7607 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4073 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1321,Z5437,Z1321,Z1321⟩,⟨(R Z2056 u8 8),Z6704,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u24 Z2859 24),(R (R Z7814 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R Z5819 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2232,(R (R Z6873 u64 64) u128 128),Z2232,Z2232⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z750 u47 47),(R (R Z4926 u12 12) u76 76),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1749,Z6194,Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z7275,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),(R (R Z5041 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1920 u103 103),Z6572,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,(R (R (R Z4090 u12 12) u76 76) u103 103),Z244,Z244⟩,⟨Z1357,(R Z5487 u103 103),Z1357,Z1357⟩,⟨Z2107,Z6755,Z2107,Z2107⟩,Z2946⟩,⟨⟨Z492,Z4448,Z492,Z492⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6014,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2253,(R (R Z6991 u64 64) u128 128),Z2253,Z2253⟩,(R Z3259 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4959 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1783,Z6264,Z1783,Z1783⟩,⟨(R u113 Z2510 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z5121,Z1164,Z1164⟩,⟨(R Z1971 u118 118),(R Z6612 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2796,(R (R Z7753 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4107 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1395,Z5567,Z1395,Z1395⟩,⟨Z2164,(R (R Z6805 u64 64) u128 128),Z2164,Z2164⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z531,Z4586,Z531,Z531⟩,⟨(R u29 Z1567 29),Z6076,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),Z7082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩,⟨⟨(R u84 Z925 84),(R (R Z4979 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1823,(R (R Z6400 u64 64) u128 128),Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z7494,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4051 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5250 u103 103),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2003 u47 47),(R Z6656 u118 118),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2834 u103 103),(R (R Z7781 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4176,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u84 Z1441 84),Z5711,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2203,Z6848,Z2203,Z2203⟩,(R Z3048 u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4907 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6132,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2360 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3413⟩,⟨⟨Z979,(R (R Z4997 u12 12) u76 76),Z979,Z979⟩,⟨Z1839,(R (R Z6448 u64 64) u128 128),Z1839,Z1839⟩,⟨(R u49 Z2578 49),Z7537,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1865,Z6548,Z1865,Z1865⟩,⟨(R u60 Z2645 60),(R Z7618 u118 118),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4077 u12 12) u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1329,(R Z5456 u103 103),Z1329,Z1329⟩,⟨Z2070,(R (R Z6710 u64 64) u128 128),Z2070,Z2070⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R Z7822 u64 64) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5856,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2236,(R (R Z6880 u64 64) u128 128),Z2236,Z2236⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4930 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1753,(R Z6214 u118 118),Z1753,Z1753⟩,⟨(R u80 Z2474 80),(R (R Z7291 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,(R Z6582 u118 118),Z1936,Z1936⟩,⟨(R u62 Z2743 62),(R Z7736 u118 118),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z264,(R (R Z4094 u12 12) u76 76),Z264,Z264⟩,⟨Z1363,Z5526,Z1363,Z1363⟩,⟨(R u109 Z2121 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z504,Z4516,Z504,Z504⟩,⟨(R u93 Z1529 93),Z6034,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2269,(R (R Z7008 u64 64) u128 128),Z2269,Z2269⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4965 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z6280,Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z7372 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5166 u103 103),Z1193,Z1193⟩,⟨(R Z1975 u118 118),Z6624,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2804,(R (R (R Z7762 u64 64) u118 118) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z298,(R (R Z4119 u12 12) u76 76),Z298,Z298⟩,⟨Z1407,Z5591,Z1407,Z1407⟩,⟨Z2178,(R Z6813 u118 118),Z2178,Z2178⟩,(R u60 Z3005 60)⟩,⟨⟨Z555,Z4596,Z555,Z555⟩,⟨(R u93 Z1581 93),Z6088,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2319 109),Z7088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3353⟩,⟨⟨Z934,(R (R (R Z4983 u12 12) u76 76) u103 103),Z934,Z934⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z7515,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4055 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1278,Z5262,Z1278,Z1278⟩,⟨Z2033,(R (R Z6670 u64 64) u128 128),Z2033,Z2033⟩,⟨(R Z2838 u103 103),(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z4204,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1473 29),(R Z5727 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2211 u47 47),Z6853,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4911 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z7187 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3424⟩,⟨⟨(R u84 Z1019 84),(R (R Z5003 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6504,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z7547 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,Z6556,Z1869,Z1869⟩,⟨(R u84 Z2664 84),(R (R Z7696 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z194,(R (R Z4081 u12 12) u76 76),Z194,Z194⟩,⟨Z1344,Z5468,Z1344,Z1344⟩,⟨(R u72 Z2074 72),(R (R Z6730 u64 64) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨(R u29 Z1501 29),Z5976,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2240,(R (R Z6931 u64 64) u128 128),Z2240,Z2240⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4936 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1759,Z6228,Z1759,Z1759⟩,⟨(R u49 Z2490 49),Z7314,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1146 u118 118),(R Z5065 u103 103),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1945 u46 46),Z6590,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2749 62),Z7742,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4098 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨Z2145,Z6772,Z2145,Z2145⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z508 u76 76),Z4532,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7017 u118 118),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3321⟩,⟨⟨(R Z906 u20 20),(R (R Z4969 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1814 u103 103),Z6350,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R Z7383 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z5216,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1983,(R Z6636 u118 118),Z1983,Z1983⟩,⟨Z2810,Z7769,Z2810,Z2810⟩⟩,⟨⟨Z317,Z4130,Z317,Z317⟩,⟨Z1411,Z5613,Z1411,Z1411⟩,⟨Z2186,(R (R Z6838 u64 64) u128 128),Z2186,Z2186⟩,Z3037⟩,⟨⟨(R Z559 u76 76),(R Z4625 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2323 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩,⟨⟨(R Z958 u20 20),(R (R Z4987 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z7522,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4064 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,(R Z6678 u118 118),Z2041,Z2041⟩,⟨Z2843,Z7797,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z386 72),Z4216,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1485 93),Z5757,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2218,(R Z6858 u118 118),Z2218,Z2218⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z696 u46 46),(R (R Z4915 u12 12) u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6150 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),(R Z7243 u118 118),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455⟩,⟨⟨(R u84 Z1029 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,Z6518,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1096 24),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1885 45),Z6564,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u84 Z2673 84),(R (R Z7711 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4085 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5477,Z1353,Z1353⟩,⟨Z2083,(R Z6743 u118 118),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,Z4407,Z477,Z477⟩,⟨(R u29 Z1505 29),Z5998,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2245 60),Z6953,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4955 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1763,Z6252,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1152 24),Z5096,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1954,(R (R Z6600 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2757,Z7746,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4102 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1383,Z5550,Z1383,Z1383⟩,⟨Z2152,Z6797,Z2152,Z2152⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z524,Z4556,Z524,Z524⟩,⟨(R u29 Z1557 29),Z6068,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2306 45),(R Z7028 u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3331⟩,⟨⟨(R u84 Z921 84),(R (R Z4973 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,Z6378,Z1819,Z1819⟩,⟨(R u49 Z2523 49),(R (R Z7396 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1205 24),Z5230,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1996,(R (R Z6649 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2820,Z7773,Z2820,Z2820⟩⟩,⟨⟨(R Z323 u8 8),Z4152,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u60 Z1417 60),Z5666,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2192,Z6842,Z2192,Z2192⟩,Z3043⟩,⟨⟨(R Z563 u76 76),Z4660,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),Z6118,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2328 109),Z7139,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3382⟩,⟨⟨(R u84 Z968 84),(R (R Z4993 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,⟨(R Z2574 u118 118),Z7532,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4068 u12 12) u76 76),Z141,Z141⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨(R Z2052 u8 8),Z6692,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u24 Z2850 24),(R (R Z7807 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4318,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5791 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2225,Z6863,Z2225,Z2225⟩,(R u60 Z3068 60)⟩,⟨⟨Z722,(R (R Z4922 u12 12) u76 76),Z722,Z722⟩,⟨Z1734,(R (R Z6166 u64 64) u128 128),Z1734,Z1734⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z7264 u64 64) u128 128),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3462⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z5013 u12 12) u76 76) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1855,(R (R Z6532 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u113 Z2612 113),Z7589,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,(R (R Z5020 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1860,Z6542,Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4074 u12 12) u76 76),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨Z2067,(R (R Z6706 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2872,(R (R Z7816 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),(R Z4338 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1494 93),(R Z5824 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2233,(R Z6875 u118 118),Z2233,Z2233⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z4927 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1750,Z6196,Z1750,Z1750⟩,⟨Z2466,(R Z7278 u118 118),Z2466,Z2466⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u24 Z1109 24),(R (R Z5042 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1924,Z6576,Z1924,Z1924⟩,⟨(R Z2731 u118 118),(R (R Z7732 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z247,(R (R (R Z4091 u12 12) u76 76) u103 103),Z247,Z247⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6756,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z495,Z4468,Z495,Z495⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6026 u64 64) u128 128),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u60 Z2254 60),(R (R Z7000 u64 64) u128 128),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4960 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,Z6268,Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z7363,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R Z5140 u103 103),Z1167,Z1167⟩,⟨Z1972,Z6614,Z1972,Z1972⟩,⟨Z2797,(R Z7754 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z291,(R (R Z4108 u12 12) u76 76),Z291,Z291⟩,⟨Z1396,Z5568,Z1396,Z1396⟩,⟨Z2173,Z6809,Z2173,Z2173⟩,Z2999⟩,⟨⟨(R Z536 u12 12),Z4588,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),Z6078,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2316 109),Z7084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3341⟩,⟨⟨Z926,(R (R Z4980 u12 12) u76 76),Z926,Z926⟩,⟨Z1824,Z6408,Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z7495,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4052 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5253,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,⟨Z2835,(R Z7782 u118 118),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z331 72),Z4194,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 Z1444 84),Z5712,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2205,Z6849,Z2205,Z2205⟩,(R Z3049 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4908 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨(R u109 Z2362 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3417⟩,⟨⟨Z988,(R (R Z4998 u12 12) u76 76),Z988,Z988⟩,⟨Z1841,Z6494,Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,(R Z6550 u118 118),Z1866,Z1866⟩,⟨(R Z2651 u20 20),(R (R Z7622 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z4078 u12 12) u76 76),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1330,Z5458,Z1330,Z1330⟩,⟨(R u72 Z2071 72),(R (R Z6712 u64 64) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7824 u118 118),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z5954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2237,(R (R Z6882 u64 64) u128 128),Z2237,Z2237⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u80 Z806 80),(R (R Z4931 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨(R u80 Z2476 80),Z7307,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z5050 u12 12) u76 76),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1937,(R Z6584 u118 118),Z1937,Z1937⟩,⟨(R u62 Z2745 62),Z7738,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z265,(R (R Z4095 u12 12) u76 76),Z265,Z265⟩,⟨Z1364,Z5527,Z1364,Z1364⟩,⟨(R u109 Z2122 109),Z6766,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z505,Z4520,Z505,Z505⟩,⟨(R u93 Z1531 93),Z6038,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2270,Z7009,Z2270,Z2270⟩,Z3318⟩,⟨⟨Z883,(R (R Z4966 u12 12) u76 76),Z883,Z883⟩,⟨Z1800,Z6284,Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨(R Z1195 u88 88),(R Z5171 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u118 118),(R (R Z6626 u64 64) u128 128),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2805,(R (R Z7765 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z300,(R (R Z4120 u12 12) u76 76),Z300,Z300⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨Z2183,Z6815,Z2183,Z2183⟩,(R u60 Z3006 60)⟩,⟨⟨Z556,Z4604,Z556,Z556⟩,⟨(R u93 Z1582 93),Z6090,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3355⟩,⟨⟨Z936,(R (R Z4984 u12 12) u76 76),Z936,Z936⟩,⟨Z1828,Z6418,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z7516,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4056 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5284,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R (R Z6672 u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2839 u103 103),(R (R Z7793 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4206,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1475 29),(R Z5731 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2212 u47 47),(R (R Z6855 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u60 Z3055 60)⟩,⟨⟨Z671,(R (R Z4912 u12 12) u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z7206,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3427⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1848,Z6508,Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1870,Z6558,Z1870,Z1870⟩,⟨Z2666,(R Z7700 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4082 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5469,Z1347,Z1347⟩,⟨(R u72 Z2075 72),Z6734,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u49 Z2901 49),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z465,Z4384,Z465,Z465⟩,⟨(R u29 Z1502 29),Z5990,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z6948,Z2241,Z2241⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4952 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1760,(R (R Z6232 u64 64) u128 128),Z1760,Z1760⟩,⟨(R u49 Z2495 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5067,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1946 u46 46),Z6592,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2750,(R Z7743 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4099 u12 12) u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨Z2146,(R Z6774 u118 118),Z2146,Z2146⟩,Z2982⟩,⟨⟨(R Z509 u76 76),Z4540,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7021 u64 64) u128 128),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3323⟩,⟨⟨(R Z907 u20 20),(R (R Z4970 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5221,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1984,Z6640,Z1984,Z1984⟩,⟨Z2815,Z7770,Z2815,Z2815⟩⟩,⟨⟨Z318,Z4132,Z318,Z318⟩,⟨Z1412,(R Z5631 u103 103),Z1412,Z1412⟩,⟨Z2187,Z6839,Z2187,Z2187⟩,Z3038⟩,⟨⟨(R Z560 u76 76),(R Z4628 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2324 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩,⟨⟨(R Z959 u20 20),(R (R Z4990 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,Z6428,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7525,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4065 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,(R Z6680 u118 118),Z2042,Z2042⟩,⟨(R u24 Z2844 24),(R Z7798 u118 118),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4219,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5762 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2220,Z6859,Z2220,Z2220⟩,(R u60 Z3062 60)⟩,⟨⟨(R u80 Z708 80),(R (R Z4916 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z7249,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩,⟨⟨(R u84 Z1030 84),(R (R Z5008 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,Z6520,Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R Z7558 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1098 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1886 45),(R (R Z6566 u64 64) u128 128),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2675 u124 124),(R (R Z7717 u64 64) u128 128),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4087 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z5481 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6745,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4408,Z478,Z478⟩,⟨(R u29 Z1506 29),Z6004,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2247,Z6956,Z2247,Z2247⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4956 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z7351,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),Z5102,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1957,Z6606,Z1957,Z1957⟩,⟨Z2787,(R (R Z7747 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4103 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1384,Z5558,Z1384,Z1384⟩,⟨Z2156,(R Z6801 u118 118),Z2156,Z2156⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z525,(R Z4560 u103 103),Z525,Z525⟩,⟨(R u29 Z1564 29),Z6070,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z7039,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3333⟩,⟨⟨(R u84 Z922 84),(R (R Z4974 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R Z6382 u118 118),Z1820,Z1820⟩,⟨(R u49 Z2524 49),(R (R Z7397 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1210 24),(R Z5239 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1998 u47 47),(R (R Z6650 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2822,(R (R Z7775 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z324 u8 8),Z4156,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u60 Z1420 60),Z5671,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,(R Z6843 u118 118),Z2197,Z2197⟩,Z3044⟩,⟨⟨Z564,Z4692,Z564,Z564⟩,⟨Z1606,Z6120,Z1606,Z1606⟩,⟨(R u109 Z2356 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3384⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,⟨Z2575,Z7533,Z2575,Z2575⟩,Z3652⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4069 u12 12) u76 76),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1310,Z5433,Z1310,Z1310⟩,⟨(R Z2053 u8 8),Z6696,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2852,(R Z7809 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4319,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1490 93),Z5807,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2229,(R Z6864 u118 118),Z2229,Z2229⟩,(R u60 Z3072 60)⟩,⟨⟨Z724,(R (R Z4923 u12 12) u76 76),Z724,Z724⟩,⟨Z1735,(R (R Z6168 u64 64) u128 128),Z1735,Z1735⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z7267 u118 118),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3463⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5014 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1856,Z6534,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29232 ok29232)
