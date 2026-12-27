import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 1062957271447371844) (lf 90117)) (node (lf 6509764625) (lf 1080981565829988419) (lf 6509764625) (lf 6509764625)) (node (lf 12685058221) (lf 864791189650931766) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 8560117989505461846028) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1677860873) (lf 3227973) (lf 1677860873) (lf 1677860873)) (node (lf 15772000427) (lf 1080943082922901520) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 85221546786828) (lf 44535120453641) (lf 44535120453641)) (node (lf 925801) (lf 738672805482364950) (lf 925801) (lf 925801))) (node (node (lf 11745222791) (lf 3506545) (lf 11745222791) (lf 11745222791)) (node (lf 7583703057) (lf 8264961085922410414108) (lf 7583703057) (lf 7583703057)) (node (lf 53331750395921) (lf 1044936279022436408) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 7969885242734605287460) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256777027746147745798) (lf 13690830915) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 7305658325498614562824) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 140750642249776) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1335435) (lf 3244321) (lf 1098987168514834502) (lf 1335435)) (node (lf 99517413499013) (lf 6715317483540607893520) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7896125303430559924288) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 6789140487533087719438) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 112160387203096) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 738675560972320788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1071986469458493610) (lf 8560172038198548529174) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579221) (lf 1080949679992766492) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 127553751547984) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 9076770951952484466724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910037) (lf 783720904101576748) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 16107044948) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 882780299124572168) (lf 761883) (lf 761883)) (node (lf 140753864720572) (lf 1099005860212703280) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 1108013059601662032) (lf 11074084997)) (node (lf 1035923583015338118) (lf 117657408552976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 963882476215369804) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1062927584633421838) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 8265006119719660945432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 90170355744804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 747687701318516772) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1080943082922860560) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 5239505895649074839560) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 7231952430489609371686) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462601) (lf 100066497560630) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040857240) (lf 9371765739143089799212) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 1062924286098538504) (lf 1728715) (lf 1728715)) (node (lf 1148553160883421374) (lf 9002893914660080746552) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 9076870070726705397868) (lf 4764852231)) (node (lf 3825508361) (lf 8855220860888101011472) (lf 3825508361) (lf 3825508361)) (node (lf 125357547602052) (lf 85221278351368) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798663) (lf 9076626827968315326484) (lf 7986798663) (lf 7986798663))) (node (node (lf 7526974222789667537028) (lf 3359083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 112160655638556) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040681671) (lf 1044926383417786406) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735783) (lf 1044925280483147812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 675614716265152520) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 9076843010646034153510) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 10939433032) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 8855301942174068244526) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 639588118269378572) (lf 1810589) (lf 1810589)) (node (lf 3260675) (lf 1153040264211398712) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 8560262135479863541828) (lf 286739)) (node (lf 1297089471120080912) (lf 83572547584016) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1548461) (lf 9371810780636921724982) (lf 1548461) (lf 1548461)) (node (lf 1153045214564942040) (lf 882782498147827724) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 963849490866536464) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 85221547048972) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033582820) (lf 738672807629848598) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 864776895999770652) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 972885277557686299) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 9076689887159191650340) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118207768879251) (lf 14362632278) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 688200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 828737101985349640) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338862694456) (lf 140750776483888) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1153040265150922822) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 702640712344371216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581121) (lf 1080969471202066496) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 7969732108252646506510) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 131951596797976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679563) (lf 882790749048438804) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 8707754997987748134934) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864357) (lf 9371909845535072895004) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 135250333057104) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541480) (lf 9076843009546522525732) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910025) (lf 918828892922937388) (lf 1677910025) (lf 1677910025)) (node (lf 466997) (lf 139652339056726) (lf 466997) (lf 466997)) (node (lf 778267) (lf 9002893888271801679880) (lf 778267) (lf 778267)) (node (lf 14093884496544902529118) (lf 1108015258624950320) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 140753326932048) (lf 13221601413)) (node (lf 3825524773) (lf 6420241635954756255760) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 1080981565829988436) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6051207677487115059220) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 3359067) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 1080947480969412632) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 891802896575283236) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 747687703466000420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 918817891968114712) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 11677532206) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 639585919246123016) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 9076626837863919976486) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280490633) (lf 105564055699520) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 1008900880974020652) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 140746615816200) (lf 1810525) (lf 1810525)) (node (lf 141304358904033) (lf 8560181064089500958776) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 9597689991) (lf 9597689991)) (node (lf 7046897713) (lf 8855247882485865283600) (lf 7046897713) (lf 7046897713)) (node (lf 12027736542807803314182) (lf 85221278613512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1153029266679037972) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582788) (lf 3342701) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 131951865233436) (lf 7583703087) (lf 7583703087)) (node (lf 16040648847) (lf 101165472088112) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 140748494602276) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626117) (lf 13087653934) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 6125057697579801018376) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365750) (lf 882806686598234160) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 846763051944411276) (lf 131952334995528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 8855446057362144362542) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 738667307924226060) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9076843020541638803512) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 8781695121958818873412) (lf 1204357)) (node (lf 417827) (lf 7526956208386795044880) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 8265105215404137693238) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1044912086343876620) (lf 843877) (lf 843877))) (node (node (lf 684626317392527492) (lf 3293511) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538393350157) (lf 6346382606463792283672) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933166948361) (lf 1098963530625744908) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108036324) (lf 7305658333195195957270) (lf 16108036324) (lf 16108036324))) (node (node (lf 26939175854089) (lf 3449251) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170899) (lf 918820090991411228) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 1071964473856475204) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 1062939679261327396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 17046683720) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 972852292208689160) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007731) (lf 130849266335792) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 9003074066341757288518) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 94567664025616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8855446067257749012544) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 9076536752677232869390) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763625100) (lf 6715425574329711493144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 1071941933398343700) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 140747555340310) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724123619464) (lf 13087408144) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 100067101294636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 140751984877656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 1153056755543883812) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 819750800632234030) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 7527055302971760164908) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 7969885227341442498568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 140753461166128) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 1153049062452035672) (lf 7231862348606289805445)) (node (lf 3288653833) (lf 7527046280379342618640) (lf 3288653833) (lf 3288653833)) (node (lf 46734412161093) (lf 9372026971011221946454) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 7231862348601457147924) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 1008889885857841176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 1062939682415673380) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 9002758795676143108132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 7231790284410349322248) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 9076689888258703278118) (lf 8523800663) (lf 8523800663))) (node (node (lf 972861642219094152) (lf 1008911880586788928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516123) (lf 8855355984270085161004) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 8707908112678497615880) (lf 6241820749) (lf 6241820749)) (node (lf 17248952513) (lf 1153030368606601272) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786177097736) (lf 7527136352371890192400) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14430036103) (lf 1071941932593037320) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1153030366190682132) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 3260783) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477613) (lf 8264916049926136627228) (lf 4362477613) (lf 4362477613)) (node (lf 130855441318030) (lf 118757658394672) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718439) (lf 7969822192339821985828) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 12885426211) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669491) (lf 117659958689846) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913385) (lf 1062950674377408560) (lf 7986913385) (lf 7986913385))) (node (node (lf 8117414155484147122316) (lf 1080976068271767619) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 7969732107153134878732) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 9076861041537218084932) (lf 1204359)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 963875879145504832) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 6051198666989325418510) (lf 1925349) (lf 1925349))) (node (node (lf 83572548509828) (lf 3457353) (lf 83572548509828) (lf 83572548509828)) (node (lf 90673421238059478307651620) (lf 98966247473176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 882790748645785614) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 7231952421693516349462) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 8265060165114212745244) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 972886377069330459) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 140748494864420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 16107724912) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543159) (lf 131955086458956) (lf 4362543159) (lf 4362543159)) (node (lf 15034163352) (lf 7305739390291907379208) (lf 15034163352) (lf 15034163352)) (node (lf 17248985277) (lf 1108004263508508720) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 4630683653) (lf 3506473) (lf 140751984590928) (lf 4630683653)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922748) (lf 1008923970718318664) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 882783597659455502) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026184060943) (lf 7084369463003828371480) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 891797948437413910) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 1153049058022850582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731932296) (lf 918813493921603600) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740181) (lf 11543412780) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1071986464089030764) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 972868784883105830) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893705) (lf 1008905279020490804) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719513) (lf 810742496564248620) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 9076689871766028861448) (lf 1810587) (lf 1810587)) (node (lf 1153061708850118878) (lf 882806687403638840) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 9076861061328427384936) (lf 2617319431)) (node (lf 7046750217) (lf 8855211853688846254096) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115943859833552900) (lf 698139315229851656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 98966515908636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 828753601303609382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541573166) (lf 882795691481890852) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 83418980732527781374738436) (lf 107212853379100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 8707529810309797806088) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 8560262118987189125158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 237595) (lf 1144019866924638272) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 8855446056262632734764) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 9076861008551869251592) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 1098979471933440056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 918813493921644560) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8707908119275567382548) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 3408241) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446957) (lf 810733700471226396) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 135250333057072) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 882795692287361060) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830433718291) (lf 589859) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669479) (lf 12885491776) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 9076536749378697986056) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 107757508788272) (lf 7986815033) (lf 7986815033))) (node (node (lf 4362313745) (lf 117660831105108) (lf 4362313745) (lf 4362313745)) (node (lf 12953559221) (lf 1008905279020630068) (lf 12953559221) (lf 12953559221)) (node (lf 6510338137) (lf 76971183046668) (lf 6510338137) (lf 6510338137)) (node (lf 3195149) (lf 9076689904751377694788) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3260687) (lf 1098986069003206724) (lf 90119)) (node (lf 6510092313) (lf 1144037459110920259) (lf 6510092313) (lf 6510092313)) (node (lf 12685058205) (lf 7896071254737473241142) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 8707691942095406694412) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 918813494458548240) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 828747552983023628) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 6789140491931134230550) (lf 7584161865) (lf 7584161865))) (node (node (lf 783705509597364358) (lf 3539313) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62126769446929) (lf 9371765730346996776988) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 1062950677531951160) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 747672310303211528) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 108857020432432) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1597579) (lf 3277089) (lf 1107994367903793222) (lf 1597579)) (node (lf 125906229502117) (lf 7084252365015470014480) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 8265060184905422045248) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 7231862345302922264590) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 10201235480) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485861384) (lf 747682760227078164) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 1153029266813255702) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 1144000075715477532) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 129752774836304) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837160) (lf 1153040262869221412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13745439023113) (lf 878297596391964716) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 17046683732) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 7969876220142187741192) (lf 778323) (lf 778323)) (node (lf 140753327849660) (lf 1108013059601662000) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 140753058463824) (lf 13221568645)) (node (lf 1035927981061849222) (lf 123154966773776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 1008918473160163404) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 140747018469390) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 83568521445400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 90168208261156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 6789149506826970382372) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 98967723868206) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 630578717843881992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 7305739406784581795878) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280507017) (lf 105564055601216) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532897432) (lf 7896071249239915102252) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728667) (lf 1071931485487497224) (lf 1728667) (lf 1728667)) (node (lf 17249067249) (lf 9076680890955053170744) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 9076897092324469669996) (lf 2617434119)) (node (lf 7046897701) (lf 7527082309176361648144) (lf 7046897701) (lf 7046897701)) (node (lf 1026932878448541828) (lf 828747552714588168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046280383705464964) (lf 3178861) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 10469670940) (lf 62125695688749) (lf 62125695688749)) (node (lf 13624729743) (lf 1062940781927301158) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 1062939679261065252) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657349) (lf 13087637548) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 123157382692916) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 8559964864919107715080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 1153049059096592422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1946329101) (lf 13086916680) (lf 1946329101) (lf 1946329101)) (node (lf 1564827) (lf 8265060175009817395246) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 9076770969544670511172) (lf 77978150488493595035746308)) (node (lf 1297089473536000016) (lf 6346364587667236257808) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1548445) (lf 918834385179476022) (lf 1548445) (lf 1548445)) (node (lf 140752589668572) (lf 8560172032700990390284) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 84122371432583) (lf 3211591) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 1143993478645710864) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 1044920335097200652) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582820) (lf 7969732112650693017622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 26939175854093) (lf 3375481) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691405331) (lf 8265006121918684200988) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192721) (lf 972885282054144068) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1153030367264423972) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 14362001480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 882780298319101960) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693418338057388088) (lf 118753162035248) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8707908146763358076998) (lf 1089541)) (node (lf 1026919682631049378) (lf 8264843985735028801552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362543153) (lf 8265105220901695832128) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 8560027918612425900046) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 139648178307096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 85222083919892) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 1153030366324899862) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 44533509398537) (lf 3539327) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 9371954881531346681884) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 17181139024) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663525096) (lf 1153049058962374692) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3825410071) (lf 918828887084392492) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 131956428636256) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 9076680864566774104072) (lf 680011) (lf 680011)) (node (lf 14093884496544902529086) (lf 140753326932016) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 1108016358136594512) (lf 11074183301)) (node (lf 2617548809) (lf 6641602564839673528336) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 1144031961552699476) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8707538824106122330132) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 918817892505059352) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 90170356006948) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1080947480969371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 7969633025762309292040) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 8560172046994641551398) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007061) (lf 105558753960000) (lf 119309428007061) (lf 119309428007061)) (node (lf 499755) (lf 918828887621337132) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 8560262102494514708488) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 8707755016679445807160) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 7046832137) (lf 9371756716550672252944) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821732469624815622) (lf 972852292208517128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 891794095449096212) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 139648446742556) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040845455) (lf 107762541953072) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 7231952429390097743908) (lf 17114718443) (lf 17114718443))) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 12214403126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 738665108900970504) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280234678) (lf 101160438923312) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 990878240020267148) (lf 112155823800387) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855787295240175770) (lf 9371954891426951331886) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321431) (lf 7231862344203410636812) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1153049060304551992) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 9003056050843736145988) (lf 1335429)) (node (lf 1351843) (lf 684626313834856464) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 8855401025763917086774) (lf 8523358271) (lf 8523358271)) (node (lf 843811) (lf 140746884251660) (lf 843811) (lf 843811))) (node (node (lf 79174032212100) (lf 3342663) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416781) (lf 702645109585575960) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 140747891376140) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 891795194289455126) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 3473785) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 963856087936204828) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1107993270875504708) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 1071946878650286116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 13690896460) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687640) (lf 1044909887320358920) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007723) (lf 135247849717808) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3375401) (lf 9076861042636729712710) (lf 4630585349)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 9371954901322555981888) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 78070694674446) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1107970730417373204) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 9076770944255903072278) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724123619464) (lf 774698305241579536) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 1062977065811017832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 828753594659766310) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893641) (lf 864786796906020910) (lf 1677893641) (lf 1677893641)) (node (lf 466969) (lf 7895990184446622285868) (lf 466969) (lf 466969)) (node (lf 1827037) (lf 8560181037701221892104) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 1108019656671526960) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9076861052532334362712) (lf 1105927)) (node (lf 7046832167) (lf 774698306382430224) (lf 7046832167) (lf 7046832167)) (node (lf 97926090784102505085681668) (lf 9372026976508780085344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 7305649324896429572116) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 1143997876692221976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 1071946881670430756) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 9076545771971115532324) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 1153030367398641702) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850667668) (lf 1080969474624847936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 417835) (lf 1008900880974118956) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 8781695088973470040072) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 972878680488017976) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786848202760) (lf 864770298930003984) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1035945575395639430) (lf 1098963530357309448) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1044916484390387732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215997189231337478) (lf 3285391) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3288702993) (lf 7084333436405832597532) (lf 3288702993) (lf 3288702993)) (node (lf 130856783528078) (lf 127553751547952) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203773452463) (lf 8560118002699601379364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 738665111048454152) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 1107986671322202160) (lf 7986913369) (lf 7986913369))) (node (node (lf 1946361873) (lf 1080976073842098252) (lf 1946361873) (lf 1946361873)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8560027917512914272268) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 8560181070686570725444) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 972886377069412422) (lf 1335431)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 1008911876090298432) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 6051207674188580175886) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3490121) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 100065759117336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745161) (lf 1044920335231418382) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 7305739397988488773654) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 972886381565771846) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 8560262117887677497380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386017198214) (lf 17046986878) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543159) (lf 139651667968076) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 828737103596027912) (lf 778333) (lf 778333)) (node (lf 17248919741) (lf 140751984590896) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 1062977062656868432) (lf 4630814725)) (node (lf 127005875364007) (lf 9664266256) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 1080981565829988424) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 8560172033800502018062) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 1044920335768289302) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177933) (lf 9076861016248450646038) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 117659287601196) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 1108015258624950299) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 1044926379994775590) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 1080962874132160564) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 8264952087519248678956) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 1153030365385375752) (lf 1827027) (lf 1827027)) (node (lf 1153061708850118846) (lf 7969876246530466807864) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 1153051262549065832) (lf 4764803079)) (node (lf 3825606693) (lf 6715398548333900709904) (lf 3825606693) (lf 3825606693)) (node (lf 125358017388738) (lf 698140414741495816) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047274567) (lf 1044916484390125588) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 882796796832153638) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735787) (lf 891802890870849572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 1080953531236483100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 12080185396) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1153002877594271752) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 1153040263003439142) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 1144021520621748288) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1153051256106614792) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 1107986671322398776) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 79170474934288) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 698139315498287116) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 1153049057888632852) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731956871) (lf 3441009) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 7084369465202851627036) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 17181138992) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 7969876235535350530084) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 1335368) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 747672308155727880) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986683961) (lf 972885277557686320) (lf 7986683961) (lf 7986683961))) (node (node (lf 6509797393) (lf 123151745450051) (lf 6509797393) (lf 6509797393)) (node (lf 12953559213) (lf 9371954894725486215220) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1062926485121531916) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 1153030369411907652) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3326223) (lf 1107993268392165444) (lf 155659)) (node (lf 6510092305) (lf 1144046255204073539) (lf 6510092305) (lf 6510092305)) (node (lf 1548469) (lf 8265006136212335362102) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942040) (lf 9076626823570268815372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 4899086345) (lf 3293509) (lf 4899086345) (lf 4899086345)) (node (lf 15772016811) (lf 8265060158517142978576) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 882790748511567884) (lf 48933166964745) (lf 48933166964745)) (node (lf 860233) (lf 7231862349700968775702) (lf 860233) (lf 860233))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 864776895194464284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192777) (lf 891820488761327684) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 8707755005684329529380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044238822162438) (lf 1335380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 7969741112153366380552) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 1044943972181000240) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1335443) (lf 3260709) (lf 140750776565830) (lf 1335443)) (node (lf 125905692565637) (lf 702640711539064848) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 8855355995265201438784) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 7305649321597894688782) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 117657945423896) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 85222083657748) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 891795194960723990) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398541) (lf 3441023) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 130852286480464) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990184) (lf 8781695104366632828964) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 123159664394326) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 8560172030501967134728) (lf 778315) (lf 778315)) (node (lf 134156258083004) (lf 140753058463792) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 1071986461069115472) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 131951059927056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 1144026463994544204) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1153040261392826382) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3490135) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 963853888912949272) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 828752501791981604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 7231871364596804927524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 100067235512366) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 630578719991365640) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 828753596270444582) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119309428007063) (lf 107215269199936) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532881048) (lf 8265006130714777223212) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 1098953083654373384) (lf 1663131) (lf 1663131)) (node (lf 17249067233) (lf 1153029269094957112) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 1153056760375722092) (lf 4764917767)) (node (lf 7046733833) (lf 810727103401459728) (lf 7046733833) (lf 7046733833)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 882786896194338836) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980976582794) (lf 3195245) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 117658213859356) (lf 4362477615) (lf 4362477615)) (node (lf 16040681615) (lf 1071947981182058534) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 1098968476816900132) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339658901) (lf 11678277678) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 8707538817509052563464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 9076861025044543668262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663780156267462668) (lf 117660831105096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 1008901980485746734) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 6051207673089068548108) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 8781695115361749106744) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 1153040265016705092) (lf 1106053)) (node (lf 303139) (lf 6420151563962208682000) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 1153029266142167052) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 84122371432581) (lf 3227975) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 9371954874934276915216) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1062934733606715404) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249700) (lf 8560027923010472411158) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361898509) (lf 3408249) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717969971) (lf 8855301932278463594524) (lf 7717969971) (lf 7717969971)) (node (lf 12396716465226405969936) (lf 1044942876092203076) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722499121) (lf 972867685371740196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 15033172040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 891787497708060680) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693417238545760312) (lf 127550328799280) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 872488965) (lf 3260711) (lf 9076843028238220197958) (lf 872488965)) (node (lf 1026915284114751620) (lf 8855139796094808195088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806208975238779568176) (lf 8855401031261475225664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 8707601871202370748430) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3211601) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 7527046284777389129752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 1044920335634071572) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1044917583902015510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5436219409) (lf 10939924496) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1044953871208480856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 9076861023945032040484) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972893719) (lf 918841537910636588) (lf 5972893719) (lf 5972893719)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 1153029265873731592) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902398014) (lf 1099009158747635760) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 8707908156658962727000) (lf 13221666949)) (node (lf 7046750245) (lf 7084324422609508073488) (lf 7046750245) (lf 7046750245)) (node (lf 1728707) (lf 1144037459110920276) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 8855355973274968883224) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 972867689868099620) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 8560036937906308562980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 10469269532) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 11677630510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 8707502788712033533960) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 9076680881059448520742) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 107215269298240) (lf 119309428007049) (lf 119309428007049)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 8707836055084459556872) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 9002902921859335503928) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 7046897673) (lf 7084369458605781860368) (lf 7046897673) (lf 7046897673)) (node (lf 12027736550504384708614) (lf 1044920334828765192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 8560181044298291658772) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 3211631) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62126769446959) (lf 7527046286976412385308) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528134) (lf 108862053597232) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203773485231) (lf 7305739405685070168100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 702645114753925252) (lf 12215148598) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 6789140484234552836104) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 972878680487821360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873428) (lf 112163272949836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 7305649320498383061004) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 9076843027138708570180) (lf 1597573)) (node (lf 1368227) (lf 7895891089861657165840) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9371954895824997842998) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9076861010750892507148) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83572078723204) (lf 3408201) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403915789) (lf 94568200896536) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 738675560569667598) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 1044917583901753366) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 1144000075715379228) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 140750642962500) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 1098968476817162276) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819738705199775878) (lf 16107462768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813337) (lf 117661435084876) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564376728) (lf 140746615554056) (lf 14564376728) (lf 14564376728)) (node (lf 17248985325) (lf 17180524592) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1044953867785797712) (lf 1409392645)) (node (lf 3691372583) (lf 98965710602256) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151800) (lf 1080976068271767624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 972855590743572494) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 810731500642664472) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 85222217875478) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 1153040261929697302) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731948684) (lf 864770297789153296) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593222676) (lf 11543314476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1071984265065775208) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 882796790993518630) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 1080959579020197934) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 8264925065921484406828) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 8707754990291166740488) (lf 1810643) (lf 1810643)) (node (lf 141304358953151) (lf 140753998102576) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1153056759033544792) (lf 1006706695)) (node (lf 3825524745) (lf 7895981161854204739600) (lf 3825524745) (lf 3825524745)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 738671708118220820) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 94568469331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 140748495216676) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291503) (lf 1153012775078117412) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 783715955829489692) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 666607517010395144) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1044926379995037734) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 1080969471201927232) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94905178124558540946620442) (lf 8855401020266358947884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 9076842994153359736840) (lf 6241755165) (lf 6241755165)) (node (lf 141303419248833) (lf 1044936275599687736) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786848186376) (lf 8855301925681393827856) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 44535120453701) (lf 1107970729612066824) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1098959680724140052) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3342703) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703085) (lf 8264925057125391384604) (lf 7583703085) (lf 7583703085)) (node (lf 130856783495310) (lf 129752774836272) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040911023) (lf 9076626836764408348708) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423876) (lf 12885450816) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 7969732104954111623176) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 140749836845104) (lf 7986913337) (lf 7986913337))) (node (node (lf 4362313753) (lf 1144026463994478659) (lf 4362313753) (lf 4362313753)) (node (lf 4094074909) (lf 918833285130944564) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 828739301008605196) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 8707755023276515573828) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1044943972181082182) (lf 1597575)) (node (lf 3557138469) (lf 6420169578360718196752) (lf 3557138469) (lf 3557138469)) (node (lf 12953575599) (lf 1080969471201968192) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 6125057700878335901710) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3539273) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 105563317338136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877828) (lf 1062934733740933134) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 7305793441184017317910) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 963856087936303132) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1044943975603830854) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 8707836070477622345764) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870385950048390) (lf 17046683715) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655833) (lf 14362001492) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 8560117987306438590472) (lf 761939) (lf 761939)) (node (lf 140753864851676) (lf 1062977062656868400) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1071984262045827152) (lf 9463472261)) (node (lf 819750800901554310) (lf 112159850332176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906360) (lf 1080987063388209224) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564549) (lf 9076680867865308987406) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098442) (lf 3539285) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 61026049777679) (lf 9371765728147973521432) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177901) (lf 1153051257046138902) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 963849490866135056) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 1108015261108060268) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019665060905138) (lf 1107976775717486630) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715094462613) (lf 864791194952532022) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897460) (lf 7896026213243641315372) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 972852292208951304) (lf 1827019) (lf 1827019)) (node (lf 1153061708849987774) (lf 8560172056890246201400) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1153052362060709992) (lf 1543626759)) (node (lf 3288637449) (lf 7084333429808762830864) (lf 3288637449) (lf 3288637449)) (node (lf 112163408068740) (lf 738675560167014408) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986864231) (lf 1071938082557001748) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 3539297) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 105563585773596) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 91269867634726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 90165322580004) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 1144003926019784732) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 7231799291609604079624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 8707908129171172032550) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269907) (lf 112155286896675) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 1810637) (lf 6051171644292049518604) (lf 1810637) (lf 1810637)) (node (lf 3219847) (lf 140749837041720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 963849490866438160) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 738675560435449868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161893) (lf 9076861015148939018260) (lf 7584161893) (lf 7584161893))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 4362477585) (lf 819740899725983772) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 882806692436803640) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 8560172045895129923620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832446984199) (lf 589891) (lf 47832446984199) (lf 47832446984199)) (node (lf 135801968418983) (lf 12885590080) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 6789149491433807593480) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 1044942872669356080) (lf 7852597337) (lf 7852597337))) (node (node (lf 6510092317) (lf 131952334995540) (lf 6510092317) (lf 6510092317)) (node (lf 12953559197) (lf 864791188845625398) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 7231952416195958210572) (lf 6510288977) (lf 6510288977)) (node (lf 3162383) (lf 972885277557784644) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286731) (lf 3195157) (lf 140750642348100) (lf 286731)) (node (lf 1297071878934036496) (lf 5756068777307456864272) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 12684992669) (lf 8855301946572114755638) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 7305793435686459179020) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 4899151881) (lf 3342661) (lf 4899151881) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 8855355968876922372112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 891797947766325260) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582820) (lf 7305649325995941199894) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 107762542051396) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 9002902910864219226148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 688195) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 13690830920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 8560036922513145774088) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862825528) (lf 1062958370958917680) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1597587) (lf 3326245) (lf 8560262136579375169606) (lf 1597587)) (node (lf 125906229436549) (lf 7526974222785304559632) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019871287656622) (lf 1008911876090396736) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892515) (lf 738668409583337486) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 123155503644696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181279307) (lf 828747553519894548) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 8560181045397803286550) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 134150821412944) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663541484) (lf 9003056033251550101540) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48929945346069) (lf 864785690951942188) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 1007711) (lf 8707745983091911983112) (lf 1007711) (lf 1007711)) (node (lf 2089087) (lf 1071986461069115440) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 1108015258624950352) (lf 11074117765)) (node (lf 3288653861) (lf 139647641436176) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 9371954907919625748556) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3277145) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 1008889885857742872) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 882795697320525860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 7305658340891777351716) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 105564793733166) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 639585917098639368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 8560118003799113007142) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 918828887084433452) (lf 516157) (lf 516157)) (node (lf 999920077649821850) (lf 1107960283043332104) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 17249067201) (lf 891813886658396216) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 3825606665) (lf 8264952072126085890064) (lf 3825606665) (lf 3825606665)) (node (lf 12027664485213765386246) (lf 891797947497889800) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980775231620) (lf 3309933) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 123155772080156) (lf 3288719377) (lf 3288719377)) (node (lf 14966907023) (lf 1098969578946330662) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735727) (lf 1107975676205858852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 11677491246) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 139650057355316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1153003977105915912) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 1153056755678101542) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 103914386137229) (lf 123158389325896) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466523) (lf 1080959575597416494) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1153003977374351372) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 9003056044246666379320) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 8707908145663846449220) (lf 1138821)) (node (lf 319523) (lf 6641512492847125954576) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 1008906378532257846) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 972854491232206860) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 684626317392527492) (lf 3260743) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416805) (lf 85772107743256) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 1071941932861472780) (lf 57730333745221) (lf 57730333745221)) (node (lf 16108036326) (lf 1153011674626949142) (lf 16108036326) (lf 16108036326))) (node (node (lf 1140973577) (lf 3424633) (lf 1140973577) (lf 1140973577)) (node (lf 12282405043) (lf 9371810766343270563868) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755344) (lf 1062957274601717828) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 1044925280483409956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782161559) (lf 15033720928) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 16107044936) (lf 1515577) (lf 1515577)) (node (lf 15034163414) (lf 74772159791112) (lf 15034163414) (lf 15034163414)) (node (lf 1040507) (lf 129749620490288) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1153049061244076102) (lf 1409359877)) (node (lf 1026919682161262724) (lf 9371648630159615164432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 9371909865326282195008) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 9002749776382260445198) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 8264916047727113371672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 1062934734143586324) (lf 1925323) (lf 1925323)) (node (lf 16175177963) (lf 1062931982679932950) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 98967589650476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 140751984590875) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 1153051257985663012) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759301641) (lf 1080958476085649452) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 139654083887216) (lf 532537) (lf 532537)) (node (lf 679963) (lf 891787498379329544) (lf 679963) (lf 679963)) (node (lf 14093884496544365527102) (lf 1108016358136594480) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 9076843038133824847960) (lf 13221798021)) (node (lf 3825606695) (lf 774698305577123856) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 9371954913417183887446) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 738671705970737172) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 963853888913047576) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 1044925283906158628) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856897071) (lf 8781397866791225835556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190509587) (lf 10940022812) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1152999579059339272) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896951) (lf 8560181054193896308774) (lf 7986896951) (lf 7986896951))) (node (node (lf 828746454143238280) (lf 963877535526600768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1153040260990173192) (lf 6510321693) (lf 6510321693)) (node (lf 17248952545) (lf 9076689898154307928120) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786848202788) (lf 9371765723749927010320) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 15503909063) (lf 1062934733338279944) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 8707754996888236507156) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215980696489771014) (lf 3244399) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 62125695688721) (lf 7895981168451274506268) (lf 62125695688721) (lf 62125695688721)) (node (lf 122059348295822) (lf 10402529328) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943791) (lf 828752496758816804) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733705035423890) (lf 12214362166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957927) (lf 12214501430) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 7231862342004387381256) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050110474928310) (lf 1044936275599491120) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 990895282651873420) (lf 963882476215304259) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 7527091336166825705524) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 738667310071709708) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1153049061109858372) (lf 1138823)) (node (lf 1400995) (lf 8855121781696298680336) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1153056753933271052) (lf 1892581) (lf 1892581))) (node (node (lf 83572548509830) (lf 3424585) (lf 83572548509830) (lf 83572548509830)) (node (lf 90671650296583557193433100) (lf 95667712540696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 85221681004558) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 140747555078166) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 3539321) (lf 5435957263) (lf 5435957263)) (node (lf 16308953267) (lf 918820091528314908) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 108862053679174) (lf 7718215763) (lf 7718215763)) (node (lf 13577312604388730732592) (lf 1107975676206120996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963853893275631750) (lf 16107044931) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687640) (lf 7231952413996934955016) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248985309) (lf 1044953867785797680) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 1062968266563715152) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 100065222246416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 123151745450056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 140747018207246) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 810731501447970840) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 882790749182656534) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 8707908120375079010326) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731948680) (lf 79169669324816) (lf 9731948680) (lf 9731948680)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 140753058881640) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 91264834207782) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972893717) (lf 864790095440904244) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 9002902895471056437256) (lf 1810635) (lf 1810635)) (node (lf 141304358887647) (lf 7305793459875714990136) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 8781713156148537688168) (lf 1543577607)) (node (lf 7046897703) (lf 8264916043329066860560) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 698136016694919176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 7969732111551181389844) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 95667980976156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 91269867372582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143666995246) (lf 828752495148138532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 918820090991370268) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 8559955857719852957704) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 140748629082150) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878684850651272) (lf 1144019869408149568) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564861) (lf 9371909854331165917228) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1153049057083326472) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 1062950674377605176) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 140747891343368) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 140747421122580) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3375473) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 7527082315773431414812) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770662473870) (lf 134150821412912) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 7305793448880598712356) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 8560027915313891016712) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 891820483057057840) (lf 7986815065) (lf 7986815065))) (node (node (lf 6509797401) (lf 117658683621460) (lf 6509797401) (lf 6509797401)) (node (lf 4094009373) (lf 918833285667848244) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 882782497342357516) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 9002902928456405270596) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 1062958370958999622) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 918839882737614912) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 738668407435853838) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3375437) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238059478307602444) (lf 10201137176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527523827993837576) (lf 698140415546802196) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 882787995705966614) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 1008892084881096732) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 140750777180230) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419347177) (lf 8781623046772594769956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 466999) (lf 15033172052) (lf 466999) (lf 466999)) (node (lf 761931) (lf 7305793433487435923464) (lf 761931) (lf 761931)) (node (lf 140753864851644) (lf 1071984262045827120) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 1099005860212703312) (lf 10000343173)) (node (lf 1035927981531652258) (lf 9664364560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 1144037459110920264) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1044913185855504398) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 864774696976515096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 90163174998043) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 1153052356557783062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 1008885487811190800) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 131952938975276) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641372183) (lf 1108015258960576620) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 140748628820006) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507029) (lf 100066497462326) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 8264961094718503436332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1044909887320621064) (lf 1826971) (lf 1826971)) (node (lf 1153061708313116862) (lf 8707746009480191049784) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 1153056760107286632) (lf 2617368583)) (node (lf 7046832165) (lf 8264925050528321617936) (lf 7046832165) (lf 7046832165)) (node (lf 1026932878448541828) (lf 747682759421771784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 828743700665794580) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 3195235) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 10469572636) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 972868789379727398) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090799) (lf 972867685371478052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 11544059948) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 12080283700) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 7305586267904576503816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 8781695105466144456742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 112163272884296) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 639588116121894924) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 8560262128882793775160) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 1008885487811231760) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 747682759690207244) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 6125057705276382412822) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 7583834161) (lf 7896026204447548293148) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 101165472284728) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 891802891542118436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256632912558071889926) (lf 1597512) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 117660629778496) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 7231871349203642138632) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 1107993268392067120) (lf 7852597305) (lf 7852597305))) (node (node (lf 4362280977) (lf 131948912214083) (lf 4362280977) (lf 4362280977)) (node (lf 1581245) (lf 7527136373262611120182) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 828739302619283468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 1044942872669454404) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p33763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c48c748899dfe4714777888923933b248e3c2511db9222602d8441042a19ac87282431d120de478b9183111224643f7805b234606a404451c584ce3b728e1c6430d11470678984e91c4d46e632191b88ef71dec78b51bf8d2e1b228dec379048544562239114a3771c7c34451b98d1246de38f8f18a36b3c5c3b991791e2946ce323868c8db31bec3d386e51e261a4c15b86d8a35710fc01984572322148c8d58f15069239528d8c0fd026d46be14283eaa35b13a409b5125a24a21fa8d5c03323223c54322876ea33b185438e919ca35319ac87251a7842a090a8d2c66b042a0e0412151a3805600cc77c91a1888e191c230519f8e3a3c628cec6931e25466e0e68098a333434478a5197869205c28cac19f039a071c7868e550a7204f48c351938c521be22a8c5510a9a171a8c8c43f0c7a148422b51198f023c522b1c449223115862b085bb0ac5463e07e8e26a31b1cc43288632a31700140775185887e019423c8541230646140c151898ca2446a840c4472101461e220846b030246161ab888ea30719842a0846aa303070c8bfc06b01290e2e339806f08e50e261c483df071545f601e812f1f1d45ee02e8180a2f319143465177921220028bac62f0c4645ce2aa8472a2e300440068194a2df00340cb435791e620421a9c35707b20d4a85cc07b217145b62f6860aa2d717d437287b8a1931094864419b8b66108c3de4199833600640cc51698426011c114516787660ebc5595165895213ba841c01f0192420a8b1c5d90f9e182a420c8ff1081211643d8844a2c309e4161515f8caa08c28aec14b0051456e34b86f8a2b3028406f437586ea0dc41f55155a2aa2aa28abc94303fe25ca8aac1ff1705454e2108382a2a304fc0cb514f8c2e453630c86f8a2972a5c1008b50a0fb0b0c3c7907c82d70cfc0b55149827e05c28a3c0a1020545162f885c69f1f0284071476f8e621d2a3b5c76b0c461dba37ecf8f1f221bf47c65143955208045d551418bae43fa89fc5b30b6e13b2307d0f3227d183630785b30c1921ae49583d510f621aa1b4c369124a217e488885e957b1d543a88abc88c7111c3288462a27f2a9c0f98ae6a27b44ec89e8205153944f6553913b840207fc5c041ef83b607ba89cd13903fe07e45475139953a07cc56e40e183be076c0705137842e09fc0145135883a10ca483c0fb026d209600d86328e8b198c234c44108d1116e223845a8c7f18fc10f8745104a23cc4835133861e0faa877c1c321dd44c6026816ca25f085433886328fc720bc3f1889108d944b60a3854d0a3d44ae2f684eea25319c40368240a24f025404c8069026943f603490fca24b246c3f85123a21a22aa890c88912321fba48fc91f124222ca88fc27d05a122de48888b6a23b1bdc08184eea237111c88cc04308c1445e31987370b8d44560268460921f104421647e78fce243a889c2e9046a3cea888c2e90e21443e21f8454a21b2464444510b95ae07dc54b510980d60242883c11b0252049c6fc510580d201bc2774c9f999e091c6704c5b80e6440262ccc9f18b6068462c4c9f836606a464f51038cca1a1a880c07b09dd18de21f86370916115287fc5ed0c0d1cce39985c6a1fb09f4053810281d304fc0b640e581ca003c07450fb8be61d8c3de50f78f1e1d443d4459f883e17bc3e687bd0cda0ffc2ec87a30d2e05d2263c5ef21ed130e261859f098d43e62e5857b0bfd43de3e690f5883e1efa879c20103f62a3a878c5dd0f4505d63d087a30e62192c319416f82de00440ba443d842601043298347045d10ee21e83d70875026604c800d012d43be0358096a1db013422e47dd80161f743ed50eba0ea2342874c4250f81439e323845aa1cb08541bb8242a1c7108c3dd50e18aa611ca86fc2150cd609021bdc6730e620dec3b650dd862e0faa86dc30f070943660268170a1af111c109804f005123ae48c88eaa1ab1954027845ea1a7233c44250d18e621db2561c5231585209e0a083ea8fcb1f9441340a983be02a2463c8f3118d433e2eb90cd8952135a865c675048505160a281949037176c40d50b583b642d2864c5f50dee1efa122c2150cee0912863c3fd0871431644090c392121fea860c3ff087142ce0ed90b2a17f220c85ec8f3101121662eb84d68fdb1fb442c50bb923621fa85cc677048522fe49088be907b247441e48c591b6231285bc7e7118542b60ed90aca16b177c859c3fd03dd42c61fd909ca0d7177c83550af90a6244440b50ad8bc2102c0f750ab8d02087477048f791ee1c4a854c27d05a523f633386868d23185c3b4468f8d1e185c34848f7923e248447b47e98fd223f2853c3fb086542961dd9072a1470e3416dc3e505b5428606c81eea13f085c10c83eaa13b09f4156509b88121b1c3d250998d021c5240ac91d1029425e4388851923a214284ac44b089a171a849c56d0a2a14ba848c5150a8d423e19b908aa11b0c3c845c27d08020faa844cadf153e2d6c843c40302ca07b2842c1f91475420e0f781eb080605c2840c65108c120a648c8828a0ff24ac21688798fda21e283ed0790f5d41ee1619079924e212e47f884a908f24844235077827e00a283ac921123d41ce1fc8432a0e31004154506f923e2484437506d879e0a72835c1db01ba206e20381ee8fd71fac40d41ed83b607b2834c6a107d2171a833c4af09d9) (ReplayFast.packedGroup 6 0x3c3c6b984550cd60944764445588aa35ca0bfc17f1dfd468e0e49195807e025255bc647222924de223804908c11156787800708f646cc77c43058c8e3be431a8305007211620d2c7c90bde182a0bfc1a508a90016002817e834b081c0d28f0c90c7090436fc0fd0131081e0038f0f08ee475c77c41a59dde3c3c1038e891e1e19ac77789371ae61a348bc8f150dbe025401f8e5506a60c1419581a5156d1b7e78a8eef039239541a9830506562d7a103c2071e2e218c32286de90c70dfc78743439242218c1ea4207a34a3c3a0d7cf1722f21b7a003c007035e01bc6b9807b239106be0038f0f1dfe06bc103806d1d9201a47138edd056a198c0358e8900a604541a18f0d100306b440043439dba389c74482b50cc64654107868f153e068472a91e1046e0d641b283c107863c5c1a186670d1a186c3b4918b883e1f2c21c4a93827a069c291803902b5081e7878207000d20863988766840f081c76491c71ae5202e20581ec860b191c32291b71df1081e6b981af00a6006c03b8073040e01dc74481a9035e468c0398e2700ee3a243358eff00a6006c0878441199602243fa886d1126460c32f8f171e260de41e083c3047e0fe420e82c707d60ce41898e550eda14d418242079dfe3a246b982071c4d0c16017880b0111081e0cf866b2346043c04487f5101621b429a854111263c5c32f83791e261db43b5823f0c361b9c34441af835e06de0368454835f35cc1828eef035e01dc54941af9dde09547648eef1d1206bc8d18053001a00640398e27021e02243f981b7121220840b681e1040e10ac76e4ab5865614a40ad46118c2211a2405c7f510da224c233c44108cd06de3359179036d0c1618280770fdf3b2477782551ae50c166b9830500a63bbc6b98e8904aa3b240398e270cd6067c00d91a301121fbc48c87fd10162ad40398e2700a60d648c5817e956b08fc15980f2860b3bbc1828a9384aa3b22182c0732389025e0e4803f0121001e0038d73012e0414049803d1bde048476e4097800e35cc7878305012d202610a90b8860b19a42248473060a45cc2ad91b51e191fee0dd8094860b19a422484730a6a3a24182917903ce1a3c3468f151df21bec31a8643087e3c444048095005600fc01e8e551bde14a425e8457110a2204467890911ce1fec54982931db92a4e35680bb0d2602748e048099df210fc78a819f039a071c7868e550a4204f401c8a7b08ae21f4441891911e6202c404917b1526389c0978dee860b3bbc334868d0c8a3c5418287818f023c32182cf151dde43848ee41b79caa3bbc78a835306562ad204bceff000e35cc7878305012e47a4744819f012a00fc72a91db036e3c328edd1a91d921a3c76e8095007a37bc01f8e5500863be4015866300ce11040f191db08d6222c448891b119e1fe441791e306b245c28f1c66300ce083c11b82b705ba3c4c8f180bea3d3067c04a803f23cb068472a40979e1e001c6b98305012e3bfa8cec64515871c748814a93806e04f429181e302b1200603084410a7211ac8c3888d000a242440080ec812f2a4c0498097008600fc0e68ef91caa3c342918a7a95272b0c74481c1012a010c01f803d15252b0e8ce8ec90cc6019c8f28def23d20254021803f15273be472a8a9315863c32549ce551bde332c0f18a9303d6176c2cc51e9888207340e3808d1e1a395429c813d006a078c235888b1236201c0ac85250a463c5477c864523cf111c23051e5807a465404a519d8d1e110410a866b21ca090c34691791d120d641bc86350c863c540328f171e221cb433085412306222c447891b11e6237c40881830012467478c51e3897a1c6478851e1888220c4436889308d6476e29a8594860b0c1431a91daa3bf11a407891771119476e346866b08a9213632288fc8dbf1dd478a4305860a115676491df1ddd0c1677f91db1bde0c1477742858d1218cc14286df05ad0c168eb8ef9006e19ac10a824105661104347868d0df6190c78884bd08aa2214467884d1dba0a4c2158304a3b73bbc8ed8ec923bf093c76e51db8cd608541208243084200f477780951dba10ac8ed51dd8eea3c5a8edcb79214a0ea45ad51d988360e0c1ec8432a33f467c78951d78cd646ca3bdc9191015001e3bd8006a373111c02491b8a3ab0d0c19c83eaa3a712a427951d18d261ab28e7c34902dd45ce334844922e5473628d855ea39718943138028a38b043c71351b989a6117a8dbc5291e294386224866721c1197e32f84688ef7049c76e40079e1e001c3bd91c8a3571f5c444c5d921fd1dee31a837f8cd61a321bed1b71e2106e639a83ea83630df41bf83ea800f3c3c00391b90cd64722019c91b11be1852003d1c91112001c0198f1703ce3be4786866908923c4410a824304821dec1ac84211dde43941b78e890a7606c2019c1e71df200cc78691c51d92016412a8eef235621fc48d87f1037202228e2c669042a471412141e78cd246ca0d8c1b100ae332c21f803301121fc43f7891b123221fc405919108aa115c0c18f15097a148c09d8def1caa01141a4802902e6028c0f383eaa38b0de449b518fa24a022249bd1c51ddd001e444866908923c44239868d0d1e45e42aa85530c3e191c78a8e891e2e3be43968057087e001c12091c8800f1bec15986e91e261a4c32e86d711da23d448d886d11be201430a8007126e)) (q (ReplayFast.packedGroup 6 0x3b741348eef06ee08f416582c5028a0fac1e083f90785152e014862504810dee1b88eff030a019c764818302fe07042a58eee86e305fc0c183711e1a070c41543718306001c3c187770efa3bbc78b8f150ab60dea0c1c1831dde05fc74480070ab201941b88efe856303dc01442ab85560f6c15848118b6e13ca2acc18502fe060c777800706e315641b88f0c8ab3060c2ac477f8dd21c9236cc14d03a5060e0bf8a9300da3a2436c877f03051b660bf86d91e1a0734549806d042a3a24032805d1dfe389c33b8862830705fc36c8f0d039a2a4c03682151d1206142248677217209041ac8615012a026423982b30dbe395401e81050a6a389c09e8def03060274408883b01e11b660bf8a9321061b62442c811107723cc401477f82fe18548f2437184860dc2218c0fd0269090e22485530715061676e80071df23c5c44281850efe3bbc0bf80070ee23c5478c806b1076067c665821506ee0f0c1e0823d048610bc218833b0ce223ba77cc77f1dde001c0bf908311091dfe1d9883a8a97001c3c1877f1e19061641d8e8923ca3b740bf803f1076067c77f80071996061424184791e1a3be422391891e2a152c22e4185800e0614442c2531d9106160bf803f1d1220ec0cf8eff000e432c7779083110a3c5c44787710a8223cc78a8811232e0d2409d83c106b20612865c269000d42362d98f118b6e13ba47ac64d23710b36210908c858f01b410a91290ce20b1c1668f10910b05fc8418f171076067c0038eff0cb6110423591830a6a2214744483b82fe001c41d8f0d0f061ddc7778f17210623d4764454b8b2a16642eb87710bd63c5c2a58206a10701b4182483b90762a4a418c86d106120ee0bf883b20cf01b48d1477f8ef23c5c33a855707021dfa789c4ad09b53c46121836f07d53c3e0f180b89ae712a426d483b90762a4e5498ec88f0319b43c04a93800e23d61298edc91e3010c8c048c38d2e419a41dc8c3000e05fc03683051e2e20ec0bf88c300da3bfc00381cd11e211e404a80431df123c60bf88c300da0c1478b8e55000e3bfc32d88f11d1204f42a0918691e3001c0bf806d060a3c5c3b88f15039a08546658377047a090c1e083c30ce20fe419d841d11df0fac162819491db22348bb80f291cb04f48c248df842a0e0486548c39dde001c1348edc916b17042b2489d8be2157a442c377033121fe10a83790cea08fa41dc7771e1920e625484ec905b177c8414305842a0c12415c5550b29203e4698807923a22d23fec67506f243423f7c1430b8d1f8e8c9876688af10fc22b47db880a0faa3c0c7b30ecd05fe0bf8edc8eff001c3bf91988e5b196c23446d98db2001a2acc559000d128610a84a08db31ddc78b463581fe00a22acc7831ddd13d62a185b11186244446644a186ee42e21b8c7791e2d05fe0bf8d72860b19d48de41b78dee43a20d7c1cb0b2905fe1358006801304f40d38182800f3c3c0bf866922f23c540038f0d00123a2413881b680133b740bf8f0f000e3c3433491791e2a06dc0d784f51ae605fc0378f0f0c2a39540038f0d034e04f400480630cd21a343218f110c36079c77c844908e614d4347830503060d643b486e50db21c9c47687cb12360ef4403831d15250c160bf8f0f0cd2112427a8d7300de11cc2ac81af0c2a395409e800900c605dc0f38ef900721a343218f11087e187c30d868f041e332c4068811123623cc43f87db11e20c1400586d9097a026c3b48def06e200f48ae4007800e06bc27a8d7302fe01bc78786151caa079c77c843f071e19a42328567039a128404a889b007a236c6f78839110a09d230ac1c7232913d68e3800889cf1db430d868c88c301e48b9445589ce171a138c44900f2156c239400982fe3c3c33480071d9201ec0d7821504860de42328009071e09c441d887b113a46d425041b78ee63c5a004c007010e05fc03d8f0f0cd206bc8728e8900ae45e478a821504860de478b872d06b20904159844908e614d40f3868f0d1a3be437d86e90c6a190c21f8f131e22197434986d711da23bc48d890911be203c00441af835e3c347778455223106be787817f036e01bc0d741b7836e1fba22ac17f1e1e0af63349178836f05fc787866900f63bbc34686451e2a1e04787817f035f3bbc33490e1035d002630a8009030505fe0bf80531dfe110478784611ae601ac03680691d123b24713820f0cc606dc33286671e263c5c15e854106ca11520dbcedd08c235cc0db8f0f000e3bfc8d98ef908ee3c340e68099020a1a343218f110d1e05fc0348e2700da3b24029919f09e30ad433184f111ea21b440280f2836f05fc23081b71ae513c634987010dad11860bf80071dfe11ec77c8f0f0c8e0074006846088ab1f8c11b42078952171a0cac4f10b7a13d20bfceff0882001c787817f032a3c342428477040e35cc77c8ec9008646cc0338663012a199c0cf81c1038e3c5c7448e550a6e04f41b28183102223cc447846c86fb24643fe419588823c3c76e8455039a1a3c8d180950df639540088043007a3be46f788850cb219ac33286671d923c4c78b820f056e20b40338e89032a08dc415891b11ca0df48d2c2930c7212f48e8419586b20652416c20f00ca04f41b28541046e20b447988110342060a442cf0f0d1e1bec34686350c863c4414984bd060a221446788e70d5a1a4c8cf44559dba) (ReplayFast.packedGroup 6 0x3b16107806f213623cc46d8007199630e478d8ecb1cb3094c76f4e51822e28ea48ec6e90d1d083e003891d0a6e07341078df3032a42342c7868f152717b438e860a841f01bc46d88f3041e122c5498ef29c933b7c23e8eda9bdb01b40494deb8cce20824bcc215005124764bc891d017200f422e91650bda163a53fc2150ce2469c01489e7862a052a4bcc91d017200f400391a111fd247605c803d1e2d208e6f78ef31d86094c76b40b98596448c78481c9039a001c0cf80b9000e279c7244803923a3c62330c0ef12f245ca107d15f1d8902e64f380b921ce3c4453f40b9841e198402e8ded08ea37ac728809d006a078c07787ff10061fe441180b909f208226f6c05d1dee37b48ae80370972027405c87f706fa03ba330ce8708ea3a12107c06f11b623cc33090e5013a083c02f90c522be10fc24580371cb204f40779173a2ee1f7a8afcefd04ae3baa862ce8d09163a12784c00713ce448c29b8e49826a28ea6eec5390a763c2261dc8af110130e62fe8b8c923b431405c4537923a01bc46d85371df6122c78d4c19800e17f446c8c3888cf1df46ee43579c923792004c53908ce306461d888f05fe0d5c0048e4ea2bb37b40f18e529c93078c7245123a146448a894ce831dda44a4778512d9cfe3b1c76591298bfa14e461c5123808642348f3845d223319346b950e18bfa3c02868c39f16d5428e0218f1780de4382788c06f11b53326332819494fb3a2c23e8e86944b33242e3491b8842428a308c611221d0b2e53e8f1100d6246c46d82cb007e00f451280069e2301ac48d88db0596010c0088007123a070c0cb4df19d8e3bb41278eda94ff389423a8e229237246c53ec06b059600440cb4a7b9e063b1c1298eda9237246c00382cb0022010c01e8f11007e28960e1808d13ce29f484688d903d629fc5128a7b0ad237c40f18e5692370b2c008806b032e01ac84d88f3000e0b2c0088043007a3c440e1808d1236332c4f390d09e2301ac29b8df311e6065c48dc1c10386246c7784df39e2e3c0c2458ef68cc337cc2458dea8a6f12542448efc8597198403580071e22236c0498095230204140e088d91de23bb42fe847d187214dc77a82cb1dba3b0a87dc5ed0b2d43de2b98587158943b625884f2a13719bc22f4f119e22426a873ce2b0916388a872cecd09163b12870c45f0c2e479a84dc66100d6001c84d88ff0126025408281c11c423bc47798eed1dae01842fe865b0e1e11a486ad1230a2143462fe8a7ea137198403582712136432e0e08094a17338a424a8e2aa1431c3c3838f24a1373bc477a87771de538b637d870d238638b278cc4b90c6d3c5e23f84751df93c5632683709233196c38789189e23070c2ca4f0d8b7617042774e279c4e1a3a77fcf1b04d23b7a777c0c10051389e3ea843a9bbb479c3288e2e93cf045c0918ddc91ff23fc780847f1e3519860358007012602548c08105026a389c10a82cb11e6065446c86710482469c15986e9030e395448e89e71c523c0476f8f2100c21984234888d22ee03c404d80290c3a1a2c1348f1a93cf17f461c89e7187a00a40618bc905ea3b6c29b8ee69cab111c01480c508b9389e0038e27032a236472a8e89071e17f46f78eef1d8210ac60d843b1df31c743474eef849e3b6c76ec745111a22bc2888ec98df61a3a72ace551d133b2c1278ede9cab11f476d824f1d8d389e46d8def9526095c1348ec0999743fc2f6881095273b841278ecc924319c4120491d923a3c0423a8efa923b122423e8ef692373b2c12b8f1a923311a444688af122314442fb85969213165476f49058bda4592005d0bd001523fe24a847d1e0523ce33b845e91c3045c0968e1e91b719a422f48d9a1fe17b478844f180be13c231fc20d0c7d1f8e33687e2919f072c8cb48cd8e024692465c4472319167e220918282d705040b544c78b3e131a464c5e921ed21ee2ef90a0843f083410f41e583b20792229c43f08a5116621f8458846f083c11b446b888211aa3d5c78f0f551ec63c787b08f5b1e3c3d647a98f1e1ea2236c44108d91ebe3c787ae90c321ec430481d90f6207245dc8db11b1229e46d88ba9137236c453486d91b6226a402c86d10091fd643687f49123233c44848a591fe229244cc8ff113120de47f8836912f244444b48539222214a41ac9111069219e48e88668fc324743f048a1923a228234ac9210d2921a6490886890b7248442d482391e6208a457c909115d1fe648d87f88fb324643ec472f920a1cba34ac8e10d2916c646685b090d323242d84867919616c21eac86707a9219643483d48fc321941ea400b8fc2002a3efc7df00151f663ec800a8cbf018432f48ef80f245d21c5c4490715237e109915e90c70854894483b889a44b23a2c0670e89206e22390ec8ab710748534559888e439a28fc07721c911ce0ed881a829707740a54287842e0a1a120c215048108fe10a823e83d3076c0f441eb83b607aa0f8c1db03e108c61098230845f084c117422b842608aa116c213045908f610a823c88bb111c22e445f889211ca18dc21906350dee226851e8453084c1144371888e117a165c07711bd06de2fa81b684e319cc13842c580ee46a2122c42321f5061603d82448307111c86a417f8bba426a0a2c3e507c20e12003c00702fe332c0c1806b06e23bfc0c2806100ce389c764821506f6))) (q (q (ReplayFast.packedGroup 6 0x41620d3c25f1f5103b63238562811f023c75d905320323ea41238f6500da097c82c866b234e0d6412082b304b63fb401d86410436002c823848901da391c0978e150556136414684b9178d03b682985fd091206b40058105000a207c43e8209034e46440f08e7d20c6071c8e7400580ba0df43bd800501d9115e80c821b1f52385415584d9051a12e4556408f86b63ea2005c08f0015069e2918456811f01ac7d48d3d06b63cb4020808f1fda09a412781a686b7097c123825b20b23d941628fec8017002c70a803d06b640cc292c06f01250a2e145905286b70d6c8298e470a7e411a1adc00b1c2a0ae601e829180d2024a005d0530016391c03480ab1f52024c021804120323cb4155828d11da0484527428b9f5209a412f88d8834f41647b280358cd619248d38241045e0b34116400b9f52042c0558ebb20a6002c01a856100de0244020803f1e5a0aac73e828d034e282a01aca3b0b1215dc50a400b9f52042c055800b1cfa00fc0e38fed085628e401a83fb086602de1f082ac806b3ea40858ebb085628e401a8f2d1a7634fc5188291051602dc8528228816f103420e841b083e28cc51b8a4705720d6c43587aa806b042c055821b051a0aac518400b833e3ea4085809d1d760174055813d006a1b640f1800b1e5a0aac106828d126602dc0acd0c30fbd002e75d813d20a6010421e809320c601bc29290330ac205642208539127a002a488c04308b9023e03581c1011d2426020822891ff17c48e9453f8bfa045c2b384650a7d23b6244904691cb059420185df03d92386829824d04ae23667968fed087a137e3be906289b313642db84de918f0b3c49048b191c2001a447c3b908651d161f582a385461a6c3a24435883610d2308c03709721842432c84110c9184628688ad115642ec886861090d304fc86c4833861e0d32418c675048120162dd85c109e5200e2df85c509dd1e0e34f874581460a1a079c05d01e5149e05c84b90a4d017e15a811900be027401b84b901e21ffc1be87f9115602ec17a850c8cc3199432187190d1118de32191028b2f15cc2be8a888a7f2364521453d8c6e149e61d850c8a2300e408b809d09723c3a1abc66723850b2e21183ea84eb161c2b98a14813f175c26a4009813e01b400481af813205e604a80ef807a04d205cc0371e31027e04f8e1f02f23c447128e1d0596386c05c80090e8a22344578099020a001c07781ad06ae38a2077ce25000e2b1429c81951c5219947168910813f05e478880b900120b2c04f8e7f153e06b47658195211a1a3c5498596813f06bc0038009059602e40bc8099020a3c4403f86610e8a224c418888d22ee222c85d866300c219e43c1838f153e0654332851122f20d6411b82b5198632fc13a8ee5034220cc0778b8b1c9e000404f853f0a7a2adc4348ed90a4e18f422b4783953e03cc15a81ab1dad19863a2888d115e0264082878306af1a3c2cb86fb06ad06be0bc8f111d8e3b6c15a82cb001202e46f88e87153e06b40d78f008a232e2c0bd8b6a82f305e470e8e2b04a6387a0bcc007059602e40bc8e8300ba002404c810514f62a7c0d685111d9a3b0448c8eca8a2301743a2888d22ee03cc15a890886af17dc288417981720024165800700de026404a81050056010c01e803f06ae017454f8b8b12fa05e4330809d0342378a1abce8d1d0a37941ab809d0972200a3fec2031719162e02185378c8e0dc20d7c68f0a6e06840d78e528a6f2a5c3748194817300242ca80b88a43191c88d44f18b7a182a05cc009000e13c405c90b91c523c4423e8e2489e314dc021832b80da0252107c6670d1902e60048007059602e447f8099020a14dc021864706e212cc53e8e49026a23d4107847d1d963c742788f1f0cca1a32107c05d000e3b1c8708f05056a1c34079850f100a22c205cc537008601bc04a4009841e00240e481cd0172386471085210b1638ac335917906a60cac717458b9c4209a470f45219c42387c1278e1c817300240e681c91bde083c05c82cb0b163944082808b111e148403088c71d861ff476b48c7832a19948bc835316b60e4c1d18b6b23b22de2447ce531dda37c4335917906a63c1c195c32b16b5162e0e4803d0b1601b46f68007032a3c34338897f048229fc37480c509622e3c5c384ef09fe17b45c648638dd209022c5c1cd1045119e1fe81ec801337bc0048e250596386c7148539041e3062004c0091bde083c728808b08ce14863358241123a0652233c2cb041e37bc7288105001214840e3858b00c2119c7658edf0ffb1d1415a88ec8f073a2c73f85fd1db9162e72988630cce45e48d98f071dee14a45c4452188ce3a247784467800e236461c40099bde083c05c803d033e0b2c0038e590012386c7158e291c4a196c29c806508d6223c46385fd08ce162c71185210eee1e0c7178e310ffa3882431ce871e0237745c540099cb20b2c1078def00da394405c8ef52106071c10a803d033e001c0ca8f0d11b219c443191a70dd20d641b783b91d8a052c02e8e551dfe002472b8f1b1e42239477d4eff98723c0277ac00711b244a461c8efe9d8b3a2c7468e810bfa1c3c61e4e599bde083c1658e589d073a0c73f4e59800e23648968c391cb23c6a741ce8d04a63a02728ce51000d37be10782cb00de0e2c46d88f31d8a07341c48b6b1bde3a0c77a83651d85) (ReplayFast.packedGroup 6 0x46965b5919f883610e28ccceff16921b4471087530f5624943f3843b071e3a328cbc0fd05a146565a482e9046a3e8c43f8f3aa3230e0c1c2818f0fc546361ac8235073e3d1c82c8fe49c8f3c145bc4c3b96f217847238a9f07f630ec51d8201171a46163e9916ca30723142a34e2d9c5e1c4c2d28e2d11f1391e8358b871712391c85685e101a228ec8c18b8d0a0246143e88b8f0afa1a3c8c3c681206946167828b911c8e17848c18b8d0bce0fec53e8eff0f461e845b58e2108761af439f838f171e1a0482951838fa639f28bac6810e2d391e0cf81e11c8e0c742f09088a2e741d48afc5e71bb1391e7238a3b16b641ac5c383fb0bc207b40e5855b169210cc21d841b0fa61f445b58b8d171e0e5c28082ef1ed5457645d852f0b4617fa723c3fb1c8d3c6620380d103d205740b1808b226e3c628a8c5150ada1d44297891f0f59411e2ec84090bde1f1421187a30f7a1efc35a9046a25b10247b251298bae181a893c6810e21438606690e0a24709f407e86f7084a0b5a890c3a305fe10b2884c8c70711439e1d7842ca1cb1b443d750e1818600a286cc0f70151432e1878350a18b1a047b750b98c9a479a83bc7ed117941ce340878aa0c3176c83050658f921832831c5ef0f8a1822830c47303da0114063815d00513d962ec8f64a0b319c411f50538ea61eb46f787869e3f101c78f50478cda05d2819c8a71229406610d8e14a017092c79d4fed917a1fb419a481d903a22f27d4c879122d3d963e78e549e5b1f3c3064f218ea21eb278fc5db18753c6606881e9055a0a9c0b18f089e2f0a9c784c64f045d3c1e34083010e2d3c1620f83fb0f8e10e2780c79505513bfe1fd8de49df703448564ef58e861e22778c46f0c653bb611a83669dbb0c243a9823506ce217c4928dd89d8b17ac2c686089d77163487f4e8d8d021e1a744c07300513a163688e2e9d071634238818d0ac139fe2ed83fb03da10ec0e58e7d8bda182272cc7d31caf17b42ec860a9c57176c7154e558d7a1e8a729cdf11bb1394606a82ac9c931f4c3054e478bc230ea718c7d30f4538be47b87ae9c5b22842624e2b8faa45b2712ca9f03fe28ea711cadf16f207d454f4ded8f1e1d5c1848dec9c4310645a44e1f87fe379270ec7330e95386e1aa8e1987ca0aa270ac0ab055537c63c48def8fce24922b5c4510ad6402a6f6c86b0f61379620e84389bc7176c2334ddd8eae1eb26ecc4171a7f1d4c3d64d3d87e6174405a8d3b82ae0792664c66b047d330e0208094918b23144944cbf8ca608aa61dc0d103dd30e60268f149833106c1da9072958b012c1144a93967e02d45744a898c9208aa53fc5db03dd29f620d83b9086d29ee0dd9150949f01041164a1580e241da3edc74b061e1f6a49ec1410635248634f83ea918f01cc46348ed8c521d2a36cc655009e08b222bc047045900be02586d88017115c82c88ed001637647d4802f1242097479647358e6a0c6a490c64922051346268891d8092117248cc41b214923b67d4802f11da416438e906491db002c1358dd88d3f1a7c14348e18c5218643a548d98aaa23ca457c04b06960822400c347045d1fde32a804f23cd1fce2a785490b8d1f7e32a834b06e2035411847d9809a420222ac4e308a91dee45787f28db3192432fc345045d158e322868680bf0c3c1c3405380924682017d06100163764017845720b2017c2b18e15008e014a2b1c45720b200ac0058dd91f520944133825d023a3d947f68f2d058a013c0258ebb203239f402b81a301121fcc45790470016376408e87070972143202fc05f2066002c6ec81e720321234823403580f600d222bc00b1bb209ac7d4435b8cee090202fc00b1bb21204823402f8016376401780539e5a09747d4402f801637640298fed005e3d941288fa880a7002c6ec82671f5100be8308fa9208e002c6ec8d3d025609ac82c8649006a0b14117805300f601cc75d83452066391c73e8481005e068c32f8037a2420222005c037007a002c2b18fed039a3ea404a806f00da01a47b2824704a63cb482c864919921a3201bd0470016158c7f681cd006e010c89340379f523854092835b1d76406421f80370972115c723809d00ba1b64037806d20663d9423a805e8db30d6c75d8e150016158c7f681cd1f52185404a8e7d008204f4796820d051a1f643fb80ba88af002c2b18fed039a0d6c75d80690c2a025473e80410342115c796435b80163ea48c0804106b63cb22d8c1c32211158e7d4856304b63cb22b1c5631f5234f4291824f1ec9158e82c82691f5114e60209180851722dc2d842098ca608ba047c30f08420e1a005cd3d20a6023c7968041001601bc29c90590ac63d9440482090cee0904166828a841314e482c808f1e5a01048298209045d158e29c88e120b114fe200909c8a73002c0478f2d06fb19240d6c6690d19069e0c4814a8017069c8199053001611f4823400b9a7a023c79685231eca0104324822f00163ea429f8e4700d204bc04a81ad1c2a0df42009033011e3cb48298345038239f40f48ebb0ac2078c29c8b128a7f40cc69e808f1e5a148c7b286630082002c08290531f520ad4400824f1d763fb403590ca8a470104036803489bf1924116437d811e3cb40209053045a192432984df20b10a2e11682098ca6137a0d6c24f1fd9069e1459058811f023c02181a72342)) (q (ReplayFast.packedGroup 6 0xf028f1c14323c31cdc1bd51db85c63a128ecc7f30b29472639c893ca30b0fcc1848393043a0cbc8e0829ea1a3193c11550898bb645b269fc5d703492dae26285a50bfd2cd617a821d05320cc61e9833092f71b443d5487b87fa10da158c2b1166a25ec1fb8adf07e62d6c2f0887b16f20ffc0f68b6b171e1f443d0834908752dae1588b3512f60fdc56f83f316b6178443d8b7907fe07b40b28b8921121bec17a9185171a15fc2cc868f239125ee43d8b7907fe0ac459a897b1a7e1f4c3e88b8d171e476454f8b6b16b60eec8ed868f0d0230648688f6e96d725ec43d8b791a7e1f4c5c691d9153e17741588b6aa3bb172c2be85fea3b70b8c219841d16912dae18e87d1171e1f1c1ff8b350d1e0bd41d48681043a2dac77991cf8456194c32787a496d72e441dc8ee116d608ac3a9861b0c2e1da47d14d3f92f621ec5bc83ff05622cd487886bb0d822e3c8e78b8d23b22a7c69f8b91083e10dc1dd868f04562d6c340821d1e5534fe43d8b7907fe25ec8e78b8d23b22a7c53e8b6b0bba1e8439f8753082e34fc49287e7171215f48688788a3b321ec5bc81f704022b7c51d91d181a642d28e7c97b238f17748b6497b90f62e1c4bd8b8d1cb22de2710c29f23820cd24bdc97b11a6248c43d8b7907fe17345c491c71722179c2be85ff09fe2e3c3e88de50872388420d8d3f16d516be199884f10ae0d0c45385af0a5d471e43d8b79234b0ffc3e390c5883e10e269fc5e71a7d25ee1588b35218a21ec5bc8815107a25ec3e987d1171e1aa47128b49238e21ec5bc8b8f171a0ffc1588b35171215f48d2874315be2d6c2f081ed02ca166434782f523931a047cb51c785622cd4862880712f621ec5bc87d3171a17343e88b8f0d5213fc45084c50b5620f47128b49102a0ffc5c49085029a469456f85e103d9469643d8b79083a0ac459a81f71a7a2a7c8528b5aa10b15f42974e2584f20b8c14e497b902a0ac459a887b16f20ffc21d897b0f4217642f08b8d15be2e240fb8d3d153e0eec5ad497b85622cd443d8b7907fe10ec428873f210a2a7c4bd85d90bc22e340fb8ade92f70ac459a887b16f20ffc712897b1719431605580b5215a2b7a4bdc73f10a221ec5bc82b1166a10ec1c79085153e07dc56f81ed029a0d244bd8b5a9c4b1cfc428881507fe1f4c7128adf016a17540f2843b210a2a7c0a98b88a10b0e3c53e83bb16d62d6c184821d066138961ff87d30e7e201c0f6814d17121744712852f0ace15b430485eb1715389628a91b3171525ee1998309234921ee158897b1c4a28ec842819f040a2b7c5c685db21120e9443d504788161e8a61dc879115121ee59a8a3b05ee411c2ed81db218a1a8c8db8c3b170e102c43d87a5210246f625484d4a18b43148dbc0ab215943162ed897f029a202a61dc5db081607b40a68b891876388e3a1897e98771a8c35487a30f9e2e3a4bfc3ef218925ee1588b3507de25fc4bd8c3b033e388c5c681fd15be2e242be85e1081642b484481ed0156034c06080cb074a1d0c0a6815d170e00a404591b7237a43168628871085a0f3c1e691c5853a0ccc8e0c853107d431641e8851218946f62e583ef0d461aa43d18b8f0f862e4420985e7085a21c443b8807237322ec29984b70bfd46de16f8b49236b03e409b4f65829a14b2711c5d922da30ec1588b35236a0fbc20990ff0b1a2e2c2f487510f5a24ac43c87cf171e0be487345478a2a15b42a34c3b856210a47118a9f04062e3461d8a9f0bb6102c1d890ad01a62e1c06580c101562cd41f78f650f9e1f145c78b910d52104c216886f10e221d483a883d100e1fa414f829d04f243fc5a480fd236e08745ad51b78ace07b40a6897f12f605845c485950052174423881950d961ebc3d587110b461dc429751b38bd6182a862c29d07a60cca823c74317113d96305860d0bd6165261dc4291c462a7c1018b8d0bb60ac459a82f9171e1ff63e7916c856330ec21482b11c46389454f8f1f0ff90ac661d897f12f6067c86282b1147642141028adf171a101c2ed9061171242241f68a3b071e3d948238b8f060610b443987430fce1a043c687870ada1d347418b8a856330ec1588b8d03fa3bec56f42b1a3660ac28dac7c517210ac661d82b12189465e3f6891685632e3c1c7868f05fe1a047d28f1f15be0fc482387c5085a2e44437887320ea1f9c15885670b1a465c3c550c5987646cc5c7868f075e431286cc4b121b1431617f90c4a2a708e48a9504792fe25ec209840f1722411c5b551b3987610247b28b8d03fa081456f8efb147546a60468138a333104c790c5e91e41465e3a88b8aa31b1d44723c4130f59332e1d1890e856325fc4bd85ed21fe16d466587af0f5617a43a68b8b1d06157c0c490e1027204d404682b099971b2c3688ccb01fa2d2261dce4717222de41fd8c3b15be46645c681f7153e223c5b585e7231a2e3c8ca919716921f446f251958fa210ea8c6d199171a391c5c88b7907f630ec56f81f7153e223c5b585e70df6465420e8b490da2465c34786812319465e20b838f07763b745ad519596f230ec56f8e47172246645c681f7153e07ec51d86fb0bce0fec4478b6b082e1d4c3d6892510be248c3c781d9086642941c78b5b0d1e0fd418486810fc20d9c8ca82770466465a447c41b111d46667238b9116f20fec3e98f650bb22e3c3d0873f2332) (q (ReplayFast.packedGroup 6 0x25e4009801507ba0fa415685c50b7e0f8c2dc85c320d218ec169821f04ba09ac13382bd0d270f9c2e18c7d1916320c324866b060a1a4a15ec5b90b8a25e42df85c320d20fa41f1863b05a6087c12e826b04ce0af426e82d707ba0ab408e926b052603f452846938c6614ee35c873c857b004c00a83e70b86013c6678cc50cd6191c182863322f21cf210fc3e907c618ec16985b90b7e17142e1906912f2004c00a83e7043e14ec22789a304be096c6368c630cd6191c18286330e7a0af4276453b843e315414983dd07d20ab41f1863b05ae17142dc84dd18ca12f407e89a914a1087e1f483e30c760b5c07e8979008249a42dc85c5008613741ee83e9055a0f8c31d82d3155a076c2df85c3043e268c642825f04b6343467e9083058a466c6898cb71a16157c29d8aef179a02c452a421f87d20f8c31d8979008249a42dc85c50086137401f82d3056600ac1ee82ad043e31f425e8a51024a001a10fc70104b649ac10f465d99220d54294832d1771087e31c869303b62bb435688e311ce23a447590d30fca1b5c22c821f0cb219740ab91a7194e0de46594aad8b8a076c2dc8c8f18e20a4c021803f09ba344465884bd19c926a662a812518d1268e4d1804f008631724d1cc650082331a466c37722e118ee466863b13463174933826b048219ac66749a38c762334933825d04be09043358c6c8c77233431d8c7d04be091c64590df18fd18ee2dc85c512f2010c26e83dd07d20ab446689a324d2010c380863b198e12f45d88bd1056e26a465e463b8086097c123863b097a343486f8cda8c77091c31d803f0e021a4c01581db17622bb43568bd105ce23a452887e5011a26a410f8aad02a2328a4d1ccd304be091c4d14d2583b63392466c97907ba0fa415685c503ba076c2dc81df21ae012c26e88cd1a22323c65884bd052633960f18aec9347339486f8d34919b16e42e281df03ba435c26e8979008200ac1ee83e9055a233462a825118fe0904335826b191523363808293134612f431c88cd17622f4447382b721a6443c4d48c5f091a33724d4c2410cd61c924d1cc6504a2336c120866b04d634324bcc3dd07d20ab44d689a307ba0fa415681dd07c6077c938927724d225e4169821512c600a24d0c25d18dd25e693489a903ba077c4d0927512f234e415b8ce30a9708542a54979934226a42e281dd0b7e077c25d8d2509da0adc224897919b949d64d081dd03be323464782b718fe0854014844724d549a693a9269191949de2e285b909b549d6146829319a149c61ee83e9055a17142dc8cf524ea32024d1c3dd07d20ab42e285b9134633d4640927124eb136c6608295135212ec677527384963182938c3dd07d20ab44d6526f8b7e324e22484ee935b07740ef89ac9347324c1ee83e9055a268c2e285b909b649bc63f824704a631f426f8c8aa4df07740ef8293135249ac25d90d719ba091c00349ad845a084c30e8028935307740ef89a9135a00a2935d26b097612dc642526b991212f46835267a4ce091c12e8c5ea4cf32f41288c5c993f327c12f82531979324e1ee83e9055a268c0ee81df19c6499c01482131925499e1ee83e9055a268c67192671927091c66849a38b8a07742dc81df042a00a4223861d09ba268c6468c93045a3342649c4471a1e0a344d684b91a45268e2dc85c5088e13744d1828f135a49ac649926d84be322a649c5b90b8a111c26e828f135a49ac30e8ac3192549ae22384bd0976341a4d1c61d088e268c14989ad097a08b466349a3845a31f24d0c1dd03be268c4d08028a4d30a3c63e52678c3a08b2928c20524a11ae61a3822a8d631ac435c86328d3b1a742e35265a15a011440552638bce1e3c0ec85cf10cd498614182d6a4bf111c22584d4a4bb1adc3578632a4b71d1c3a48632a4b317942f38c2ea4af188c30b874aa4ab42b42f0840b03da01141b884630d6e1e921e5c4a909aa0a7e32887d923ce03640f8429b853e0f2c14d48b58be222d427b52538bce2e12928c1fb15b9493e7ff8dbf08f64072926c475091a3662925c0fb08e20652924c7f309dd491e20587a0a48b14542b7852ea08f1784823480b8bc2202a711c3a51c4548ee1f782df2475490e45b8532a373173445391b8a483178484342d98be211c427b42d585b20f8416a51f3880647ca91fc0fd0dd20b5a91ec2dd247709e414e52398d76135291bc85123f148d63e4922f8dce48ba900c763240148ce3d68def1deb0e9477a52318ea2151a917c4250f7d48b62ed9086a457034c85652298bb217bc3e2860aa44f174c0ab92258e86488e2b685150a5e22f43f691f88ffb17643fe522181a607aa90fc7d51cad38c62ec8e30a43b1b2c119841d05a5486e33a823ea433146c0a5521387e60bd4909521788e2459290ac3ff0fa629f2909c21d053d48461ff87a2a41f0874197520d8bd61634304c7d30bb21822905c3f9077610da904c0730479481e17182790d5202d414e505d8d024172902c2e304f21b4411a82c0a40720240ca5201831e0e1a8ffd1970f1947ee3a18d3d02ae47ec40b51fd883e1f1c21b51fb90a647e61f9821d07520cd28fbc8a1100e13142d59084a3eb12c405451f382ca07a28f8c4ff1c5d47be327822ca3db107485251eb8fa61e843d188ed8c9623b436451938c46464a855c2f5215547a63c78753061221ac3d651e58472) (ReplayFast.packedGroup 6 0x76c0ef8253048e093c690800719fe084c86b8041005e10f40148d071956349c29481e312b10836232867680af03f40994055806e167c02a805702b2000a056cd11015a32620acc5c50b7e053e33084ec815b231c66d40578b8a07740ed85b903be322c6368d211a3a00b435684810882016c02b8159051a333c10990d709ae343458889dd13be02b4014804b195a053c3f8808904a2099c0cf81a319c2239c680414fa1761f740a7845282b3322c6368d211a3a1ab402b805b090200b42e281dd03b616e40ef825d199e084c86b84d71a1a2c445e389df0052012c1108cad17ea05440ab8089224a114a02bc1dd03be12e44718d0c80ab167c01b81dd03be23ac63688e3006e167c4758d2100aa34d43838c6d0d5a322c0ef81dd08921b7c10a80290056343424684b904ba333c0258cad02b2015c65d4159894223a202bc0570346143202ac0370b3e23ac63686ad1a42322c0ef81dd08921b7c10a80290b8a076c2dc805509ae343425c825d199e012c65688c70266078c513405580061a5c2cf88eb1916077c0ee84490dbe0854014803707d20f7432690d7054e333c106828d00aa1b2438d8d3680ab01346568c6d0d5a322c01581db096613a40998c9b14a6286c4998055013a0a4c0a781588a1b14343bd808892f3083c2af48eb835a000a36fc0030dbe06b632181ac8dbf167c01b86df18d923a61338d0091cf233465d48e3a1ae1ae243ec87d11c629341718a7491c70b7c1768a5890fb292453082f914b920be32186c90c421a1a3bec66b0d111b7e1288ce08daf02748ef459f806e09ac2cf46ad82560474644459f8b3e31da33bc5c50b7e13b22cfc0370006094c62f859f04d2318a2cfc30518ea1dc43ca8c7288d7097c62e421f8d2e44ba032c1dd03b605b201bc037043e33cc001877d105d00de10f8cf3190233c4356867719da196c01b8c61008601046758cc108f2098c1268ce919ae33bc0e690830172233467c887d196a4434032854108d500de015826504da121c12c805b198233a466b804b060a329467c86d7033e071465a811b006e167a36bc05b0056046c4668cb50b3e068c01b46778d5a00ac10f8cf3190219dc630826511c633040258ca48cef1b5c3568cf1043e33cc00185c507d20f742df83e30b72010c02082a71982098c1268ce919ae073433b809904821b7c91f84f309ae46fa471c1dd03be09941368259198233a466b90d7094201646758cb50926068c67780b9023e463a448c1dd0aaa065a443c221054d20be4178cf68daf087c67980030c9e192c36b405980b6016402b8ced19ae128465a46d7998233dc1318265049a33a46308cd721061b5a431c26d04ca33a432f8cc0905f1e5467d46ad843e33cc0ee81df0d5a00a410982150fcb33041268cd68daf1dc467c46ad99de32042e285b9088e33ac26b865d8972260a31dc1dd03be472a10fc0030c72190c10f86888c7317142df86650cd213b229dc47505611376321868c870b20bc448846c857b07741f183e7032e06740e28384844f125c158421f8e3e33ea001c979043e000c675804f008633046308265049633cc8eb8cd68007087c6408cf512f20f741f482ad0b8a16e42278639097a137415e82951982012c652804118c200ac0ed82270a76443c440888721861fd4115865319ee14a45fb8b17015e0544001453b89262a24679422780823184113853b092611ec67981ad19d914ee0258ca500823184015910f1102221c86187f50a76046c001c08900063c3a29dc04b194a01040d98c60857b16e42e2844f09ba087c6408cf5097a25e41ee83e9055a0af4020804b18c214ec31d8ce904da09546798cd70cd645e231dc53b194a0d1c31d8bb68a77329436b8cf6857b16e42e2844f09ba087c6408cf5097a25e401583dd07d20ab415e8c6100a2197429d869386921e9232ecc6119820984674453b897a18e429d819f039606f46788cb50922015c08d918f221d14ee0ed816e857b076c576803f03c63292142c1250972294210fc21f07ba0fa415689790a76343c1428c6f008200fc65792690b72171426e8c8d1a4612e46924285843e0f741f482ad12f2004c00a828504d634ca142c25d19a219242e283e907c609441338ce31a0619ac12082bd0c661a8446382848a77013c02189a119a10a4e04e810b0175087e1ee83e9055a25e410f853b0cba0a4c2e285b90d26136c63484bb024a1f92349c65d0526076c021803f0d26268c654812103c6286c0468a91048e096c12f81a119b633f468682c5196d1a4e2dc85c50086137401f8041052612f46928ca119561c345e88247194619c4431465d98aa010c020803f24d231f412f8c8b0cca45e463d8c7d190a0f741f3865c8a7714ec10f88e304d6322c3328c8b12f2004c00a83dd07d20ab41f1825104ba099c63f8c7d0d26090432486ac91c709444638c7e8d730974667453b8b8a16e426d853b023a0a4c03f83dd07d20ab435c87e58272294235cc4bb04d6348229dc25d0a7518ee0ed8aed02ae2f2a29dc53b00fe499c149897907ba0fa415685c503ba16e40ef90d70096192426e82670c761ae41288cdb1946339c25e86d78a522f2a31dc25119b114ee10f811d052614ec31d46ad8c520a1231dc8c700fe0f741f482ad0b8a16e426d8133000e12ec528453b8cca192434642bd87ce170c182853a843f))))) (q (q (q (ReplayFast.packedGroup 6 0x53c015807b005b18e40178059029e00ac08480730059016602c8cf304ca330202cc26b0d7100b601785c50b7e00b427b402f8c7200bc05c8c6118da053c235402d8d2e18e41f385c3021219c432e851f00b209ac12e8d1d193632ec667844100b60444327814f0056322c00e800d005a0274897822f045a0d141a38289195a1cf409e887f056603c43ff91770ff21f7444682930c2614f425981831a19016631c865d06b632d46768cf300b2099432d8cc108d2193c0a78893005602b464087f5001a00b404488630346329232ec65d04da09ac674465d91d233ca0a7c047029d18ee32191ba88a7499c66b9273198101960268064860b114c1828c6c8b3f1a14158445388a633841258cce88a709641328cbc860b317c1268c5c841b193422d41598b3e3482017c7f1005d053e32782a5045900be015803d006e18ec10685c503ba16fc0ef802f005208540a787e4805f0f8c01783dd086617142df844902b20c14498415983b60562182c8eb09dd053e049868b11d61c64279405592ee254c0fe8992805f16fc2e18801039a07043f8802f042a0c1432e855f029e23cc02a415992ee07e44a9414f839a16fc0e085c3060a157c2e28f11029d00be40081c1039a16fc2e1802f02b2190c4bc8f1082b31fc4017844908a620040e6888102b21dec2298881056212242478d2082b31fc440081cd0b7e16e432e8607056216144c7402f8fe220040e6880311d605640174881910233323bdc77b19b500be04982b1008600ba475c12f0055239e01e8094841b0a94106459f8b3e3472471d13914112006400800d007a00aa01bc1dd03be00da440cd2d049a337a400c0950fe317142df91048fcb327c3f28cf28ef7331c1268d0c8dbf194c40046d7949602d4531467789260ac229ec47b08d1144623d82b0800717142df853d09de19dc0018c8d0a22012422381dd03be01bc014861f23cd1ab60ee81df042a01ec01445118a2216e42e284d50006323435686778cee31ba356c3e907ba076c0ef803d0552039a33bc51119a2097467a45278552149a29eccf50a2233440018c8d07d20f741548527025e2682293c5c503b616e40ef80e501be012426a4511800632342e281dd0b72077c023851119c6149c86b84d501c233d433b812f0a7919de0018c8d03be011c2e281dd0a4e084c93780288a4f149c2e285bf09de33d40348c6f0a220944671453d84a231ba293c06f18de14f4288c5c50b7e316c0018c8d008e084c2e281dd0b7e077c014844909de000c64681df008e17140ee8213005211242df88c709d9000e0558003193a19dc288852718dd19de6718073005514460018c9d01561442229c1dd03be114a001c5c5015619dc63785bf01d613bc03780028cef03ac2e280ab0b7e14f4880802a8a7b338c293c25119e9144603480028a1b120415844df89320ac21adccf3090e33b215ac1f512850a1603d835a8237210443a41098212335c1358ce08213094412c8cf2817300ac00680b918ae01cc08d83dd07d20a14156810918c10a1608d802b0172315c03a8158823700ac05c8c5700e6317c630825318d9042626f9266817300ac0848c6718c201ec62f82b507c603ac1f482d10171042623280eb100502e607580ad026228ca056c02b015a320408d810918c201a464b40ad824e048408a8c5500d231e202ac2b1005f01540178479091e346a02acd051a1a120c685402f805e347201bc61d0c3e00a2017c4771a5900ae001802b015a00bc3308d20805f015401780ad006e02e41348cff060a10f469487711a4d02e60568285006d02b602a802f042a197428680b9015a0dfe23f848b1a0902b605c850d005e00ac3388241056600dc1bf81250d96015410a865d0466144468280ad0cb6018436b451183be077401782150a2200a401b802b118e0dfc09285c50b72015432e84d7097204d449d4511806e14343878003005e015410a865d005619841bf81250a4e14f205cc0370a1a000c0178055042a19740158661118e0dfc0ee81df089200a4020803f0a7a02e444090c304be32542888ca08a7b0104356450d800600bc2e285b900aa085432e84d700561984463803706fe0fa40ee83dd03be343425c8803089200a4020803f054e333c656828d1a490dfe01580030a1a00dc017802b118e015410a85c503ba16fc0ef837f0082324c014437f84be31f2015c37f00aa00bc10a803703ba077c0158d210cee11240148041050b097c003402b80aa00bc10a85c503ba16fc0ef802b008214f2015c03700aa00bc1bf802b0b8a16e410a865d09ae0fa41ee83e3054e19dc1ad82d70ef61ab407e82848d5b343412f8cc68a7b00a4250c44909d900ae144820d00561b7a106c041135900ae10a865d094200ac2458c8b051a333a015c2150cba12840ee81df041a1ab4224802900561dec092828d0972333c850853c8ef749b463e437f805e000c321837e8dbf322414680068943128464246ad8b8a16fc2dc85c3190e0a34512402f800600dc0178c9f0c7318e426e465d83ba077c22380430051167e23a8d0c89430a34663402f805e077c0ee90d70b8a16e426b8055006e000c2508c7f03be07741098041005211242e285bf09da094c286c661191512860ef81dd04260104014863b21ae193c32e8cdb04a61a34686445384260104014402f99ba322402a803703ba) (ReplayFast.packedGroup 6 0xf5642983d49e1f33b45ef841717d50b261918296814f0b240534ded882a1b442f48dec9de3204c40c834310823b061e9831f052d0da620b875706d21ffa744c2a71c5b193c7164e33862a0faa718c0470c9208ba716c041045d386613b87e09bbf1fa484c4c05902e214c197439987322fc41d18c0487330e4c1cc8bf29bbb42bc1994d7f855a0aa46a3c047041134e602380450699313e6278c111829313e3a98755189d34d620e868a9a6706740e84a1b87de0a62376c6ed143534b63a98df09a530fbc14e4d27907a0a72692c00d02d9348e2028bcb0f4903a6074822c986f005c00680e295a3008c00a80de958f08b4020834c8b132b1c2c48583186d2b1e5688581158d347653d86329a3719243228352949b29345e282fb1861345e0bd8ba49a23480c16a486190c2245a3b6c6750ed9343e10b821505a5342e31a8d0a99f71fa4388422d869a33ec1164903908a240a686c6ef0dea18ca685c2d524c208e40144ce1808a011c1a94cd785e60c045ec469f99ae0b5a08fc5dd0d7635ca086cce11119029e053869e820f043408f8107022637e2462c8c50a85341e28d85c69a0b1f9c3c249dd81661aa42e88cde846708cc4ee4d03842608641a74d0189e606542578ef099ff33ec22b834c98eb1cfc63a4cfd8952133a67dc34d0ca60d425e5c34f0c9e2f2a143c28707d533e601f816c99ef177435d87a486c7106442383628577105483a885b05760d0a671c41f19c533d613c829699e31b4420c907b0fe933be33f8716994f329c14b4ced882a106460a4ceb8fd624a2673c2631e7533966be8d6904c6361a671c7cb18bd32ce3328cb299c30d244054cdf8a060bbc20c86d11c5933363758ccc99bb0bf41808c308d271784349880a99a33344770900b1b253346668825904ca3b0266dd0591e7d329e10d8ca699b301a403682d099af1bd48d382d099a7062c8a9433d87ca0cf41544ac1875e0ecc5604a258802289415485b9068e1e924bdc41512f533466b5824d1af5326e200822119352aee1cf83b31575333e2fa87bf0f7a1bac4ef4ccd8de2496a664c4010e921b0c3cf4c9d8cce32743b44cc785ce0c045f44cc584ce09ac1288f46997b093c6bf4bc7978e18ca608c751182112ae37b81b70cea12aa65dc4791b5d32de1878382996b41d43ff411f9a8e377c08f8e3299531004654410d9a8e350c0868d8e9967199c3e04cb1846a0e7c7994caf8be213b2656c3e5054d32ae01e80909953088c322834e994f05341a64ca58a12328e33f8714994310647904c9d8c361a2264dc03d054d326682c921b0f75325e16b82d10ce2325603691a69927226c48a4b11884a2c42648c5e90fe9323e35184da8adf15bc8484c8d8dca1ca2645c87f20b2061411e9209116b01dc45a4c898bbe35ca643d21b030a08f403b8560990b1d8c3e04c838b521eb2640c3f107de2bc24bdc75312f50aee15d87aa96231bcc3768b1098ff1afc1554c7d895e1bac35047978f2e425492d4c7ba12a05d263cc6a30f2a0a6463ac21b069d31ce6648f6e98e3108c62fc6e518bd31be3e190c898d317d48e94c678d7643c2632c6850f15318e10c8bb098c312f47dc436386c60b0215fc85b108e08d41cc82be98bf17d43df42bb87a60aec1b34635820218d262ec1dd0622422a62dc22102ce0d4a62bc84110310afe77683d3057d315603b824097eb05840b4802897a30e6c5b94bcd82be00a239ec3130e792f2e1a78351009608b25e3c4af0d412ec6188802896231004845909f062618ca4efc76113bd2bbe2e084ec89570b4c55682d6850f12ac256828695db103c5b94aad80e6469a548c1ef03da01147c74a7b86260faa531c61b0c2e1db2157c2af06a9128622584a0944b10045124a61846a3cfa52cc06d0479295613e840100b2423c1534a5387a60b02528c0a7050d293618182f717b1292611082aa944b0aa419bc33707d5286e379863293bf1d6c31949dd8d960b02157c3e5055d26b636e86e30c6526a620181ec934717c427949a184fa0aa24bcc41923b5256620b905292771f9478c461188ea1842499c5cb210920b6007882c853f194414f47f58832439232ec4a90fe905662f2865c821304240ac47df884648023c9c0450fbd1e462c290f68d2b1e4c34a472f8f221cba3ffc4170ffd23ce2f691d28fbb17b43ee48eb8bae35ca448c079112123a61ff91fc91bf01ac53d48d98bb2418a234c07911b108c63278230867f0cfc234437f8ca20dfa356c4490d59224e1ff8e30911b1784923488180f623ca431c04f11bd0cc61988296904b060c47a82a6900307bc93280e28fff17a46ee429f88b6177c14f47f5a232135a3f8c40720c11f9606891f28fbb175c3024363a0ea1ebc3d585a906c60d0a3bdc2ed121d1ae625485dd0d8e136a345c7d1218119762b490908cb70b4c16b80a11d1118e62008e19069d133e26784f28c27177c0f7453d8fee136228fc6c721e1133e8a3807509d911ae21286e70f7508c602382a504610db626484cf0b8d0dae1b683cd06d511a60a0873486ff01341b8409d83ba077c04e42bd80f209c42aa82bc86b701a4475429389160ac2084c37f1a2e11e468340f1803a209205cc1fd151d02b60568a0f02a6287a056c15702aa281a04ec213008e00a2044c5bf07c60f9c2e1873d0f2a1ef202cc003005f18e4017810900b2)) (q (ReplayFast.packedGroup 6 0x15f45ce52ad8fce1e2a19ec401067927b62e685cb13d927de2b9857d13ed312e2b9857d1895441e00980151afb10146a1d25b0f4905a62018169009207a2090c121220e048c0968d42998b3314956825304d235f2956ccc51b0e093c6ce52938b9e172c51444d58bba1352765cd75252536162018c6306a20d3c1098bf49aeb3b2c6c282471ae93b2e12e82511d954aae2ef84d4a553076c2f085c6a54f0f7c1aa52a581622b5269ccd3901cd4a8e0678028a53f4a7c15841a78622069a950d27903fa15cc572410394620bc4940400f801e0034081529f8b0a362294ec1d703aa057c0ce529b83fa253a848c187212131866308fd693c316142be89e0979b01145e65299a03640d42438dbca52b2dec0fe8ae09c37100470d456b85624a540fe8ae315c22b942b58ada8c731914324861f1a3618e49438138817302e454e81f715b902e610180b8a52f050c22a529596f22dec5b48b7d16fe15ae3aa856aa50f00fc5e68094a4fb0c441aa5271807e0d5231ccce10c72039a78dc3af24f93bce93892869d8701bc02080929adb02cc0578ae0959f15cc5674ce5947a02d450c434180820a4219bc341066d0b2e18782ca84db3bcc1368d6d049a0994672426d9de609b412b8ce49adb35b412c8ec29de73bcc78d824904c2339278dcf4704963672779cef31d9a09546bb4d899b123c6c12682651b093c6e6ba82591d95362678d8dcb04963d62157c401009201341574d7b9b123ccc79d826d1af5362694a8d9304ae362294ac25904aa3dba2cbc597040a49e2949cf391b22092c76f529188be188c1bd528f8622057c0a5528d8c92083a65bc07100e632da945d251147207f450c52898806076c5d8d09f17620faa7c5c5870afa2a8a309c0d30c253dee7c58d91091a3dea943cb4705ba2cca942c58505614a0e2be8a3ea5032ccc1798a38a4ff103c1b34abf8b0e2afa93ec39f16d13bb620a8eeca4f716045ce52798ae62dfa93bc57d172549d60688138a4e717dc89e8a09040628e255fc57d157d49c617282f1165913de2e084f6959f15f4567526f8b0e1e2a8cfc5e50a8533be27d8ceea0ff104c83f8f20a29b18bc30e874aa18b104c5d64cdb87fe431466d4fb185ba3ec267dccfb124d3c26156804b1e11336e66d8b629f6309e41604cdb975a2eac8cf914d07f63bfc5a88cdb17be1a047d84cdb85d21b4466d514d97560ffc8c7914d167949b617482f51769491e36c90d122d213628e5c74d0a2615927c7c5b91f1e01628cfc3ff233d453610e82f51dd13ec636882e91f62472c7d2510384761bd416a4f8187fe29f2787d1030cca45321abc3571f023c3c920913c99bb21fc82c87b886af3c3c1ab924708460e6466e526b86124412923cf810816491a934c18b04720e22923cf8106ae076c84f85f50f7e491c3de4cdd877a3c3c66e8f74a4cf45a456281e886df0fac1b782d0a48f1bac37881db248d345e68b8b72a48f178463d52038cfe0ac268bcd17154d248600f8315124148063848f94a3fb035c0b181e88243441c6a281211b1d445e21183bca1e3007c00c8102a0c7425488b476f8ede1ef27c0cf0f23b53cbe1eb87a0997f32fc868879c9e1f0d5c69dc3ff2189335e39c831a998f20f414b4357975a34ec663888d24ca0d5c28f846317560c0c7c08b9f172e293622882b086af331c85680ab19ae202c0a690470d46223439f92411a760d5c5268b3d16c6418c4bf48f787ea23da69dc3571701335e1ab913c998f0d5c8ed48f78ba634ea1abc3ff175623dc53e83571dfe3c3c77f8cc707fe29f45a88b730da21d4c4bd8925124e217c4258a53846a0e7c5298eec94b308f452c8077039d0d5e1ff88f714fa2eac5b98b3d19ae43c420e920b231e2d8c10e87530d023cac79883571e5d43c61ff8b3d19ae29f45b98b5104f20bbc368841723f938860ec8ae699af1a8c35490f1172d23de5d583ff19ae147c77f860f208e1a8c21c8b51083623dc5b94cd799ae10ec1c7860f111a411c40590ad021a1cfc351814d01562cf45b1821d1c4147f64bd892710961fa416181170e2538861f98e2099b73ec411a8cdaa3bf0ea45f951538bbe058c8a951db970207e457351d7a0fe1ffa6f7cdef0f1537b613c8dec9de3063403481d49dbb0e4c20c8edc86430764778832103c9472e33091030c8a1e7a8dfc15d101546ee1268dbea11f0544847518f997e43443cf517787da0cca8a9c0d903d5420e1f683ef17750aee83a878f19060aea03ec47100f9376683a90830b523762897c5190b8d449661b8caaa23311447dc510f8ce6445a886c51508a214aa882c27907e61f8247bc6d105de2e5c4bd850311ed4406405926502e143de8c9874a864b20f43f083250531147e204851e8d9f10241f5467b8d9e19ec38a50e58eaa15b43c450d78d6a1b0c4ef50d38bea18cc4ef86f10f811cee39d851b0635430e20486c71afe05fa860c6bd1afe1e7a850c14d065d20462d98810a12314740a54e439c863e540888dc898231d4c60850838612420a847c155163d37760ab8ddc86d305ec1b44e198156086c4918e19054d42161fd8438a1071e3c3a982baa0f71d8c0db5063874a2e02830c6a30e21414e4918f20a0171cfc3d24f8f8d464842642c42319093c660ab88658e860cca193c5150a590c86193832110ca0a5a778c3f31de1214e39892570ed1) (q (ReplayFast.packedGroup 6 0x47a605c8aa7170245460fa8ae69b0b0ffc6c2510787fa07a26a3c3471a8d1fee035803f0ff53dee1968e5e950f07ec5744a81986a2a0427c8a86986b141c2808c3494f314142858a789a4b00646924e1b81aa0aaa6d1c3ff0f3d36163e987a086d30c241b44d438d020e7c3c64d398fd2235a699c2f9085934761ff87d118cd340e1c8842c8f7710943dd4ce1843a001a577c3a520fd195e3e3824486e71e3c13c886b0fe908ae96e8493090e3dda053c2290456003430b91a680a7195c20180a700a61c7c34940538cae100c05380530e361a4a029c6570fa24afc05380530e4a1af43ca837315dd20b60ed882c99170fa402c86a307ba0ab259ac5d923d5196e687865a86630fcc19843cb8bbe0f2a528c5f1249127862f491508ad7105c8f4454b87e62cd2226c41324650dce06580c10e4a1abc35d85e10806076c2fb83c3029e0c3c1aa813702c203f407d8a5124aa152c8ea859906e60ac422692c513c23622226c44d089216ec2b5928098c718743464bcd84be091c7aa40a7a57e029c93a86578fa2014c05c457192a607dc4a3431395d607dc55540a7a57e0c4c38d871d0dc61b7420280a7026e13942758d43042a3312053c3130e36101436e86e30e3a014c95f857101f603dc27280a70272195c26a85dd019e111c6be8c63004a05b467f49f7883225a219dc555178d0c4e95f833b089204e409b80fb01ee138c20283130bc2499440592c51b0a2f3430f87950d1a1c92189c3130d761e5467080e68627112439286690626135406791a0862710140738d3919c21d24189433b8fa20cec02992bf032a44fc07d80f702721014645871f0d761e546708d0311ea039c96289f70941322e392913f25aa19140ca80f701f602e44d4868d179b18943138bf493ef17c43c89281056127966d1848b1b951f9654d81f715b51e5e2c38a948677014c2fb85988543080c4a14053a57e1f0c029871b0dd21b8c36e89e507760edc202833b0fca4b0c09b80fb01ee13ac2138a2507d21e5c9738139179a0a8470d433b80a61c6c4f287c307761ba41db905913ee1c7495f857101f6029c213833b253e4b9c09c809d066d2bbe09c92be8caf101469c80e707be195a4fcc3d7070d27de029857109d64afc07b86dd0dc61ba438d87c313ca0eec0e583b70272202c213840513ee4b0c51283e507d20a843cb835493ef1c6c20286e90f86109c27286dd0dc61c74053865701ce135467b84470c72496a32bc405002a004c0249107008e496c2dc86571a39279602992cd0ae1278e56d87ff15d51e4e5b487ff170918e694d89728ae304dc95f456b8ad627942b489e28ad715c42bd89f884c315f457140538fa2101495f80530272490409b80a101f615ac1db81d703aa057c0c7863909521aec26a8cf7088e1e4c5e6821513ee098231cc30f257e04dc07d81390142101469c86bd25864384223929505624a847bd84f912ee10ac7e9456ba57e04e42b584a90d76135406791a10e4915ae95f813701f604e4202856b0be2069c25086390d7a4b0c87046398ad6490402992bf027204dc05080fd01ce011402381d719164a14765456b8f861f4402992bf0272490409b80a101fa109c07d876b253a482431c871f15de039c51282a11a6619141b8856a9a67101496192d51c3616cc2508bcc95df00440228d328c731c940a7929e834f057c0d34053880a4afc09c9241026e02840298639061e0edc69c86bd0e4a0edc202830f256e4b940c78aef0d1918e63e89241257e014c09b80fd0272028431c871f0d7a039c02392091de6334231cc7d1257e04dc07e87c3084e490402980fb02720284904863903964b942f881a709424ba40738047252a0ac427c80071de64bae6c7824b1e6d2bbe2f886690cce2bba974c0cd226e2892973c97703fa254a95ccaeb07de41fa31cd2bf0fa2490409b80fd01f6014c39292e50be2128409b81390142482431c868d0c4e2f340d38029008e4a5415884f925714b962fb858e80a712a435d84d50bba35cc02987249e6b457c5b84cbd997a3d041288d96997b099c65e42559b163cd412a8f68a5c7179c2f28ba88223179c523410b820e044408581191a89350621383ea8b7717c42ae4125825604946a044f78b7613da5e3c07908bd005e00b800d01bd0c4e10c83e506262f1a970c26504963d5296fcd9708f2366296ecf7d08f63e1296dcfbd08f63f22157c2af08b94a066bd8da32502372a96ccd931b1611e46c652d78c2e117a96ac4050f49391e2f38e46a5a70f7c1eb834ea5a3007c00880e2a59f091c12e8d82a59b1c744638cc4a587084c96152cb85ca41fa954c5e10f49350e95485e1089a350a964c3f922694ae695c80069aeb39cc0f18e1084c335d413052c789263ff2962cbf503d94b06960927286770edc213833a9af735ec804847b204d4b0e10b82a8a50311e46d84d7b890e124c7f84c1f8b9a172c60f4103a5020bf408142619eda36441308ede834f146c0d34cc5998a35ea541c5cd0b962a0a19dc40503b617841f5833b0f494afe95f87d1258349049454aef95de159295cd2b904b609746cd52bf8fa249ca95ec18308b6206c3288352a577178454852b99ed6363c12a8f36a56f1914324834e82d305a422e52b5880a1a4a959c5cf0b9a172c58b42af809e0aba958c5f70c1e28240fb8a1895ff1d4c57f52af8ae6) (ReplayFast.packedGroup 6 0x2b540fe8b3293e72b540fb8a9493db0fb489049db8ea211324e7c743126527367b2880a938f22dc45149c58fae147a4cfc27d05ad26662828993a5de1fd24c6c5ef0f71260e28282b092f30bbc20c8e848c5f106c3174977876a436a4b4c5e70fe9258e20e90a892a703441534947a5de457a411c3b511d11ede3e390f48c5f0ed402f42c790460b1c12d825f048e3d1a163c2c70492339a312d15f089743ac8ee437388320dca224c0fd05a9111e1fe888e802b111c2258015089213b42f88ff1056115c63548978894311fc24c8d9e888f00542504027891a0ac200ec007259e4baa00ac01d002a009c4c981db253e4b7200ec0271326422400ac027132600542eb801d24be1c6c8b6402384ba091c12f8d86802b00740138993243e00743728015004e264c96e86250c5e111c4ed89630b1a273c3b387b70ea2344c2f685d92129005680d8571004e264c224844b2256009c4c9801d002a008c3748947027244b407349478c4a18bc013899325ba258c2c68767039a070c463838912a60fc44cf898d12d23c6c96545718dca0072163cf33049a3dba013c02713da00743748571058e179c3658977125222ec4a3497793ee1eba4a3c5ff139a0ac23dbc9c7138918ae1dc855a8ae315c430ec4f9056115c60138982886b0eec21d431ba00e409423d8dc8858f007494e899e82133f547dc84791f8d03861fc843480ab3ba479582531da9009e91c801d804e48a402a80270c561874070801d260e264c8d292e681c3264c225844709aa0b1c1584055804e0c6c084857101c2411c02a40e18bb203841ee87a28ae30c6c01392dd0f6e15c4301932100a915c684a81db0f8a0152084c1090c5618742b886c90636112c22389771326251c26b80d325cd25de91480268ae318ac30e85dd0d910c6e0138d3b0f8e009a084c027021217d497e4109804e042496e86250c3a01541fd841f0d0e0ac42b88433039a4c62084d2dd0c4a187422484470d0e0ac4084831a92c74be44a94947803a009a498c2e9213103862ec8cbc804f266401380e10bda175c92f86a300b24252070c0e1004e1b2c4c9899f0a1604142f38a81088e112c2ef84d701564aac35193151262258c47c82fb107a38bc1e783c7053924c6225844725564c54351896305f61c4a070c0270c4a18ac37c92dd128e24c4224844b088e03f484684ef09ae17b4069899325ce10740709254928f11242258447128e03f484684ef09ae17b40698570928f112c22384d50d8e2b4497e85ed128e264a18dd29f0892111c803902508f2410a163c50509f227ca070c1cd026d009e315862501c217b42f885b30df24b74013831b058e387c02a42c78c56189407085ed004e1be427585bf12ee102409b87d718c60b1c2ad497781c217b496e85b30be2009c18d84eb002a008c0738134863718ac30e840b1df61b243d2914d0b25009e312862b0df203842d985ed132613ac2df80270c5e008c540840b1016200413e89770fae10742ad836f07d6475418d49779dfe25da070c6250c561be4224844b09de4bf407e80e1212a176498f53218f6e4bf298ac44b088e177c06e84d692ef4c544bb531f9502264a568c44b088e2b4498ec5dd09ad2a065408952a23b0ff42194947928e08044984a8183f624c200ec5f5089200742258023223a13b253cca8109fe29e298cc449088e4c6492784792637121c6d053198892111c7f78cbb20394c5e10e8008a62b081449852498f86317a7f8c58f1fe131c63e18c709b0b49246c253138d76411a94ec449089617d494e514da10e4532988c0d102694c3e2e9930d8e86424a96fc5e10816411c63392dea617102435e879e9cab102472a5309843a0bc476b52398bba48e296fc6bd10014b6e96f92db1b394c1e77d922b0d91336e3e38cdaa60b1f44981c6bd24210f561ea832e9fcb1a047f249a18d7a2682980cfa90f1910d61da8434a443177c9104fcf86ca3f3a96fd2df090e124c7db52ff8fae0d5a97ec1db0bc2425297dc30f076a106c1c152f992ee07d44a352f78d0249ba97ac35503960d3a979c8d30bfd4bc63d692efa1d617fa91cc44b088e48e2070c01d002a03840154f5984be091c7ac52dd9fe20ac288fc25f1eed318e20e911e939b112463189cd08ee123c244901c9fe33fc496e8c6313994bb62158f76a5bb3fc4244848f08ee189430e84490d1a407280dc95303f224c24e6c449088e27347f984951fdd2736241847d1ffd271e4e38451139915c62b889929fe3189430e844925ba3fc434690269fe3112496e84471fe2122c80d52dd8c4a187434692dca5d30fec8c552dd888e4b747fe847920694b7623f84752011318e3128c629af735ec242849b09223fca96cc5f30b8d4b5623b84831b49497e2eb925e894317b425052cd8bda171a65dc49319754afe24484771b5d4a7e301860121294a7637284ec997b17bc84a4255997a095294dc52908b138d634b869b05ad364630b86210d91185603686149a970ff46f241279b22049c08a8d4a9b2338d40878d90845708ac96c527b8aee49ea924c25f24914a1627c9294a4ab0ffc21952499b0a098c7b54d859faa096c7c64c3d8d021a1461e4be78bb23612396c2b717cd197e0e6809480c30184396428b8a2a0a2c922404b8096197a307c60f2562290a919d273227a290a887c449221d47ae94591db1485)))) (q (q (ReplayFast.packedGroup 6 0xfc3fd80290286157a798c6290d913c9692b85629dab102c954479d8c8a190c3ce4ecf87721daa719c1dd1e8e322a6c2cd85000d0b46210827d05a208e42048ecf1e8e07747194ecf8812108413e8c8b133f43744cf4d0b8842342a15fc415057d3b062b491209ca3179c8c64e2f82ae4c3a6f6c039253532ee2458cba86d30e541b445bd8f8616f24bbc41b12ed0c961f9832486430fdc190436f88420dba529c41514a50d8e3c78362966b0ffc59a492183ba24826b4c3f31bd9342e6878d0a9a0317c468044ab884a12aa15fc2e5057d0abe10682ae999f100c8694c7f882a4812633c4231fe10f261e48ec0936b49448ed49a18846333a4cdc5f323ea1ef24cac41b0d1526162f9895f87fe107c4aec7c724ba1eda4adc7c318cd25563e2921e92a710243638e508433257c017c953081200bc10c4953881226124a7c0d518fd086610b8219004a1b3a4a1c94307d51a4e21283ea8c5b176c75d42b5880e254a135c973056a253a012c6270c3e00943448055842a01541358f3f049a3e92135c24704be3d8a012c3d7004a18b430f8631254609ac2f08efb0c261b243d286930e9509ae13589b5125a1f5c2ec895b12e509ae10a86270c3e1a244d089b5254624b4316826b076e108437c899512ba097c7af90e3056a2552135c92d0fae1764313861f0d12084c1e1826b04a2091c1298e2f1aed09ae2ec8213042a266c766826b1c5e35a24cdc5d9042a266a717c1cd21fd26d649689b18f8a4a024d0d2a3125a445c951892d0c4e187c10a8689077a0f143eb84210bb226544ae899b804607341588ebb24f63d624cac62d0c4e1be4109824704a63c9487182b705fe26d24aec62d0c4e1be410a82131d9e3b34871870505ca26d2496c6270c3e0854109892d0d123c9c4a1c42f058d24b61ff821704323b544ca8e1f083e266c20f841b0c5a189c37c861f042a18c410987690d1224b43a98f311ece093482f492d93621b4482e4025925a250c012810512b90aee3a982ba93130e441849176930b1af4961496d842a085c9674965881226824a1c025020a00844a1896d0fa234741ff85e1260620024a1c025130a32f44c7841d083e10342f083ff0c3e18c4100899b12ca26544a185e70da2142c17792411c5e1a8c3a587a4930b00944b6c98f03f6253a4b5c5e712f1009608280210bb226242058025225a1f3c6338800804b00944b5842922ad25ae4c4922d12d600944c492eb258a25b431686270df226544b282ff1336261436887431f5925b64c48cbd08422624916896b130a00944c4863125d64b1431387690e8626544b6899b06061d4c7d94025804a1f4c4b94025931222342ec8013004a4be46f18e7d8876233c73e52f993124be444652eb8c3e18c497552f98c3e18c48ab92eba45a1d2a973c83b0b8d438e4e989b30da2275a4c4ce570fa6438a4aec973125a08144c7495b9312253a4aac95512b61b444ae4d819b0209346d9498987e20ad475d898913364b761d7907ea59f109496752d589f60ac2017c02f258548d62f79234a59f1b9c16952cb8bce1eba962c7c511194afe2f081ea8f631e3c83a885b06860d9c2d487b0a557087416e8ee89e4f004c10b801b04320ffc1f592ab1e4e10cc1dd8094a557085c10c83ff07d616e402c86a30f4a187c318874aa547084c10a82c7253f189c30f86889e4f084c10a84529da308541098ed11dc9015610a821300a93b4679382531da13cde79b824d1f194a0631c898ea1c725cc0fc894e9bc313ec2288ffe9aa335446f08e6b091a398a6f0c47b090239926a8cd531aa211d46aa47b1856e1ec265ec1db0816427a350c7d70f4516f63578cbd0f7e16cc2de87a307b61a8265ec3d707c21e8c2db86a0824b277c871411d8ebe48e2085c42104fa0b5c0ed840707d60c5418b8cbd018e035c0144107820e042c0928d49023a378210fc2d7043e0b426cfc80912c535ee6bd9281257e4b546cf529d861e0edc1a845ab898216ac296528988a217442994aef87da2bba943c2df121d497e3a189e0a46f48dc469525da29a1ef292dc7430a5d47d63af87590c6532f613e8cbc933f09f44cf8cbd85a2427465e82a681ff09f406380ff23e912fe22884bea47317cc3dc521f8bde17643de914d0f7d45be37886eb0c65005605080450029453633687a30d2e05d289bc6970cde18ca431c4d910c6001a890c5150bca151287ac5d70c1543860c3818b1a25435e2fa84af0dd613ca86ac04911ea0dc450ac6510f49005600a8a14a1a700549624d7d802a35f25d8c0151761426600a9288a12b00549434bf5802a2fd280dc01521ad3fc600a90d29a1700546854d0d802a3432376c0150dd9333600a8ccc9a03005468049ad802a26b2667c015199d18d600a86349623005458849df802a277a32dc0150cb5087e00a821e8fe300543f84f8f802a4972358c0150d613d9600a925a9e8f0054870493b802a24ea434c015226d131e00a84c682eb00540ba4633802a18ca014c0150051018623f90d500c120c60df8868870f20c41c3823c992b19ac64a4f3393e62cf2795c49b0561121e24382b09ddf11fc15847678c2e1d9a76acf8f07d53a161f283db069937ce4fb8b3c9a7737cc003429b843a0a6a689c015018a4a8a673c01501963bba65ec0150c9e087a04ec015013a00aa568c01122dd2a0694a8b9693ef) (ReplayFast.packedGroup 6 0x69421f8443132225444ce82010bca080c2e5892f12ea47444c08545113e23ee8db84c0913f06944c884ff19c6265a2a2c43f088a110444f88a3117e22dc2a281a10a590dae11a836a918b06944c8487d887e1114221887c916714c445988bf13d1069672c81a487a315b427a83d11189225e33f878489eb1e3c2228441088617a43a884f490fb174439bc4c1138e14b224fc7d3238d06964ba849f24520ac40d285d90e6e27d42098a0113de255c87f47378e6e48a44ce47378e6e45042b38cce8e6f45042c68ce7093f069439b89410562202c0a6849f1e3e24e4284830313d619fc21f84410b02127444a8897100e23ec2988cbd0e2d127e0d28737245227d44a082b1082628044f7867f0bb610fc22089ab21fe3aec2b389490762270c43a8899010e127a39bc941056219fc37d85db03b610fc83585ed228212a42e3922b215a202c93281430192009443e859506f6072c30d86230e661cdc8f386871f7a404c3ba901490fb1bec2148a510fe604044a5830310f9252e21f84411f0a2adc7bb494193e234044a5894113fd252e1d883a5129648b44dd4941856216044f8906b1a0226bc915894105ee202c0a683ef24522814209843f03fe10b44a58871245a201c4dd87430a6134063e7931293e306944f887cf2111255e0d2858d129207d44ab4c9f80924202500c577118921b62c082b0834b21b44cb8f2d140221b40d287fd1409069664f85d90349339e4a881f51289327e43689969403280443689970bd6458a500c56710da327c3fe8a00999f327c4c54ccd88ba116c00692d6812301bc0484cbd8d46258639f8ed490db25844978303197a25444be84fb087e110433f8ccd093a21b433f8901122a33bc3518ed50e7e0ebc3c64ccd8b02261a4b0ccbd12a2102c4be84fb0bb610fc78f81ef12c202ac35482f9098633bc44d8900997b07d44a285d921fe159c2c692291316327c4ce4cab884a1fc264fc413118b111422087511e4217a446247df861e0edc3ef4c7b85d6243a433c86720a5230646088070a59319e3ea908497eb102c3f84ab388461fc22cec3f9226514c6298859d0a65115e187845706a927f635e87c3208d27a62ce859b0ea2150a4efc39b07420e5c55949d780ea236a4e9c5d90f4927460ae87b493934a1415849c387de34ca4e0c5e7174526fe2ed81a4937b102c95d49b78dca1af4393495d883e0ffc2ee895c9367094412e8ed285b70f7c16d49b1884a42a241cc5ed107126b60978caa8027004c7ac42d180260b424d2c0131c652576009895c92bf004c4af4985802626124cdc013133500560098014824b004c09249a1802643824b6c013226d2556009916e925b004c8fa48cb802645323f8c01312a9042e009810a8f6b004c67347998026344a3bbc013199d1bb60098d7c8d63004c84a463980262fd231ac013221d18ce009901a8c63004c63346278026343230fc0130dd913ae0098ccc898f004c68042d3802626b2150c013134109ae009863484a7004c4ef4219802631ea10bc0131f1d085600986b08427004c7b241c180263d1a0dcc0130fe105d600988ca80ab004c263402f802605d2014c0130c6500960098028804306e43d0401b80261a5c33684eb20c5004e02a80210f9e009400d80130c3e09aa010c0130036187c150401b842a084c00d4013842a084c009801b997a0b1a009c013042e015494f861f1fcd004e0098213042a08646bd8cd10382073401783b70042085c00d8edf049a3ce210bd241005d006e01783b70426085410c8d7b19a20734169861f0382004c01086270c62006c10b87690eed085e02a87c92501006e02a86270c62084c1268e8106ca006c1294021842a015431386311e763e5c74a82d306ca3e8c00dc7c30ed1004e1098215043235ec66881c1039a00bc1db801313d21a147cb858113f9004e10a80551af6189c0098217003618c401086811e7633cc7cb8e9505a60d947d187690f6a10145d842d3937e16044e042198c3e1e644e982d305ea0862169c61f005e0edc31c8055137a1e644e98681125a26cc2128215042e0b4c3d9821319a23cec7d181c106ca3a52496c21522251e6630f802f076e18e44de80550026085c00d80210f9225b44d982350f321ddc3da909925011e6616e82188eef08541098cd11e7a3cec0e687771e7118e64de8627042a18c44eb87690ea6094c31c8fa3049a3cf231cc253042a091c12f8f6084a708541098ee71e52094c769402f8426085430f802f00aa35ec10c82f513a60b744d98639193e26dc10e83bd0842427c3cc89b71da21d0c4e446398c3e015438e83bd0842343a30fc055085e3c9a017c9b10426187c94f802f125a26944e989b7043a270c3418ee08c3f187c4d880550fa21f3c4e8880b0c71187e02a8627042a084c0e38cd1253e18ec3e8861e936301543138215042610a44d88cd1253e18ec30fc0550c3e18c43e792810e963b52198c21d066126c60e3842900aa202c4d88fe78f9e4a024d8c429038e202c0e68055136210a48d580549af70bc410c405580aa32f6313861f0d1925ce20c907c85430a844b94025804a32f24c7cd7b05610a86150898e8b7f100c30943e387c616fc3df4c8981a632227e0c3a922cd31a63728c689f673f047f3848b1fb13eb62ee87a49ecf416490d87b89ec71d4479085791bdd3d7e18a92189eb3)) (q (ReplayFast.packedGroup 6 0x18948a1880b215a3c140a680ab1556260465e896a8c4b4ba460c8aab0c4a2a6a260c2010a2641ac2fb84c1152e2a8428089351e0a450c55585e712d224a445d91dd15451306289906b12ce42b449a8f05018e13045a58b9b17262e642f388a593f625a2260c50109822e8c5d08b4d0da225a41778ddf124d1306280880b02ba00940c6814d126613045b38b430bce112e22589688983173428090ad0156202c0a687430a6622e440388a511a647742d28a4d098114ce2be85cd149a14ca4c0c5cd0bce337c4b491b9125124ce2808baf16a62d9420c85f1156d144e939924120d6144c5418981147e28f45198a3507da15f41d287431266202c4fe814d148a13fc3bd887110ee201c8ae4933a4e6144c4c08a3f0afa28cc2088a3520d628f44c38111148e11343a98a37031e202c856814d02ba031c01285f108e224cc27c8a3a930328e4289d273248208149398981170a17cc8358b7b0b9a14045be898716b2202c856837f02ba031c012818d0afa1d0c23883a9029a2bfc2ae85610a261d3429790330f112bfe5bd81cb22322de24c0d06b040a2dec2e6850116fa2d1c4c384190be226045ac880b215a05340ae80c7004a063455bc4711267179c8ee874311a2234c83a88070f5a472c49949818be2179c4c39087034e47cc2da80c7004a06342388565130216ea528c3c1223928164b484ff25dd280e4c587d3174a26764a2873892973a147808352928b262c1ff8a410bc2252c84390b3101602ac0a68a03242229f4351899d1a6a4c144a28b71167646145b0499d940622344c585e12422252c8438a41133a28148e388ec940b262c520894b140639fc4ce4609887617b40e58608933b22342f0921110160ffc53e833f2166076c6f282a307d6107c4ce4a039296262c223898b0fa21f1c3e9899d1481280640080a307d60cfc49e8ed513ff186c798499d974a4b8c5d3899d173a27ee285844a93eb43ac4b4494b93160ffc4a584390876106c08683c09297262c52087d312962e924f8c25308d526be00c800d02e1267679a8ba8931729044c5899d16fd262e4c587fd13e242b4055880b029a262c52089af16fe07fc5d38b3b154a48b45b08b9d0e860e944bf86a9172a202c0ae81db0bb217b48e384a90b8e0ac414f91bd06f6142433f86c10f2a188c343903e93e3262c520912d16fe07fc5d38aa5060648b45b08b9d07da0e944f881a5085a21cc3f382b10cfe27aa4f8c80b0f8a23640e58f7493df1f3c96f49eb8b021d0c3c649e98b021d0c33f930092371b2c3a6823912352766354923a93ab006422f49cd907a0f22164c83d07da104413c82c92209272e06b8024888b160c22249c781661aa414e46a78d861ad4014467d8cfa1a9c38b49b9985e1d4c60149af937226ba4ddcc510ea6304a4becceb0f591db64be8bd68e7329040fd8ae4895709f425541b183621ce43b649b985ee0bec61649af97860c0c5ea49ab8d5233ba4d3c07b04d926760fc8ae4932f21e44c8c39b0ef5262e5d28b7f040a29024c3c40723f926063a6856725e118962f3862492c712a40db85f523c2171a255c6f70956258a4bec753177925d657f8b2892df1a041d4878c929325245d4496782c6035c88340df81be25424afc09904d906962098ba88067069401949578cfe1e2a4a8c8eb2172433a295c44f0a55252e1008aa492931d4c5b8494585ce0bcc5d94941816a385a49fc68123f20ea48ff4939843a0a5a49ac5e1260924be3e888fb821a10ea3f8c4090fe123163638d728f7f1414651444582aa496a221c7c31ca906960d288c503ee25140fe89750f7e2674222844324c6248c8af896f0772106c1ff8437226a1f444b38969132d1efe0d288c503fa46944ba46db81561a8c6b946998156323a2dec7c31e5e317a1f1c5190e7908663df83e307ae08642e386990f450f4636d85bc834b06941e8899090fb425c4c445918cce10fe45f868887a316441e8429f881610fc14f887d257d036606480d900491ece3d988ca917f19143218ed4916711c42dd45918afa261a220c27912e510fe02687d921723b521e8c8b307a223144a885e710160534220843f088a261c2e5852d100e234c2ff85010b2122ce4628951040a1106497922b088121f647a8ed487a323141e8895110fa17844c2899c90fb0f444a88975040a080c497880b215a48ac4ce8945130227444c3887d09fe265c372924a87a30f444c548a38bc213d23e5c41f0f96431a43ec5cd087e110c47d843f088a228c45b89cc87a30f444a844f58bea257a1e8c3d1118a11064c3880b215a0534055898110fa13e44be43d1a45613d445f8d1d0bbe421c405814d07a2179421484b3087e11144c385cb0a5a201c469859123b90f460d2843f088224fc1ab89fb13721f1c501874311660f4245fc8c5127224d44e585cb117e0f444ec48bf8b961794205843f088a11044ad89d50a1617fc46888d311ae22fc40387e9233e14ac39f8ed502fe1a8c4d382fb0ee21c5a49cc205125d13d627a894491831cfc0bf44f589ea261a2c8c98112ea474468e892f0a16265a2a2c5f512b913d60d284f513210dfe20585e121aa4afc026837f06e2193476a44f58a8a14d40d2843f09ea23042c88d089183151427a8535034a11042c88d19214631ac2e5843f088a11040d481b311823b0227ac5cb09e9227e037909a8a8b) (q (ReplayFast.packedGroup 6 0x2d1262ac67118a908965a48451169900a60e086a7055a0aac1408869044a00a25e1c587152d2ad627f8501142d271e5cc8505170d0b2e6cf82cb04062a823ecc04d0fb126de17d89c6935b00e455a42cb89660b2a45ad1931169209e38688268b3b106c2ce47b18f8626da389c40917851ab603489ac806b1ab401a463d8c7a37b219bc55b04fa107464583fb066d157e20c87b08577105415d42cb8e26367c10185fd0bf617dc93980b9152e178420582cb10163bec856841115462aac0a68a9501560fbc378827905be2a6c2af8923125220f414e86a3201646e26d0c41108262d5239ec7c307a210146ca82130b6a1e7c35b8217125a1cf26cfc713056213e45bd4c8f8be2323a6cac40504261e826becb7b09fe2e0a6bdc2e917051f6e2e685cb159518a63eb9047111a192c36486290d361f6a693c4050e921e7a60fc6a9183d321633f845109451c4e389820324e602e455085cd152e42b477d8a9505962aac2f384110bee1bc454d855f182724a445d8abf9f1617fa378c39b22be41bc49042cb952e0b2c54d8efb152a0b7c13c83ef215a02ac55086f107361f0c4908aa910e21aa469349f593ea43e2490c3ef250d22a643c877a83d3101c06881e9026a03dc07d86388e271c4c05c92730bee42b41659253157e2d1c5bd8b850b9a10642ff884591a241d42afc5f10f5e1eb4365874d24961ed40c8851b0b32157a165cefb215a102c2f881db08463214490878305964402389cc1324e617dc54e91e90bc242b477d8b4716f62e1405580c11666161c2e686f10f862e0c35482e31af617fc2d284c51152228442288f91c4a1c4c1f986cb16b2492c3bb4d7b91ae1fa46778b788de342b40608efb0bc2411c446864b0de21b2425786eb11c21ddc07d82d88de345ac3ac86f0983f0b8c3894c13983e353c6098ab89a9f2da46a1c587128f179c4a34c138bce457c49488bb157e17fa048cc13012134ce31c92be982700f46094cb38be238724b6ccb3087d22d68a7896c8b77107413e88b30b7622d434f469d882e1a7264dc041007e3a1464d487f830a17c4142887f06ee159268cc119000d1a7620c8a5a8cdb19b434e4825830620941544697a08e178434b4d139b923ac40d18e769a0f1c2c8244bcd9a0e158234bc0210d4d04ae34b86650e321be208ccbcd1e6d044e7218113025604646a7432986523dea085cc630472042a19bc337054d343e1f2814b10d134362f98c849a130f0421946918c361a42683c5190ed11f6678a87d90f4909360c88f5e8493001c126826304923d52126cfd5049a3d12675c27d07f63c5c858473b8b861cea45ac4e91b3d1bf637e882720761c1482248278e021c2c81e423d83ba209a0c2c1852412416411e921b1169300685c90cc8d3b1a7437c4bffa1e2003c0b8473b8e760faa378c3d1125a00a43709238891f126c2478da0823b1bc408e4bfd98022ffc2288bfc962317cc91746b58be61ad43618b11125a43a2157c45b0ca20aba673c413081e2dda66ec5dd0dd929963fb82aa82273e5471b81131b2928a60218f1489c313843f94a1383ba341a2bfcaa90afe2e82056c0ad1452284c0a88a648d2709f434941f1880e00944e5816303e1333e53c9038991f3c342b2431986324862635c18d031231aa5f6c6b511c23b52558cb110cb5277e5f689df07620e945584bed93be2ae41d58bec984b142c2808c2498d7272c85640f18eca1d740784c51a49e32ec98d8fee982700fc95f4c038d4e3b525ebc4550ac92f5627b85ba8c4b063431249cb818e272a5e1c6bd21392b4e2be858715a52ef618a86ce9767223476a86bd0fad2ade2be8b7c940b172c2e68b9292b30eec47448c19182289a255c75314a506f62fb81bd23d6183c4ac8a050c5612aa502ca050bee06f48f589590be6107c30789fb148a28cc3e388e90cae482c3de8a3f071e28dc51a874d0afa21824acca050bee06f48f5860f13f629140888a47156e156c8f6862b071e28d451b868112b21d0c51f4ab7940a291c2fb81bd23d627ec5228a3312d2249c3f486d114660ba434089830e2928160fd85f7037a47ac3078a050ab647b4315838f15b22b6c55b8ae90d02469457585e712b22ca63a18ae2956f06f42fb91eb1a6a28160fd81bd0bee47ac56b89fb15d2142c5028aeb0be623a43e3865719ba2b6c11a8f5690c31d0c1848d4310c23bb2502c1fb15ae27ec574850b0bce25a449488bb0fd927ee1fd868b0d7a1f4498583e1055210ec1a38d7e8fdb477457144c1a3ca09ac63141bd898206f493985338ab6107413e81db10164994367814123aa05c20dec4c1037a2adc4fd84c104fa41ac0ed8a39147a291451f84ff101642b4920814d015628d41d28743140a291c21285330d9e22f418387ed22ed2ade2608ab7037b18ac8f6855b083a261c13e81db101642b4367815d037a072c8e480c7004a2bfe2388560956f08144fd84c104fa41ac0ed8b8316fa2dec285880b215a49040a680ab16b21d0c5028b85084a1b3c0db907b239128162e585f70f4e179c3eb91dd208e234c35191f693f7101c260827d24821af46bf8ed4930313e487c462583120092289c58725dd130628984c10c4925ae3a18933a2be1d4c1cb8df08c4b41ac5418a3f147a28cc2be89351e0a29140888a05148d1306289906b0bee08042609241152e2a8455185011f16) (ReplayFast.packedGroup 6 0x3c8446483ab24de0f3c382829c87433c2411292e3073a2afc2e6857503ee2ba427f85ff11a241d44b48a5515ad0e76112839d16fe49641d08b84953f1b8c39443a1844a0e8407e86e905aa22040ca43a18aea173454f8929117618742ff439d873a089469a83a0959303f4004813687430e842ba85f7132a1dac0cc8ac916ee05ec3aa8cbd8b263aca564c1990aea0ff42e685f70efe248c40385e10fa2202c3d0814d0e7e164c9228eb502f62dba3bfc7ff0efd0e865d48587132a2dc44a4915f074224943f387890e7e1f44446439d844a34d455f81f715d62b5c650892510be0e7456c8369132a2b6a1cec1f715d61d4460c8adb02f60e7255fc1f715c92a7e6508b4694f71d545bb477f99422d12112c5b91542080c11285b916f500d607e86e9032a1dfc01a82d4844b08942dc8aa0844b16e45e185b9044a46945cd4225844a16e453d8abf056a2cdc5cc880b029a28144e385e70b0e17fc54f88d311ae306442887e916ba47e465e854a957f16e47684a9f9a862db2432c3ef07da292a3dbc3a107e60c240aa88648b731edc93987b7017216e455f8ac915522a748568efb01562a5435482f91f16226c54f8901920233ba6d1c6cb1a192afe1128b11157d1ede1128da30be61bdc3db4da3844a16e42e68aab157e06f4504850103f62a3c1fe85e110020a0c7c58845128e2a6a55fc5b9044a3a5455f85b9152a2aa474290ad0156368a742c5b9152a2a3c05a8da39f16353e35484ff1a67226c480854a957f2aa427f8aab0bce173455f88d120ea457c78b8a9a8c77364431d4a7b844a3a5453d46518c9a19446d14ac989f213fc5644c5d82ae483a558ca1322011ad636586b48b7316e45588e8524e52ac655885b915a606f410084ff256249cc52385cd044a350c51b90ad24ca038c1418844956316e41128a7b9a6a49ca4d7c421226516e610185b8933f11445ad46b581fa34422dcc5b9135e2da476985cd044a161c1d086b5170613fc6a78b85224606dc59990ad0e9a0ac435480ab0cfe226c48a878a8d6b08944d785b90b9a1ad46a78c6f17091ad627c8b788b73080c2dc4629a1424afa2dcced3135e18a437d82250bee16e2314c9af044a29ec5c1461f81ea03e401240d18842076c203827d01a2267a2dcc42103b603f483d82d10c51115e0ed840b08420c3c1f58283235e178411d82390dda084c69986390d6e115a29fc409084a09f462e853f0b72016464586a3019a41c43d2865b04461d1c30f453f884a09f435a853f20e203341118ab09da726bc05c4b118f862c4274ac22514f703f43748137026a492c4734a51874e459a4d7c225083a29ec88e85cd1da60ad44d790ad1c6602ac7c58a51256a1a8c74a84ff1136240470e854b168138762a58e1c9d2b38cc2e68b751d2a2eba528c22514f626bc20e8a50935f089460c9265101626bc04a91b09e5f1fa42a54f2789fe2892769c225083a29ec88e80fd0dd2204409b82d50c2a119a15ac27d056a034419b4a7b844a3b4c0fb8ae914aa46945754a558b0e13fc2e685e71a8617fc56d88d70fd203f41688ad5144b1aa42a5c2f522e90c96428883d05ea0c942a5421f98ba289435186c300b2295453d81c101f2087a78bc0fd05a13c260fb8aea9da70894769841d01fa1ba49308f01826a04dc01e80e69da7107413e923e9da32a840fb8ae09d0b38cc9584c1f87ee02d42bfc6a90afd0b2e47c8b6a844b08948d282ca8aff13fc44d88431c49144e20a857e844b089460f85131695307e1128b9a978728f41008aa08aff08d47d845138a2608945504513844a144c5cc89c712d224a445d85e723ba2e4a289c22503ee2b8416587d1126a202c345888d08762cdc0a6841b0e7e0e3c0868b6d16ba0c241f983330576213a112c51316aa144c7608513152e3a142898b5303ee2b5c77d8b2d0d5242b405584ff0bce17345e185ff11a6228411284c28a2715fc55585e70afe3a1428981bd152a3b44569c5f70f2f450c52245138bce144c2e68efb0f2e15fc7428aa88aff15fc1008a471d0a2ebc2898efb16820b8c35490ad015613fc5698c13913624045b5ccef0561226e2e688bb11362daa2bfc5e704023a142bf81bd148a3b44518457f8bce144c2e68efb0afe1e5e27f89690da2249c49487e91176307c3cb85fe8aff144c8568e850b9a18742bf484590160ff40ed841b0b3a08f4880457f8afe10642f385f71a8617fc4228b748a273a142898aab0bce173455484ff182625a2289c1f70a253b4627f85708a2717345748aeb09fe25a42f385129d0b0b2c742910b101605343e8888d0e7e24d45968b55218e10ec20d838f021a2d145a183f306120ccc8b9884e9d832a5c1008a32996707dc56b44f78be232cc39985c71b2a0b4c23784f69d0b3b0416587d10bee05c43e8843b0d160f8415485f71e661a2c20d87d11d0a2a6a696cd2d22bd3b0616587d10bee05c42e681f70d16106c56d8aeb1d2b161c6a3c61d128d0aa63e883ff26161af41568d4705513a160c282dd14c13a0616e8fb49cff16142ff47a98bce4bbc3d44cc999921d1c1698726856b0ff406882b51e12441a1cec39d06d505c644685e10be2431c233841b087649942cc834902e2452442991cc9c8710643c7926a9c6f0f843454e338bc2261270ec9471661385e05992a49bdb07dc5744ddf8d961a8c3934d9f928e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x432c1878cff0f2a380a711c6a905f233be43a87e919de2e32694c6a9016a0e945788bc99a7a2e7a578c2f91032205442088711a520f3c4e142cb85962cac5ed85e1215a202c84386a9015605345fd8c4d12db0be471142cb884a17d41658af10bc2202c843837f17762f4c1d28bc912da19fc22885811f7a072c80442cb85962b9a16bc3ef142d0b2e35482f90dee03f421282d7107a0b2a16bd0ad015634a413b82d698eb31d41f881e11be62d4405a86a9247620f44388411142d31d65738d950bc242b484380ab167a2d445b183ef0d5248ec41e8871162f0e943bd4989a47647044c448ed90e2285a375c15f02ce0092366c83d100e286c63a852e8d4b1d0c4c444eb8bc2421c82388ed11190f8e37584eb12aa24b41f1427f84fe436234ac4af20d1129e3408b1684f7129c36686a504f61a5270ec6d1095538362ec8e489b2b2a9c72c87d89afb384c48e90069a8711447064cf585ca4b7266fc59f0f191f663ec87fd154d285e17890e68fb32a9c3ec8cde923f17448494917a3260dea3eccaa1122e285c47185db080e07b415887d9154619fc504850308a21a3c7ff43279e42247c193491795522a7455092291a862a5c20485d91e3e03f487f82d10ace339c54d839b151e0fc4555875319ea1a8c4e9873f0f12242c48b907510f21eac380842c99eb0bfc67a842c9a87350c35184090bb2274c39f90ff0ace35f41f883af05da243c43987e724061e326becf1f151d350e78f8a8f07e20ebc1768cf5121d25e628189788237046c7124cdf99be2a8250bd155142d337e5548aa719be2a72699c5d124bd337e66f8a95075e1aa417c84131a6333d44e14d2790e22482454c3ed074a22a208dc11b124133d643a87e916d5337e9148aaa994f42b435180ab1a51130665381e48283156c13e841d0d9e42b4932880b02820ce426089ca8957249c425892510be12aa454c8a9125532d64eb84f289cf199c27343db87b60a0c4004bf784ee26ba10bc2170f4507be20189a902c21ed40f748678f1e145443349038e9a3bd2391c7c30e450a6e17d8f0712060a6a2b5c3f50ad50c9e2b68326977b0c3c1aa4b2d8fa6387a4bcc9790b36337a58bc711097624c219ec33d1afd296e20486c30c8a1e9252acfff206a12446df4a5384fa10845de49f185d2294a421c1db080e1a4a1e3c0d1078e0e361b488a3108504963e183d11b2a185c092423388461f04119838c925f1d6c12982171a4d15be2b78af702aa2c5a2b7c15102a62fda092c6e102490da60688b9b01a20da41e3c20316f50da6068822506d22e542f380d10add0da61b48843125e03445cc8bc3215a3bec0558b370ea20bd41d986811ec649bc1e783c7121a20f414b8c19043a2d72497c0d1044a2e522b7cb6d0ffe05ec3ab8925216e15bc5c946298ffe05ec314436981a22e6c42180d104060da44978b7a86d308940688b95040603445bd8b5d06d21a2c20d8b6c922b0a0c012484381a23b42391c3d10dce48bc4f885b30d6e1e74391470585ba33d231ac3e1218116f61788b3e898b102c2f087c30dca16f43d1916b0e62085c25ac6670e510e9e5a982f916590a861e887c313e21adc3d140d184060342145c3b510650346100891501a208942fb8a5501722ccc5bf8575101642b40a680ab05422df41bf859305162e0c6be86a91a650a2e2f085750bca076c2e683d10f86365444690471a5e34c480686170e7e1a8c14584b509890a8648a8a55017242b4055822516fe15d45998b5905422e0c6be86a91136215c42183a6854302e41128b7f0aea03442fb87c3111a411c32582a10e0a0efc2c98fe0898b17342ff88d31142131425285f50dca45ac31a84ec94ab46940684a2584ba3c8a48ac91501723bec51c49159e0a0342382c3ab16b1167614189ae81a3080c068439d87ca0f6c1a8423d87a60cba068c20101a228e4068823d0402291a11ec0d1047a0e721b7c41b06de495211ec201044a25142ba823d044a251451290ad0bc20ff440080a3015615d40ed8a45146213fc354889b1252245442187ff146e16743828a34944b42b49688c37044a25142fb85930fa215d40cb89951d6a05ec51b423d844a251449a926510160ff42f385cd148a13fc2ff88d120ea1ffc4b48a371466106c13e810b047a09aa314c75723050e865ba896914b50e7695880d1873a0e8406882251df62ebc97184ff0b9a2ea42ba85ff11ae1fa45128b40856b3cbc46b40d1873a089415a80d10bce17345c184ff16fe15d42ff8b69196a2342068c2b507420e7411285e70b9a2e0c27f8b7f0aea17fc46888d720ea1fa44b48b4701fa034459986a914a90e9e1f982f5074e0874909829901560f4c3144a5581fa03442a58b32856b0e841ce8a550bce17341128e8509fe350c2ba85ff11a2235c83a87e912d21ffc5a282b516621aa470e4d43844a173474284ff1a853a165ba8ba70ffe1d5c0bd8925216e05645d04a5587420e741128efb07fa179c2e68e8509fe3a542ba85ff11a2235483a87e712d23b4c89a838f14a93b4e27f85cd0bfe235c3f48a2516593a5627f83fd167630645b0926719c13a1677d83fd167e3a1460c8b6524ce08745644e85974e15d459f8b5305ba10640ed87511e420ecc4918925107a1f9c3c490ad0e7e02ac76a86a305460a6c2ce8b649a87350c5b84a558ea24bda382c3f30ea2) (ReplayFast.packedGroup 6 0x11aa161c2f9074608744f68871107a214413983d3065e055c5cf427394361b6c14b4257846610a401885dd05f2046c6408b5104f209cc5b18b9f04ae2e94161886f218a285a12bc40504f22eb436890c505f210a46488925124e24ac3f3884b10f20b042168bad0fae1e843a8856d0e7e095c3c2427396a209e45d690c51c4210a401882f9190209cc5d282c310de2c5a161cb51175a1b448629075108e1ebc16185e301d60f2625486b284e709e43c782f90bd232441b98923125620f443c842d04e61b6c1e44233885200c434d82328da738bc83b863e846710a401886d307c6046c64082f9154e2b9c5a882790da608cc5b98b6306120e444c8887110a21e7e31f8b9e846717cc208818f0ec61f7c5b18b9f074a2c5c4378871108e214411983070c7d1b4e5a8811b19022e943698b7317a21d544c888730fce2e7c2b690728e7b15dc4ab46d3954e10a401882f90da60c3c1db85dd0bea017c6918681075e21347b746d396c62d442088af116c6046c5738871100e368c5d246b3942617c447f9165116a11c436943e3880a17cc2ee84a90112284c07b80fb0f3200946b984d70cba0134359804f07c624b491c87c10f2a4a9a044c5f30bba12a48e991651426435c238879909b619744aa892d0a32022496c469b8bea03f434d46d58d661b0412946d38f3235ca08dc40b0c26046c5cb46b58d82337234dc6f723a512fe27d84be82372eac59e8429096600c417c86a907de067c08d8abb15da33bc216411b967a2eac35486b508521f5c2598031033e0ec48f482f903b6102c823888d101642b439f864b029a02ac364811b12fe1a6c5a889af16c51ad65d58b3d0d5210a4259803103ea2b9c40590ad24ca0ec4055811b16a21bdc35a81611a151ad685680ab101605345b1896d173d046e1f7811a8d57102c93346a58d7a2d8c5a883b705ca0ebc7b58f71097612dc6fa891d1ed11306664930a84770c7498588e108121af45b98b9f1c9208ec42b80ab114e0aac1568e2f0ca60f844cd8ba4896b094c16586531c290cd601880a718aa0e941f686bd16a20b944878871102a21445cf81570e8623dc80c833486c71d446f88ca086432d4467a8ba4842334f40ab8c04814f2cf401882110642029c1b1841307de2dcc3a98a1710de41d435a87aa88d70fbc5d282f120fd0dae0e7855703ad0d8e5b18bad080a1f0c373846b096a00ba053c0a7167900be1e8846b245e16cc01740a7863a0e641de930912122a240538cc486433654018821106163204190836306d637cc39190c5075e02d43c785d516c610141db82f1142e13046748bf686d70c2c6f983210616320439190c5142e21c440a8bc886c71c8c5d6432195ce0c2e2f0840b03da42b44e8808b236908461088b508593285c15dd09723f1084659e8d9500620c84164873d175a1ee45b983af0d4a14d416f80b504f20fc43a9892110de21c442d82bb06c620f4108830d06161b54369923b0d5600cc40682bf22f60daa352c2df07e241fc5d244c183b221bc4388343102a20f418384c085930c846ca80310e7a0b245ed8bbf07220c241f682bb10de0b9448742c9864210446ca80310e7a0b7c13c86a50baa02d41648c15016a08ec62646a58d4a0fb41d2892110de37645b946a5965630542f0840b03da0e44626814d1a521a92190cd9500621cf43cf8321167a02d413c82df07e217542088b63080a0c3c1db8a1710e2205441e84c086432cf42ea841105be09e405a8bad05931e3c1908d2705be0fc40ec8815059207923cfcd95167a1e7c3dccae724822d8a3cfcae7215a02ac13c82df07da0e94490892f10e11c863e1840507a21e8c3cf85b304261ee4333872084331f0c2fa916b100a20440ca867304311cf65a88c710f861cf449c8b3d17a204743e18405124221c4439883d0fce2b9c05a923b0d461e7c39f8b73173e43945d2493996c61f0c638873d19022cf457380b5127221c41cc8920927309e416f892f907a24e239ec5e12482102c82381ed111a42b459e8b7316c61a8c0a6873f0156262208ec7c3023a1cf2092c3d10f8604940cd8761125d1ade35b874a806300c45cb49b19ece298241bc0fb004900c65c0803117561e9c3eb868105fe1a3c7d2481d95ea2c043f0c6d1095712ac4bd478787e233d23bdc41323ad1bce3ca8bca806300c45c0463f87ea3c62253c3f511ee1d0c6ee42cb91ee20747174175909a05d47de4281850231f2157c1cb1b110a26045802484e70fb441e87e1063e286a018cbab05962eb489180308477392485788f68053109413e840905a203e44d28a5321ba00a411d86f3136100c65a88d9518aa129c3bd83f105120bb45b98b6307362644437887510e6216c41b87e70d0208d41378273006218fc5d28185173e0abc7118b8c80fb03ec03e463f87361d5493f878b0f0e0c342b6863e8ef72d442fa83f116c60ebc34083b70fbe017c3bd8b9f174a1d34439856d2559129e2538b5107e22c5c438885116e62e7c724c1570d49368e7178b9e894f0bfc5a883f1162e21c443a8815100e1fa45cf88f71c5e129c6d18ba49c4b0abc711c68f08a23d2a62acefb15cd017e21190db00be31543e042cb85962eaa694c8511a4d31d643c8af1874a270a165cc751b2a0b2c5d681e11be61aa405a83f10baa43246948b63080a388c1d78af113860794576814d076e)) (q (ReplayFast.packedGroup 6 0x1d242358449164911ae08d8405014e184c0748b1f082633dc39f84578ea215b479089250fce0ebc3c44449834e047c169924b0f3111160ec8b9f174a174c185c5e90ada1454790886712461294403852b09a9029e0538b3c847f1f4421a40a7973e08fc1fb80e9014e046c3e884351b2a03842e9815316e62e5c70f80b516a207944098819108e21042898ddf247908fe08d80e9014e1f4447d8ae6805f00bc33a82d484331b9410c40a79702046c11f819f2482029a11fc23f0fb22e7c2c18abb07860bc42cc8f6c847f47a411f811b01d22d4422b86e9089108fe8f4823f01d2046c560830b1daa1d243a3846b0bc20b4c92581ee86171f641858871107a0b7c13c8ca68667101463c430b85be0fbc1d8890e847f03a408d81251759084683c85128237046c59e416d81ea498208dc11b01d205b411f87d107fe10ec68e8de5234a223c1c7821116c50b2679f921b1f6908467108ae704220b245f18bdf17ca02d418484a685930b241848e430ea6217477642c9981a47ec607421187e630546268c4706120874108423f96c62e0411f816d15ce2bb41f98b73173e392442888ec847f2d8c11f816d023603a418586bb06660b246138b0b0e86055c8fc8857114e1fac47b80ab09b2113c298858118350b2686283f315ce2e7c3a1815705910cce3918b508617067c0538c27184647ec585423f82da08fc5c0429d94261e6211fcae7173e055c3a183a502e30aec49040a7814e2a020b6c11b01d2178420586ab101642b40a689d10156022c0b687d10f9648446f2888f111a1a8c39f925710a608fc0b88bf117ba2fec3a9823505ba3cf20b8c17117be2fac3a9821d230a26cc6bc417187e647e48e0923c82db046c0f087b902e22d440b6811a82e30c2c08d416da456067c1598b97066a2e0208dc29d1e6603a408d8d1d1b2a0a745e9858302da1f443e585e108ce22348808bdb10a604fc0b8429d8c7603a408d816d053a34741ff87d119c62eb45b184170f1e38846ca83f3072a0c246f28b5104f20d0c427879f15cd0a7668e8d950fa21f2c86385e108ce352c446904710a610ec8569265081a053439f86a322920e3c0558445053a16bc5fc429d87e60c24199884f10aa21045a88279053a1d4c2af444597f62fac6268c4707e60c2413c87b70ba2160c222463b82da2dca2d7c58302e305c42c98c111a2e3aca08dd1e9167a05b41df8abb0d56046c5c0416d81d226545c08b3d23d20f1456086ab02374c245b140e997562cf408d816d01d247b407e826f0d1e23fa255c73f1f5909be8b48909026105b6074811b07fe09bc1dd88e9123210cc1ef84ab02da2f7c5f5926d0d020e7c3a98f6f1ee64adc47e416d823603a413783bb11d22464171836f0da20ffc21d843307be1bcc920881d02da3eb43a485dd085e35cc06791e686df30543408cb1073e31ca0b6c68102da0dbc42686ee885f12a426a426f81d2046c21783b9234a12ac5a8811b234a03a421783b905c609bc5f887e117f509be08d842f234a0b8c1c785af046a09bc63f8bac84df087442488350d0209ba2d7c11b01d210bc1dc8b72885f03a408d83ff11d2223c21784ab976a2f6c17485ae885f12ac5ee842f043a49b431d44ab85c61a24368868309562fc2344cbfb0d070ea410e863b8d021a822d7cbb50fc22efa2c4c5dd1ae510be5ee839717bd0dbe0b686a9176a12ac5df416d97c612ac60640e986de046c1ff80e91c3e469460c816d1e662eb4217868105ea1a3c5b987530bba33cc7d1876b0b123eb43a484368b1333cc2ee86c1086f03f42f88682885f2eb47998b9716e61aa434082f50ea610bc31d8c9d001510be7ce8fa31b2227fc3b4416d823603a420e836f183246941ff91350bc2474440581ef256a0d2407c8d911c6a10fc364861b0ed21a040b682f5167905b67d08fa30ee616647cb40e9823603a40b68f33234a2eb417a8b730fc22d420b6c36f02360ffc0ed880b215a05b408692b5085e0ce43a2416d81d230f434785990b122aec7ef40e986de046c1ff83b511d216bc0748aaf176a3ccc5ed86d1215a21143c1881081d3046c1ff836f076a0c3c20d84370de61a242ee8d7323a20ed4187841b019e33fc074816d25f600641c3468982360ffc1b785af076a0c3c20d84370de61a24553481187663f92344cb970d520ecc3408fe28b5f0ed418792b70d121df4333897686df046c1b791d11e66046c1b78b630bba0ffc2d6d1cf0d1e42aa119c39504650dbe59e811b10220ffc89a836f0781111642b85af114e16b4222436f823620441ff892d172e1aa407e805906de0a0c780492d90221aac07e9103087e23fe8558b629023204459e8b6316a22e5c5d683f305c609e435486d1043a0a6441e88f9224d213641e88f90e21204666d811a901b055c3a18fed1c5d1bbe1fb92068237046c5c046db8d023d8a359cac7039d1a867b78a891dad08ce1d58bf082372eac119811b085237ca341c4a911fe0f4e2e385190c4d08ce119811b22a10b0e07d879884af1014350423384ae08cc2148031023632045d690c505862dcc1e98b630bba0be407e8bd113861dec43a8ba50fd223fc36586ef0dea2e34376868320c10f4e57383910612270c438885118ba2e7a161c233175a43145538257085200c408d8ae70bba320407e82c316c60edc1878d230e921d1c31388ff075e) (ReplayFast.packedGroup 6 0xfbc50b8877117627248ee432180b600cc5bd844915ba11b428b80b506422cca28bcb7d16f627245bc84511af911b62fb91eb16fa2dec11281a700a602340458025139211745bc84b101ee114434289a30e3a3ffa224d241044911062ef8c8901a6300202dc05b006509ee0fe8ae480b7016c5bf81fd04f62b921f1c57d1671016e2fb840519ee1d243a3805b08921d12186c5cf0b962b8a174c3c7154909ee2df805ba4e6239494540338ee64b0402d820303fa00cc5528257a4822b92019c05b03fa080c0198ae924822aa2019c05b05da07f42fb87b90172253457185cb0afa095c54084ff05d217fc2d385a90bce2bac3ef8adb006611b456a403387360bb4208827907de2484437887504f60d0c44c87e9061a00ca174c4ff0afa253446882e920ea2b6c4b487e084af17dc04483e304ae03ac5758ad50bce110202dcb8316fe2adc3dc80b90bee2b745be805b24a60f8c3ef8a8116d2307c599846d830a1a0411a8e2505610ba646888d7117609ec44c87e90a2e00ca02dc7b901722df456e85cf12e217dc3f58a8109fe17fc46888d7117641d413d88990fd225a45c287df16d2145c17480338cfa19ec019888b056219fc2288c85093a016c23645178e82145c3a7830d0e5d1fae04483e304ae03ac5c287b7166611063688440879303dc27740898be2177404483c88fc31f7c575425787c6095a3ecc5f1242d1ee692085bf04491ede3db82ed05be2cfa3dbcb8305c62cca3b9c34f16851db644d8928869f1db43b9823f069d1e7e56b81fb14650d3e3cf924115ae0eec474834f12322d121a7cb550b9e2d4c4a3850516910a0618785f500be1d343c2873f069e0a0411182528d670c3c0c786b28ee71db45a381fd0ee51e7e2be8b4c8f0705344194773a4822b5a3b7c4a90be22ac23b6cb430eda2a5c760838d23a232ca370c41f0f8e1b823b6d2730ed20f1c54b47698bee1d162df91e88e4715cc390c4ff128d1c4e2b989468dcb1dac82a46e3816202bc5db46e187f210e236ec23505911afe3a889b88d4b1aec67b873f06150d861b082c08c6b0b8c31a46a18eaa29ba344c57d16111a0e11a8f5a8b5f05fc36385af1c3518ee2b987510f5118d62f386d10d5247c229ec0d50d7e14f44a74613873634b22eac76d0eaa2f0212bc5dd0d8e095a295c73f06c5130628585011599123e01e9158882b1cfc29543d5861210541ea4483800e4344431432f8d1e3faa154c2d105510b56008800d03390b46168848f14a90b462448495092e3692166cdbf2532120c6d742a993ca36f20cbc079032d04fe59e821d16c5029e09f91308053029c2898028843f03345244031870e0e0a014c029014e102401882a904fa4b2420e821e85530aa401882d1014e27ec16642d19e0a029a166cb51175a2dcc1b78baa855300a460c803084670b4416680f9134900a61548031046610740538029033e102468442a984663c5c05342338062130416a8b630fa2029c9858029033e4ba44298efb02de08cc01480a71df62eb48478b730ea60aa473042d596c60b5426080a71df600a4204861304662b9c5a88ced02a20fd4710878f16e62e5c1848dd90baa2eac409884f12f6079470c832e8c270b545d644c1814e00c420d84c10fa24212260cb63014e3bec16a8029033e2eb45a88ae702a22eac368868105d205bc72e8f0f1cb50b560538f05006108ee07e862705a9046e9218816806b19a40ca40318052067c08d91e88053029c01886bd0476029c01884091b2a00a43e8823f0c6a10e2014c0a700621af401a8029170111ae0f2814d066b163c0e943218d7a1302074c6bd034e070407d84712496423436e86e30dd900a66ca833508d603a41f880a7075e00a45b983210c26033403e46138052029c018875316a21af420482ab055a088419081a705ca21a4487808b10de0afc0758132866b029c01886bd066a00d64b28713008e00d219acb81172e0cd45b145658be218942b2446b88d62e022d7c34724a900c60538513006101f60d3807d011607022ccc9271096249442f89f080fb030c0d38625030a01f40e0455f88121e5462d834f06a20a940af84b584fe009404580fb0261111681690150a764102018c0a7081200c46ca888f088a09f420e80fd18c61a7c0368136888b2eac01880a708123654447802916e62d441b7c97b024b0ba470e403180521e9c05389c5006100a62228029014e04941b789fb18650aa671b82a886df1ec4053433785560ab432983e10edd04960928d9500624694629833723da0dba19bc0a7234a0cdc0558efb165630545fd8309072e129c62643d184fa35fa19bc0a7234a314c1e891a5066e0dbe1dd8beb05d20dba1e8d1a5182a2fec1cb8309014e46945fd8c531df62cac61f867f189a091631f819ba32e27aa092c0a71b2a3bec0148409111e30cc0188b0b07a2049435e87c3184e2fcc9858e55048a066c25a8c2a847703542c44029814e144c01480e9175a10a401880a70f864c2c1e886bd04762d8c10986e10e4100a605380290a27035435c4029814e11ac0148bac88d736542148031014e2e5c19a86a4888b177405380d51189046e77d80a681d33154053c0a701d234745c080e9014e347408d840512b6184c5d691e919ee1d1c3a4873f0d76104c2358449088911ae07480a71a3a046c202895b0c262eb48f48cf70e8e))) (q (q (ReplayFast.packedGroup 6 0x16c2f2834f07760fe40be830f14fa2e8c5c986f30ea21fd43408fad124a1cfc682417d863a47b41a782e304f205f2108cc1f069905f618e91ed00b617941a78ba308321fd4368892710960b0411a8b6e8197246418e91ed00b614542f28535069e04141dd85f701962ba45d78b7507ee1d443bf8419128e248c4928815216e151c8cf817702fa0cd4235814d0c220c9a065c31d23da0d3c1088adb01962baa108c31d23da0d3c02d85e50776307c108857506c20dae4cc82b086c314d43b58b770d020e7c11a87551fd21df47a4421197362db4065c6d10421013e20a83bb07f20c74474804f23da1f4468e805b14fa039429a876b019607ec5238a3d0ea22502065c0cb15c1013e027808f947e07ec571404f88da0eec474836b063a15f40278739011e0d3c60c82e304f215f433e8a19148e28dc34e81d907ee1d443d686d106e6249449390b710960d842a3408f877623a4236857d06d60fe4214843b056a1a0c30c830f03be17743798cff1ae5013e18e8535009e023c341436b8bce15c4088408f87760fe42ea81df031e0dac04746838d0219f45238a370ea6457c1cf8dee8cfb07ec2858adb128e2baa20acb3907760fe418e83e311d22d042f391ed047e0d3c02d8b3f0fea1b443a885151246249c3d488070fd213fc59b84150d461a0488845c58b8a477233dc0a904ae03e43cc91a9004910562ee87a5082a10ba33ac69b252918d618e88e90f8e0eec70f80b88c5f10141db862e87a717c41e982d88c5f077c2dc818f039d0ad635484ff056a17fa2e2cd390e2d0a1e2e28286866b0eec19a4619a3da2dea017c6e70f8600bc3dd45b9861e0edc2dc45d587760fe418785b983be2b1a2ced15f1745077e1878cd30dd6077c2ce45af8c7a42fc4d642e98eaa2a6a141c2250ae60ba2054c28301ea12b406280a8886f17742ba843701fa0fa42cccc97026d15d630b86190d69157e2ef882d0eed15762409026889311247cd452b808249c2260c077234d112e29a876b157a17dc2c9879120a911265128dce8737245434f43698ea21752199cab50982284210fcbcd0ab9034613e8401110d02e602d877301a2087c05c85350bee2aac2b9875106660da43e88c190b261b921b4caab08323c8449488bb0bca15cc54785cf0bfe2aa427f8aa10bba17dc3078925216e02e429a8aa3246205dc1b4841b061e0ed497d862f0b5e348c33a882086d32aac20c8f210ea21b442cc8a9a8667087c0688aab08323c8449488bb124a42dc3a885730bca202c551814d0b96145419391dd0a76150a05cc0b9101605349398efb0bee1d145558a9d140a2a8c54a84191e42278413c82df07de1bc4491873f20fe2a6c41e888d1daa0e3c1878332843f034410f85730a6a107c2fb87c7104632642c986831535087e2b985e50a6a17dc93980b9153a1d145028aa10b26087c554836918e22a6a1b4c39b0f8604347f0421f89fe17fc46990ad1df620f405589d915290346068821f06d2347410f836901a215d40fb844908360c3c1da85dd089647442d78d2315d60ecc295444b843e0344224836904024ac408e8845216a202c20c8a3f054605342e5896113c111261b480d103ee05ec8e88ae915d62b6c20c8f210ea21b442cc417b8a6a1dac0cc8575040217dc08e8a370ea205ec65e421f81a215141e340d1840617dc939874501a22dea103c5f5040d016e02d804f00fa08fc10f4433957e2a9210fcd1d05d101f6027805b0ee62e9c03e8b950b9a112427f90a5083e4b8c5d48969125222ec95785fe80fb2e9c4ce91d115ca07dc552899d23a22b941dd85cf11d24abc9718ba912d224a445d85ff0a0a2e2a027c05b0ee6013c03e84b3047e16e2065c5cd14322bac1308adb0a02251a03ec21f096616e41dd83f90196223c21d807d0865032e25985b9077623a4065834d0abe179c31a8b3f167213fc2254635896616e41dd88e901960d342af84190bce17341fc8635016a0fdc5d0857d0cf62dd40c786b30c5e05343a6897d03c919ee2e68d468abf2ebc5a08ba30afa307a10fc4b30b720eec0de821f11d2157a2b8c1fb15d5157e23684ff069a07ec0888a310ae2291a10fc4b3248216e203ec3df07c2157c10f807d05590d3656a8aeb15d2106431a4257826e04d404587988197069c0b291f30182032c3da86250116073a027c05b0ee6095c33d804f047e2e644ac8b9b12d224a445d8b9b0bce28144e392770bfd013e1dd81a707f20d34027421188320844965404f87f20eec027467b8cf628f40fd924115c119ee68e88e50dc211b418682b10b0a141433d81fb0222264c523467b8a0a2bac57185e713e911b65438a4485130234144434d886a10cc1f08053011a022c012879921b1013e25481a70bba022407d80f70f32009437584d7011a013c0e781d7069a0f9c2a8425780b61dcc12b8d1d0449095e12b822523a217744c284b508da27cc4a983e10b5d12d66f68aa888db09e418985e7044a0b8c368897301d6022212bc25725610c8654a82011461095e719811d0bce095c5228a3f12d224a445d91dd0a0a28ea12bc5e70bee08048a188a51545047652382011555016e074805b023a0c8422481fd04ad11260688aa4864303a45bf411d81d2016c5ca40e98642016c0198773044a069c08e8449251607f45718aeb08da1af4074821f096911b62f3841113ee) (ReplayFast.packedGroup 6 0xbc19085f71be602242fe8335065e4a52044c02f064205b404487a70bee37cc14c839b07be4a521d3c16d15b9022601783210bee37cc0b68add02be2e0c0b383a7168e0ed494a813501560b2c044827a876b34f462b86ee874f0e6c33a439187464c221c6c7b7074d05b60988415061a05b420a929502be0c342fb8df307de07f407a838d15ae15fc0558134871b03d427f85f71be61aa40178321071a17fc2d283b503bd0e36017832111aa23743f3887907220e340b34415826200bc19085f71be60a6492382f1043a3b7a1efd247043a1f5c791438d882627b214cc299071a159c01785f71be60c8494a839b04334a549598add02be34f440a88d30432077c4e485fe87372b740af80f5065f02d469e86a9103221049094299871a4acc2b3832f02db086401783210bee37cc1f9929503fa077c0b68ad705be09e41d1821d124221c443b883d11761c1414c84bb0bfd05b60ef89c90bfe059c20981df11a241d43d786cb1a223c04210816c865f057c01783210bee37cc1f9838d252a07f4959856701ea13fc354832f07362b5c1ef85ff0b4a0ac458b8c3b097d0f7e208832118ea23721cdd29501ea1aa427f815f06424acc2b3839b0bfe16941dac2b10722324c25f439b82be0c842b388d50fce0e4648181b6865f0e3494a80f509fe00bc1908567065d0e361c8838d18d203d21c6c98307190e461c8802f0bee37cc190856715ba057c0ab8743075247e4428890d19bd0e462b3802f0bee37cc19083f302ce057c20983a305e210b443987e70e86337a1c6c02f06690d3656e88f702bd0cd619085f71be6491c670432f861a077c0b380f50bfe104c46e887913d90c861908b5882e705cc0ee87ee864307f456c41d787da075a18dc41924bd0c3e403930c85c7203c98640f98e8603e210dca031f0107be05a8309072e129a0ebc3910ef505de3a88755160503e61cb90e480a7055c4918815100e498c47b852d094a02ac22784d6809f0c241cb86d2805f00bc2e585cd009e014c07c85bf02b32a8c1008a3e81f30c340174053878e2b2a027c02f0b92421c186402f809e014c939831d00a602e402785f702b20f1c1128177153a2a5455291e9080617840f780f9005e2aac2098e511256074e43c82d682ef014c0ac8225078e2a545548aa505060c44550415980a6013c3b44053a48205640bb842324920c74029805b009e05dc2fb8df3069e058407a87b703a64a540ac85350aea177420283b7061e17d40eb82530f661d6c36a86951ae60dec0a18cfe83af17d41db805e83a70edc18785e504f2307c27f86a915ba17fc20288d302be20f428a8a1b0d9a086c3c14177809e0ba418e805300b61d540bb834f02b21f0c77986dc82ef013c174831d00a6016c0b085e5069e17dc6f980f50f6e0ac428285ff11ae235420287e90fce05dc94a867f0eaa1e140eb871682ef307c27f8add0bfe0fbc4cb88dc82b30b8c1db804f063a014c02d85e502c2059c1a784191942249449490b7117617fc3a882b10bca14d42fb815f0b1e14540ac854302ee11d40e9814d064d0b8e027831d00a6016c2f28161015224a445d85ff13920ba40b3834f0562266407a84190bee37cc3788add03b2057c20286a482c314d4950405380a631bc17180530bee013c6f981610d3603d494a86a9252a0ac42c280f50cfe057c228868f209a083480443118bca0ad2171c053084a492417142e996d207f456d42e380a617dc0278df302c21a6c07a82b10a0a159c94a86a9056a152c2d288f9114212fc0af41d78d4612aa0b3c1671709057e57181fd16f902a63c981fd13c5014e0b0805301520c6c0af830f076e334c37581d3030e19ea0afc31b00a605842fb804f1be619ec188815f034e4a8413d81d7071e0ac434282e905e20b8a0ebc1d7080a2b1a174d2a105d209ea18dc05302c217dc33d81a70b1d0ba617181fd25710b8e5c28b690ea237bc3ff422d8ea229ea029c04f03be17dc6f98053071e0edc15889c90b0a1a142ff88d511ba1f9c43c878b045a2e143a98b68845b339c16b41df8bce494c0b3c1fd15d5014e0298167080a077c2dc81d682cf014c158858505d104c613081fd156d03d6574808d83fa2e0a029d2e50c5e05842b3805302ce072409880e701ea04da029c161034e014c045808d004a03d41cd83df07ae08b2029c2e3257a013c4e482b1039e1554029831a85c718bc2fb804f0fae0b8c1584131880a058409882e9809e3c6c4e48fd284f709ec5bf41318642072417481308643069c02b808b011a2b1c01283df01ea0e6a174c0f901ea1baa171cf1b0d0a0cba160cb7b040a28f2108c20514610586920816082fb4a0c1028ab682f72e141028a4682c3013c94540cb819628bc0fe8a76819707ec1028b0e809f0c7402780b91a6a18d402780cb02c248ac3dc8f8b071a2a849718a95056a2aa20b0c31d009e02e41fc80cb226a0e3c60c841d096a0c4c3f2816108661ffc3ab89250fce15cc8394161863a02e421b82248197013c18e80b91a6a013c19085f70f2e0bd40b08635076a4ac47c585f70196164c4a2876b02f60ba47cc40cb81964ac20b0c31d009e4b2405c40cb9016058493285e103b60c7405c82250abe15d4254826b07a5013e920823f0c6a013c18e91ed00b605f4065841482fb14d495740cb81962e84065831d23da0d3c108831d23da)) (q (ReplayFast.packedGroup 6 0x179c91b89830bfd03063a18397061224cc5cd8aeb0bba055c31f84a710ae02ac4538531089e4332029c3ff01822d92027c05d005e0ffc0278d350fa2462c447843b231e0e3c02981719016072c0e3844880a700bc0b892e304ae1d0c108805284af2e8c5a68edd16dd08463a1825715d60d8c56b41718ed61dcc5ab8b610eaa3a02027c05d009e00bc0b8880b029a228c97185cd042208f45d39225174108462e6821082e3013c017817104f62b945d380b51a9d09ee2e685e504f60ad45d0427b84f62a4c1658ae884f7179411e41718b9a2d941888b6081d72b8c5d08c1f1699013e02e804f114603ac8e88b9317361d0c499844716d903ae017805d23a22d72027c05d005e013c68e8b5d15c22e549138b92809f03ac02e83ff061a05c4447805d009e2e845ce8b930bba09ec27a8ba284f72dbc2f281d90ad635a413b8b4d083a03f42cc404f83b20fcc02e83ff005e055c02788e90f8e0e3c70f918f04ae2dc45a7821d04f233541ea425787e60874406404f8e86013c029cb7112662ea2027c74307fe013c28a8e2f16da2ddc40385dd0ea2014c48687890efe0e3c89a417187fe2b945718ae10e8617740b88adb077223a489a8aeb15ae0ea41b141718e8624cc27a8aea81d7017401783ff061a2d945ae85450183223c5ab8b67128e14145ad405d81d6030402e90ad16fa202c0a6817116f508f62e682b483371d0c1d48685033647e20bdc5cd02f62d645bf8b8316fa13fc17191dc83a71d0c886417b8bca2dfa060c0c100ba03ac59b880b215a2ce40a68171815609cc158413184be09746df40c1818208140178a3502e201742f0840b101642b451f814d01561d0c13d8a45005e081451a83ef020604c412b8411082628dc51982a102f504c61f78103043a0e8c2168871107a214411e8296818301740988171215a030440589d124ca1894055815d029a17340e982b109f209cc1d28585053217fc4e084c517420be4354889b12010a6646888d711ba41d43f4887912422d3430f829916222e8417c89aa85332e8c2ce84132596391c48d8b6e84e7173427c84510af6079446985ff0b4a168c39b41e59142201c2d541d3805e01740b890ad01562d7c2be81d303ca17ec13982f90d52304a0f2cb5f215a02ac15884f908a2260446988a109861aa413941d3805e2d7c0b88b670bce104c158898103a623720b8c0eb058203ac0178b5d00ba202c5c9814d074a1d0c0f2817116950796075802f16ba01745c981311016053485689d101161d0c93b80ab08161aac2f083ef03ca2c445cc84eb05f225b435187a504ae2db46868763047249a48ce82ae84af21f40c441e596ba2e4c3a19277215a202c4e8808b0d562e6c2f3844d0c261d345b692690472072c7654131805e0174075813103ca4abc12b8b9d16c2202c856814d015609ec2628ba684f71aa44b6425781d6281402e802f0c3a095a139c4c516c9095e40590ad015605342f285ff11a6095c26285e50bfe237443c88d3100e20f41f7930d17420be4354906d15e1095e403880b029a17945af90930e7e22343e18211856a2d920f2cb5d17262e545028743101605349114189881e340a098c2050262262c971802f0b2e05ec51a89db147d05f65b3930d174504c602e811f901642b44e8811b8116241a079c40b12b503ae07580f304222cca079c05d01e61aec20583cb1f5903ce02e80f3005e1aac5c180eb1472142c6708b5881e703ac02e8205101600bc3558a35040a291417c821d07464c240e5817d1dbd03ae02e91530881017602e80eb031203cc01785f71be60c8494a80b502361f0c28b411b816a0d3440a88d302be494c4c082b081d717dc6f980f303120fdc017832100ba057c0ab84a90b9e047c35d84d501562adc22781e50e86046a02ec05d01e6062407a928b01fa2d1c2fb8df3005e0c840759295076a2df2075c05d01d603cc0c480f5251603f45a387b70bee37cc13c82730bea00bc19081311306095c158867f04f5095e2e788b911ae17fc2d1825716f909ee25488990fd21c5438b86cb0d4613b42178465089e1272139d25319e22e1212bc157139d086681d8fff097a38420c4c0f315b9060634485fe81e707f4079416d96ca2d9c4b4877281e74a2c0b6802f15b22b5402e80eb01e603f456b83a5124221bc3e18c5f22d6108c3a682bf05d103ce07992b3005e2b6456a81df03022b5c1d2892110ee22ec15889c91cfd060607e805c82db03cc5708ae909fe2b5435483ef005e2b6402e80fd15ae2c5c797887481e74a2c079816d02cd03ce07985f71be60fbc017832100ba03ac1d280fd15ae104416f890f10de211c8b086cb0d761f0c393416d81e617dc6f9802f0642017407d84a901fa2b5c16f8aef04f617c42ee829d023d03ce2fb8df307de00bc19080f505f203cc2cd85a30b4e16a40ef85f90d362b5c571841104f22c5c3a1886f10e217741a1883d100e09cc191852e81e717dc6f980f507de00bc190805d01d603f456b8131162e21dc45d87ed08220be41f783a5162e21bc43988470fce45843818b290f19017602e928a8113201445a8f0c80bb017401783210bee37cc044816d0262086202ec02f064217dc6f98299066a491c10e805d0bfa3bcc76f405d8bfa38a4082819f056604dc12b80090276062429a8e8b01e601744428180811305b41d38b8302be) (q (ReplayFast.packedGroup 6 0x14c6388b690b0a173c0f0928500fa016c2f287550bfe23543f38f1b18c901f605481e103fa31c45b4804f06420e5c18481e108121af43e18443261616cc0af83370156129a029c2b102c202a4027805300fa023414b91ed175e2ddc1198b66811b059c03ec05302c201f4027827d12a647b414b85e70152173c2c2808d0a0a251c2ff8b6d16ae234c403822b16dd02365ba81a7173101f602981610b0a01f428280a90b9e251c02780a903fa3c5c5b4407d811a02a2029c161009e077c14b805301522d545d78b7704662d9c03e90a507760d841f082230d8641c2119c67f072e0c241228ba280a7077c0b0804f052e161405485cf009e014c5ba81a70a262e620efc16702c202a42c281de82cf02a40f0816683bf173c0fe8b8305322d1a0b0c2b1015207f402785cf03c214f40b089fb03be2d1c5bd8167250a16142ff88d111a641d44038ca100b60c840af822b82ae1d0c94440a9809e02a449d92748303144c58d40a9809e02a43d882b10302013c054853d15c10606575804f015205840c0804f034e08aa0c0cad70bce13e42e685850bfe234446e907510f2328402d818115b1069e27c85cd034d08ae56e829715b5069e2c2894683030fb41728cca82c309f437480fd247e10846884125818620da054c04f1df62ba402780a91df6469414b812502c22bac56d8ad70bce3b720b0cefb234a0a5c13e895315d62b6c9598ae109fe09844a341259df6469414b8ad915d62b6c8f6827b024a25a2054c04f1df602a2074cd0d0fd21b2c49840a981522b7202fc3b70bea100402f86810c660a02054c0a901ea058457280e903022b5c17682bf10ea1fa40d38d0d0d961efc56f41a786464a5407a84ff01520584074818115ae2b941d2831d05d20ef40c282351e89060618880a881d32b940278ad90a7e03a20b0c0f50152013c191929522462b5c2fa85e509fe17340b085ff11ae23543f487e712620ebc34086cb0f161d343aa87c108462b6a054c323252a17340548b0d24a62c3c27f81a715e625a449488bb0301069e27f85cd009e1a244a38f1715f502a6191929501ea2bac0ef80a9034e2b5c4548968834f0984027841309fe17342ff88d120ea3c5c3d6875305d102a602780c301ea0c8c94a8ad9080202a457280e9034e09f4068802505fe022c23882b1104a1a3c11540a989fe077c57585cd009e05842ff88d120ea02a43fa823315ad0c8e02784b320d60172188d123009d0c3e2b689da85c71e9c35f42df87ca0cf216ec5e90c5102fe20380be83130fb40c442d186663652164c56705a10afe1f68b1681a3033406842af8fb6365214dc0fb0fb10a5e1fd888e84ff077452940b9863a02e202dc31d00b509ee18e834e8187030c13f4273833e0f1a12bc5f117ad004e8d180128363102486040bf83b61a5a05ec3e50361023e204894a800302fc00080bc80bb013c289929480a7179c28289991b3d013e0278b39009e00bc597874307c600bc597805d07fe46944478b4112662cc2027c27300ba023c1fe81db00a6013c01785e1101642b43e88d350f4605744468a7d25be192c1518735014a1d2c1f58733083e178c12b8b5e84e7023c01786ab04e6014c5d0850b17422d7c85680ab05361a8c76a823da4ae08f2139c053009e28fa11ec43f2155023e0278053011d07be0ae8962833712c44d141118e8624fa029c053056103ae2e585e50479014e02e80531016053485680ab04e600bc0758d1d03362d72075c05d00a603ac2bd804f02220174405814d005e066c0f7423d861e4bca0f7c80b029a42b4055827302ba141c2bd85cb16ca2d9c5ae82fb0cfe179c14c894701b217142ff877316ae1a8c46a82390772062c76a87e707121cfc3a6889681d703ac158417188e21592075c053009e00bc405814d01d504462fb8e330b1e05c2075c19b1469014e2be82b100ba013c02987d11a3a039408880eb03f635b46a18ae081d7017468e802f01d628d2088cd1d0fa2194422d40eb9432339451e815704e5014e027805d0bee03ac28380530f8e05c42c789850bba03946b68e1280a7013c01781fb0182141c2e58aeb15d2179c33f80530bfd03ae02e804f005e03ac08887c7130a177453c80e519ca384a088c111018211b428291dd0cfe014e46a87e700a503ae0758a4082e31f1c2a28cce81d7179451a8a19148a38bc282880711a64772060ca3503f62b62027c04f018216145c440c18afa013a029c3a913d5013e02e802f07fe013c68e8d350fa2462c447843b231e05c402980c103de179c12b874312664aac5a240c197362e4c4b58b6c80a71dcc5ab8b670ea608d416e82c8809f0174017804f23a2228c40590ad140a014c0a680ab018203ac1398b8f1722179c11e40eb9742270411e40c19726066c5c3404f809e017401780c10be6107c47486570f8e25743de838f1c3e1d3413d829701d61d0c3c4890d122620543f48d3d1e4e2ba214bcb6d17322e4c4308b4a84f72b645b28b5d183e1dca060c30d00ba0ffc017805304f603040f7829717421c845b742978bce1d0c499823d16e907be5758ba303de2dda13dc30d077244d413d829717420a645a64297852e0a645748211171d0a662f3836a852f2b5c1088b4884f72bac5d18b910423055c0cd40c1805e0174186805301822e845d18b6f1306251a060c74301822b6c5ba8b7702ae) (ReplayFast.packedGroup 6 0x7840ec80d70bee1dcc8f580c1148e10641dd919508da1b4431d84ff147a05fc363873f061628fa02ec02f009e0c7402e80b91dfe18ac3e880bf809e09f486181fb0066013c0de8a410b9e078406b8a47146e11b43918a3c817300bc01981e125150176017805d0066013c0f0879f01ba035c0fd8033148e078423689691246201c02781bd148238bc51f405d809e00cc01781fb14ba078406b80cb037a29046508923100e38bc539402f821602e4017805d21e600bc02780bf01bb1f440b340bf8172042c017925100bb080408285f7215a178420580ab00ba02fc68e8d350fa224d40fe9047152225142c986a3050639145e18a971942045c3b640bf820a49cc02ec80b029a0414027924120d624d40de9279128a2dec5be8b590a0203aa017c0b9021602fc01790f3020a013c0de846d15ca142c02e879f0c5609f48f68adb21864acc389405d8a16041402781bd15ca1b44186863a805f02fc05c810b01ba0474017805d0466080408e802f1532202c0828ad30a1605344a2857301d6056202ec11d040204142f381fd128a2b4c5e1805d043d04760ed8141020a06f44a2906b020a08041688ad317862a5c36885cd0c75037640590ad020a013c0ae81bd1396037420e827d0ab64abc66c81cb0202049a06ec80b01ba49040a68105009e06f44a285e701ae069c50292af0bfe234483a816d194203ac5a640bf8172041494580bf020a49ca05fc80b029a0414027924120d6013c0de817b16f502e608580b9017e047468e87d104e6016c503804f02cf08fc0d8411d821602e408e80bf8f1e17dc02f80bf126a347469a87d1005e013c355827303fa22345068a0f1416251439f859304ea10641f9827906c63c8c6978ca1063e21aa05fc05f147102e608580bf02ce07c405c803300b602344f98179805e07ac1ff85dd239e094c21980fd23620a6c0bc4253843a14d456440b987fe00cc05c805b0bba12d40f585130b5a27ca0f8d2b1145a4a4c02781bd148207c4315827d23da28848618723144d07c650e8a2d12d224943f386d1009e06f452092930ae61d4431d868109fe23043c24167821602fc08ec5f7144600cc8f440bf817e017c0b38a41037a00bc08e8ad31016053451a8a091462161c49f874302b1059e02f811d03e241ac0178ad3215a02ac3a88681146a282451883ab02ce49bc1f982f51ec624341e78cc683e309cc504411d809e42b4405815d139603741bf924124ca076c223811d083a09f42ad86cf0cb633640e587351daa19841358c631012263a08ec05f009e06f44a285731506179c08e8929117629e42ff411d8ffe0e8205fc05f24e6017c53a85e7009e41ac0de8a73150629c44a2856909fe17fc468907512d21ffc52e80bf14d9042e06b810b023a2bac10080d703e224d40278aaa823b035c575810b020a035c129894503fa037408e42538216080406b82610216080406b8aab10160534920853501ae312c129426181ba2aaa129cba3034e03ac5b341f181ae2e12085c10b0066035c02f83128217035c52340ff8952451205fc04f01fe178413e80d70bee108413f825303e2185c08080bf02161f5a129c0ff0bc209f420381db084209fc86e86cf03e2189c11c810105b508ce2ee876e81af035c8d285f7046600cc3a2805a8467035c8d292c081af08cc01980d704a6080c54c425381ae46945ac423381ae46945ac822b840a28d2103c1db0bba06dc8f18206844b0bdc1818b3e81bb41ac02740d7a34a037401985f701ae47a206ec0d7234a4a2a06bc05f234a49cc02781bd131642b406e89fd081617840f6814d01ae08142b982c1148a28fc27f80ea81af102c2f081ed029a42b48d29273156e2df402781bd13fa03744c58b7b01d6309427f8a74817b06dc3ad87610dee102c0ed8bed0d2609fc3198c0304a602f4135865301ae0aaa111c51300b5087e0278a9483fb08940de804e83d72a640fb8ad8817b02f416d41e98be22f5437a821e83bf19ac1c441b1a10a0f840d8417782ee25d20d3c50b1869059e10e8a3082c345a456281ea82bf0f644fc40f580a6087454a40e98ea21d5460440a9a392202a046c0d50d8e102484e407d8bee34748f4405fa456016a02ec5cd0ae60ad202dc05b00fa01740198273044a2a942f28acf15420abc54b805f155213fc2ff88d1114641d44b48aaa80bf00cc1398225154a1f2c019805e80fb016c0198273055e08945508aa515462b3c54785e500fa2aa427f85ff11a2234c8d29075102a2aac3ff87f515362a5c60c8f17153234f454a407d806609cc1128aa500b6469402fc68b0fa2106c225405b806617dc8f4805b00bb00cc139805d153207a4017405d806609cc112831d01fa04dc9888a9504de4c5a02dc03304e608945678a9d1542014c54b83ed00b62aa48568efb015615fc54a405b806609cc1128aa5153a2a8c02d84c51555016e01980530bca0c3a029c0b9153100ce1588053009e448c02980331e0a013a019c05b00ba0c74019805f0bca02a42e7858503c203d428285ff11aa1f9c17487551e361cf202fc05b0152078402e831d006617942e78585009e03d428285ff11aa1f9c02f805280bb02a40fe805b168e02a40f080f50cfe0c8402e82e9072e0c24122815e80bb02a40f0805d01ea141419081fd0b0a014c0af8157045605ec07488b880b7013c29e80a903fa))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0108945080e076c4fe869320f606dc3af875919ae300c3a580110032158c3298093077a469c136405ba5fe2ecc35e8d7e806700bc02980d7101642b4055814d20d62d4401780f505620fb45cb8b9f09fa160422883a50ba207944388c7a80434904019805b00fa023402d805f20d600849148d0101522d9c597822507de4b72054c05b245200845358a6910ca292c17c92dc811b00845ac405f80be016c2ed853503b6102c40590ad137a20040ae8c37014a17b42e3929109dd017e010805b0bb6101c0f6814d00be2d645b38b5d16be2d6c20984510ba20c9a010c0210066016c03ecde302ba058c20e87d317ce21ec467860c8043008403e80a90066016c91a808d0bd22bbc18780c905ee44b459c408d806648d45239235225a2d045bb82f701190086019805b00fa48d44058d0100422e145be814d16f6103469940a98066016c03e84210043176c0ed840b225a34043e783db0042223435b904680fb038c03e80a901f203240468303017102360eb808d174503e65ba8a3702222dda071c0a900fa03a45c28b7d02162da2046c0f91f52062203ec08d015201f405ccba10147038c5d7407d811a02a402d80a3101605340818aef168201f45d140a3806610842ed81db080e09f40f6814d014602e45d1811186062bba051c3a50e86028c486885122ee0c1c36740b995160bfc577408d817202340888c28811b02e45be808d166504462b690ad00b6202c0ae86ab24ca102c01984210bb614d408880d90472049c6699269023a0f94465865a824f072c0e38eca823b1084669926907ca0c5c3c0865a8223016c405815d081600cc21085db0a6a076c1ed880121ba02941bd92cc817302a402d85db1706101c0f6814d20d62e145be8b7b0ea21d0c2e883a91d1a40cc98640a9a452016a02ec02f0f8e0d5a02dc0f5006602a469a80b900ba00bc29a805b16e62eb45cf810b872e1d0c2b685e91ca503ae0178b3c817b03ac405405d806602a429a81db00ba177c0f784668173111c054408d811a202a054c0a900a600bc2f4830f173d02a601780a9175a02e401984250a6a202c637820701d502e635580330816178415081b7005e2cf45d58591215502a60178bad00bf017c0198843015206da02fc0330a6a02f2019c033021648b45a180b900be042a05cc111021600cc08e81270282042c2ed922d006614d40ed8b2f16ce202c8568b5f02ba1ff405c8b6513ba2d720a0c10b0066176c20381ed029a41ac208922d16ba2d9c5af85d1133e0c9a093d22d16b10476085922d006628d2088d229021700cc92080f5805e2d8a079c3971bb103ae856840b0bc2076c50040e38bd20c3a064c0c9148d03063a886a080b700bc627403380b6032c019805b8ffa0302019c0c10066035c1758aef005e2eb44fe80f30f862cf45cb888d208e02cc39f86a3247620fc45b802f1016016c5cf40d7805e290a060c0330182032c9148b550bd20c3c5a640cb805e2d42060c033018203241758aee819317a41878a3e818300cc060880b02ba0534932840b14fe17840ed80c905d6032c446922917460e942b68f75119e3e6a065c31d0a6a1f145d18baf057e21c4403817d0ba202e45cd40c9a452291a060c02f00662eac15f88730fce2e7c051c7430ada25ba019c0a300660ff4856880b0fa224d4055814d208e29f435180c11c5600bc52f8bb517be0bcc8c240c19c5600bc40583fd0fa229f48568935208e1a8c0a680ab14862cf45b982e7230900ce0518033018203242ef846702ba42d43d3853503b602e2064c0a3018200cc01785df08ce053483580c917d22f9403e8bb4819300bc20c85df08ce053485a80ab20d617a45cf8a4317562cf417787f50ada1d0c92f83f312460d8c2d089cd06e5030605180c100bf1f4c02f40c1806600bc5a8802f1016053420c8b971a662e7a051c0330a6a028c0608d0100a503068a985df0f4e076c0298951237e02e2051c0331016053405140bf927a3502051cb7b16fa2d1c2e8831a806700cc05188a3216a177c233815d0a6a076c68e80b9009d028e01780330bbe14d40ed840b014630cc53f880b019205744f7802f186602e625485ed0b8e245c26740a3805e03cc83592291016309c5e28c31011b053403ec56d0221017e405815d24ca22342f08e7c80bb3c1402e405b829a247a019c03300b6017c1fe81db215a202c93287d101c6223453e80a3067e0fac20f8e2b009d017e017805f0ffa30ca02fc9bf00a5016e49a802f225a27f46194033863a00cc02d805f005e017459a8c4c80bf0c74405814d00ba2cd40178a8d18a6311c5f58bdb0ba20fcc13c89b7107e22dc986405d8f8e13aa02dc033170a014c3e284ea80a700bc5c040338066202c782804f0fa61822027c02f175900ce0178b8124522e12017c04f006600bc21485f700be47a2027c033005e080c1028a08806700bc0198205009e10a42fb91eb147e035c52381bd14821794920830f045500be01781e100ba02e402d807d005e017402980b903c2016c04689f30bee05e48f44053805e01740fb81e100a60fd405c805b03b2035c2fb91e9152e2aac25a83ff0bba10643c785e712d2248c41e822313e609e41b98e43060e1f9420d828701ea0ea419286990e0902e60f092b080bb00bc027805d018202e431591ed1a6a02fa060c1fb0066013c0de8a410b9e) (ReplayFast.packedGroup 6 0x12e470142458fe64a42120cb7b03ea2b8211ccfdb1c0a12e47e142359882302c3ab8c448147028c6244225844a2dea119c76b0d1e30745f08c0701d21a1411a8f6083df1b440f7422f98a208bc24684751b6508be6d284811fe508ae85c845d21023eb20fecba1174e07f45d7422595c22e545a587871735088e2db84f0843f1634108cb0d01462c9a0ecc17903ea2aa42c68ba7014607e452240a3814605e45d08ae90a2a15b40ec85d307e248a45d784130bd21d447908867124a129485b854308ca17b427780fd19ea2d4a0fec41308ad028e0bc8ba1020a07840fe820b16ca48a4051420ba45a16fc01741fd82f2082c5ba8579174248a40fe8bae841729145748f1f0762082c59f8baf07de16f483f420b88462fd2104cb6502aa2c82103cfab24023e92074c2e301d230ba102c5d90c0d080e7d7870d209508061068a6483fb145416e41fb8bb23aea0fbc4a7031907c650181ef99f623220f6c7d51bc90276015809d07d20f7402c86a30a4d017e02f89950781017e1fe85e10fa21e8c35787a10c9607b468e81db004242b402f894483db1f442f08029218e119c796841b03960f020b3c2ef05c2059a0b0c34502c105fe014817f23da41ac307417f82fe1b1c1fd83d080a7014c8f541658052059411f91ea83d73c3484d880483d3369c6e084751b69075e41386fd0e0e1c3c82b41d39d9a09446bb41bd89120ac20ddc3d9195906e60458240805f00bc6ca4061805e01820dbc02f06ad06c60178aa6834f00bc5da41a5805e2a120c7c02f188506360178b9e831300bc5d24185805e082a0c0c02f15cd05f60178b9682f700bc5b94179805e2eaa0bac02f177505c60178bbe82db00bc5e74167805e2f620b1c02f17a505660178b18828300bc515413f805e143a093c02f14a2365208ece651ce611e4735411182de09342ca410b948e2bac0fc8b848207176c843807281f3117448e80431a8903c67fe891d1c1d02de1eb80b681c701bc22f40c9910202e627187f28153176c4d4407d805e02a45d29229015201f45b080b9173a08445c540b9874a069458e8b130ffa2e9c4f48af0815302a4014c02f005102a6914807d01520be405c83a515de03245d18e2f0da622f41e68c7481930be45778aea817302a403e82f907de4b745b340a9a45202a43fe80b881531ff45b2407d815201f406480f101c62d9a078c0c916c22d943d384090ea2144c078827d1e2e03f4412876b026e3444347808b2136480c22240f188263c8449387e916862d745ad82ed0da213ec65140c98192038c5d78ba901e22d54575843101560b2c5d140f1805e00a42ec82bf10e243fc403856701e22c8c0c08b150ba2074a078ce2f1745038e0179229005103260648b8b074a03245d3867f01e23c5c07140f18cfe0e945ce8b4f13d63ea415f40e3973a2b945b88309048903261d284130ea217a4790830f124a1f9c5d0873d056101f603e8b2e818f00bc444802880fb00bc014807d24522d0203ecb3b0bd201f2054c02f0ffa00a203ecb3b061e2ce2039c021128a18b4029c053006600844a281db0bc242b445f807d111a495c4708073087d01f602988bf215a00cc0108945158601f476a871f0fae10fc47e85f31b2243a467e407d80a6495c45f868c80a7202c02981c703960a7c02dc0bf0561014e4058021128a014c44690470c96016c0e481bb015101ce989805fa5be26f405284f680a700bc85680ab1016053493280330816016c03987d70126014c61b90c500be33da039c0330d561f0c063405b805e0a7c010894500b607540c7839900e60ac202dc021128a00cc405815d053e499435590ad0bc2076c02d82b125b61fcc05289a70049017e017805f00b61cfc07a807d05fa10b415d8b3c80fb00bc52b807d10e20b5a063c05b018e032417e808d1dad03260178a670722295a063c02f178a2fcc8558c3080fb00bc52b82f100f902fe15482c9017e29542469008817f126496340a98e961464398889c811b00bc09f407d805e214441e8a670662295a039c2a905923f7c2498fba80bf00bc841405b805e0ebc8ef40338066259c0108945080e016c13e841d088e1cec67580c70c4a16ec019805b0ab6072c405405b80b601cc02f803312ce00844a2840703b624d4635880b215a2fb42c8815d018e009403e8853190e1a448e48ed5111a08bc151894280fb0ee43b281d51de21be40378bd480e700cc49a868f00be00cc40590ad039601cc76a84470462486c163407380662fb48568021128a017c405815d139607240e5868f12ce38cc2a9925704121be40ca807304d9017e010894518d6202c856815d13962bfc0108945006642b4405815d139624d402d81cb18d6017c34780c712ce17c4238818502e21704276914f045e0b1a02fc021128a0e241428073191d016e01980211c662512019c0330372261c00c805b04d6016c0198021128a16340dc818d245244b4741847103d21d943ae8c03056210fc203827d03b60dd45f6807d0d0a0ebc02f407d880e09f40ed837505621a1402f83a916b1017e7ef817508ee3f2202dc021128a00cc0dc818d080e176c0f684730b1a076c9148bed1d0622cc28c805b017e214c15189d280b700844a2858d037206342ed840720d644b423990d5116617042388e8301e222fc8a782d900d2263a019c0d7005e00cc13e840700b6)) (q (ReplayFast.packedGroup 6 0x44400590ff026e07242ca400b80520b6c204803513a60a64061912d01f6049409789a502861154117800b0dd63c92005c11100520b6c20480350f461f144e98299025e03ec4d28125028611541178deb0cf217b42e384e5002a03f40368e590a263c7c017816f06920e2410182ed00520b6c20487a30f8a396478f800b01d20abc13d406d8052102401a89d3053217b478f912d05b601b407d8125025e26940a185c708aa12bc117866b05c2084c0b7406d822200a416d8409006a274c78f90ff026e072403688df02de05ac1a4834b20e20f8413e83868223044416d80291d7600d414c85ed1e3e03ec0928015025e26940a18a1308aa095c257816f045e199c37641118052030c78f82db00523aec0c48136806b02ac01480c31e3e0a940938157006a04440c4c16f1a4a1ac208ec02905b6165487f4111805200d43518059053244b416d82ba811f1a3c117403580520b6c8b680ab054a049c0ab808f05b600a489682990d8602ac152812702ae1a8c02c8e591e3e070401a812f21fe0ac42ca811101720efc4ef8188806b07d43ca80290d46016415286c31cb23c7c89682db056200d487f859502220bdc1df89df09c23ecc08e832d1a75070609281c1006a04dc03683c5058d00d656180350d0d07d601485131cb21e545ac85ed1e3e0b6c13b802f049a0efc4ef82b1054615bc27d8fd91f7207d42948af88547397c27d8b5c82af1a8c02c82990052396406185131e3e44b416d84091d760b8472b811b0f2a009493e807d16b22b741588b7d0596055c3a18c2109f639d2093c2a5015600a472c80c31e3e44b416d840905e60a8c75d90ff1cae087c3ca811b004a49f403e8b65185a0b2c614408f8f2a00a472c81270786023a151c513005244b472c8f1f05450bde263819511de0c62179c6a300b20bb2170c2e121fd0bb614c80291cb2144c78f912d05b643fc130802f05c3072415dc1370d1e049494b822e8547098401742998a260a64361837085331024014851308c6274a080c02902010a5e16d85d902010a2e326911a82a305440a98bb883d306cc0f440c181822902141d12f0429080e1d983af073e2ae20c4c2bb249a365c2408fb682eb36346c784751b15021e04382b082cb080c158410181ae059402f80cb2466183c0ed880b02ea107492a8339211604020bad14b00be1bec0db87c702ea013a0b2c0cb183248ca065c0d72482062414180cb23d623a40278c1902ca0b840bd805f0da225ec49387e9194a0ac2141c3bb1369062615991eb07760a0a039c0732465040614580cb083a447485281b1071e30640bd81db0bc2202c8568029234a4ad48ea804f07b6105c36d85750abe13340c4810107a50a2e60c817b234a0dbc0274283a592032a06dc6c70812036c6b942799cb200a213bc5950c0d08ae50f8e1715ed07de37186d6823b04740fb8e6d08ea399a0fbc47f0916398a0bfc4bd0976399206dd1bd01b608aa0b8c1f5143105b6387905a82cb0414075860f02c705b40c08163050600a406b816501ea0ea40b880cb0c5605fc0bd817d061202c40fb4171805205940b8817b0772035c34086fb01ea0ea43478fd5047f1424158417186de05c20b2c16302ca05e411f87c7009d059601480d723da032c173829702ca05ea11fd1ed01960a5c0bac36f02f505c602787c702c505b601492410065058e14381b707f629f49748de5009e032c173817b01e71d4c36e40e58ea6105c3c78397061241d442d80f306861eac1b380cb04ee487206ec3f9051502d62c681d080bf05e40b6828700be00bc68e913c80bf0a1c0bc827900be03740bc828704f2017c11f8105006626d202fc23f016a08fc02f80af01ca05c40ba839302ea017c56a81710612129c0b140e5847e017c057810501ca1f441ff918f05e602346f4405f8fa2017c21d423f847e49044da4279850e04140bc8d1d056a05e41438d1d136902be08280ae82cb0eec964816514b232c20b6c02901ae09e489d40af9c2e02bc0b6427982f21f4413c8178816702cc0be42798052035c14c819f05460ffc6f28d1d03e603ac0c080f502f605f4065827905c202cc1f99047111a202c18483950d461cfc0a691c485330a1c0f98298854700a449a860e853323ec0c042878052035a141c7d102f1080e1418299050e0a8c6d8400b8016080c38086ff1f250bae0d48d5885d3186c3b342e3965a00a216ecf9d0dfe3e7a16dc5d900510b660208138834b2b4404a415984b6097c7de41418bae12a496640b5820a01cc4da40af815e069405a8140815f02cc057815885af06cc0d48e4c85a3356c0d08d6684132d940a88208859b116c1068a1485932bf43a98b2285830b04164904108ea4052164c47f08f24012160d0231ff2122c81642bfa27e45b215dcfb91f8e11ec6cd42b5a48201ca157c40d0fe23682154cb0716122c143408de084b33ae46eb81a31cf5092e12c8f4f04963c0a12cc26504b23b1a151c29908fe372a150c00725c246ec6c1429985060a1c24a847d1b650a1e24c84970ab90a0e16692990936121480e428196fa07d4571412788022ef2084c02f14a20f147de83c50562049c08484751f9108be158822f18a232ec250427f9122316213dc1f515ca3d8c57542758b2a0254238924b10063c343368c8e84e732a447e426f856213ec130cae903ea2e0a129cfbf1fae) (q (ReplayFast.packedGroup 6 0x6fe003818f0a1a3b6a0d7c829046d063e0df8cc1031e01bc0d780890c063ba20d7c18f1e2201bc2c681ae831f19a400381bf01da01bc76c81e122f21a348d18ee50c86393c7718529096e063a0f0c1bf1e22152466085dd01fd06fe0038d6b004e079c76c418d8b3e410a04fc6d9013e053c42c41438b3e0332079c5db00423b144a2405581c228fc02a818d01e62a8c0a1810d837e2b8a079c05501c228fc0ff8b7c80ab063402a8b3917ce1f4c0f48ba101e6378c457843b021a08f45af40f381c228fc0f081ed154501560798055174107b60f98ae280ab038451f818d0bb2015444987d30a3e2e8c3518eff17262d344bc80ab016242cc57140f3831a1f541fd80e1147e4ba463381ed1746106c5a68b6f05ce03ca0f0c1e1174207a63fe818c83c3063437d868103c22ce40f4843516be08742ec805517ce224c65f92151746495c4298b6f23861d4c79441e98fa606320f0c18d0fa6063477f81e9169a2dbc1b7805517450386070827916f903860708b5f074a06342ec800b167207dc5d082f903c22e8c20980e116be0fcc216886f10ea41d43f481f517261aa45b541e1a4520632070c1f7174206340058b3905ea03842f787c5080a32ac5598b4d13622dba070c1f7174206345d181e116fa0b8c3e98b4d01c207f20f0cba303ee2e840058b3905ea063420981e115c616fc1058b93075a1aa469841e183ee2e840058b3907de10a417a818d03c217641408aa3075e41fc75d8b9c83fb0dbc5b741f7831a17b409941f5895206342f68ba123322e7414d8a130f3223ac35192030e2207d43688b4c83eb03f447988eb0d9641820ddc66f178d033652681bb019a22520f5cfff105e40020f4c3fb14f906fe0df8a3e83cb28f40fc8b7a83c7399c0f18e0a83af28f45268a3e811b02340e68888838f3bbc0b79002838317b41e441bf83f22df2046c08d00a70ee401483b700a5048e174820e811b023414340cb9f0a3d3c1238f02815f3d2c7be82471df9023606583bd011a0c0402f408d8776058c4848105011a06fc057803d22b222c2057c163121237a40918483015d06fe0e3880a811b0eec0b1808c8377128c15841a589220ac2042c0850561062627e82b082ff15dc1584175890a0ac20b8c47d056105be23c82b082d71254158415785ae0b42033c66300cd052e48e8200828b04bc24740a7837e029a0a1c105020504ce8b18028819700a4065406780ce0e1411b41278f922632092cf6b1ee21c247b741118f6e0e345a340e5836e035a068c0f502f6013c088816301d60fcc06880e482231f5c084c6fb00bd0396485817b01ea0e5c027875300be3a343a1818c81a3105c3a9907519060392041c083056103362e881e48193127c01740c38e4a291405fc1d70dfa0b7437e87030e123e9a051c22f09d21ca2044c66900d702e422f405783ee08aa028d13902e228e200cc06b0349005600880190129002e02b80510a2600a400580cd235200bc72c8a5100160034204801521be01441c78029019a46a472c912d04420a9c0dd820304e6051202bc00b019a015c0998513001a00ac16d808880af01441c7800b0a2600a406691a9005e396464d8a5080a3002c0668051007e04e2028c00b019a0144021813880a300a4204800b019a44b472c85132352028c15581bb1e3e0b6c0288057078a14ac3ca916c8147033416c405785621a3c02b408988120b34158800d002208bc05f845501724a4202bc02f0112015c6c240899ed2056477540578916380425c8240802b0334068909d04fa3a2402b400b8016005409a406d8112189c4024035814630a200ac0291cae00543ca800b02720b6c87f8125191644b4204803500da073434780c308aa03240a483511c5a0b1a061c0291cae44b416d806d001604e434782b121fe07340e18ebb006a00543ca9229024a03f407d8c8b053239640618f1f08120424213876b058203a403e839d1761042601485ed225a102494e831513ce38b484885c1054e1a9c27683e10ce24642036c2db005244b414c80151cae1e549148035001604e487f812501f639642898f1f081200bc12082610562165427d851b049a330c153927d1a1e0efc4ef85571f72397c6ff823908a2078c16440358052002c09c82db21fe03ec8d140158052002c09c922905b643fc14c8e590a263c7c896840913a60aac15683e5002a07241a5816e802b3c7c07e8015048200bc75d8224802b04e41558f1f21fe10f434782b1016e03f407d801504a646041c383831e35005687f8015043200d4630817f097a06d40f18f79005e1c2c10f40359c1237e46ff84510e1610ac6144015897612dc6fb8e0b04d237f2005c02905b6005487f80fb134a04bc00580350532144c036802f021202e42ca4109856200a416d84090f4639642898f1f225a08bc6a88a5b158609840f481b3048205d427d87011b8501b600a812f024a002c01a829901f60b6c0148ebb21fe269407e84090f461f144e9873f1cb244b4347822f050a1154274845f0a3a20ec92b81cf068e0edc03681fd046501b60eb8cd0802b002c0148409006a274c06182db21fe04dc00a8ebb02360a240e182df03d6052a00ac13700520a6472c8513225a0054347809500de167c0844015826e00a416d90ff081200d43d187c513a617b489687470e920474263862722fe09d2005c02905b6) (ReplayFast.packedGroup 6 0xa1c14c8d8904d60b5c076805a82d330a45268b98806705a4019427984f200ca081c103006502d605a803281e703cc019409f813e00ca00fc01f006507f60fe8032838307040194127824e00ca173d12b006505060a08032857f0afc01942e1a36600ca16fd20d0065088e1118032840b0814019421f843e00ca16ece0d00650b6e41c803285b3241401942d7a25200ca168c7fd00650b368e38032859343d401942c191e600ca15dc7dd00650ace91480328563224c01942af9a7e00ca156d06500650a9646c80328547389c019429da1fe00ca14dd0cf00650a662f58032852b180401942878b1a00ca141c5ed00650a063e7803284fb1f24019427b8f8a00ca139c7d50065081e3e9803284031f3401941f38c1a00ca0f7c60b006506de303803283631814019419b8c0600ca0c4c5db006506062ec803282fb175c019417b801636420b6c20702da341c8214179844e41320b3c12b00de04020b1c033095209ec07a412b806603fc8678101025e426c47940f58066175c42c84db009e42e206bc033005e03d406b81388213450401941018066175c866812f120903d6019802f0bae03d413d820081eb00bc07a80ff8066175c8518905025e080207ac033005e175c07285ed219a12a409784f3113e4592072c02f0066175c13d90cc81af175c87f8033005e09ec2ca40d181a2035c6e382931ba9035e33b80272081034680a8dab09be4012064ceef090e371a05ec04f045d02ce8b6803281473a7c752816f1d5901ce13a8273147901b63958137014604e202fc4a90be20a0a02ec8db001a14da019c033050d014e8d0804f80860622019c04f00661bec4ca805e8067013c019805d00da014c0bd406d806601b418e81b706b2034202ec05d009d00ce01980c9009d01b608080f4809f0414039403383e6060489d85e107fa00cc0828439083645b408480e48067041402781b10fa604040198532809f1f4c3e88179009e1e5408080b30fa6041405e806c809f1f4c082806d07fa17843d280bd0fa21f4c0b386a3020a01b40bc87c70bc20ff48568a91228e12a4269807500d208bc33c812b195e280c010804f03de452a05ec80b020200cc5ff406d820a1f4c3e8806d01ae1f1c0bc82b3017a3b54027906b02fa140c36882ef1f2204048a790f6817b1f4c3e8806d02f20404059c0b301e901b63e981010f8e1f442f0810503b609f4010816300da014c05e406d8d8203fc28c806c817b0ff46c88801017a066c20e915a80a7106c029925484fb1a8c3e987d102f21f1c0d8906b009e42b4299817d015625e48a541b1a15a1f4c3e88179020206c407a427b8bae12a42f6829b053909ce96a8275148909369018129825229120fdc10d03f6085e52681e583ca2b820fdcfbd04e638ea014c1fb0052083e1dc841b24a900a6014807283bf1a3410781de81bf06cc06f41698f9e05a20c4c049027105a62ec82168287014401741038fa6040a039c10100e647aa051c8f501450206040814281534b540544143947a0154080922d005e02640b48087149a167c6d287fd0d1d02a62c1808702850206080840314fe02ac054814d245a00bc0ff805516f602042c18189028508e611c824c84430f1411042798bae3c4a13bc27704f240ac29d903a84f30a4c0b7901e84ef403c7fa8eef200109d611f8189173109ce2158115147109ae436810c81bf037c803426180761162126c24d2001094e2a790fa825b13842ca4083810604b46c7424da03e14446e0423d9d5e06a46e04239847214ec2868da684733fd40138db4819702bc29d80ca846f293480342339d6206a46e4422b9aae3bbc6a942218456088401382931b3908ae7dc8d9b0cee3f52112d0ad04c108866cb84df1f79087675680271d4107b65268ffe83d7021c9018dbe830b29340f54005800a207c0c241b3836614ec2868dac836736ec0138ffa831f063c8108dc50a22400a0b9d03b004e37420aec2930cee370207bc07501ee138c375802502ba05ca0c7c18f1fee14346d4418f804e07b20a8c18f1375052e0a581b3034235920a5c2eb1c9503e60d98911123a15bc0cf80f9031204e405640f99222083422d8655000e370407c82950296054456a4219a0a2137c81c42138426403481c80271b9d084e1099007044e36b2109c1bd034a3722105c3d721b507a668d868c81db2474488813881d73f547dc816f1f8d035e06b810101ea05e407581010d5603b206bc1010066035c8a590471daa09f408081e8816702cc0d88588816703ac17d817d01661aa46fd81b181d60c748b480ec81bf37242889024819303240d8401f803e004406f408980ea02220b6c70d02d90806866865d223604e2076c2f5043a03b20fec26b028220e428e862683f32c245268b06825b04540968d48804300844a2412982522e0a0facdab0a7636e20f6cdb70a7637120f4c4090f2a35fa0dfca4d2009069e12181be82cf05e40b382fb034d063e3aa8751182d05de07481f902ed04a60fc8ae881db063c0768128831f063c44440ed831e3b7c0768edb02e2001a076c007031e3b7c0de816b1db203b477041299ad600a406b8129000d006e3c084e50c36006a0f0c1a9005d06fe4408388831f063c77081bf1ad6137c00341bf831e3b8400382931dde3b6476d918904863b943b88ee6831f06fc6b5818f1db6001c29d85211db1)))) (q (q (ReplayFast.packedGroup 6 0x113c14381050d4601640b184b302fa05cc09c813700720b5c44080752136117c22a8d931b0e1e646e986590ce60adc0a3870701a201ac09f836500c606bc455403982e604e40b184b3004e14ec227819f02f2063c0d18d53007218f42948883217a04ec0e28d5f027a056c18e832d046235c209dcd53026e04e4259819f039e366403885af02761e620d1c173089e05e40c78163004e14ec0e58d99089e08bc32182cd05d61dd40b8417982c61e54166417382c6113c0b3c28702cd05b6788909b0e51058e0478293004e113c14381631bae0b5c0d94163811e0a1c0b1816d01c62a7c0bd416d852614ec8174163811e0a1c16b8661057d05760c481ee8297052c29d80271b31052e6cb850d1f6d007600e853b004e363200ecd8b0a1a3dda001c6fb00060074347811781121c2438680bf1b2614348d68f84803b000c76480bf026e13a411787f71d9202fc0018137118e0072001c0ff022e000c7648277017e01bc84d816d0336138208bc11701ff24440b180fe824b058c2ca41178562049414386fb0d1e045a092c00b0df616540e6808b0d1e242405f909b0b3e361438680ef0a763e1208bc3c51f820494385870d1fa9043e140872a8113043c04481b90471043e044810f1b6a37047778dd0821f043c26f850d2055043e81d8487203d0226044814b02ba05ca044c14b0112043c6e081bd1b9a066c6ed410f829602240d28027206e066c824408982960a74227842f000602240878dc11a9a045c0bc410f80060a74044814b004e3904227842f021e05e609b81d68297000c0a581eb03461624217804903ea46840bc41f5885e12a40be87f303b5068e0d1814b201e07c6168868e834733340f5814b08de07c419d881b038e156473c81a31d6d07c62ac817982f240ea0f5c14b1b4e37440dcc64708b6191c49b8588829706e46d3814b1b9a05ac6e0414b83ea15540f5881b0296071a0f5c1f50a92000c0a041b9837207c40f581f5999a000c0ed41eb83d6137c2aa823c83e3137c795903683d73cac0f587f704ca3c720f5c003038e07ac0f6c549028107ae00181c703b716240a0804923ce186c30b89d506f5071e0178287199906e626f9000832b01bc0954185830a3bbc1498e62830b39b429d8e66830708ac6aa41759dde3fe2064c0c91b72137c811417183ea009c2868ff8812302447c6412d890e3bbc6aa41198fee192411741159b1a36d41478d70822340bc26f8dba8217042c0888dbb02e23722088c22702ea4092085d0391b9e143481440e79d4614ec75840bda5aa08da03fc07f1a26137c12c40b99f820882022c139026e0284005818101da08bc03a80451016039c008804701720a1c440929108a6115205cc595017a02e2022c0750142002c02280e703b6274405c859481c312dc1498f9c8173060405c40bd84fe00ba05bcefb025e0aac05b81830d1e02fc5cc8cc3050e07340e490a70422167c01a8a4d03c5023e02b8281011e0bb405e8f1505ee05ec19d9181045d023e05e8f1500ae0bdc2d8808f08c215541388a0301a20acc10380fd0b29023e05e805705ee16c41408f15011d02f6103828100ae0bdc07082870386083405e8a03011e08340e1828708c209c406882b301f902f61408057017a0bda070c28100ae0bdc070810b017b05ec176833b0179042e070828100ae0bdc0858c391056023a085c80b00a10386140868f050200f401f92bf145200bc02880e1048209bc526859f1ffd03f6010817680af0a0402b40ef9ef23df47778f76812f0bbc73940839dde3a82035cd611aba0a4c6b14057841a015c005806b05ee015c176822f052a230c36482070c9e020c1738135096200f4073880b023e00bc04b80ef000e3ab40d58fd50c2a0462077c0fd0a763a9c0d580ef1f9103f675081ab1f7a03be30a80ca812f025c7778293223e3bda04bc00704be02467c1816f1ef1020e117817b01fa45f48568091005e08941379203010502460e681b9058d020e0888f8c80af01ac17b8295118601cc048882f0d9208bc10387950c9e04b40038083137a45f4034809723360d4c194824d00ae3842041c0910f36081c17b82b300d620bc117819b0d460b9c0ca84b101061b2c4008287039a09340fd812903e2042a048c06b01de065477c8073030a024471c9203148a04547bc409180aa293404841859c7e3ffc02a8a4d147a04547c640ef80d61a3c1178341057203ba096d03f038e4082077c79b21fa0a9a041d125040e42b4028406b80d605ec23786690ce6280c039820705ee0acc2ca82b5010605dc8204083840e0ad4126406b85ee0a540cd86a300d6081c3cd80ef010503ee7be8707202102469018b988107020c02881db137a200409690ec810701cc35182b5041a07941268185021901ae3478207001601cc03582b5041a079412681ed021901ae00580730d1e0bdc0cd802f01f6076c0358091010607ac52240fb8016081c028406b80ea01aa077c05901f603bc09b40fb81f601aa077c06f01c60ab404a80b901dd0bde0c0829c85eb05fc827426f84de0902179d2ed1f6d0bbe735816f1cc90bb638f868e85d71c7c47e42d79e22275c09b405180a2238a0bbc751021503060bb80c0819b480c0664217842e0432156c299050e08120b2c0430a490236143808d055a1a3a046c345076e0eec0469241050e0b5c404816485af) (ReplayFast.packedGroup 6 0x479c01b861b25cd01c685c827880db006403282be80d7060c09684df1cd5019623488ef199a0af4160883b02fa1152031c0c920823754286902c80a7014c00c806300ca0a1c8b8406789920832032c05300320b54031c45d21721622030c1210185014e010801911e21fdc2688049123a327c26591e70c2e014c0cc81c5098209b2029d1e70fee0a1c2a883e707ba019401b835500ee0f044af4021803223c409c804923ce186c41d891d026e01c401b8140803300641178555110216540e28cc4803b007468c4019838601848bf8041004200f43fd80190aaa15340278025005e10c40da8053003a21fc0054061838645fc01e829a80a734644668d84803b007406582931dde3bda027c185012d0086877828305ba08bc2aa827101a2014c027819900420acc0604053845e15544c588ef04e22f1c310861701a201e40cb819d004218c40bb404f8aaa061c2ca404780d6087433b84df1d3d003e374800e808b011c08880450a1a375a023d043204a121c6e440459dde044201ccd9b1b323bbc6ce400b801603aa019cffb1dde405a012c025012100c609b813500de239a012c0ef0a760a4c7c2401d84be032a005c0630a760a4c7e44009a0ce19ac0f44005850e00cc01c80050012014c16b800b232a00740e18c9509ce00c401283af1ed23a647db8f4105ca0d942a08066804b009433280d48063014c7e180250cce3d341278f7e804b00c4346401d8072002c8ca828700120b5c0298005003a052c215802509ce05c2012c12301a9002e3478009800a00e4012808b00121fdc88d8617234e0b1a004c02501160a1c004800b032a426c03a816c801700e40049195000a00cc14380ef008e002c13e8c8c80171dac07481752029002601281c3007200cc1438009001604bc26c804501de09dc3868b990976382c7778e06808b0a1c0198039004a070c004800b025e1364045888101c6426c30b80b7149e0b1a005c287006600e4002802503860024045813502ce011484d828309e60294005811f1e01011608280ef04ee1c34159876b02a238f480a80611ff100260228135029e0024027819502b203ba027c08f02f6088c07182e6808b04bc022808f0b3e405a022c195263a03bc03185c1095a0a249478e2d0b3e0282012c03900660a1c0228039000a04dc0278617155a3312002c0250072001414380af009e01b40e481c3034e01f42da85b713ce0704144407d85060a040f7406d80da0a540cd807c809f013c8f3407d826e04e403e822f019e268407b81ce815f00940028039050e186c30b80af027204dc036819b04fa0ba4062807d042a46f2062c0ed0c9a26848848724815f185c0128005007200cc14380e301fe03bc03180af1dde1de47fd8ff904fa0ba2057c0a10c9e043a050c25b1df9018e7de8eef1f6d011e179842b1dde3ef2012c039000a00940e181df00630604140879c804b0a1c16b8053007200cc00e814b004a077c08c8030804b014c019828705ae007401c814b027204dc050818b030e0094023803184ce096c6b740058d1e00e40198005111e106c17183d900c602bc04581c30061018e21d8201111e0a1c076804f23ce0ba40af81c3134204e2002c039000a1fdc076804f210242e407f8139026e045c05580d3018a268403181cf25a632dc375400586b200e40198287033e041405781c90386069c0778005025e4afc2cf8fbd03c610ac5868101055100162cf8fbd1d4238ec2158d7b000902be1438045845e220412a4039815e00e40e6868f008903563a6812701d102be0e6803901da0a1c03e82d7050206ca03ec137045e01b42748075811e1c9201cc1cd027200e403a84d3056101d601c81cd0272033c06a83bb04520a1c2a28ecf077200cc68e868f045e03444408151240602ba01cc1cd0272033c06a80390fee47bc2174039839a04e40e5922102fa02ac09b8033050e00e435188f500b201f4347822f00ea13a422a9291059a05243ca879b25ea018c90180fa80fb1aec01cc1cd0272033c0e59221015610bc8d081170072018c140806c80c70a1c03e8035043e2d941658c2c8073073409c80cf23ce185c8d080d50396488409b8287076e298c55680390b86076c03180e1055e087c0ec8b8281c303a4668894905e20da2031c0c91f46375412e8f288073073409b8139038a4a3c1614033889e00e421780e1050e00e403182930a76113c01982771f0a1c340878b9880670384143803900c6009c29d844f023600cc09c801d0e1a2e6409d81cb1aa604542278119008e4a3436f8e310d1a05c40c783b70cca14a40938234822b14ec01c828700c603840198027022a002c59b413b8a7600e4143806301c200cc08d844f003a1c345cc9195004e36642158b7a82473be40d94033839a070c0198cb91d263a6c12d824f1d0e148c7484033839a0a8c0e48287027a186c30b86451a3604ec0a381cd0d1e070c14380330566048a019c15f0065051e5f78bfd18160e943a18fcc82770d6464a8a63027504f6347868d0cca0a04393413b82760d7c1ae8f5082773f3c7a1411b833e02247c381cd0392070c7e58e6f1d520a8c215813d0b5e0e7c8188bfd0c8a077a070c2870072018c149853b096e293481581f70d1d018e149844f05ae220408d842f2136117c39280bf0c46185c5cc823b01c212dc5268f5d0e5a415a01cc293004e)) (q (ReplayFast.packedGroup 6 0x4e22781f30002004c29d8539058a3e247a982471e15004e7e8853b1f89000600b8029004613a40008729035a1c9a000c0050026008c11180c7025e03d4017802900de007c000868f0342468c7348e77052639ea011c013005201bc01181348053001408e80050026000414c815d005200ac164802e8057031c00281a1005639c2014c299000a007c0098001059200bc0d081ab005100ae69291a28053031c0158069005a14ec73b803f005100b68d18e688057423417040298532057406380051cee3f74692865e803f004c00b801b80360a641648910803700440634017802601dc04c80138026000c00b8679008a006c6e482931b5a007c017881b02ad007e63b86790052011200dc0030cf219dc26f90071a56007c001801a8053000c00fc1ed0b29005e00b8dc91bae007c334800d0051007e00b8dd709ba005c6eb801f1b9200ac6dd85591b5a022425b802d09d2044c09b8a3c805b005c6eb87270d1d00ae23280298ab206ca00fc0171bae004c63b8dc9003e06cc3238028803f004c0be8003003d009e0018021801a00ba00bc0172086008400685588043004c06f868f0006094c695802b046600ba00bc0130002005c010800301be094c34780271a2a0784015c66902fa10bc254871900be32d2010c50d0026191c2ac80211a3e00a600182db02821a3c03582d28043000c2ac817d003f094c0f74017804e004c0018039002e006e017881b00fd005e00980030b2a34dc0f680448027042c1098013002e006c82182271bad006e795816b1b91005e0858213002608646e7401380260a640d8817d0ab1004e15d805c80033ac416681f30002359c26f80271d7215647514001800600bc00d806f04862444751802d002e236c1be8e971d1e007c08280010046379a000c64100760a0c25c828d027e22b485d87f904c2000405d81530136004c726401f8006026200dceab006e3bbc2c58eb8802f3a5c37d870d0e0e3af431b8ebe80130e3c020803f000610ec01082031f82002410588328023000c2ca400d8022007c0f3800d0022007c00b84a9050605f40db801b0b2a1fdc18287f2803701bc00d401f802205f4866801f00de008e01e8095000a024a00fc01f085e1a8c02c8011095205f402d800323b1007e21781ad00230b6c0068011085e198400f401185b2003401482cd002223d409c82db0e363be400b84a90242291401186b9013d008e1508cd100461c3c0e94011859a0b6c77c817d1ae601248f382d9001a00a400b8119054200440288eef00ce3342014c17d0d5a0a2c6b9401f85b205f486686ad045d005e00b807b003e077401587990139007e0be8283036e005c14284a902fa1fcc030401b82ca010c0028094802f0b6446382da801b000c0844005818e000e00181f1001d000e168868f0b3e000c002800c8007000c1438dbf002e22047aa82511f19005e001822f0fee0132001c1c30005003603a82b505a21a3c03a82d1025200a401a801b056601d44c580fd05a204a4901804b001a01cc10b80571ffd0036168819b003e003411780d1085e433433986c7002e117a00fc88100c2018c3f182da801b1fdc141819f060a00340a0807900c6007c8f0406191020b6416782da80af01cc22d82e92081012e16680732085003600681c6806b00a400d81d503a20a9403a898b02fe03f403882e90ed6012c1bc8d888053006c03a8287016a00a40ea83bd068a0234135806d1012362200dc2f70007000c14381f10036244402190a300c9006e0018075056a0b4403b819b050e00d400c824d003601cc16c90cd085e01a404e803d228e051436281fc8037262c6908fff203a085c2a082d9085e0b6c00d9040806b01bc14388810006073416880931d8600f414d80730491000e03b807505a2031c002808b050e073434780ff0256015c001838b2136069c05f827b006a2e640a881be800701dc0638287011604ac02b82d100ea073434780ff052a07240028091001610ac1348fff02d2000c92081f91aea04bc2778f0d0962018203cc17d01b501de03c82cd00ed01e6063800505a21a3c0c6407792220b4407980750252043405e81e480eb07c42cf82df234a083c03a876b040e417a03ac22d129101c690182f480db15844c78691222901ae28c859480cf008c6bb401184960042032c29105b100363fb8305001901869478288809b01340034053a04a40bc1498ffa802336046b8400d82fa076c1b690b900ce0044006824480a31434125404d8262363c1328f8c807336b426f9016805b3ac41498eb88033028c01680191d3900de0738eaa805b0a4c29d8ea68033020c051400f8032014c030829903260644026800f03120dfc01b92be801f01ac00c88f100c2014c0108555032606440268065050e1fdc01c800f00a2155414387f7047e44e406e820901f209cc395817d099200b42a8400f8fee014411f8aa9227209cc39590b911ea1ca4007810680d7006447880610aaa014c0c98191009a019414380210fee021414f8051815a0374028404d9036029c418804d0c72036403840399b7e001c150826306ee00e2032c18300d639b42868e7280c31654030801900a60acc01088f1038a019410d898a80cb083c0dd87f701fa018c1c0826c80c3014c010801911e201942ca818b00da0a540cd8061006e2472030c2db041a018201bc0490996) (q (ReplayFast.packedGroup 4 0x240038011149a03c2000c0010041002e01380018002060410380b2800300340058001002d002e0cf8013001601545ac8155001a2dec00792d50b0642b405580870199005e0cf8012802b00548c3400385a209d400140018002020200ac23f0005004e89c8002802302c4001400f85a22e0a005c1ff000500261688ae8800f0b445cc400385060b740008a3900aa001c14180030409001e00382d10002202c0a690ad015600340178a3d01522912003c001001a10a40a140058002040c079400180020024099868e8003031c0088007000a039406380130002066c0078011000e001400580150031002e063800103360044002800b002b00c42a4835b08a9002e0d081ab018e00040cd8005002a001c012804f001633e430a8efb02c20072009c00905ba001c063800f008e001406b81a9002208bc2a98549026e02e414b859f18da095a003c00701d9002600282990239001e0638005024900060f98005023a000400b801b000e14ec00285570012004c1958f528027000400b8007003614ec29c8f0b048e3e22004c001002e006c22780070a76014c00480128037001c000801703e2006c0194007800e006c80340078002001c00bc0050aaa0472003d0251f2a00040b790430a72001c00b8fdd058a091c7ab4017800214e4003825b1f29) (ReplayFast.packedGroup 0 0x3e200340018001000a002c02a886d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33763 : (runProg 6 (evenMask 217) (s33763,get4 s33763 0) p33763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7743 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z795 16),Z4679,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1531 93),(R Z5656 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6986,Z2467,Z2467⟩⟩,⟨⟨(R u20 Z158 20),Z3635,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1077 93),(R Z4864 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R Z6054 u88 88),Z1825,Z1825⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7308 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3831,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1220 20),Z5133,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2045,Z6510,Z2045,Z2045⟩,⟨Z2844,Z7532,Z2844,Z2844⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4219 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1406,(R (R Z5263 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u60 Z2256 60),Z6809,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),(R (R Z7651 u64 64) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,(R Z7773 u104 104),(R u65 Z29 65)⟩,⟨Z926,Z4756,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5719,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z7084,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z4928 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1843,Z6178,Z1843,Z1843⟩,⟨(R Z2731 u125 125),Z7356,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 Z367 16),Z3881,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1310,(R Z5174 u106 106),Z1310,Z1310⟩,⟨Z2150,(R Z6606 u104 104),Z2150,Z2150⟩,⟨(R Z2887 u104 104),Z7550,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 Z566 16),Z4314,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1423 60),(R (R (R Z5294 u15 15) u79 79) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),(R Z6840 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7675 u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7806 u104 104),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),(R (R Z4778 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7147 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨Z1170,Z5007,Z1170,Z1170⟩,⟨Z1946,(R Z6354 u88 88),Z1946,Z1946⟩,⟨(R u126 Z2777 126),(R Z7489 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R Z5221 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2209,Z6713,Z2209,Z2209⟩,⟨(R u60 Z2949 60),Z7578,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z599,(R Z4486 u106 106),Z599,Z599⟩,⟨(R (R Z1463 u84 84) u124 124),Z5453,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6858 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3263 u125 125),Z7694,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7844,(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),Z4822,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5982 u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2589 49),Z7246,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z295,Z3801,Z295,Z295⟩,⟨Z1204,(R (R Z5064 u15 15) u79 79),Z1204,Z1204⟩,⟨(R u103 Z2015 103),Z6426,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2818,(R Z7506 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z491,(R (R Z4195 u15 15) u79 79),Z491,Z491⟩,⟨Z1374,(R (R Z5241 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2239,(R Z6771 u104 104),Z2239,Z2239⟩,⟨Z3043,Z7621,Z3043,Z3043⟩⟩,⟨⟨Z671,(R (R Z4562 u100 100) u106 106),Z671,Z671⟩,⟨(R u93 Z1490 93),Z5538,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6893 u104 104),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3323,(R Z7717 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7748,(R u1 Z15 1)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R Z4734 u15 15) u79 79),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5662,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2484 u80 80),(R Z6993 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z1095,(R Z4883 u106 106),Z1095,Z1095⟩,⟨Z1829,(R Z6070 u104 104),Z1829,Z1829⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7312 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3854,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1255 29),(R Z5141 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,Z6541,Z2049,Z2049⟩,⟨Z2852,Z7537,Z2852,Z2852⟩⟩,⟨⟨Z542,(R (R Z4230 u15 15) u79 79),Z542,Z542⟩,⟨Z1410,(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),Z1410,Z1410⟩,⟨(R u60 Z2262 60),(R Z6818 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7659 u64 64) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7781 u64 64),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R Z4761 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1606,(R Z5734 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z7088,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3679,Z244,Z244⟩,⟨(R Z1143 u88 88),(R (R Z4933 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6194,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z7365,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z371 16),Z3885,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1322,Z5182,Z1322,Z1322⟩,⟨Z2156,(R Z6622 u104 104),Z2156,Z2156⟩,⟨(R (R Z2891 u88 88) u104 104),Z7555,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z570 16),Z4334,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5302 u15 15) u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2305 45),Z6845,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3232 u64 64),(R Z7680 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R (R Z7811 u64 64) u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),Z4799,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z7174,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z3733,Z282,Z282⟩,⟨Z1190,(R Z5017 u100 100),Z1190,Z1190⟩,⟨Z1956,Z6366,Z1956,Z1956⟩,⟨Z2783,(R Z7493 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),Z4087,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1349,Z1349⟩,⟨Z2217,(R Z6740 u104 104),Z2217,Z2217⟩,⟨(R u126 Z2990 126),Z7586,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z606,(R Z4526 u106 106),Z606,Z606⟩,⟨(R u29 Z1469 29),(R Z5468 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R (R Z6862 u64 64) u104 104),Z2329,Z2329⟩,⟨Z3298,Z7699,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),Z4834,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1788 u39 39),(R Z5998 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R Z7256 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z299,Z3817,Z299,Z299⟩,⟨(R u20 Z1208 20),(R (R Z5069 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2022 103),(R Z6450 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R Z7511 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z502,(R (R Z4200 u15 15) u79 79),Z502,Z502⟩,⟨Z1383,(R (R Z5247 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2243,Z6793,Z2243,Z2243⟩,⟨(R Z3047 u124 124),(R Z7633 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4574 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5577,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R Z6947 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7721,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7755,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4742,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5693,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z7010 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3649,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1109,Z4906,Z1109,Z1109⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7323,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z359,Z3861,Z359,Z359⟩,⟨(R u93 Z1286 93),(R Z5148 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),Z6554,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2862 u64 64),(R Z7541 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z554,(R (R Z4235 u15 15) u79 79),Z554,Z554⟩,⟨Z1414,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1414,Z1414⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6822 u88 88),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7663 u88 88) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7788,(R u1 Z38 1)⟩,⟨Z934,(R (R Z4769 u15 15) u79 79),Z934,Z934⟩,⟨Z1645,Z5743,Z1645,Z1645⟩,⟨(R u113 Z2519 113),Z7093,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3696,Z262,Z262⟩,⟨(R Z1147 u88 88),Z4979,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6218,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,(R (R Z7376 u64 64) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z3984 u15 15) u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,(R (R Z5210 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2160,(R Z6651 u64 64),Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z7566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,Z4374,Z574,Z574⟩,⟨(R u60 Z1432 60),Z5422,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),Z6849,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R (R Z7684 u64 64) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z87,Z3564,(R Z7822 u64 64),Z87⟩,⟨(R u20 Z995 20),Z4804,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7205,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,⟨(R Z1195 u88 88),(R Z5037 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z6382,Z1968,Z1968⟩,⟨Z2796,Z7498,Z2796,Z2796⟩⟩,⟨⟨Z471,(R (R Z4123 u15 15) u79 79),Z471,Z471⟩,⟨Z1356,(R (R Z5230 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2222,Z6754,Z2222,Z2222⟩,⟨(R u60 Z3005 60),Z7603,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4534,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1475 29),Z5477,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6869,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3305 126),(R Z7704 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1013 20),Z4850,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u103 Z1809 103),Z6014,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z7264 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3822,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1212 20),Z5097,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6466 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7515,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4209 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1390,(R (R Z5252 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2247,Z6797,Z2247,Z2247⟩,⟨(R u60 Z3054 60),(R Z7638 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z722,Z4607,Z722,Z722⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6952,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,Z7734,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7761,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4751 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5711 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z7039,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3656,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1117,(R (R Z4924 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1837,Z6130,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7343,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨(R u93 Z1299 93),Z5160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6573,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z7545 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4240 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u20 Z1418 20),(R (R Z5281 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z6830,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨(R u126 Z3197 126),(R Z7671 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3514,(R (R Z7802 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z979,(R (R Z4773 u15 15) u79 79),Z979,Z979⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5774 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z7129 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3712,Z269,Z269⟩,⟨Z1158,Z4991,Z1158,Z1158⟩,⟨Z1937,Z6258,Z1937,Z1937⟩,⟨Z2772,(R Z7387 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4015,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1336,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1336,Z1336⟩,⟨Z2198,Z6674,Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z7571 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z583 16),Z4451,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1445,(R Z5436 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6854,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3258 u125 125),(R Z7689 u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,Z7835,(R u1 Z91 1)⟩,⟨(R u20 Z999 20),Z4809,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1737,Z5962,Z1737,Z1737⟩,⟨Z2575,Z7209,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,⟨(R Z1199 u88 88),(R (R Z5060 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),Z6406,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2811 u39 39),(R Z7502 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z481,(R Z4164 u106 106),Z481,Z481⟩,⟨Z1360,(R (R Z5236 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2229,Z6759,Z2229,Z2229⟩,⟨Z3037,Z7612,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4551,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5499,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6876,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3317,(R Z7709 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R Z4859 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2628,Z7278,Z2628,Z2628⟩⟩,⟨⟨Z332,Z3827,Z332,Z332⟩,⟨Z1216,(R Z5120 u106 106),Z1216,Z1216⟩,⟨Z2041,(R Z6486 u88 88),Z2041,Z2041⟩,⟨Z2835,(R Z7523 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z516,(R (R (R Z4213 u15 15) u79 79) u100 100),Z516,Z516⟩,⟨Z1395,(R (R (R Z5258 u15 15) u79 79) u100 100),Z1395,Z1395⟩,⟨(R u60 Z2252 60),Z6804,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3061 60),(R (R Z7644 u88 88) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4652 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1527 93),(R Z5633 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u16 Z2442 16),(R (R Z6974 u88 88) u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3386,(R Z7745 u104 104),(R u1 Z8 1)⟩,⟨(R u16 Z796 16),Z4707,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1532 93),Z5657,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6987,Z2473,Z2473⟩⟩,⟨⟨Z159,Z3637,Z159,Z159⟩,⟨(R u93 Z1082 93),(R Z4869 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z6058,Z1826,Z1826⟩,⟨(R u20 Z2647 20),Z7309,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z347 u79 79),Z3832,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1221,Z5137,Z1221,Z1221⟩,⟨Z2046,Z6514,Z2046,Z2046⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨Z536,(R (R Z4220 u15 15) u79 79),Z536,Z536⟩,⟨Z1407,(R (R Z5264 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u60 Z2258 60),(R Z6810 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),(R (R Z7652 u88 88) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R Z7774 u104 104),(R u65 Z30 65)⟩,⟨Z927,Z4757,Z927,Z927⟩,⟨(R u93 Z1592 93),Z5720,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z7085,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R (R Z4930 u15 15) u79 79) u106 106),Z1131,Z1131⟩,⟨Z1844,Z6182,Z1844,Z1844⟩,⟨Z2734,(R Z7361 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z368 16),Z3882,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1315,(R Z5177 u106 106),Z1315,Z1315⟩,⟨Z2151,(R Z6610 u104 104),Z2151,Z2151⟩,⟨(R Z2888 u88 88),(R Z7551 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z567,Z4316,Z567,Z567⟩,⟨(R u20 Z1424 20),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2302 45),Z6841,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7676 u88 88),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R (R Z7807 u64 64) u104 104),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),(R (R Z4779 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨Z1172,(R (R Z5014 u100 100) u106 106),Z1172,Z1172⟩,⟨Z1947,(R Z6355 u88 88),Z1947,Z1947⟩,⟨(R u126 Z2778 126),Z7490,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4054 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R (R Z5222 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2210,(R Z6719 u88 88),Z2210,Z2210⟩,⟨(R u60 Z2962 60),Z7579,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z600,(R Z4514 u100 100),Z600,Z600⟩,⟨(R (R Z1464 u84 84) u124 124),Z5458,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R Z6859 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3292 126),Z7695,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7846,(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),Z4829,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1763 u106 106),Z5986,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z7248,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z296,Z3810,Z296,Z296⟩,⟨Z1205,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1205,Z1205⟩,⟨(R u103 Z2016 103),Z6430,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),(R Z7507 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z496,(R (R Z4196 u15 15) u79 79),Z496,Z496⟩,⟨Z1375,(R (R Z5242 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2240,Z6773,Z2240,Z2240⟩,⟨Z3044,(R Z7622 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4564 u100 100) u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5554,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6903,Z2382,Z2382⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7752,(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u15 15) 16),Z4736,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5673 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6995,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z172,Z3644,Z172,Z172⟩,⟨Z1098,(R Z4888 u106 106),Z1098,Z1098⟩,⟨Z1830,Z6078,Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u100 100),Z7313,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z356,Z3858,Z356,Z356⟩,⟨(R u29 Z1266 29),Z5143,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2050,Z6542,Z2050,Z2050⟩,⟨Z2853,(R Z7538 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z546,(R (R Z4231 u15 15) u79 79),Z546,Z546⟩,⟨Z1411,(R (R (R Z5271 u15 15) u79 79) u100 100),Z1411,Z1411⟩,⟨Z2264,(R Z6819 u88 88),Z2264,Z2264⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7660 u88 88) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7782,Z35⟩,⟨(R Z931 u84 84),Z4763,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u16 Z1623 16),Z5738,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2516 113),Z7089,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨(R Z1144 u88 88),(R (R Z4936 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6202 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,(R Z7369 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z372,Z3886,Z372,Z372⟩,⟨Z1323,Z5186,Z1323,Z1323⟩,⟨Z2157,(R (R Z6626 u64 64) u104 104),Z2157,Z2157⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7556 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z571 16),Z4335,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),(R (R Z5303 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z6846,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3233 u64 64),(R (R Z7681 u64 64) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R Z7813 u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z4800,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z7183,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨Z1191,(R Z5022 u106 106),Z1191,Z1191⟩,⟨Z1957,(R Z6370 u104 104),Z1957,Z1957⟩,⟨Z2787,Z7494,Z2787,Z2787⟩⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,⟨Z1353,(R (R Z5226 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2218,Z6741,Z2218,Z2218⟩,⟨(R (R Z2996 u106 106) u124 124),Z7591,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z607,(R Z4527 u106 106),Z607,Z607⟩,⟨(R u29 Z1470 29),(R Z5474 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6863,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,Z7700,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),Z4837,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1789,Z6001,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z7257 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1209,(R (R Z5072 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u103 Z2023 103),(R Z6454 u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2827 103),Z7512,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z506,(R (R Z4202 u15 15) u79 79),Z506,Z506⟩,⟨Z1384,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1384,Z1384⟩,⟨Z2244,(R Z6794 u88 88),Z2244,Z2244⟩,⟨(R Z3048 u124 124),(R (R Z7635 u88 88) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4595 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5580,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2409 109),Z6949,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7722 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7756,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4744 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5694,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2498 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3651,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1111,(R Z4911 u100 100),Z1111,Z1111⟩,⟨Z1834,(R Z6098 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z7334 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z3862,Z360,Z360⟩,⟨(R u93 Z1287 93),(R Z5151 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨(R Z2864 u64 64),(R Z7542 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4236 u15 15) u79 79),Z558,Z558⟩,⟨(R u20 Z1415 20),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6823 u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7665 u88 88) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,Z7789,(R u1 Z39 1)⟩,⟨Z936,(R (R Z4770 u15 15) u79 79),Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),Z5746,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u126 Z2768 126),Z7381,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3991,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1330,(R (R Z5211 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R Z7567 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4378,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5425,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2313 109),Z6850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R Z7685 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7825,Z88⟩,⟨(R u20 Z996 20),(R Z4806 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1734,Z5865,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z7206,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,⟨(R Z1196 u88 88),(R Z5041 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z6386,Z1969,Z1969⟩,⟨Z2802,Z7499,Z2802,Z2802⟩⟩,⟨⟨Z472,(R (R Z4124 u15 15) u79 79),Z472,Z472⟩,⟨Z1357,(R (R Z5231 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,⟨(R u60 Z3006 60),(R Z7604 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4538,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5489 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6870,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u126 Z3306 126),(R Z7705 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1014 20),(R Z4852 u106 106),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1815 u100 100),Z6018,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),(R Z7266 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3823,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u20 Z1213 20),Z5104,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6470 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2831,Z7516,Z2831,Z2831⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4210 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1392,(R (R Z5253 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u60 Z2248 60),(R Z6798 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R Z7641 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z788 16),Z4608,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6953,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7769 u104 104),(R u65 Z26 65)⟩,⟨Z883,Z4753,Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5712 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z7054,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3658,Z194,Z194⟩,⟨Z1118,(R (R Z4925 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1838,Z6146,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z7344,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3868,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7546,Z2868,Z2868⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4250 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1420 60),(R (R Z5284 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),(R Z6831 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3199 126),(R (R Z7672 u64 64) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R Z7803 u104 104),(R u1 Z45 1)⟩,⟨Z980,(R (R (R Z4774 u15 15) u79 79) u100 100),Z980,Z980⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5775 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z7131,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3713,Z270,Z270⟩,⟨Z1161,Z4997,Z1161,Z1161⟩,⟨Z1940,Z6270,Z1940,Z1940⟩,⟨(R u126 Z2774 126),Z7390,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,⟨Z1337,(R (R Z5216 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2199,Z6681,Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z7572 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z593,Z4455,Z593,Z593⟩,⟨Z1451,Z5438,Z1451,Z1451⟩,⟨(R u109 Z2318 109),(R Z6855 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3259 u125 125),Z7690,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7836 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),Z4814,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5966,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2578 49),(R Z7232 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨Z1200,(R (R Z5061 u15 15) u79 79),Z1200,Z1200⟩,⟨(R Z1974 u104 104),Z6410,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2815,(R Z7503 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z483,Z4174,Z483,Z483⟩,⟨Z1363,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1363,Z1363⟩,⟨Z2235,(R Z6763 u64 64),Z2235,Z2235⟩,⟨Z3038,(R Z7617 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4552,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z6877 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,(R Z7710 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),(R (R Z4861 u100 100) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u60 Z2633 60),(R Z7282 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3828,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1217,Z5127,Z1217,Z1217⟩,⟨Z2042,(R (R Z6490 u64 64) u88 88),Z2042,Z2042⟩,⟨Z2840,Z7524,Z2840,Z2840⟩⟩,⟨⟨Z522,(R (R (R Z4214 u15 15) u79 79) u100 100),Z522,Z522⟩,⟨Z1396,(R (R Z5259 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2253,(R Z6806 u88 88),Z2253,Z2253⟩,⟨(R u60 Z3062 60),(R Z7645 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4655 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1528 93),Z5646,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2444 16),(R Z6977 u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3375,(R Z7740 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7746 u104 104),(R u1 Z12 1)⟩,⟨(R u16 Z797 16),Z4719,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5658,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2482 u104 104),Z6990,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u20 Z160 20),Z3639,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1083 93),Z4871,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z6062,Z1827,Z1827⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7310,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z353,Z3840,Z353,Z353⟩,⟨Z1225,(R Z5138 u100 100),Z1225,Z1225⟩,⟨Z2047,Z6534,Z2047,Z2047⟩,⟨Z2847,Z7534,Z2847,Z2847⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z4226 u15 15) u79 79) u106 106),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1408,(R (R Z5267 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u60 Z2259 60),Z6811,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7654 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7775 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z928,(R Z4758 u100 100),Z928,Z928⟩,⟨(R u93 Z1594 93),Z5721,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z7086,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z4931 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1871,(R Z6186 u88 88),Z1871,Z1871⟩,⟨Z2737,(R Z7362 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z369,Z3883,Z369,Z369⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨Z2152,(R Z6614 u104 104),Z2152,Z2152⟩,⟨(R (R Z2889 u88 88) u104 104),Z7553,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨(R u60 Z1426 60),(R (R Z5298 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),Z6842,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7677 u64 64) u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R Z7808 u104 104),(R u65 Z66 65)⟩,⟨Z988,(R (R Z4780 u15 15) u79 79),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7157 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3722,Z277,Z277⟩,⟨Z1186,(R Z5015 u100 100),Z1186,Z1186⟩,⟨Z1948,Z6358,Z1948,Z1948⟩,⟨Z2779,Z7491,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4055 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5223 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2211,(R Z6723 u104 104),Z2211,Z2211⟩,⟨(R Z2971 u62 62),(R Z7580 u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z601,(R Z4516 u100 100),Z601,Z601⟩,⟨(R (R Z1465 u84 84) u124 124),Z5459,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R Z6860 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3293 126),(R Z7696 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R Z7848 u64 64),(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R Z4831 u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z7249 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z297,Z3811,Z297,Z297⟩,⟨(R u20 Z1206 20),(R (R Z5067 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2019 103),Z6434,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),(R Z7509 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z497,(R (R Z4198 u15 15) u79 79),Z497,Z497⟩,⟨Z1380,(R (R Z5243 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2241,Z6774,Z2241,Z2241⟩,⟨Z3045,Z7625,Z3045,Z3045⟩⟩,⟨⟨Z696,(R Z4568 u100 100),Z696,Z696⟩,⟨(R u93 Z1493 93),(R Z5567 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6918,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z7719,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R Z7753 u64 64),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4737,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5675,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7000 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z178,Z3645,Z178,Z178⟩,⟨Z1107,Z4897,Z1107,Z1107⟩,⟨Z1831,Z6082,Z1831,Z1831⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7314,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z357,Z3859,Z357,Z357⟩,⟨(R u29 Z1267 29),Z5144,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2053 u39 39),Z6546,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2856,(R Z7539 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z547,(R (R Z4232 u15 15) u79 79),Z547,Z547⟩,⟨Z1412,(R (R (R Z5272 u15 15) u79 79) u100 100),Z1412,Z1412⟩,⟨Z2275,(R Z6820 u88 88),Z2275,Z2275⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7661 u88 88) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7785,(R u1 Z36 1)⟩,⟨(R Z932 u84 84),Z4764,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1628 u64 64),Z5739,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),Z7090,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3690,Z255,Z255⟩,⟨(R Z1145 u88 88),Z4957,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z6210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z7371 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z3982 u15 15) u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1327,(R (R Z5208 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2158,Z6630,Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z7559,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z572 16),Z4336,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u20 Z1430 20),(R (R Z5306 u15 15) u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2307 45),(R Z6847 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3234 u64 64),(R Z7682 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7818,(R u65 Z70 65)⟩,⟨(R u20 Z993 20),Z4802,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨Z1192,Z5025,Z1192,Z1192⟩,⟨Z1960,Z6374,Z1960,Z1960⟩,⟨Z2791,Z7495,Z2791,Z2791⟩⟩,⟨⟨Z459,(R (R Z4121 u15 15) u79 79),Z459,Z459⟩,⟨Z1354,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1354,Z1354⟩,⟨Z2219,Z6743,Z2219,Z2219⟩,⟨Z2999,Z7595,Z2999,Z2999⟩⟩,⟨⟨Z611,(R Z4528 u106 106),Z611,Z611⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z7702,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),Z4838,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1791 u39 39),Z6006,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z7259,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3820,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1210,Z5093,Z1210,Z1210⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6458 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2828,Z7513,Z2828,Z2828⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4206 u15 15) u79 79),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1385,(R (R Z5249 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u60 Z2245 60),Z6795,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R Z7636 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4596 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6950,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7757,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5701,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7029,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3653,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1114,(R (R Z4922 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨Z2705,(R Z7337 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u16 Z361 16),Z3863,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1292 93),(R Z5156 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z6566 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2865 u64 64),(R Z7543 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4238 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1416,(R (R Z5279 u15 15) u79 79),Z1416,Z1416⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R Z6828 u64 64) u88 88),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R u126 Z3195 126),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R Z7797 u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z941 20),(R (R Z4771 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1654 u88 88),(R Z5757 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,(R Z7111 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨Z1154,(R Z4981 u100 100),Z1154,Z1154⟩,⟨Z1925,(R Z6246 u88 88),Z1925,Z1925⟩,⟨(R u126 Z2769 126),(R Z7382 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4007,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1333,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1333,Z1333⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z7568 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4406,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,Z5426,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3244,(R (R Z7687 u64 64) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R Z7832 u64 64),(R u1 Z89 1)⟩,⟨(R u20 Z997 20),Z4807,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z7207 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨(R Z1197 u88 88),(R (R Z5058 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6399 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2805,(R Z7500 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z475,Z4134,Z475,Z475⟩,⟨Z1358,(R (R Z5234 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2224,(R Z6756 u104 104),Z2224,Z2224⟩,⟨(R u60 Z3009 60),(R Z7606 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4539,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1483 29),Z5495,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z6872,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3310,(R Z7706 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1015 20),Z4855,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1819,Z6022,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z7269 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3825,Z329,Z329⟩,⟨(R u20 Z1214 20),Z5110,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6474 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7520,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4211 u15 15) u79 79),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1393,(R (R Z5254 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2249,Z6799,Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R (R Z7642 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4619,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1506 29),(R Z5608 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6971 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3359,Z7736,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R Z7770 u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z894 20),Z4754,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),(R Z5713 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z7082,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3660,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z4926 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1839,Z6150,Z1839,Z1839⟩,⟨(R u113 Z2719 113),Z7353,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,⟨Z1307,(R Z5172 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6578,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z7547,Z2871,Z2871⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4251 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u20 Z1421 20),(R (R (R Z5292 u15 15) u79 79) u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2298 45),Z6833,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7673 u88 88),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7804 u104 104),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),(R (R Z4775 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5779 u100 100),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z7135,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z271,Z3715,Z271,Z271⟩,⟨Z1167,Z5001,Z1167,Z1167⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u126 Z2775 126),(R Z7391 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R (R Z5217 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2204,Z6682,Z2204,Z2204⟩,⟨(R Z2942 u125 125),(R Z7576 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨(R (R Z1461 u84 84) u124 124),Z5448,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6856 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3260 u125 125),Z7691,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R Z7839 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),Z4815,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5974,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2586 49),(R Z7234 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z3764,Z293,Z293⟩,⟨(R u20 Z1202 20),(R (R Z5062 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1975,(R Z6418 u104 104),Z1975,Z1975⟩,⟨(R u103 Z2816 103),(R (R Z7504 u88 88) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z486,Z4186,Z486,Z486⟩,⟨Z1368,(R (R Z5238 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2237,Z6769,Z2237,Z2237⟩,⟨Z3041,Z7618,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4553 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6887,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3320,(R (R Z7711 u64 64) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨(R u93 Z1070 93),(R Z4862 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z6046,Z1823,Z1823⟩,⟨(R u60 Z2639 60),Z7285,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3829,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u20 Z1218 20),(R Z5131 u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2043,Z6494,Z2043,Z2043⟩,⟨Z2841,Z7525,Z2841,Z2841⟩⟩,⟨⟨Z532,(R (R (R Z4215 u15 15) u79 79) u100 100),Z532,Z532⟩,⟨Z1401,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1401,Z1401⟩,⟨(R u60 Z2254 60),Z6807,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),(R Z7646 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4658 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1529 93),(R Z5653 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2453 16),Z6982,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3382,(R Z7741 u104 104),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R (R Z7747 u64 64) u104 104),(R u1 Z13 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4733,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1534 93),Z5659,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6992,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u20 Z161 20),Z3641,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1091,Z4872,Z1091,Z1091⟩,⟨Z1828,Z6066,Z1828,Z1828⟩,⟨(R (R Z2675 u100 100) u124 124),Z7311,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨Z2048,(R Z6538 u104 104),Z2048,Z2048⟩,⟨Z2850,Z7536,Z2850,Z2850⟩⟩,⟨⟨Z541,(R (R (R Z4227 u15 15) u79 79) u106 106),Z541,Z541⟩,⟨Z1409,(R (R (R Z5268 u15 15) u79 79) u100 100),Z1409,Z1409⟩,⟨(R u60 Z2261 60),Z6812,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7655 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7776,(R u65 Z32 65)⟩,⟨Z929,Z4759,Z929,Z929⟩,⟨(R Z1604 u79 79),(R Z5733 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2514 113),(R Z7087 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R (R Z4932 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1879 45),Z6190,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,Z7364,Z2746,Z2746⟩⟩,⟨⟨(R u16 Z370 16),Z3884,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1321,Z5179,Z1321,Z1321⟩,⟨Z2153,(R Z6618 u104 104),Z2153,Z2153⟩,⟨(R (R Z2890 u88 88) u104 104),Z7554,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z569,Z4327,Z569,Z569⟩,⟨(R u20 Z1427 20),(R (R Z5299 u15 15) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2304 45),Z6843,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3211,(R Z7678 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R Z7810 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),(R (R Z4783 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5810,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3729,Z281,Z281⟩,⟨Z1187,(R Z5016 u100 100),Z1187,Z1187⟩,⟨Z1950,Z6362,Z1950,Z1950⟩,⟨(R u126 Z2780 126),Z7492,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4056 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R (R Z5224 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2212,(R Z6736 u88 88),Z2212,Z2212⟩,⟨(R u126 Z2979 126),Z7582,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z605,Z4520,Z605,Z605⟩,⟨(R u29 Z1468 29),(R Z5464 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6861 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u126 Z3294 126),(R Z7697 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1006 20),Z4833,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z7251,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z298,Z3816,Z298,Z298⟩,⟨(R u20 Z1207 20),(R (R Z5068 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2021 103),Z6438,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2822,(R Z7510 u88 88),Z2822,Z2822⟩⟩,⟨⟨Z499,(R (R Z4199 u15 15) u79 79),Z499,Z499⟩,⟨Z1382,(R (R Z5246 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2242,(R Z6778 u64 64),Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z7632 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z714,(R Z4572 u100 100),Z714,Z714⟩,⟨(R u93 Z1494 93),(R Z5568 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6931 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,Z7720,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,Z7754,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4738,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5688 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7009 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z188 u84 84),Z3647,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R (R Z4904 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1832,Z6086,Z1832,Z1832⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z7319 u64 64),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3860,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1281 93),Z5147,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2054 u39 39),Z6550,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2859,(R Z7540 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z548,(R (R Z4234 u15 15) u79 79),Z548,Z548⟩,⟨Z1413,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1413,Z1413⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6821 u88 88) u104 104),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7662 u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7786 u64 64),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z4767,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,Z5742,Z1639,Z1639⟩,⟨(R u113 Z2518 113),Z7092,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3691,Z261,Z261⟩,⟨Z1146,Z4961,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6214,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2762 126),(R Z7372 u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z380,(R (R Z3983 u15 15) u79 79),Z380,Z380⟩,⟨Z1328,(R (R Z5209 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2159,(R Z6649 u64 64),Z2159,Z2159⟩,⟨Z2916,(R Z7560 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z573,Z4355,Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5309 u15 15) u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2308 45),(R Z6848 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u64 64),(R Z7683 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7821,(R u65 Z71 65)⟩,⟨(R u20 Z994 20),(R Z4803 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z7203 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1193,(R Z5036 u106 106),Z1193,Z1193⟩,⟨Z1967,Z6378,Z1967,Z1967⟩,⟨Z2794,Z7497,Z2794,Z2794⟩⟩,⟨⟨Z466,(R (R Z4122 u15 15) u79 79),Z466,Z466⟩,⟨Z1355,(R (R Z5229 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2220,(R Z6747 u64 64),Z2220,Z2220⟩,⟨(R u60 Z3003 60),Z7599,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4532,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R Z6868 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u126 Z3304 126),Z7703,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1011 20),Z4848,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1808 103),Z6010,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z7260,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3821,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1211,Z5096,Z1211,Z1211⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6462 u88 88) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z7514 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4207 u15 15) u79 79),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1388,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨Z2246,Z6796,Z2246,Z2246⟩,⟨(R Z3050 u124 124),(R Z7637 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4599,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z5589,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),(R Z6951 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z7733 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7758 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4747,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5704,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z7036 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3654,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1116,(R (R Z4923 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1836,(R Z6122 u88 88),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3864,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1293 93),(R Z5158 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),(R Z6570 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2866 u64 64),(R Z7544 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4239 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1417 60),(R (R Z5280 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6829,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u126 Z3196 126),(R Z7667 u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R Z7798 u104 104),(R u1 Z42 1)⟩,⟨Z962,(R (R Z4772 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1655 u80 80),(R (R Z5769 u100 100) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z268,Z3710,Z268,Z268⟩,⟨Z1155,(R Z4984 u106 106),Z1155,Z1155⟩,⟨Z1936,Z6254,Z1936,Z1936⟩,⟨(R u126 Z2771 126),Z7383,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4009 u100 100),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1335,(R (R Z5213 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2197,(R Z6670 u64 64),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4426,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6853,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3245,Z7688,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,Z7833,(R u1 Z90 1)⟩,⟨(R u20 Z998 20),Z4808,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1736,Z5958,Z1736,Z1736⟩,⟨Z2574,Z7208,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3761,Z290,Z290⟩,⟨(R Z1198 u88 88),(R (R Z5059 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6402 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7501 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,⟨Z1359,(R (R Z5235 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨Z3018,(R (R Z7611 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z617 u80 80),Z4550,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1484 93),Z5498,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z6873 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3315 u124 124),(R Z7707 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z4858,Z1042,Z1042⟩,⟨Z1820,(R Z6026 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3826,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1215,Z5118,Z1215,Z1215⟩,⟨(R u103 Z2029 103),(R Z6482 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2833 103),Z7522,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z512,(R (R Z4212 u15 15) u79 79),Z512,Z512⟩,⟨Z1394,(R (R Z5257 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z6800,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R Z7643 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4650 u106 106),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),(R Z5618 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6972 u88 88),Z2435,Z2435⟩,⟨Z3372,Z7738,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,(R Z7771 u104 104),(R u65 Z28 65)⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u93 Z1583 93),(R Z5718 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R Z7083 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3671,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1121,(R (R (R Z4927 u15 15) u79 79) u100 100),Z1121,Z1121⟩,⟨Z1842,Z6170,Z1842,Z1842⟩,⟨(R u113 Z2720 113),(R Z7354 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1309,(R Z5173 u106 106),Z1309,Z1309⟩,⟨(R Z2133 u106 106),(R Z6598 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2877,Z7548,Z2877,Z2877⟩⟩,⟨⟨Z565,(R (R Z4252 u15 15) u79 79),Z565,Z565⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2299 45),Z6839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7674 u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R Z7805 u104 104),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4777 u15 15) u79 79) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5782 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7146 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z273,Z3716,Z273,Z273⟩,⟨Z1169,(R Z5005 u106 106),Z1169,Z1169⟩,⟨Z1945,(R Z6353 u88 88),Z1945,Z1945⟩,⟨Z2776,(R Z7394 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5218 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2207,Z6683,Z2207,Z2207⟩,⟨Z2946,(R (R Z7577 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z595,(R Z4474 u100 100),Z595,Z595⟩,⟨(R Z1462 u124 124),Z5449,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),(R Z6857 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u125 125),Z7692,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7842 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),Z4821,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1761 u100 100),Z5978,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2587 49),(R Z7240 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z294,Z3767,Z294,Z294⟩,⟨Z1203,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1203,Z1203⟩,⟨(R Z1976 u104 104),Z6422,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2817,(R Z7505 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z488,(R (R Z4194 u15 15) u79 79),Z488,Z488⟩,⟨Z1370,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1370,Z1370⟩,⟨Z2238,Z6770,Z2238,Z2238⟩,⟨Z3042,Z7619,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4556 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z6889 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z4863 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6050,Z1824,Z1824⟩,⟨(R u60 Z2645 60),Z7307,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3830,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1219 20),Z5132,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2044,(R Z6502 u104 104),Z2044,Z2044⟩,⟨Z2843,(R Z7531 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z533 u15 15),(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1404,(R (R Z5262 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2255,Z6808,Z2255,Z2255⟩,⟨(R u60 Z3067 60),(R Z7650 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4659 u106 106),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5654,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2456 u64 64),(R Z6984 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,(R Z7742 u104 104),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33763 ok33763)
