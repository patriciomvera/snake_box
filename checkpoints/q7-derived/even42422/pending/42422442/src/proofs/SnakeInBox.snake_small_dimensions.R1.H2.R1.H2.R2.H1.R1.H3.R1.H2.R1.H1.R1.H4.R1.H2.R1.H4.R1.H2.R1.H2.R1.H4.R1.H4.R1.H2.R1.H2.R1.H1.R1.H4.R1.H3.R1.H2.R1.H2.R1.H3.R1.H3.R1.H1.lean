import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 828753597881057318) (lf 57349)) (node (lf 34636696838159) (lf 963882476215304227) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027382981) (lf 8265096202707324796972) (lf 14027382981) (lf 14027382981)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517))) (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 1144008873016803372) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712333) (lf 1130504670667014152) (lf 1712333) (lf 1712333)) (node (lf 17248936173) (lf 140754334302278) (lf 17248936173) (lf 17248936173))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 8265006119719660945432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 1130522263255973902) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975227999) (lf 82472901722126) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2080563219) (lf 864783498371137576) (lf 2080563219) (lf 2080563219)) (node (lf 105565801250972) (lf 7822194193255813709854) (lf 105565801250972) (lf 105565801250972)) (node (lf 794719) (lf 2056240) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 130853024677926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3342681) (lf 8781623064364780814404) (lf 1597575)) (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 630859) (lf 9371900848231422787630) (lf 630859) (lf 630859)) (node (lf 7986798663) (lf 134150821412912) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432581) (lf 94568939913260) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 963886878154211412) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 1130538755527983112) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 140754334449752) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206245908614) (lf 774708756574732316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 169332575764516) (lf 7526983236581629083676) (lf 169332575764516) (lf 169332575764516)) (node (lf 53332287348761) (lf 738675560972320788) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067201) (lf 107762072190996) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191877664902) (lf 1144006672785104936) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 17114325167) (lf 7896125284738862252062) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 2056296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 13154189380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 3154452519) (lf 756690508969213980) (lf 3154452519) (lf 3154452519)) (node (lf 12249124496039062568972) (lf 9371900864724097204300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 140754334187576) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 117657408552995) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786292748) (lf 6346391613663047041048) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134704470319301) (lf 891797947766325260) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 140754334629998) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1008892084880957468) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 7822194192156302082076) (lf 4362543145) (lf 4362543145)) (node (lf 14564368537) (lf 1130534358286712852) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 828743702276407316) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 1008913530458210348) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441906360) (lf 7895990182247599030312) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564909264) (lf 137999715532836) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391803) (lf 135255768875116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 1008893187614048286) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436432455) (lf 698134917183275016) (lf 5436432455) (lf 5436432455)) (node (lf 15906676941) (lf 1107993270875504708) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321394720901) (lf 756694357796782104) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254355) (lf 698140415144149006) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443449529) (lf 7969741112153366380552) (lf 16443449529) (lf 16443449529))) (node (node (lf 117108525670547) (lf 918821190502735902) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 936833944711200790) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 1153040261929697302) (lf 3375385) (lf 3375385))) (node (node (lf 221195) (lf 918841539252813888) (lf 221195) (lf 221195)) (node (lf 15369609413) (lf 7084333445201925619756) (lf 15369609413) (lf 15369609413)) (node (lf 1892515) (lf 891803996086911014) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 90166933192740) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 101162049536048) (lf 548871)) (node (lf 10551960982613777399822) (lf 1008918473160097859) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14027382921) (lf 9371954890327439704108) (lf 14027382921) (lf 14027382921)) (node (lf 15906676901) (lf 108862053597232) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740061028098481635332) (lf 89620399390744) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 963865987433283630) (lf 101716168319113) (lf 101716168319113)) (node (lf 1843409) (lf 1130512367248523272) (lf 1843409) (lf 1843409)) (node (lf 140753462198480) (lf 1071971070926241872) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9961448981879698046982) (lf 1008889885857701912) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 8265060162915189489688) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 1062934733740933134) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563509310) (lf 118756785979406) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 954855485616750627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 13154607172) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 13959299120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1153040265150922822) (lf 1335443)) (node (lf 3020234789) (lf 702645114417414168) (lf 3020234789) (lf 3020234789)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 882806692436803640) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 107214061830190) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 1144031962760986710) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 138004682096744) (lf 7852679253) (lf 7852679253))) (node (node (lf 114908697059465) (lf 864780749122306076) (lf 114908697059465) (lf 114908697059465)) (node (lf 7986421783) (lf 9371657643955939688476) (lf 7986421783) (lf 7986421783)) (node (lf 123709622509781) (lf 137998641790996) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 9932963860) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346069) (lf 878297596391964716) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047669808) (lf 8265096195010743402526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818512) (lf 16846274670) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326257) (lf 135253218738246) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 918820095554846748) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323589) (lf 8265105231896812109908) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1130517868833275972) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 123154966773827) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 7822131139562495524888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771093) (lf 1130522263121756172) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 91268592222216) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 7084333436405832597532) (lf 4362543129) (lf 4362543129)) (node (lf 778323) (lf 10403102742) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 10067181590) (lf 3211529) (lf 3211529))) (node (node (lf 119307280490633) (lf 864786790262095907) (lf 119307280490633) (lf 119307280490633)) (node (lf 680003) (lf 7896071247040891846696) (lf 680003) (lf 680003)) (node (lf 876647) (lf 972867689868099620) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 135256305746036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 864783497096069160) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747471) (lf 1130484879457419272) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 972886381565771846) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479126669) (lf 878296495538143256) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 7895981166252251250712) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 738675560569667598) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913395896) (lf 74773770403848) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 117108525670533) (lf 954870333990141982) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 137998776467478) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 108862657576996) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 963875884313002048) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 972868789379727398) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 140748494602276) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 140751984590896) (lf 1106053)) (node (lf 999886538786652302) (lf 963886874261880899) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564237449) (lf 8265006131814288850990) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 118757658394672) (lf 1892455) (lf 1892455))) (node (node (lf 1188972293469052934) (lf 85771571191836) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101166412513416) (lf 954868683783176256) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 137997836943368) (lf 1728595) (lf 1728595)) (node (lf 17181819088) (lf 118757658525784) (lf 17181819088) (lf 17181819088))) (node (node (lf 96216999387271) (lf 1143997876692082712) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474381430828) (lf 9371900836136794882072) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8191327264458147414166) (lf 1098963530759962638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106302) (lf 1153012773601722382) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171548823) (lf 963862690173468712) (lf 118208171548823) (lf 118208171548823)) (node (lf 1040447) (lf 8264925058224903012382) (lf 1040447) (lf 1040447)) (node (lf 8523603999) (lf 16845946950) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 16375513136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 783709907710230552) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551710733) (lf 7896161332227578953792) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 1130517868027969592) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342651529) (lf 107215269789760) (lf 11342651529) (lf 11342651529)) (node (lf 24741897609229) (lf 6346382606463792283672) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610181) (lf 10403020812) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 17181925480) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 918841536836894748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1396180759832100902) (lf 7527028272577902870556) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 15101272279) (lf 891797948303196180) (lf 15101272279) (lf 15101272279)) (node (lf 3195139) (lf 17181081620) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 918828892922937388) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 9371954882630858309662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345490641) (lf 16510050422) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 17181573200) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487970) (lf 1144000076923781148) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 121509793800333) (lf 137997836312584) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 138001863475268) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217805837) (lf 139651064135806) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 6346436649659320827928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406084) (lf 1130533258238197772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001717) (lf 114358336749576) (lf 17249001717) (lf 17249001717))) (node (node (lf 1946361877) (lf 774708756708950046) (lf 1946361877) (lf 1946361877)) (node (lf 12953526441) (lf 8264925057125391384604) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 1130494776001740822) (lf 1827037) (lf 1827037)) (node (lf 3457291) (lf 738672805482364950) (lf 3457291) (lf 3457291))) (node (node (lf 972878684850667668) (lf 954858784151855150) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1728707) (lf 8265060171711282511912) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1098968479434702884) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 7305658340891777351716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 1008898685172187176) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920488879407054918) (lf 16845438984) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 1062958374113345606) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835717) (lf 864774695634100248) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 7527055291976643887128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65427317907527) (lf 137998239137806) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089211) (lf 972852293282758664) (lf 2089211) (lf 2089211))) (node (node (lf 954846693886673028) (lf 1008893184392585246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466539) (lf 9371954881531346681884) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1130537656955863062) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 129753378816036) (lf 3522845) (lf 3522845))) (node (node (lf 156132597514252) (lf 1008911876090257472) (lf 156132597514252) (lf 156132597514252)) (node (lf 6912925767) (lf 7896071249239915102252) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 1062940781927301158) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 972867686445547556) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 7969885260326791331908) (lf 1597573)) (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 114362498449544) (lf 8265060175009817395246) (lf 114362498449544) (lf 114362498449544)) (node (lf 7047274535) (lf 129752774836272) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 107212988088350) (lf 9731907719) (lf 9731907719)) (node (lf 3020251147) (lf 954875280852942924) (lf 3020251147) (lf 3020251147)) (node (lf 102158438002440724053245970) (lf 1130534357481406472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 1130534362850115672) (lf 7986896979) (lf 7986896979))) (node (node (lf 6420178585566483398790) (lf 878288799225069596) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825508373) (lf 6198817663272125448220) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 698140415546802196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105599) (lf 9002686729286012026900) (lf 2105599) (lf 2105599))) (node (node (lf 711652314142883974) (lf 1008898686447255592) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 14496784472) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 12348883000) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 963853892805378072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 9371909865326282195008) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760168) (lf 1071957876786708536) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5033271307) (lf 112163273441356) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416805) (lf 7822122132363240767512) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623812) (lf 85221546786828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975260759) (lf 140754334613612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 963856087936163868) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9371702679952213475356) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1130522263658627092) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 747678905225494548) (lf 3326211) (lf 3326211))) (node (node (lf 10330428896601853558792) (lf 963864884029186092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231151800) (lf 7895981175048344272936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 2097403) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 16375513192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 864777999537930270) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 138001057775643) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 1130534361507938372) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 711652306357305368) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 7822176175558769311768) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 17180983304) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946329093) (lf 783713201077731358) (lf 1946329093) (lf 1946329093)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 882790749182656534) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 140747555078166) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 9371900844932887904296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 137999849750566) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 828752495148138532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 918828891647868972) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879004368910) (lf 1130494775062216712) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040911023) (lf 1098987171132375110) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 918823944382414872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 9371729699350954491928) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 891797947900542990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3113076) (lf 135249326424076) (lf 3113076) (lf 3113076))) (node (node (lf 17044108140563) (lf 774711505823563816) (lf 17044108140563) (lf 17044108140563)) (node (lf 9224227824150015983770) (lf 7895963155152276619294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 11141341222) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 11140464678) (lf 3473695) (lf 3473695))) (node (node (lf 990895282651873428) (lf 1144021520621748288) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503909063) (lf 7896125292435443646508) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 1098969578946330662) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 936839987327270950) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 1153035864956862502) (lf 286725)) (node (lf 52228882882575) (lf 963882476215304259) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564253893) (lf 9371900847131911159852) (lf 14564253893) (lf 14564253893)) (node (lf 6778560549) (lf 138001057775664) (lf 6778560549) (lf 6778560549))) (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 864786795630952494) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432081) (lf 882790748243132424) (lf 14027432081) (lf 14027432081)) (node (lf 16040960209) (lf 1130522267685158992) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080497675) (lf 963853888912908312) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664227982) (lf 9371810764144247308312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 85221681463310) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975227967) (lf 90169483231246) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5838659603) (lf 878307491728326696) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 12349300792) (lf 8523620447) (lf 8523620447)) (node (lf 3227941) (lf 135251071254566) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1153040265016705092) (lf 1204363)) (node (lf 1400995) (lf 1144031961552699459) (lf 1400995) (lf 1400995)) (node (lf 614411) (lf 8265105211006091182126) (lf 614411) (lf 614411)) (node (lf 7986798631) (lf 138005084799024) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454789) (lf 94567664214060) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 1008922874427998292) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 140754333794312) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 129752774836328) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 169332575764500) (lf 7822131141761518780444) (lf 169332575764500) (lf 169332575764500)) (node (lf 53332287332377) (lf 747682760227078164) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358772929) (lf 108861583835156) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 8265060166213724373022) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 15838961772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 134153572876356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 2751782919) (lf 774704907478728732) (lf 2751782919) (lf 2751782919)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 891820488761327684) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 117657408553027) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 6420178589958019465240) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 1130512367516958732) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390102) (lf 140754334679156) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 7895981168451274506268) (lf 4362543129) (lf 4362543129)) (node (lf 1843417) (lf 1130537656821645332) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 1153055654958497812) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507029) (lf 1144008874291871788) (lf 119307280507029) (lf 119307280507029)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 1153045214430691536) (lf 882795697320525860) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3440955) (lf 17181802604) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 3277175) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 1144001176435408926) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449747531) (lf 1130480481410842632) (lf 7449747531) (lf 7449747531)) (node (lf 15906676909) (lf 1130538759554515012) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 878294296514854936) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 7084324427007554584600) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232775721031) (lf 1130485979371716622) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248755897) (lf 747672311913824264) (lf 17248755897) (lf 17248755897))) (node (node (lf 86321931657349) (lf 918821190502998046) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 91270471270436) (lf 3408153) (lf 3408153))) (node (node (lf 1286299) (lf 954868685058244672) (lf 1286299) (lf 1286299)) (node (lf 13758931077) (lf 7527055302971760164908) (lf 13758931077) (lf 13758931077)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891)) (node (lf 3162439) (lf 1071946878650023972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 140750776483888) (lf 548875)) (node (lf 86441664369572064459407374) (lf 1008918479804039244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14564253833) (lf 7527136368864564609070) (lf 14564253833) (lf 14564253833)) (node (lf 16443547845) (lf 138001997414448) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188963496369373188) (lf 83572547936280) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 828755251310133384) (lf 1008901983707070510) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15101206673) (lf 1130517864806744072) (lf 15101206673) (lf 15101206673)) (node (lf 17181819116) (lf 1130537660848177232) (lf 17181819116) (lf 17181819116))) (node (node (lf 87420906365067) (lf 1008913529116033048) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622121) (lf 9371864807339775852568) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 1130533258372415502) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884026638398) (lf 130851414065166) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87421443301523) (lf 954855490918711336) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523358271) (lf 7527055295275178770462) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 16845930564) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 852016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1153052359779008582) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 711652313672171544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 1130511270958104632) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 105562780467235) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 1144037460319125600) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369477) (lf 1130484879725854732) (lf 48933972369477) (lf 48933972369477)) (node (lf 958579) (lf 138005084799080) (lf 958579) (lf 958579))) (node (node (lf 114908697043081) (lf 864776894858919964) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228177943) (lf 6346436651858344083484) (lf 4228177943) (lf 4228177943)) (node (lf 14564384981) (lf 1130504671472320532) (lf 14564384981) (lf 14564384981)) (node (lf 17248821441) (lf 129752305074196) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301641) (lf 864785690750451747) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556769360) (lf 16375513115) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375413) (lf 17181491270) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 954848892573876252) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 9371909876321398472788) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 972885282054144068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143932939) (lf 123158389719136) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 7895918115857467949080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007206597) (lf 85221547245580) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783959) (lf 9127198728) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944596496403) (lf 756694358199435294) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825541145) (lf 7527055294175667142684) (lf 3825541145) (lf 3825541145)) (node (lf 778267) (lf 16845553686) (lf 778267) (lf 778267)) (node (lf 3227913) (lf 130851950936086) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007061) (lf 864786796906020910) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 90170356203556) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 17181868148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 918826692624613416) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449698375) (lf 1130485978969063432) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 783715955561054232) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 8264916047727113371672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426781003847) (lf 747682759824424974) (lf 65426781003847) (lf 65426781003847)) (node (lf 135256306548920) (lf 1098953083654111240) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 702645114753925252) (lf 963857187447791646) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564843) (lf 9371900838335818137628) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1130533258909286422) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 114360215797796) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 9371729710346070769708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1130522264866586662) (lf 1990819) (lf 1990819)) (node (lf 3375437) (lf 828752498369429540) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 134148204068912) (lf 1138821)) (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564335753) (lf 9371810776238875213870) (lf 14564335753) (lf 14564335753)) (node (lf 7449944167) (lf 138003205521456) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188972293469052932) (lf 107212853870620) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101166412497032) (lf 963875883037933632) (lf 101166412497032) (lf 101166412497032)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 17181802704) (lf 138003205652568) (lf 17181802704) (lf 17181802704))) (node (node (lf 96217938927759) (lf 1144021517937393688) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381430824) (lf 8265105198911463276568) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798002144061571222) (lf 1107970730014720014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099733975230) (lf 82473304375316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118207768879239) (lf 963862685005930536) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 13959913552) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 16509747248) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 864774701003046936) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108016365720617126) (lf 1130522266074546232) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6198790635083801870468) (lf 112159850332195) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 6420169582758764707864) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 738675560435449868) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 1071986464089030764) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941237388) (lf 954848888547205148) (lf 114358941237388) (lf 114358941237388)) (node (lf 1396180759832100886) (lf 7822176177757792567324) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 1777879) (lf 1130512368053829652) (lf 1777879) (lf 1777879)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 918841537910636588) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197744825) (lf 6420241649148895789096) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 16846340214) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 134154915053656) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 756691608480841758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 137998641618964) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1062957274601717828) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887652997285959254020) (lf 734172511369134104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 6420223625954293252120) (lf 1433647) (lf 1433647)) (node (lf 8117540287063797563540) (lf 1071941932861472780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 118756383326216) (lf 16577896665) (lf 16577896665))) (node (node (lf 46731190542357) (lf 774706001822973982) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526425) (lf 9371729701549977747484) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 85222217875478) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 1153011674626949142) (lf 3178765) (lf 3178765))) (node (node (lf 7969822186296669536392) (lf 963865983540813870) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1107975678689460260) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 747687705076613156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 1144006673993547816) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322848423588385046542) (lf 738675560167014408) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718443) (lf 1130533262130511942) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552966797) (lf 864780748853870616) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 140746616012808) (lf 2056435) (lf 2056435))) (node (node (lf 954848892909928580) (lf 1008913529518686238) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1400987) (lf 6346436652957855711262) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1130538756467507222) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 134151425392676) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839052807) (lf 8265006130714777223212) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 1130533259983028262) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 1071946878650482724) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 9076689904751377694788) (lf 1138823)) (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 118760544960648) (lf 9371864819434403758126) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986864231) (lf 138004547862576) (lf 7986864231) (lf 7986864231))) (node (node (lf 92919001325703) (lf 92369916657704) (lf 92919001325703) (lf 92919001325703)) (node (lf 7181017131) (lf 963882480107700300) (lf 7181017131) (lf 7181017131)) (node (lf 14430150867) (lf 1098963530357309448) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1130537661385048152) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 756694358065217564) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852204053) (lf 6346391615862070296604) (lf 7852204053) (lf 7852204053)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 17249067233) (lf 90169885884436) (lf 17249067233) (lf 17249067233))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 16846094424) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 135252279214136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 1008889889079164952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386436) (lf 9371954901322555981888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621353597059760168) (lf 1130534360702631992) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2885804043) (lf 116559172468820) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416781) (lf 7895909108658213191704) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544182333624451366932) (lf 137998104920076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800691) (lf 1130537662861443182) (lf 8523800691) (lf 8523800691))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 532537) (lf 6420241642551826022428) (lf 532537) (lf 532537)) (node (lf 15101272277) (lf 85222084116500) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 6789149498030877360148) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988180) (lf 1008900880973791267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620231151800) (lf 8264916056523206393896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714764496) (lf 747687708499165220) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473719) (lf 16509747304) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 918821195066474526) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 138001863180315) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 1098986071620747332) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787531) (lf 734173610880778264) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 7895963151853741735960) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834291348) (lf 1107970729880502284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577667257) (lf 738665108900970504) (lf 16577667257) (lf 16577667257))) (node (node (lf 5704491029) (lf 864780749256523806) (lf 5704491029) (lf 5704491029)) (node (lf 516123) (lf 8265006121918684200988) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1130511268676403222) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383))) (node (node (lf 237595) (lf 1144009973803499566) (lf 237595) (lf 237595)) (node (lf 11953940565910645915652) (lf 8265105207707556298792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1130504672680280102) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 882795691481890852) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 954857688666898476) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 85221278351368) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 1107994367903711259) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980976582794) (lf 918817891968114712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 7527136356769936703512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038389123694614) (lf 1130512367651176462) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3113068) (lf 17181016076) (lf 3113068) (lf 3113068))) (node (node (lf 2080579607) (lf 878296496611885096) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 8264898036627138740254) (lf 12953559213) (lf 12953559213)) (node (lf 1008927826794610844) (lf 16845684774) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490079) (lf 101166210285606) (lf 3490079) (lf 3490079))) (node (node (lf 990895282651873420) (lf 954875282128011340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430036103) (lf 8265060173910305767468) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 1130537658029604902) (lf 7315693637) (lf 7315693637)) (node (lf 3293521) (lf 91266444820518) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 972868785957175334) (lf 548869)) (node (lf 10551816850382935736334) (lf 963882483530252364) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13356277897) (lf 8265105209906579554348) (lf 13356277897) (lf 13356277897)) (node (lf 16443613413) (lf 107762541953072) (lf 16443613413) (lf 16443613413))) (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 918829991159496750) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206733) (lf 1130511267736879112) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 114359612014672) (lf 17248936145) (lf 17248936145))) (node (node (lf 2080497671) (lf 1008889885857439768) (lf 2080497671) (lf 2080497671)) (node (lf 8781505959233624260750) (lf 7822338305145354944536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 137998239596558) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 91268994875406) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080563207) (lf 918826693899681832) (lf 2080563207) (lf 2080563207)) (node (lf 532543) (lf 8264916051025648255006) (lf 532543) (lf 532543)) (node (lf 6510338079) (lf 16845832248) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 17181229094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3391835) (lf 936857581124190278) (lf 1335435)) (node (lf 1466531) (lf 1144037459110920259) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 9371909855430677545006) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 135250333057072) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 107213927612460) (lf 9731907717) (lf 9731907717)) (node (lf 15772016811) (lf 1144030863249358932) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 698136016963354636) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 138004547862632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 783712101566103580) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825524759) (lf 7895918118056491204636) (lf 3825524759) (lf 3825524759)) (node (lf 1549291054346977364) (lf 1130494775867523092) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2105569) (lf 114359142055956) (lf 2105569) (lf 2105569))) (node (node (lf 13745439023113) (lf 783720904101576748) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019871287591070) (lf 9371864810638310735902) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457315920) (lf 16846258284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 135253084520516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 783712106733486108) (lf 6912598055) (lf 6912598055)) (node (lf 112713566560397) (lf 9371909871923351961676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 117660831580246) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 7084261376612771282968) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771141) (lf 936833944040112140) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 81372987424776) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 1144003926019784732) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 8264916049926136627228) (lf 3825541145) (lf 3825541145)) (node (lf 15101272217) (lf 1130538756333289492) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 10066722838) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 1144008871808360492) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 7527136365566029725736) (lf 581699) (lf 581699)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 135255903092846) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543626759) (lf 3309943) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663433) (lf 774711504548495400) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747527) (lf 1130481580922486792) (lf 7449747527) (lf 7449747527)) (node (lf 15906480301) (lf 140754334285892) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810447) (lf 7527046284777389129752) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 10403037198) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999134936) (lf 1153012773199069192) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 117108525703317) (lf 918841536971112478) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548443) (lf 9371864809538799108124) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 11006246948) (lf 3424537) (lf 3424537))) (node (node (lf 1302683) (lf 954868679756505152) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 7822203208151649861676) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 936839992360697894) (lf 1925315) (lf 1925315)) (node (lf 3211591) (lf 1098968476816900132) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 1062963868517138480) (lf 548883)) (node (lf 105014031999119) (lf 1144026463994478659) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564335813) (lf 7822284274044454305838) (lf 14564335813) (lf 14564335813)) (node (lf 16443547813) (lf 114359611818032) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188972292462395396) (lf 107212585435160) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101166412513444) (lf 1144009972528431150) (lf 101166412513444) (lf 101166412513444)) (node (lf 1712273) (lf 1130522262853320712) (lf 1712273) (lf 1712273)) (node (lf 15973843152) (lf 1130538760359821392) (lf 15973843152) (lf 15973843152))) (node (node (lf 96216999387275) (lf 1143997876691820568) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605737) (lf 7896161310237346398232) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804116066455) (lf 1071941932995690510) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884494345342271550) (lf 135249460641806) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118207768879251) (lf 954855485616971816) (lf 118207768879251) (lf 118207768879251)) (node (lf 516143) (lf 7822203200455068467230) (lf 516143) (lf 516143)) (node (lf 1040479) (lf 13288128539) (lf 1040479) (lf 1040479)) (node (lf 3227943) (lf 15838576688) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 140751447851088) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 756688309945958424) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 891813891691561016) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268844169) (lf 105564056191040) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 5829873772398985314328) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 698140415009931276) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 135250333057128) (lf 958565) (lf 958565))) (node (node (lf 79724123619464) (lf 878307490923020316) (lf 79724123619464) (lf 79724123619464)) (node (lf 7986274327) (lf 6420223628153316507676) (lf 7986274327) (lf 7986274327)) (node (lf 14564384981) (lf 882790749048438804) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 134150351650836) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 864785697394393132) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028280) (lf 8265105202209998159902) (lf 175926223028280) (lf 175926223028280)) (node (lf 123710025179345) (lf 16846323828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 13959495760) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774343) (lf 963856091828633628) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306155323533) (lf 9371954912317672259668) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1130522266879852612) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888517) (lf 139648916652158) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062944631225090188) (lf 8264852997332330070040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 137998105378828) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 101164197019656) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 756691603313459230) (lf 1677893651) (lf 1677893651)) (node (lf 35737953443865) (lf 7822203199355556839452) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 738675561106538518) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 135249997512726) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007049) (lf 864786790463569966) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 1062939682415673380) (lf 942147) (lf 942147)) (node (lf 3375425) (lf 747687701318516772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 954855489643642920) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449698319) (lf 9127026696) (lf 7449698319) (lf 7449698319)) (node (lf 8523735147) (lf 108862053875782) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049477) (lf 783709902542848024) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 9371720692151699734552) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 47834326425623) (lf 1130494775464869902) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753998905528) (lf 140746615554056) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7822122132367603810436) (lf 963877533244899358) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1071941933532561430) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 118758262374436) (lf 3473693) (lf 3473693))) (node (node (lf 1279038238836817932) (lf 963877535526600768) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 7527136367765052981292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 91269867831334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 8781478931584518651940) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 17180721200) (lf 1204357)) (node (lf 999903581552459918) (lf 1008922875703066708) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118761216065732) (lf 7822338317239982850094) (lf 118761216065732) (lf 118761216065732)) (node (lf 7986815079) (lf 10402725936) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432583) (lf 89620802043934) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 1008911879311720512) (lf 1400875) (lf 1400875)) (node (lf 7718232147) (lf 1130533257969762312) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 9371909843336049639448) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 1130538755930636302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099197104318) (lf 6124994653782087483412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118208171532435) (lf 963877533915988008) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 7527136360068471586846) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 16846028880) (lf 17114603743) (lf 17114603743)) (node (lf 3326251) (lf 2097200) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 774711505958748292) (lf 918817896531591192) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 197919140266084) (lf 138001058168888) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1006739467) (lf 112161125957708) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 7084252369413516525592) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 747682759690207244) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615636) (lf 1130534364192292972) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114358941237384) (lf 954870333855924252) (lf 114358941237384) (lf 114358941237384)) (node (lf 1396180759429300246) (lf 7895963154052764991516) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 14564384921) (lf 936833944576983060) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 738671705970737172) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846101) (lf 954857689941966892) (lf 48932092846101) (lf 48932092846101)) (node (lf 141300197728441) (lf 7084324435803647606824) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474265) (lf 2097179) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 135254426697816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 774706006990356510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 137998775836694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1130533261996294212) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270128132100) (lf 702645109250031640) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 7084306412609045069848) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002018649834406036) (lf 1130534357749841932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 9127657480) (lf 16577896633) (lf 16577896633))) (node (node (lf 1677893637) (lf 878296495940796446) (lf 1677893637) (lf 1677893637)) (node (lf 12416524441) (lf 7527136358968959959068) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 137998776008726) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 747680004737122326) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667656) (lf 1008901984982138926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412128261) (lf 7896161319033439420456) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 140748494503963) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 8781397866791225835556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 783720902826508332) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879407054862) (lf 1130493675550572552) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040943791) (lf 1071965573368102982) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 864774695835664408) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 7895990173451506008088) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151174) (lf 882790748645785614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 81373255860236) (lf 2056427) (lf 2056427))) (node (node (lf 954848893111279748) (lf 1144003926154002462) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 2056363) (lf 7084306415907579953182) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 140747554906134) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 135250937036836) (lf 3408159) (lf 3408159))) (node (node (lf 846763051944411276) (lf 1144019869408149568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6912794631) (lf 9371810775139363586092) (lf 6912794631) (lf 6912794631)) (node (lf 7047258181) (lf 1071947981182058534) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 9076870031144286797860) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 936856481612562500) (lf 1204359)) (node (lf 352291) (lf 1144030866671910996) (lf 352291) (lf 352291)) (node (lf 118761216065672) (lf 7896161322331974303790) (lf 118761216065672) (lf 118761216065672)) (node (lf 7449927751) (lf 130852286480432) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778631) (lf 92368640958504) (lf 10268778631) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 1008918476381487180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309199059) (lf 1130537656016338952) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 1108004263508508699) (lf 16443662547) (lf 16443662547))) (node (node (lf 783705509597364358) (lf 756690503801831452) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7852040213) (lf 6420178592157042720796) (lf 7852040213) (lf 7852040213)) (node (lf 53332287348821) (lf 9932333076) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 9932505108) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191877664914) (lf 1144006672784883747) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 851995) (lf 17114587295) (lf 17114587295)) (node (lf 3457327) (lf 17181376568) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1143997877900525592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12248998395249496195084) (lf 7896161338824648720460) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 197919140266024) (lf 1130537659237564472) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 80396297311661228071944203) (lf 116557896908867) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926403915789) (lf 8264843990133075312664) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486623764) (lf 828747552983023628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 1108016360619688046) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1008892084880695324) (lf 10134659219) (lf 10134659219)) (node (lf 466985) (lf 7084324429206577840156) (lf 466985) (lf 466985)) (node (lf 1777877) (lf 1130533258775068692) (lf 1777877) (lf 1777877)) (node (lf 3416479) (lf 747678908983590932) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441922748) (lf 7527055300772736909352) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 1130494776941264932) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506487) (lf 2097256) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174565) (lf 954849992085504030) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854107422429315212) (lf 138005084799003) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 1130537660042870852) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049483) (lf 711652308504789016) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 8264898033328603856920) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 1130538755796418572) (lf 1761367) (lf 1761367)) (node (lf 17248985305) (lf 747672308155727880) (lf 17248985305) (lf 17248985305))) (node (node (lf 86321931657363) (lf 864777994370547742) (lf 86321931657363) (lf 86321931657363)) (node (lf 172627486654490) (lf 9371810766343270563868) (lf 172627486654490) (lf 172627486654490)) (node (lf 1827019) (lf 891797948437413910) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 918839888039215168) (lf 253979) (lf 253979)) (node (lf 97926681115943859833552900) (lf 9371909852132142661672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 882796796832153638) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 891802890870849572) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 963864887921655852) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223437) (lf 137997836484616) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130538759688732742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 918841536568459288) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 7822284261949826400280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 936833944174329870) (lf 135804250415303) (lf 135804250415303)) (node (lf 25502318700) (lf 936825693676109836) (lf 25502318700) (lf 25502318700))) (node (node (lf 47830836387863) (lf 783718705078321192) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 7084324430306089467934) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 393243) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 114360350015526) (lf 3522847) (lf 3522847))) (node (node (lf 8117414155484147122316) (lf 954875276826345539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1107976778201088038) (lf 7315693605) (lf 7315693605)) (node (lf 3162451) (lf 1098969576328527910) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 140748629278758) (lf 90119)) (node (lf 10551960982613777399830) (lf 1008918477656555596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14564335815) (lf 9371909854331165917228) (lf 14564335815) (lf 14564335815)) (node (lf 15906676933) (lf 138001863180336) (lf 15906676933) (lf 15906676933))) (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 954858788178526254) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432081) (lf 891797947497889800) (lf 14027432081) (lf 14027432081)) (node (lf 17248919761) (lf 138002668781648) (lf 17248919761) (lf 17248919761))) (node (node (lf 3154370575) (lf 1008895936929988632) (lf 3154370575) (lf 3154370575)) (node (lf 26941189365801) (lf 7896125281440327368728) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116164759) (lf 1062927584632987662) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 9529851918) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5838725143) (lf 918841537642201128) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 9371720695450234617886) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 13153894427) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 12348489776) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1153035867104346182) (lf 1597579)) (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 9371954891426951331886) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 17180262427) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 95668451541038) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 1008923973939626070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 1130481581190922252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 130852286480488) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 878297595318222876) (lf 114908697059469) (lf 114908697059469)) (node (lf 7986421799) (lf 8264852999531353325596) (lf 7986421799) (lf 7986421799)) (node (lf 1549287205854937112) (lf 85222083657748) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2105537) (lf 118757188632596) (lf 2105537) (lf 2105537))) (node (node (lf 31337759301653) (lf 783720897659125804) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 193520556818520) (lf 15973179502) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309873) (lf 17181474884) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 864776900026302492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 9371954907919625748556) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 936856485035114564) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 123154966773795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 972862741059141644) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 90169080578056) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 9371720694350722990108) (lf 4362543145) (lf 4362543145)) (node (lf 1777817) (lf 10066550806) (lf 1777817) (lf 1777817)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 1144021519279570988) (lf 101715094446217) (lf 101715094446217)) (node (lf 614467) (lf 7822284270745919422504) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1130512369127571492) (lf 827459) (lf 827459)) (node (lf 3506491) (lf 17181818990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 783718703803252776) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436399631) (lf 698139315229851656) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 936857584546742342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293082253) (lf 774702703288090648) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637770711055) (lf 7822194189957278826520) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 16845488142) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134904) (lf 936823494652854280) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108257235077) (lf 954849988058832926) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 7896161312436369653788) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 85222218334230) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 101166076067876) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 14295801989) (lf 7895990184446622285868) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 1130517866820010022) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 1107975676205858852) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 140751447654448) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1144026468625399884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027366537) (lf 7896071250339426730030) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 138002668585008) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061028098481635332) (lf 89620667826204) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919873962120) (lf 918839886764146752) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206673) (lf 85221278810120) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198480) (lf 140754334384208) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 87420906365063) (lf 1144003925751349272) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227842879528) (lf 8265096191712208519192) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798002144061571270) (lf 1130534357884059662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106334) (lf 17181032462) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421443301511) (lf 954870334661230632) (lf 87421443301511) (lf 87421443301511)) (node (lf 516127) (lf 7895990176750040891422) (lf 516127) (lf 516127)) (node (lf 778271) (lf 13288824902) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 15972810800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 774702708455473176) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 936849887965347896) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 105562780491840) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416811) (lf 6198808653873847435288) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158293) (lf 1130485979237498892) (lf 64327135158293) (lf 64327135158293)) (node (lf 958549) (lf 138005219033192) (lf 958549) (lf 958549))) (node (node (lf 936828446616682632) (lf 918820090991370268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1396149973103722518) (lf 7084306414808068325404) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 119311441764505) (lf 1130511268542185492) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 135249863294996) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846103) (lf 864785690951942188) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926223028272) (lf 9371909846634584522782) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490649) (lf 16509747227) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 135253889826896) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 783718705347707014) (lf 1008892088102420508) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629957) (lf 9371954913417183887446) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742797) (lf 107762542248004) (lf 7315742797) (lf 7315742797))) (node (node (lf 42333143932933) (lf 139647641436227) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877763674252) (lf 9371657641756916432920) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365782) (lf 108860778528776) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1946329107) (lf 878294296917508126) (lf 1946329107) (lf 1946329107)) (node (lf 106115288604825) (lf 7895990175650529263644) (lf 106115288604825) (lf 106115288604825)) (node (lf 1558297153620230170) (lf 747682760361295894) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326217) (lf 17181098006) (lf 3326217) (lf 3326217))) (node (node (lf 972861642219094152) (lf 918841538044854318) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 7896125290236420390952) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1071946881670430756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 6789149506826970382372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 963862688898400296) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449665551) (lf 10402988040) (lf 7449665551) (lf 7449665551)) (node (lf 8523735143) (lf 138001997692998) (lf 8523735143) (lf 8523735143))) (node (node (lf 112710479093893) (lf 878297595049787416) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003799) (lf 85221681004558) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753864687800) (lf 1153035862943596552) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 954848893111279762) (lf 1008895937332641822) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 2056383) (lf 9371909845535072895004) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 11006705700) (lf 3490077) (lf 3490077))) (node (node (lf 156132597514260) (lf 1008911880586788928) (lf 156132597514260) (lf 156132597514260)) (node (lf 1630279) (lf 7822284272944942678060) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 137999850209318) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 891802893152731172) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 7305793459875714990136) (lf 1335429)) (node (lf 8191210140077751713934) (lf 1008922871206674499) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 972891882010476680) (lf 7896125293534955274286) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7047274567) (lf 16845176880) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 86871082819614) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 1144019868133081152) (lf 3154485291) (lf 3154485291)) (node (lf 5839151123) (lf 1071941932593037320) (lf 5839151123) (lf 5839151123)) (node (lf 7852679251) (lf 1071975468972752984) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911367) (lf 711654507528044572) (lf 96217938911367) (lf 96217938911367)) (node (lf 133052920774802) (lf 9371954879332323426328) (lf 133052920774802) (lf 133052920774802)) (node (lf 9076798002144061472918) (lf 140747018035214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9408965512754617893054) (lf 675621311187435540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532423) (lf 1008898681950502947) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 7822284265248361283614) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 14496235547) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 118759604551736) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284316102818) (lf 954846693550620696) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59928820162573) (lf 8265105220901695832128) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760168) (lf 1130533261190987832) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2885787659) (lf 112159850332227) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 7526974227183351070744) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 1130494775330652172) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543))) (node (node (lf 114358941221000) (lf 963859940924637212) (lf 114358941221000) (lf 114358941221000)) (node (lf 1396180759831953430) (lf 8264898035527627112476) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 14564384921) (lf 1130517865612050452) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 6789140490831622602772) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 954857684640227372) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115624304824) (lf 7527046293573482151976) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 2097307) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408183) (lf 17181638744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 783713206245113886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 137999849668635) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1071964473856475204) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321394720907) (lf 878287699444989976) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349391) (lf 7527028270378879615000) (lf 26941189349391) (lf 26941189349391)) (node (lf 9002984002601856041108) (lf 1098963530625744908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001689) (lf 135249057988616) (lf 17249001689) (lf 17249001689))) (node (node (lf 5704458261) (lf 783715955963707422) (lf 5704458261) (lf 5704458261)) (node (lf 105565532782744) (lf 7822284264148849655836) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056413) (lf 1130504671606538262) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 1153012774138593302) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850651272) (lf 1008901980485607470) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940565911115702338) (lf 8265096200508301541416) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876163) (lf 91269867372582) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1153012775078117412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 864785696119324716) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879407022094) (lf 747682759421771784) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114718439) (lf 1130534361642156102) (lf 17114718439) (lf 17114718439))) (node (node (lf 7526974222789667537028) (lf 878307490654584856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 8264925054926368129048) (lf 105015105872015) (lf 105015105872015)) (node (lf 103366625961301253300994070) (lf 1130511268139532302) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 25502318700) (lf 129751768203276) (lf 25502318700) (lf 25502318700))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 7527028273677414498334) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 11007123492) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 17181212708) (lf 3440927) (lf 3440927))) (node (node (lf 990878240020267148) (lf 1144019866924638272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 828753594659766310) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 1153035866970128452) (lf 1335431)) (node (lf 1351843) (lf 1008923970718318659) (lf 1351843) (lf 1351843)) (node (lf 118761216049288) (lf 8265096203806836424750) (lf 118761216049288) (lf 118761216049288)) (node (lf 7449927719) (lf 138004682096688) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520455) (lf 107213659177000) (lf 11342520455) (lf 11342520455)) (node (lf 11745468587) (lf 1144026465202847820) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 1107970729612066824) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 1130538760896692312) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908618) (lf 878294296783290396) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 169328549068820) (lf 7084261378811794538524) (lf 169328549068820) (lf 169328549068820)) (node (lf 48934106603545) (lf 10403086356) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067233) (lf 101165002326036) (lf 17249067233) (lf 17249067233))) (node (node (lf 963853893275631750) (lf 1144006675268616232) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819226783) (lf 7822338308443889827870) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1269864) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 114362363281476) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 711654512695427100) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 8265096220299510841420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 197919140249640) (lf 1130538758749208632) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 9597722763) (lf 116561319952468) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 9371648634557661675544) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308434414017740820) (lf 882790748511567884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 1130538762373087342) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 466969) (lf 7527046286976412385308) (lf 466969) (lf 466969)) (node (lf 14564368537) (lf 1071941933398343700) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 828743699055116308) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 1008900880973979692) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922744) (lf 7822203205952626606120) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 90170355744804) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 134156257230956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3211639) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 963857191340261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 138005219033115) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1107993268392067099) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 878288798956634136) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060943) (lf 9371702677753190219800) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106587207) (lf 140754333827084) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985273) (lf 7674593206973476683784) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 936831192845123606) (lf 3162391) (lf 3162391))) (node (node (lf 221203) (lf 918839882200670272) (lf 221203) (lf 221203)) (node (lf 14295867589) (lf 9371954888128416448552) (lf 14295867589) (lf 14295867589)) (node (lf 1892547) (lf 1130511269750145062) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 972867685371478052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 1008900884195442732) (lf 57727649128457) (lf 57727649128457)) (node (lf 184724396580940) (lf 828747552714588168) (lf 184724396580940) (lf 184724396580940)) (node (lf 1144045712696983726) (lf 140750776483867) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980976582788) (lf 954846689523949592) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 7896071238244798824472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 972862741193359374) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087))) (node (node (lf 5838675991) (lf 878297596123529256) (lf 5838675991) (lf 5838675991)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1269808) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 11140923430) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 140748628738075) (lf 7852564549) (lf 7852564549)) (node (lf 3293523) (lf 140748628820006) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p38531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1146169811c888b1144222856c8a07140c2b651b18d8a17b28d7c063233d20fe435883f0b9d024e1108254812302440008092a35b0f0c01b83daa357070486d51a9819204da8d3c7690ee9449615283788fb744943ed51a5806e145a8d1c2db048d46861698122a33f0f1431084e507ed46764278634a337211c31c51998746465e2ce82128f2318dc3c851958fd2463e8c78634a32717c431d51918c4e1b3c2f1c5e30cfd463e417884ea31b443c423518b85ba091a28bc3c30bfe12c41ed45158a2a156c28b51898a5e461e24d8512a30b1a6c30585ec90a312cc1ed46378f96214431b44f38c4213cc1fb5183a2d6018c8c0c84f011e1d36417874ca2ff011409291508f1b19fc38c87128ebb086c16d824702121e34430875ca2fb00540088198a2f7086c134824722f344a4047517783ba160c1cb8709207e081a8bac56f0b2616ea84dc083213545ce0c8859b0a253c7e0b2857709a9217e2e786c3107e21ac42f41a183423c7c0d98f96834306c40db8f26833b068400e819c9f973f2c7bb831d1e6145c610f804f046945be09e816aa2c712242a19162a2db008c06f90528f3721743cd516b8c2e18ea8b4c29705dd459e307823c842b0d941af85970429095e1cf8256a2cb04f40cd51638e4a17028b0c7ed10e21fd2828d05105dd457e3e588508457086401d82bd0455457609e8170a2b71c9c349515986a2455e39383bea2ab17442e9867f0d19454e05f811ca2a302fc07c514fa0d60de43508316a0bf079482f856ca29b058489e514b844218bc12b5149873242ba8a3c6070d1945161e5856f0ae20fb22e1c351077d17062e185510b81450e44387c986ba1f5c3e45141866644fe44087b990ce1ee289ec577206907ee0f181faa2770d441db5139817e03da89bc1e903c603da89ac49d0d4944ce05f811aa263088c150802ca25f0e641db512d878a01bc1fb512b844218ac2f6512982421d1a893c08d0f031e04892c86b0e91448e42587a590c21e92890c639223f091c88ec121108d1fee41787fa8f4321a43d0511b8fc621a43a35119803a008c08d5117853e0bea88ac4b9222721cc403c867100d44462f686f30d3e15b2437c38707551cf6437873d1066169a1ecc3c307b1443e43487e2a21b44348878f7f04b63dba887c27304ce3d8a886cf651f1609847bc510b843208aa884ca39030e28aa34ec6f30d39441e1e185f507b11a7634e856ca20b17d431d5103827a05b2880c421087943fe0c8859b042d03fe2ce83a30e2903ee07d801301fd43b687685a6a1fb15d41ef8456a1f707741c7817b040d43e60ee8393020e082287bc4810d2543d61ce86f10d8a1c7438950f3870e0eba878c6570df543be2d490ed875e43ae41b88390fa5084e0f282128e670e7438a41ef8e7e1dda0bac1db0b4e12d40f7416f82de00540ba43c1843e0124306828904750efe1e0835f077d1cc600787330e6143a6323842887ff02041ff50e78b52439638590e390f620c23b2c8670ec9421e0048001210d0ffe1e6850d0c5a0ffa870c3a10e2d132e2fb822a89831304265856ca1bf184c31e50dd8aea116a40ec869108d1cd639a881d0a4d436e09e819e8e2f1bc438b50d98796087c02b802ca1af126c2b650d58952149a869d0cd0c75434614f82c8a19f343c686856ca19b432442450cb905e1f7a864c86b0f01431e09e878780a605c239dc73b0f0d031e0f480c6a10f149c84383daa123216c40e4773a1221dca862c6290c620bf285ad0b50ee5430e3358300a09f1d043bc47f9a09e1fe2860c85510d942fe37882570c5618bc38b50bd8c5e095285dc22104ad42e609e8198a16f0dfc0fc47f38fe642d643e8830a16705a40b0802ca163057c0b3802ca15f0a7c18041f98aee07e2856c57509a542ae0b1802ca1530f341ff50a7879a18c41ff508f83c6423a852c2210c62095a851c37d077942863ee875790c21d5a84fc547205d2b7e1a8835315bd42360f1908c90ab21f43f947b390c221523a2c7450f65427643587daa13718c412a5099801200042fd865907b2215443087dc901b21f440650978ed220ca3a0c7410ff11e664388798a12b41144195093901a424643e886c902b20e440a473f8e7e20423dec81510721ef23fbc7b910ce1fda847c579211b0df40fd508b8fbe20bc3c2508986f641a2843c7db10d6206281cc579207142163d788670ed5420e1a886ec8e231bc438850818c7641fe3ed886b109141f60f281e9023541ee3d7886710e541e614f82fca0ef1d0c43b507581921934834507390f621b2838c37b076d41be1a783b6a0db03bc0fd506b844608941bc5069853e0b3a833c3850665419682a83aca0c71f3c3b4c8710ed1418682a83aaa0bf0514109505d86461f3c3d6c8710f59416e1e783d10ad9416624984f8a0af052435384d4a0ab41143e7505382e207da090c8690f11047e08f801b024120f644383ab0fab1d143ea472f8e5e20f42e75051a09a1c2a827c85d11054136441879d90ba1e72825c13d005941260f28214a08f126c26a504590e221ba821c7cd208321f43b9503f910a1dee41c877a90f721f443d503d875e40ee43d887d0f9940e60f180f306fe07ea3a1c7430edd40de2c085a883f3078c0b281f8a06b078c0fc503383b607ba818c1dd0b0a0e24103502f8162075a1d8c3850761192e32583730ad9) (ReplayFast.packedGroup 6 0x48d602185f721020f6a918c273246148ce30c9212a463180c885908b07b548be86984caa45b183c11d522b86f60edc914c36b059d489e3078238a44b3da427387358e6a1f9a8f0c139016a00e48f0522380e6071405951e1878a47847b45221809208d290fc5f721a5484e02185f70c72212484e90c907b2442c21582a922fd481e2fb863aa3ff010c1ed84a902e142fe30c90bea3eb1864136824688bf018413691d488b311642aa845ea3a7447c8b2c023033d447e312806f0242114412351018cca1a32853c2f9214318ac85d4ff3827a47d48b2486785f2219a7f8d10120a53fbe2fa92129ed301b48e94f039ed23c0a7f6c5a70f8620ca7f3c2a50bd93da68ff8f689fa3133c1f64f699ed23f4403a90a69fc70e741de4fdf87360ef27e8cf0323fe3f427edc5fb016a00f415d80d521420f627e8cf6b1fb63f4403b92069fbb13440b84fdb9fb63f7c2058fee9fb73f747b58fef00ee10147f1851b1ede3f9c7ed4fe388d23fcc85482670c523f8a7eec8691ed63f7403b8fec9fdf447c7ee4fdf9fbe3fc431ec2670c793f767ee863d1fdd48762199106a43717c48ca52198ed240ca90bc36303f548562f88634a4271f7c82952118ffa1d9a7fac62921513fb623490a90c5a18a47fa83271fd93f9e31e832d1fce1b647f450bfa17e41b27edc63d1fbe48447ed463d8c7a41b2908c619220a439c423812120da3d448d58f34a41f4274906c8490b89482e1d192098b3a4122903c469215218a47ea5205908e45aa901c84f0b8918f6090863c9fe711a485486291fe548062f9863aa0a700f482951ff88ce3daa2ffc5ff07b547f60bf83f6a3f73f7c2748fe6a3db17d440e51e385b6091a8c6c37d20693fae1cd820e9f9f46342e2486990d23fac7e782671fb1473e2bc81f6a36f15d431fc4d30ac6115a31ec8470b8b18fc2e2863ca31f165c10851858b3a085a8bdc427018d371e6e28dc70ad9447e7f78fd104ce3f72880d07f220942fe88e9104a13744142fa8041109242741ed506d80ce0b6c30c8246a0cf0ab43a85053886a441a7e9c6ef0d361bb243ec0d7005921c62cb904890d715cc0fb486990d23f841318fd290d309ac13e8fcc90cf18ac12948638bea45aa3aec0670eb92186030917a90bb078c829481d8c32207242dc5f123d9211630c911e908718648c7484183ca478a41cc221217d192e37a864a906f01748e7482f80c2426a416c3cb230913ce1e284f289970864265482b88fa4402102c1dd040908260ee8208905315e483641f183b607c20f6c1db03d90f5e1e183d687bb0f0c1ee47d78676419a105c1dd0415081e0ee820687ef0f141fb42478436091a3bec7d70ef91dc63eb87708f8b20e43e24809907220da3f8c83910111f2e41c87f08e5b1f2c39647398f961ce23d4c7cb0f511d3e3e5874e8f2b20bc3ca4737905e1cda40fc82f103d1fa641787e88eb320bc3ac40bd90ba02f23f7c85d0fdd1ebe43387ae8f8721c43e1475190e21d423f6c8710fd91ff643e87fc8f6b21f43da482790b6218a14ec86105391d5643587548f8321a43e0400f90d2003a2e7c8450b9d209642185ce904721042e7454f905a153a400c8270a9d1ffe414854e8ffb208c2a747c59056153a3e1c8250a9d126640084988f831ff424c47958ffe12621aec7c306b91e4e3e2835c8ea31f041ae429d8f260a72396c795053902f63a880bc801f1cb400747378e6e003a39cc739001d45d60f191b68a5314a48ba42578442095a8b3c21f22cd44d63799134845717f411550ff83ca43fa874c3cf21d143e62c790f8a0e30e6483847338de21cca0a3c1e7028d1a9637986a4854f088c153470f8de21c3a389c6f10e251c56378871484a70884129425184420942214c3cf085107d60f181f483ef078c0fb41fd83c607f211ec21f047908ee10f823a846f087c11b4239843e08e2127c221049d0fb61e583ec862f089418b44a787a2129a11ac21f046908460f28210842f079410b420f83ca083a8fcc07f217903fe37880fea14b020c85251f7831600b28fac10b00590b462fa87df22410b36166836305a147ce03b90a88f8f153c1ae87c7105544860208850903b099c89047e38c2e1f8c40e916a8edf1dbc1ae87c790721f1a8f8c28700ea0956110862b04a947be03a8287217947b613e86388fc70f143f183f709ba067a88fc2670436437c16e911ea31f099c31e512184360b7489047dfa31e1f7a8f5c19f23d3008c08e51e78be618d2870c59921c1439e020910520fe2142408c58321cd13e62a7881109f14796009811ca3c7088412b820ea3c31cc43f251df844218bc128516d8af245b285ec22121794776419880590e22012428c3c30bea21428edd0630751474e1e291d2a3b3020485351d78106429a1edc3c307b5475601981b3011d474e27383f6a317086c8c551d18a9e20464088867104d473e30c909aa39b03042b651cb80fa42a28e4c5f5238f184c31c51c58be645aa8e1d07f22d518de31b874ea2bf457c3a745038a12140a8e0c57509a9214e43588528eb721a43ad51bf857617ec21c91b4a37b1e2418751bb8e3e16542df47bf90fa1efc1ae51a3873a1c841de509b843609948d144db8442426a26bc4d70aa6136a8dcc37b059146de2bb81f68f43158c2ae850e8f131e843c4475f90d21d7a8dac6410cb146ce2ef85e10059)) (q (ReplayFast.packedGroup 6 0x333c2f8836506e60b3c65c81e706da07a465a82fd05ba4f4415c8cb3043e00b41e68cc127a701bc40e53d183ce07a44d489a500594f260f381e904424f2401653cf857232ca9e6c22103ce07a49e6825904fe3184024802d0bae08e29e6c1e903ce436465f861304424f2c01683cd0bae330411c82850c723184427803700c61d3404653cb83d2079c86c8cbf0092014c6308ca9213618e425b884f19ae1d343068091036232f41418236a7930f34660846f194a467e246907c8e6b139439a919ea78f092412590a8a78b03440f853c3851e087c01682310bd94f0632d86610bd94efe303860509a14ef683286faa7771b341fc8679049618ca9dcc385065e0eb49dbc7b90fa14ed637a86470ad94ece111822105f54ec62bb80c5017e15b41b381fa87c712041f1841ea75f06540cb802ca75b160c0ed87c2a7570a8c18053a987960f3c22a53a78afe160c61c53a58b36064410853a38b36064410953a1872a19c4828539fa12e16a29cec3f908294e6e2b1855d0a254e661049397a16a169a9cac52f26fd4e4e2c1858517394e46064810102654e3e35786fd22264e3204bc097026914c62c985310b754e36249851f09794afe95f935085830c24160538b815604da9c4c60d04794e1e36586ec86071b2c2cc871285ff0c0c1b582fea70b05948ba5383a5e643c2160c29705814e0624987fc8e3f1c7c9bcc67b26f14dfe0b284d2a6fb064c0ea537b8faa153a9bcc3a10e294dde4408708a6eb03a40fb53738e4a16f29b8c7b50f554dbe06481f4a6db1abc191536b82ba4da62518146a0df0e64837536786a64d52861c591072e1afc861536580f6093a9a3d34710e54d8e1cb85910e154d863d78320a6bf182411c52cda59a1abc3b8887926a14d7603f90b8a6b744fc38650c3830e1c3481f820a8f3f040486142ef8f3e0bba9acc609046d4d5e3a887b7065d1e7e3bd879ea0f741ec19051bb890a15c48dd513d86fa44f29aac37d07751fc6074908e8a9b0c8c3d587b10f7e1fc42a684bca6a708a419053518cae1bf29a7c2ab06414d363579320a697183437550ab81560d540ea812d03ae04f403c810d21554d260558355052510fe210843ea68f201c25e53458cc619742f65343814204da9a0c6a70df14cfe1c58708a67b1abc37c533b86fe039c0fa815d02c602540559131261d4ce60719338a5fb151497e533981b200b299bc55d08b54cd62478136a6671f1443b5331a0c21be2997c3ab265b415437d47bd8f7a0cca995c4d50ac6116a21dd2c308754ca61999327a27e1c2297ec72525f94c960758136a647108421d5321a5c21be298fc7b90eed4c763158250a63719ec1d082fd00f60c02988c37f26214c6643d870aa62f127c0a3531584be3fea989c11105f5202e3b8880aa62315cc95e530f81ce07d416782c902c64c2a977c58f25dd4c3616782c92617182411d53098c9a1bea983c37b25a94c1624d8510a6070904198530181ce07d297fc72725f14bf624785c0a5f7108423a52f986a60efa97bc07102451eee3ce87baa5eb1c9c1de52f390ee20242d152f18cca03ac16752ef820e082a827d04f08e94b5e35f92d6a5970e7c96552ed872e1c24975d03f04114b7e2c6842125bd4ba6357815b06461ec43d7874310e607b437e92e78192193416752e58ce21c2a971c15120654b8683d8322a5bf1c2c3fc8474a5bb03240f647cb8f96221296dc7c511094b6640384b8a5af450c38652d587320ef2969c39906014b460ee87bea59f1afc38452cd81a24b260ad81ec8a7714ec96452cb822621c2964c56f0b794b1e0898300a5774aec0dc4815902a2212962c6b70e114b0e3e58876a583183411b52bf90ea1fbc21f52bd81ce07ea95dc7690ec54ae60298234a56f08dc11a85d10022094a95ac57303f5446e0308625011e446c1fb52438c06490a3c9ca31020e28aa398c0490471108e13792428657017404440bd84320f143a487472192443c88583f705560cac0c187930e62108c05e504b80f2412a959c13d21b14ac63128246a55f02fc09b52ad827e0c5a955c23d01e605ba954c07b214d4a9e01a912724f54a962cd8212a5470bbc3ce8792a5431864903529f811a1d34427916aa53b00cc8ea87db10a117fe25b85fea53700dc8c15299909e18e294bc061043600dc398842308ea1d043ff486780f6219a94ac7ab06454a4e30c863aa5231864882479786fa0eda173c03500ba1d243a390c90242132c41b91f505c20b9c3df879705814a3e0199236a51b13fc85451ff8c0647fa945c59b20914a260278130a50f04d407d528580fe024a941c053247d4a0640784f4a4ff142c854527d806249d293dc5f7248549e6307805707d943a606090e8a4ef480c0485275a4060232939c617006a49c62fb925e8c931924153526f806e023a901c74d240549b62fb861321a6490a935c5f7238d49a631b92678062499602e808ca4c70a0c26d52618062184c92fc637011949763a6884f21bd496e0db8090a4b30adc18752578c02490a8c5c61f2315495630f882ea4a7180c1ec524d8c3e00c4926525180f2447a927c61f00c24936174924b811a49268948246a48f18c41295081a1020f62922c071024a02fc88f524380760adc8855241900e200291fc60d047548f686685c4a2470c3c89185c4a4771544289523981d6116291bc4b307b5) (q (ReplayFast.packedGroup 6 0x69430ec1991a9910be217861d1aed2ece2c293988f13457c046461d8c3a1e24138895584e6323a3c4c789085e369c9e7822b0f061e944aa81e903ca048c67247898c3a00ec2178da7279e318465985fd005e09c488590c91092471c665461d996215642b5803b009611741b28373059e10bc6d38641279e07a40f2861d0f1217f411587830f661e948df865927d625549ee8cf492ab0b7c1874789809607a40f28dc308722f8c5db82df01460464674461d8096096430e8dc308722f8c16e89551b75187602582730c3a10e4727461d84b6096402381e3167e29e4050895515ca0544691442f9b4e15642b581e903ce436422e803b00a601241b28373059e18743c48cbf18c232a42fd842f196a094c3088ccb04fe4f2a217c265085d1e260f481e505761e2421c8be312aa048c9f9495597c615841b682530c5e1c5c3388bfc8f130aec64187891bba094c3188e431c9e018c2f8827f24c11e2616e826517651876029804903d2079c86c802f04b2187415d8955190634b46678ddd05ba187c030830f0f12091a667c25903d2079c86c82831c52393c0d886131927216c4d8d15f0121255621c85fb124f46fc42b90cb07b1187612c8053009207a40f390d9197e318465485fb085e32d46658613279510be0f481e505ba187c03082470f1642749478cc70246329423784691982101c662403b86ca0dcc167856b03ce15640f4842f0076087c11390d927864fc4016845d12aa187415d93d727aa332a30ec3cd0ab215ac22e837303c60db46678eb31ca639c430e82fd1be20b744e780d1124d187630e803d04b20a146498ea300c64f7a4aacda306ca0dcc16785590ad607a40f3803b21b2117410f802d27e2089c217836d27ae0bf44aa403b885e0d941b982cf03ce0db40f48d0927d24f3c4d8803b05fa08840168dcd27a24f2466553d1879610e46c44dcda79e078c4918ccf1b9a033c9ed403ba79e079c0f493d127ea25547598dcd05ba00ec6f8822127b600b24aad3d103d2079409181e703d24fcc110802d079625529fad3d103d2079466982df024632929e7d3f5279e333a9f4cd09085e0d941b982cf0ad6079c1b6855903d211741e5802d04420bf470c93f327a24fd49f48ccea7eb0adc15d8dcca7e74fcc16f82db1be94fce2b585610ab2159c67582dd219d38660f481e502453426217836506e60b3c2b581e706da15640f481e51c3232e470e8dbf27e60af422e83cb005a088417e8dd727a20ba40918cee885f0d941b982cf0ad6079c2ac81e903ca10bc70c8cb927e236fc15e93f308ba0f2c016822112a2375c9fa82591a1208ac704877f0c4a01bc090824705a6048c0838ceea7eb08846eb897904c238529f9cdbf057a079c0f489b1086e10e47068e05079600b41108dd7081e31ec147825f12f14fc665c8e1906ca0dcc167856b03ce15640f4821f21b24f0c016845d1c0a09641e684390bf600f470488b907b202bc3f08c7b0e9e4f629f4ccb5194a32cc16d82b927a14f0e0f381e927e148be65a8267199510be217836506e60b3c91781e703d24f0c15c82bb1966087c86c802d079a175c660823904b24fa46628467194a41f49f7c0af08314fa615d83cd198207a40f382b91966436465f85590ad6117465a837306da4fa417d8ca505b6195c4e753e980de18948f18c61006e492e0f481e502460b4c92553e3a25202329e1c42f06ca0dcc167922f0ad6079c2ac81e9278611749f489b127d64fbc8f1825927c64fc611c821f0bae00b29f7c36506e60b3c91781e703d24f9c9f7821f005a175c11e53ef83ce07a49f7802d051e25ea9f7c28f12f14fb61c483ac9363079c0f489b1136600b29f5d3eb086e10cc65f53eb998a10e472353e986e6079c1b681e903ca0bec9e88955005a25449f489b092ab07944d9895527d3041c67a843919494f9e0f381e927ce00b44bd80af11494f9e9f28978a7870d941b982cf245e079c0f483cb21b200b494c897927864f9605788a0a78725e42f385e10bd6079c0f493c2a7c74f8c12d827118ed4f8e6dd826518e54a6694c827304ce36ea94ccdcb04b637b28f1c12920f910be1b28373059e48bc0f381e9199e37c4217802d043e373415b825b12f20d941b982cf0bce17842f581e703d2228405793c29a13101414749a9815e0a3a217c36506e60b3c9178df1199e19ac0f481e507960f347298e71007a1894037842f1b9a0adc301825b221626a43bf442f8bae08e42178ea2935304848f1824723423422217c2591be20f34738806f0c4a0f2c729803d06e607640f1836d0bea4a6486587e907b60f6482983f7085e124c2c387c30fea11d408082db05f6249c06889a8a533189494c53dd82520462917c1e703d2088401683cb079a175c9178ccf1ca639c401e93dd1b9a08e412c828519263a8c9f0c0630c2e4f7e2fa925ea7bb0f2c729803d056e4f6e75188a5079a39c413984cb12f61e14057874d19264f66031808ca45f15642b583cb08ba0f349eb82b90bfa26cc9ec8cbf1982010c9178ccaa7b30f2c01d84391c9e0ae41e683cb1c8617f4917c61704e648ba9ebc5d7079a0f2c9eb82bb136610e421b8e47091a22929ebc1e703c632fc6608cb30bf608e412c8283050a32f46308ccb006e018c30b86391092213c84e874d07b6023c25481a3036205b465453c999a61a349e493d599a6) (ReplayFast.packedGroup 6 0x37a41888cfe89fb00ec6bf861d18de320c3c18d7718ce00ec6bf8c6f0c3a320c6848783079a09fc0f381e9043e4364016805309fa395c69690df00622124427909d0e9a024404481a310b2356227ec3cd006209fc27e8849109e42743a68dcd20a6024404481a310b2358227ed1c9220a184430a84fd1d79342613f92031a1137360f381e9043e436401680531a6a414c6964d5983ce07a46a68d6121b2414c6ac4d0980620244933808d0346018402f88591a9e0c44670478384fe0adc93d92a70f061e1402e805f0f4a1d34187809105a6068c42c8e1919c1320e13f8cc71906342465980351b9a1d34427827f0b893736048808d0346017c6e64d0984fe320c1e681e703d2087c30490d9005a32fc01780531952342404880890346373642c8cac9a131d243a6909d109e17fc8e4910519ae334c30a86190c8a336c65a869b2255320e0f381e91982342430b806321b232fc01b93de98cf31bc633803b0d0635fc13f856b0ac215642b38c831a1237346e3926d1ce93736018827f00c6327c046925d1b9d34266598cc1193f018c9394c8380761a0c6bf827f03ce07a486c8c83197e334c66080372392018c3c44c8383d2079c86c827f193e395c73a86171905327e0f481e721b209fc3098d89190700c4882884f0e9a31ce04680631b1d319e30e84071b3113f627e90a898c309cc93d461d9afe079c0f48c670c3a318464190d918e609cc93d90c9109207a40f390d918e609cc2e2461d9afe09fc30e8cbf0b8a00c413f8849109e43243a6927b012202346e181b700c601847148e4324c6377230ecd7f04fe078c30e85c5109e1d3404881a3035a06cc6568ca9190f01548b7461d990e07a40f390d904fe480c0f381e50122068c0d6861c993743344294c8784fe48f493d4c6798ce35fa63fc06307ed319e633827f2406319c13f8c87241e09fc01b85f507a644841ed84a91b06024404681a318fe01840f1816f1a4531fe04680630122068c0f381e9044231fc1418c9b1a6201646844c9b83c605ba63fc1e3012202340d1806302de136c6984c67990e17d46308c7f007a373412c827304ce31cc63b8c9f2242145c63392831935327e85e8c9f0c2a1f7a6e6cdcd0c22185430c8c9f18ee42f485d828305a631cc71cc2b72245373601e85f503ce078c31d90e71092319c84e90c91b99321e2fa81e703c609f4643863b21ce2124427909d21921d3492d8c6118ce00f46e6d24307b631cc254805302e5321e13e920d0c32185c13e81e703d2427486491210b8a213c3a6925b18c2321c63b8c672486088463980531a130f340164c9784c236fa5dbc3cb079a106a4aac1e703c605aa42cc1e703ca13fc0cd48578bea17dc70280571b7d214e30a863a8eff09a40db808e8eb3079c0f491b287bb0f74704474b8bb619a2217ce0908ca38321eece0d08ce33ba195c74b045500ee01d8d7e84330f4c1ee40b9886a29e201dc03b1b45022602f81a5011100ee1b28373059e00ec05c8c6f0432012c6c485590ad6012c22e82bb0872029453c4219805e31840258049008e32fc9e78cb31952332c13984cb0f0a432c90e8851198a104c66340b9996202e401d802f06ca0dcc167832b085e018c10c87571a06386417c8ded04ca1894925475780c617c413f929e8433018c1e282bb005e02d43ac80d51c9e015c02a8dcb1a760864138822b0efe1e0c3c2800f0eae1d34069814b01111d662f8827f0c2e49a2217c02f085e0aec736827f0eb21e2c3d1830f05a6386467c906d214237823acc5f10ad6079c2b085590ace07a484e90c90456371c86c8e43095b10e41ec442f8ad61564200845d085e467c15d8cf50872123453c442f81aa393c13f920324cd0cae15d8087007600bc1b28373059e15ac2ac845b095a10dc9f58e8500ae09fc7b5821924f61dfc3c187850f4a1d3418782d31c3204c467e805d085e0caa256c56b0ab2116c15d808706ca0dcc16784ac8e971e143a68090895b04dc53c442f805e078c53c8a43114610dc9f580cb00aa003c0a58d3487bb078c59f85590ace056c0a88bf715ca14fc269431183d2079417c812281ab10e47ed40b98e9602e413f8d9e81731d2c01d885301720f4c4aa8c968173214c63082bb06ca0dcc167803b06da10bc1808da7005e15ac0ec81e30ab2079422e8c830bf646fc21c885710b22cfc5bf875921961ea41ee810105a6035418880b90712163c10487750ed21f0c256903290a700ec05281e903ca0dcc1b6842f02360c023a5c373085e0b4c01d8365059e1d2c0178bb710a631840258049197e4f3c65985fb1a11333e86487a290a70aec18787a310a643248df822b192f325c02b804b18e5325e64180491b852ede2b5855919a6325c15d804b08ba395c21c8bb7014629e23a5c42f05a600ec017874b279e333c2fe8d09a2161e0c3d2830e8e970dcc1b6842f05fa00ec1b282cf00a60b4c0178d090e9637326f8d17d1ab11d2e0f481e721b202343a587a5061e0aec65f85fb279a332a6e6c2d319a60aec8918ea69a1307a40f390d91a1202443a4874b213a1e94031830f057632fc6548cc10bf64a3c1ec8cc7080e4faa684c05f03d2079c86c81e5034634240cc8641195a356415d8439213134260318d3f1cea06c49318e38999f4f3c6598dcf061e1e8c3d388530e9a46fc6e180551a4202440f381e50346)))) (q (q (ReplayFast.packedGroup 6 0x3712865cdc304c2393a84ccd3b04c23482845c5670ab2134c2b081770a2237a46f08ddd1a46080e27384b303522c32100c20104061f1a7edc03124ce02d4084c1090e8d3ace0f381e90442020c0164e978c06010c893910a9c5f0a040d580908eb714f420e410984361d6c09082470212172c0c0800e9c53097c30c92709c3316441044d9980fa38626c1c5f104da18e26bbd3df1c8d347e73a8d6d1bea086474b4ccfa1f232ce82183ac939f04dc08f497b8106491a452c7cf075102e668180b91d09227e7ed8d7e90a321446eb827f1bd92146132826d1c291cee3408db689fb0794529856b06e615841b685590ace0c04533810719de33f486793f308ca020c67c442385ba46f48c543b78f7e20c2143c6cb0a1d08660d684e7223502a627e803b081e086405780a91afe0dcc0f3836503d20a1c016821f0592273c4504287807613f42078219016202bc12c8d7f06e60d940f1888d112632c41db82c9050e034445243b786ca0db414483b71b060d0c45842879aee333c6c44219807613f46bf837306ca086410f822105924a644bc8287056e478c1108cb506da4ecc65282db12f90a1e0f1891b043e32cc06889850906226a10cc4fd0432011c0178d9f007635fc1438cb11b12347c6308785219621442098d98850f01246bb42199b3e35fc0f481e7005a08641338759012635e210cc03b091a227a01dc2191d0a25ec01d862b012613f44bd822122f2086472385f5198a35fc0f381e904b20a1c1428e2f1ed6108c86488490e7600b41e688631ccd1cee7b58e2f008e0c6469a421989fa25ec11091791afe079c0f48cb1043209641428e290e76393c6e58ea3886a333e01e82b70c0632fe885908b07b11cee2b585610ab2159c65f90531fe21f8430b873b18c2371a65fce431b86185c654d21f18c1086665f897b007619ac27e822122f208fc10c8e4308ce3a8a10cc1e903ce25ec1108219005a00ec4338cb10ad6156427e917908ae10d409988b8843332fc6bf821912f615ac2ac84fd044245e422b803b10ce32c41b9836500920b2465490530fc21cec6308ce908ce371265fcd7f043225ec2b5855909fa08848bc845719620dcc0f3836503d20f340168049059232a482987e10e7631846bb4ca98092078c930919e843325ec2b5855909fa08848bc84570076219c6bf8cb106e6079c1b281e91c9e10d465483cd005a012402382c91b9634ec15b82189953340c05cc4671cd900ee27e897b044245e40f381e3017209641438285007632cc6658cd3197e32f402185f72392212484e83db063212a4654804702e500ee6bf84fd12f608848bc80b904b20a146679099007648f4917403b8ad635fc27e897b0ab208848bc845701720d941b9828505920964667909900763acc92c50998442079c0f48e29879a02a40164ccf998a391c7448e851ed6490c30985f521a502e66c984fd12f608840f381e90172012401683cd213102e66bf84fd12f643342b58559044245e422b803b06e60d941649259008e49a492382d324ba02e47278dc324c238a46678c60a4bb497465f52698ad6156422b8eb2a4c3393c1398dc29d673acc73880b9814a02e2738ce711c8549660f381e9005a175c2f28668a19b0aa493092592199498602493c2a4b3496426d922ea4bb32cc6658cd3195209cc309909b0966102c663525987de3acc91ec2b708ca373a866ccc5056e3daa84ccd931b1e11946d34ebd82ae4e3a4e7d0cd196125ee4e784fd12f610146c7497b9afe13f484c836506e60b244e7856b0ab2115c75e897b196148be2b585610ab2159c66082b71b8d46fe68182db1bd946ce6dd82db19d146866dd929920da372a8bcc1e703d20f2c025802c939f273c6c990a188ce33924e7c9cf06ca0dcc84c82c909fa35fc2b58559214245e422b897ba532078c4bd919f815202945208a6b01a229924bdd29903ce07a44bd5179a532079c0f4804b12f700b46bb82b727ca25ea866c2b71aed428665a8cb31996096c312806f03d2079495088470242468412349cf86ca42646c98d7f007615841b685590796273c65f8cb5196648bc0378625008611946698681199644144248847213a432409091070996091c184847d077a16fc4f949cf939e0d941b99099059215ac2ac83cb08ae00646c984fd1afe07a40f2929902364f9c85082b71b85428621a80af130d273e1b990990ad615641e584571b2635fc1b682fb2142273c94c90cd1bda3774894c6171fe1433631282db19ea340c853c2671fe1273e4e7843508ce33d2850c467194942666c981e903ce43642b5855908ae13f46bf8cb103d2079c10f8049005a43646c48435117202bc4c38fdb9af2099c6cf4ebd879a363a4bdc1e703d225e44bd802c9d6733042328cd29d47395c67a88671bb939c62328e569ca70234894918a9c5349646e14dcd80c245e48c544fd89fa367a6acc035006232ca67fc2712485320e029938898cf137463f478380ba101c67f461d824220da27ecd7f18de09fc30e803b03d207946338c83006213f43c18d590c2e018c64f8f6b08ca119c6e78ce92496048c17c8dba9ab309fc2b585610ab2159c6e392a724da018402e8e751bc2429c67c4d099c86327c6e1478383ce07a486c841889fb31bc01d8d7f0c3a319c64181e703d213f43c18dc921b2107a3c1c27f254e49b4030805d1d2e) (q (ReplayFast.packedGroup 6 0x3f467c82a9058e01746e2808d0f02132a42bccb90076215c3a48c7290af00ec6d1856b03c615842ac856703d242748648cbd1b12441c21580fd05520b1c26588571b8d32f623d80870076368c2b581e30ac215642b381e90c0e114c1f680fd083a131415482c70996371c6e880630c2e17cc92f4cb9809e0134028803b03ca32e43a4808d0122018c02f81a322fa357265cc03b1a12427442b8d311b8a0c642ff91211c5a39e43708e6890af00ec9f0482d8076368c0f181e91c12018c217808d0e921d3484e90c9109e20b44e780fd10ae45aa4e7c42b08a6441c702482d8076368c15482c7099636fa217c1e303d210ba0c1c1090076079c0f281830442273c4168e750c2632e48e4884f0e9a0234048805b00be068c0cc8d5c997300ec6d181e703d2390c1e58051005a108c02d9270905b00ec6d181e303d2018c04687490e9a43244278cb9197a218c72b882d08a6132c15480fc997b185c01d8051220a395a65cc03b1b4611bc23291c9193e32d4028804f1a1132d665281e303d213b407b80fd024e32b61638f6a994b11342298e46939f088401d8da303ce078c0f4802f006e00d4416842308de13b403d802d0796342416380fd089a119472344238ad6078c2b085590ace07a46e384231c8520b60f181e91cae108c6e744ed83c607a467a842319d110be017842e8433049c83e418382120dcc1b682fd0306382470e846f043233ba217c037006a38146df842388a60b1c07e421983ca10bc093811e8307060c0848da700c200ec6d181e303d2462c40e84230f1e17d4154874d011a00bc07e844d08a639c47234183821200ec6d181e303d237846fa8c9f1b760b1c02780fd089a11946f24109807602a402d8109105a01ec03c89cf194a060c65a8de11a9e37d4018861708ca02346f287470e9a443c4278f690c3a10346f44183807602a4416807b139e04246528079030600c465c8cc1195a331466993d3064a17cc65e86d519ad060e30c80a900f2016c01d808d0e8e1d34090884f23ea060c16e8e091aa608642178e11081a441470241838152016c01d8619011a1d1c887874906e60db403d82fd00f2040404381d903ca39d46b68d1f078a0fdc2c384ed0306047c09b847b081a4a5c72b4ca58152016c70a8ccb1bda3a9c0188e52939f368c32280a9105a01e403d805b0d06336c68189cf05a600ec054805b021220b403d8079194a34346658cb5198a185c8fa869b0242335c42392009a1b02a402d803b006202343a38121015220b403d805b1b3e47d46bc4d038152042400f8021010e368c2f686070831336e313803b198a00c493a8ded1ace0cb47564cc5995a32d41968cda939f20b46d18683010e07944e74ca59cda49f4660482d821220b47368cf900763304933874d109e00ec2e2482d905a368c6818031194a11bc2338cd30d063312681c0a900b600ec93a4cb18856441a417c625105d20b66818d4d1b451cee3418da2821302a4043803b1b46020c03e8109051e20b409884fd8e7613f2416c0a90106042403e805b0076368c341882d1bda36ec6eb92a7196920b6054805b105a38747538dcf254e334a416cd590152016c9f1861f2316091c1748cee821302a403e808300b600ec6d181090d0610044168e1d1bae33bc9268cb8905b00ec4168d0d1a0633ac8f68cf4905b32c43a3874d0242213c30e883724aa3a9a30ecded1bea47246ee4109810e02a4041836d00fa0dcc17d8131105a01f4040808300b600ec0848ccb1ace340c6f691bf1fb5042601d805b0106020403e810903ca34449f98a5707f62a2430e8ceb19c23434652817d0062373230eccb108d21d1c30e8df4821333f46b08cc51bca32c401880b505b60422688c01f1b46191430480210c5217b403e80810106016c01d8d4919d633846528619006202343a6884f065a18e468985f30d3634426a4c083007632c43a3812120da35e2658d267196120b6054807d0106020400f803b1b46375c6778e151972354c70686190062493c9338e1d0e921d343228629213a213c829832d1c0a389441692011c4125566f282db19f900ee6d18259007621444aa87590152020c12c803b12aa1d64054885100f6352413f8d031cda353623784671d4e1a0c7424d498076214412c89550eb202a403d8e0919de11bc2338e1d1a771a0c706495592aa385413c8dbe92ab09fc1388dca807700ec6374759809e1d623f3c60707963724110856b03ce15842ac856703d20154759802d1b8e01fc30b8d4d035a139c7b487e7212243541f684490839227e0df80b28eb3182416382388077096401d8955113e029c3ac8092992f113489b45bb824a02a21eec1e303d202a489b866501e900ee01d83dd00ea01cc6a78d5304ce359a1eec03b03ce07940cc8d488407150c2dd403b807602e60088045015100ee69d8e4f1a76080c12c80b30076049464b817704b2079c2b0856703d2088485e802d079a146478183dd04e602e2727c075192f4a6470a8c971bad34ee12c860904720b1c69d4203840604ac69dc0a912ab01d444f4203881e05dc12c85610ab2159c05984130812016c03880750a222554269908b2132182411c82c72196393c69d8e6d04063a42865c21b0c32099c6778cb91c2238248f08d26a133159c2ac84d30ac205dc2889099219643341018dc904c23a42866ce6d04c2) (ReplayFast.packedGroup 6 0xf347594ccb80ae489a663c05722cd33061cb904110f63302662c39b274533062c88cad040e1adc0bb851284970e8433e824b20f132fe8ed93c4997b0eb483193c4997340d40fd80bf216532d60b481fc995b0e5c3844ca582a640ca64bc589259d31ce2c8904110f6081c194870898df160c2d349cf849619e483c497f8e421cca4aac0e9270921660bd903090af15fc2d348378cf620b638c80fe8fcf3324663856c8f23162c0be82068f07039c9c547818b4e1cee87187088c7b147482c461d8b3a0e8c38946038842153a2ddc36b06be1994167456b8af207ea2b0c3a10cf61c422acc6c9236113f61d1859d01fe1c4c33b91b0889b0e8c8c24423809e108a221c443089e15b2217c0370bea460c30b85f522d600dc4248847213a443c1ed851f18fd0f7601a85f723050b9e03091f4830717d43ef91a4817342748ff40a980aa3f4204fc073027a06fc0cf405b8f22091a01dc05b18de027c01d80710b7500ee04f80b90076368c04c80a905ce02e40f381e9015e060c01683cd085d060e1b68221276625f46bc8ce505b635fa04fcda301720f740c1803b0ac2159c03b8075013e027403880730a220db41b982fb03ca299c5168a5314de05f46a98d4f05b63382188c6030899060e188840b030511360218cbe8307016c0c18c6e83b3181c02884530a7a0fb20c1c44d0076368c208841309fa01140ec81831cda38246f08e43024a42fc67c44fd8076368c0548099013e01c427e41d98076368c1b9836d008a060c057812501320bec0ec90a112aa3832226cda3062201d420980a9008a060c2dd842f9b2642846c7431180b631ba173c12b192d08660218603221507660f381e912fa25fc016418383c607a407a81098cca03da07dc15b02ae28a2044c7e10e9e024202dcd9f0212368c0f181e9030603ec02d802f006e00d4652878101fa1004656405b81f6060c0848da30432016c044856b1b460f3475980510d06391a044c109030608641e6803b03b23acc028804d009e02220ecc109030603ec10c805b0076079c0f481d921b210047b58e891c1a37942fb84ec83b337742178061011a38149f9855880b7368c65280c9007607640f181e90022016c041807d01fa187416384011b8602346ee82e719e9086607d8183021200ec6d181e303d20f4c18882190022016c03e861d089a1a0c07e82a9058e023474b8dbf2366156230ece0d0c3a379210cc31101f6368c10c856b8d063794030856b0076186439d924b0c3b33f49f188368ad734ec6d14219862217d41e980fb03060f34084803b0432375c70680610ad60134693929d080e38422b5cda3089a00ec0f381e303d200b407e821f05523a5c6df4219885e4fcc10c805d011a15663a3874d0242213c8fa861c843333ac10c84ed80c22072217c10120fa086409386131bca01846bb43118212060c1e68eb3009a17d407d803b1b461f9c1888d3523921a0c69f43118076060c1e68eb30212013402785f50fce020c07d80871b46078c2178749213a432465e84ed06221cec7b584cb05524a1a276c08306e60db42768301214913b608084ec885f0f34759804d0bea1f9c041808d012201740d9842f062213b68e48218885f01743c18cfc843315ac2b085590ace433c10c8e8881f7060c084803b085e13b40088051009a013c31e80fb062202242fa85c50fcf0794424884f213a1d341ed808d0122017c0d1815722fa3462044c1e51b8634b42fb8e570c2618e4427874d012202240d18df081f70144027804d079a00ec6d180fb1b8634b467a85f700ba02343a6884f0c720c7430a86131cb639843f38e5681f7013c026847b079a021c01d8da303c6215c883842b026a03ec15488590e921d34864884f099647248828d210c2a17fc4164859811a0174672485783ca1f843a7808d0122017402f81a322fa3382416cdcf1ba637443f3c6450d361814895463d821213b40268011085e060c01d863d011a0244030805f0346348c6a78859036637a231ec10909da013c0268051002e10bc0c1803b0e9a213c31e87e700c238a23f3c74d109e1d2484e83cd0076368c6ee861d1a46191431485ff220a37e430a86051bfa1a6c2f6463d9b864a446dd44ed885e060c1e681090076368c0f381e91d6618f421584530fce20b404687490e8e427409089cf220e370c6ee821f106e00b403e84ec905b079c0f4805b00c200b410f8dba8fcf0424217863d03060f34759803b0fce368c229842b00761d243a6909d109e441c9508ddc8c7b060c1e68eb3085e042401d81e303d203f4154863d09961e143a687e7811a01846bc463d9b4607a40f180fd058e0f34759803b1b7e36ec0308619011a1d1c3a68121109e20dc8fa91050fcd10be0c183cd021200ec6d181e303d200bc01b8035085e3acc3c0845301fa0aa41638dbb0c7a448c3f3c4ed05a636623c0cdc30c12108e163823c830704240438da3030620b43c0802f006e00d401984230fce11ec42b84531b11215e0f181e901fa0b1c6e18d210c0e0fb4263841c8fcf021c01d8da303c607a46528cb501fa0b1c7b58dc31a42181c1f6840d099e1f9c6e891a1223a47123c0c857197200ec6d1878100c602343a4909d18e632f62159107194931ce01d8063011a1d248648da303c607a407e82a9058e132c3418f6a8f0300ec6d181e303d2399c2268c97024e))) (q (ReplayFast.packedGroup 6 0x4f9614f907510fe1dd43cf42f18c9a1a4a176c2f106b20bb2714c4811c514f8e967856321f91ba635386e8a7c31da4822903306361be23ebd3e10fad4db60ad936ca7c34edc1d453df863a1be29eec6b30ddd4f6e0ad9032a7af056c9a653d58f9e34d283ac769208a41d23cfc3970f3d34c61c78d30a0eb07c483a86faa45b015c91653d38ed61ebc18f531f830e162c199931f040d4f463d78776a79f421419153cd802a007405953cb8d6617b29e4d24b03e14f0e16782cb2767013c91f53b1804a005c07b539987a20f2c268539580a6440a9c7c55d209149b693687cca7130c0417e807b22654dfe2c88397040d31ce1cb8c729c330e5c70c535d8a8e107a99bc3ad2086461286ad0d516020d145e5532b87f2107298bc4690e154c5615180df22f54bb60bf817b17594bae335810105fd4b96295849b259f0f7c856507da0fa1c2a962d31f065d4af69b183970b224baa95dc54708394ac635f870ca24b1bd489252ab893614ac953c57507be134294fc87b253e19ac9b1529f871e07748208e1902021efc14a8300a53b11ec346529984aa01fc17d42558602095417d50d78aea435a763ced51d92098476352978746394a324c0110239030e0618648a51f193487b4815902a13d2943c77724ff1d940dd4a07940e282c016527d856a1d4293dc66b0d2106e63bb8765037149ce442870ca4e30a341498075217549b643d8caca4d30e2c1d74707871a21ec3da87070f7d411e2969046a4cf166c10b5261a0aa0eba92ed0550df13fee1cd904884ef09dc7fd524b8ee2492a92cc393072a2ec28fbc39d23ed3e662b2855709a509a61348ecd1ef609b47cc4fe1a0c60eb276dcedb1fc24c547744edb9db609b413c8fcc9dbb093c7fb4edb9db6098476e525587da49e402882c887770e6c1dd52538aba0374063524f8a8e075a82fc3970b22417c9b151b18a6e1452779c39723613b967728eed04ce3bca8f0c0c923c149368209184a49721e437e410982120b22923c21300f24122921c0b32462011c0fa523d90da48de43d8c969f1f051c783c55b04250ba67bc8f0705d23e3a8a9d153041d48c602280b2a45f489c640827d1921489e63e8e030502385a90fc76903e148261b882c8a1ff44fc87f517da2fa01cc05951f78e3a0eea8fac4a70ad947ce2c58397192e061c82f4269a3e609ac1348ed4a3e73dfc1408ec8a3d74aec81951e38292074a8f0c74303e146fe039819ea3630a7c17d9079020219ac8d88e18a37b4c748ef87108ec720143b151b380ea024a8d8d03f26c5468628d81bca33f05ec19951858b2243ea8c1c4370df545e68ef90a5049e01fc28a516d8c9a459e37d913790f2449e3ea911d870a446e1a183aca1ff05fc35f8334a1e7065c10850e18aea4caa86ac34306822b7241cc59d074620e2733c23f05fd152e2a587088e0f399c38350d38cd64402867c5470ddd433633282cc89fb03fc33984fca1971adc19850a18cd61adc6b650998b1a4b92848c05109a5422e0388079039d41f66b08886a0db064c1fd8514a0bf40fc10350598aa6158c22e4fe78a8e074a7edc39f21fd3f4614f83a10cf615846e7862f20f13df633d80fe9d230e2c748479fa6c61e7c70c4eb38b1a4b12756d07703e13a9e2a893369d2f19ac3464e9190da21e4744cc731ac13a160c791f69bc303cc6f04e799c8640ca73ac3a302024822738c18b262d39b63538e698a5e126c78f4e6785c60cc272dce5b2065398629a81d49bfb045c6fe4e5ba0ee1be272bc1010899394e82480bf1b75393e2bd856c9c8f163c87d4e43a0c60eba716d043075d38a61ef84589c4b12dc84d4e21870e0e245c84e1da75e084a41cc83900f6482270ad0f30f9a384682090f89c1b09041a08ff69c130f846c14e059626061c5664dfd822a00b26fcc21320be067a6fac9bd138217b26f8c5470dd537b636590e09bd30d044cd4d2d8aea0f7c69684d08cc3198434942efa1f20e4c1774de5a0ee1bea6f0c57903f9377633d8dc89b9f0bf46e783009baf3eb47b582611ef9374e028841e9ba341ac7f383789b9f01ec0494dcd83f640d402691509b9709e47b54dc98e321a426e3c3a1215d37161e583cd0829370e6dd80c3017e0b3a6dfccb321f536ee10990491b4701e408e4d9fa0860ea26ccc05107d9363e2ce83a30c3a084c82486cb00f247aa6c1c41f23e610526bfc075049d35e61ef84549aef14fc26b4d6d8b3a0e8c38b4cb98aee32e26b3c38520c935863ea83ac9abb1be40a486a709ad356633d868c9aa714fc9bf4d4f8b1608226a6c389041135261bf80f3059d34fe0bd82048f3719ec34542c18f360b0269dc77d0c0534d61c283ac9a63061c2c582069a5b158c22a4d27870a0eba354c6a9107d348e35386fc9a430a7c1654d1f8cea19e42f64d19809a4aaa689c6191b0534460f193b08eff01843bf4d0d84e64a9a684c0432461340e009916c8c7b15fc31e48538be6214a67ec49b2729025e0888096887f11f421f4cf98b224bb267ac26b2521327e13c8c9e99df010491b479587921e523e0c3c90f8112661e484988e5b0874396429d843a0a72656c5911959325e1c88c9699d7010c9294ce980de4ac22ffc0410bfd3396314927e99c307049ae4cdb86fe4af2279c26720d901b603684f29053078c4144cd786fa07e2211c609084502a630580a899a7) (q (ReplayFast.packedGroup 6 0xe2c2d48831106620ec43d90450faa4cfc37c83ad0d6e1a9c19c86eaa9e70e843885347820e413a85fd33d0d5e4d1a84cc355219d354e2bb8d5287bb09e41ee4e7184ce42fa681c1e31a05353e1c78d4e87770df41dd4ce582be39c2252c39521310c5618a84a486e70204672436586e600ec3268365059d02f603780bc8fc701bc3f1420183ba080291ac6192469474e03c91d2a5af0e4496b530f86fe4c3a7f9c0791fe550be0f3942ea1cb160c87285a6a9e33a4487854efa1e22cf2a76c01b002203f27f0cfe103e13fe68d390329dcf3b9c12f8ff8a9d7160c2c2857f175d53a630583eca9cf160c2c28a62a9cb41dc87854e387121e42a68d4d114e553868788a76a9bf20cc2d454afa95e16a2a6ec6310bd9536e8f98bf0a9b30e5c4084d9988a63662802d1f90a1d3bc62c190ee9dc3401477882671dc1535e2b1855509a95356a4f8884a9a71cec2d454d1861a2a02011c023002a03e276fc25b04e23b7a917c21f29a1489e70b8c7d1f5b09b46ec4f8b8716204213dc27b244d3de685282909d973b2c7c5826d1ef109ee917827b04fe38d2768c5830b51372e7d68dcb1da1534611182caa99f182433454a99466148c54853278c9a00ea77fc2b9056e3bfa735d0f114a933267358cc9191a3a54a548e92a00b099413f9004866f0e449938336a99b2dac2918abea997532c57e85211861532e291851d15fd53261c59260a98f2a045468309152d32fe1868cbea98b28ac2918a5c8f03160c3c054c38af21152a60d4c114a90a2e10f828aa98328fc9e28a5aa97f193434640e581ca00b2a5ec5d90bce19a2398c6090e611d2e2e8874aa9770e241d754b986be1c5aa5bc0fd02650a2e110828aa96b03f409b4d998c0e3662a59c339075952c60c39396a95f42d410353978b0a4e5c1034bb5950a0c2453c4a6594ca2ed2a51d04121f53e0616f82db1f01527e40485a8976b2a0ca4f94a31769498693086f88ad703a42b554ad8b0a0e24a55c5a9216a0822a54c0310ead529e1c28330a94b32cc1045303871a4c0aa51c30714d1299e2a9814694cb299453a830d14cd52862bf84f4a2cb006c8b252bf8cae4afa532c30906162992a4fc30714ed527657190f115f5526e2bb8cdaa9334f6ca4bd1a71a61525600e801102e50b861c981dd05c14f2e35893caa927390c9e25491815604d27aac38b07122ec23ccc2411ea90bae18382ea857f1e6415f548f859e014c98542eb852e0baaa46cccb26b245c422c54898a8242c40eb41b982a24f44a44825f03714f460a8918527a20c7aa44c39702f65222a1cc769208a07c437d80c92871522e3dc8330a9134b148c242e1a0821ed43df820505c20cbaa25d0730df547ee353944a9ea347ec7a85487a2e24ae40fa4fe386fa3f8aa27c38f289d33f62bb8cfca90b15dc0fd54838c1208f2a40ccc7047a182422a52eda63e0de2702d2ed1c09453e061914ea8ff0cf419d8bcaa8fb15dc269547b81da058c0fa47d787460c0c0cf4335870a1f5a176c24105da1eec19a464980261922a3cc1c504253d06009801102353cee02480b29e6f3cec7a082611e6d4c7e0a183178d420c5a958c38f263d44fe1c886bf256244fc981547786aa0752a3ac229179551ce0ed81dd164d51c630286b48e0f15e40b18706907b20f464b546f86764cf4a36d05510dd51ae0c393f4a8d3064c03881d49c3b166c70e4de186fe37829fbc17b27ed519e0ad8f34a7cb0dec1cc93e4a8cb09b47ff4cb58aee0dfc0768cb4a8c70e44958542782a2509aa30c59b230d06e61c8859102f606e4103545f84523d92a2ec15728914ed602982c88e0f03bc0fb464ba76a192a2a5c87b0a961c1a970d2e10df9516e35b86e4a8b31a9c37254578d8e1b349a2545585aa0cbaa29c2d90f7d44463169110a8a3055c9c654198ba25062a27c7770f72467aa26c2970ea13f7e1be8fde9a9319946a4519f867e467a2f1c5d10c1249c22eec5dd0bc5512e0a48322a8931dd43d68322a88f0cfc19150838a66420a9dbc3851a6a4edc198544584760b329efd3df20651f5e19d87d6a88708bc146544186aa0a42a1fc15102d63c729e7d3cf27b50466012801f023150f6011801d0239503e365940ea8770cfc19943b986f60ee2a1cc64d059950de1c687bea86b076c9ff5433a5c60e343b7533782a24f4c97143b9873a1c741dc5085a10a4db2351c6a309460c5a83ec397266d1a961c5907c894b1294352535b87224d6c19b5431a83e1c2a9dcc33b277150be379831506f11e7e820887b0f3d50b63578157264150ae19f831ea56316249585429a0661be40a493faa84f055c5b45425a7b641dc99e50cba1961baaa11c59b281d50861a48fe125c5507e43f8887283b4f846b0541b843e088414654198ba619fa9e7c15b279d505e11680f10599505608e8216a8270dec89d541182fe4fd2a07c52d230d50361cd940b86f60ef29f4d3e90f9950261968caca80f02c40e95361856a1efa1aed36106b94e261b19388a80b162c62754038a820742a00c295047e0bea1dcc35107714ffe3d7835ca7fb1c7438953fb8d4e411a9fcc64d0d154fde1c787b520820cbc102823f02020bea93fc721077d0bd693f876a81870bd406153f587221afc8a08c96a7e7053c0ac8738a343021c8d053f185924fae30493e6a26b1ac489a53e9a08238629f3c0490475) (ReplayFast.packedGroup 6 0x483c28b4e7da4ee378e0d1915d1bc535a66c58247848e117c10f8d689b474a3420f4d85848e36426b7c037243935a63078d911a1f1bd437983cd29b933ee71b8fc11d6e1714424884f213a1d348d28e2f1d2a1b3c6b54c7180d631c2123c06b048e31c262ecc390ce2303a367c5010d9d09363278003107d091e6d082590b8a317422f82472a5618bc12686f50de6183c1e5912b04b2185c423910f18fe1374427874d1a1e33ec8d78db29a1f11946d44cfb80c602340198cfb0122068c0cf813d1bc6103469b4cfb99f601b474f840d1d1933ee6b2840d1ac5317622f82472a5618bc37a86f30c1e0f2c895828304b238ec71f85c5108e443c8d784651c661034718424788be0a0c12c8cfb048e38ac6878e3c899300dc3c4424799f6185c12c84c9006e10bc6b78c5d048e06c46b44d6f84b2343a6b4c8631092211c84e910f1086441c63f8493097a10842c392409a1f183437986b50952218c83f8842899333ec72e8d0f034606dc0d881ab1c9a34bc6ad84c9218d343e12c92768d9f1bcc378862f0d9d33ee6c5825919f61abc4214cfb8be6470a22fcd7b00d6117c6384cdd8c9e0f5a22fc45f024254c2421c5f52359117e6d082591b02117c66e8d0f1085337601b8cae88bf368422f8cdd19f6343e03082591ad2368422f8d81109e1d34423910f231613cc17382d31cb233dc687832d1ab601e46a28e45225a13748d5808d006634ba6a2c6f50de254d2687ce590dea1bc4a968e6299f7368422f8d8119ba213c3a680372a153376a908259252532be2fa86f30c1a1ad425483db20fe4a4a22fcd811b42096422f8cae999318e48af950a995f01848c584f31a1e183c1e586f50ad20ddc2af8557043e332475f91111cee480ca84809119aa108c75a8d13108e443c896817f1ade01e46574cc980c2462c2798d0f2a561adc19686331ade01f46578cd524065422657c061084602fc75a90d91a2604f44278d410e9a00cc046445f9b4209642e28da104b235a403084f3199254ac3138cfb240633741969509108e443c896845f09ba36846b48caf1b0a329c6a29522995f35946a28cae9b0b096403c91ab011a00cc6c28d391a8b108c62b4cdd80c2542468a8cdd011a024401981a31a8a108c7e08d13108e443c89684dd02fe35cc03c90da99f754ac313862909e633ec73e832d1abe480c03c80612a1202346618033017e4acc6994cc984b201848c58da109e654ac17382d30c324644423884f0e9a542488f86290c4e332467d8e7d19860cb409380bf1b46357a664d52b04b2368430c84f300c2462c8c88847109e1d34a84911f0c4e18a48878d6900d61a0c22f840d09e63a7c6648d01065a049c05f92511ac9117e89684dd0c323da422f91af1ae6351468a80792355447e8878d0f19aa10342008127017e3a6473b911f1ed201e46b7519184b254ba7eec6f506ea0dbc37882fb1a0a19fc23386291cdd315e37186928437077c0f08c5704361cda757c13d0386067a6f1c1b7036234e26c2c031006632aa6b4c06b052133a630c920087ef3a4c84e91a4848f17d494d406b80d60fdc1238e6e87ef01ac12c953102420a146f78e17221e1bc40378ce9225a462c1698d8509ba46447544247850a0a2403583cd1c6a37bc1928d690dea15a41bb855f0aae087c123840907ee0c9c8888eae87ef1824346424787fe4d2a035d531221e048414482590dea1bc46c085c5109242741fb95390c32091c03586f30abe1bc42b28d571aca0c9c6b98de31abe144403786cf2316189c6b74de38dea15a41bb855f0aae087c1e6862d222254ac304860d1ab635ac6b895290812358a123c2471aae378c1938d729bc71bc42058d5f00de33a4896918b05a613748c88d6e848f186437a86f100d701ac192832d048e462c71d8e3f05a654b21fbc259050a1714424909d07ee184430c8fdd1bc50fdea988d810de61bc4a9b95391b0a0fdc316850d0d9d0fde88782590242462c12382d30de61bc41fb86cf0c4e36a21fbc6f50de213741fb953a9b0b0a246c25539850a35ea7eec285079a012437a86f30aae159410f952b0bda377c3068dfb0bfe349404f81bf027a13fc7ee5537aa6e0ffca9c553baa5a39daa9cc2851b2201bc6bd5537850a0a246c28d7aa6970a2420583cd0dea1bcc10f8629269617b26c2cd85064e36caa9ac6290cfd54ce0df915caa630964423952f8b8a3682a96c6270cfd54ae37a86f3043e0f2c30785ecaa5317e4258843307ad549e169867eaa4b3ad48e48e549bc7185c30c8de299cf35ec6c084f319cd548e6f58e1309e63402a90c5f50be63972a8fc26700de016a885c2b92215019e033826705b6016aa8ed1951ed1546e1be81f4aa3318ac147405b8c32016aa8bcec704f209b47b142e187120ea417087cca4e716441ca90f90ce21dec93955158712161487753fd873a4ff2a89c17b21f60cfc9435181806e0a0430b9181220954460748458aa1f0cec4c0550d94ca3e52a84c0312a11542e030950984ca02328e8d1d109f544b6312912c924f10e401e8926aa0f0e8c10955058a3a215aa6ad4d5267d540e2b784d0aa03052426b54ff86fa5212a7ec5630aaa1342a69c58329a54e362ba84d0a3bb15fc9c691dd0b4938761cd8e1ca9f705ec1c79396a9f30d4c39390cea34f40cc8d38206a9ef4b8c8d38790a7d34fa41d854f58b06))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc25b8e831d161b74747424d9d2a1d643f341cb839607240348c710a7a093427284e71d4a01ac3ac8ccc89cf01ac21a8bcd096e3aaa272c1c9049a44a44318de309c5093636e8eb122523ae4035875919bd0726035824d250615942ab81c90a7a1342271c06b1d6e1d6466c44ad807a12b20e4c24d00d20fbc20a84190392014c0358557257205bc0b88cdb2799072e03481ca885f34f43ac8caa849b01a46388d37049a01a41f7806b0476012420c424d80d6155c2b286090c1a34f46a184d908661abc5e641cb87de1052034c06b0de601a428d81cb0c1a4a0c26441cb9b42185c126806907de54840e5863b108e04848878f691ab6397428d85650aae1344035841b009213c4697842f063638aa217c37506de1ae4911812919cd072e034851b0aca155c2688da10c2e09341f7806b085e106c02481cb09c64714424884721ce427488785171ed200f468d8cab0256488a271c61709cd10be6d0824d00d210bc28d85650aae134430b84e3096212cc64e8d4309e244146b88847221e3da2271cda12a4201a428d85650aae134430b824d07de01ac4c4841b0092138c278823b0c121394273d0e71a85139630b83c5238a1aac424884721ce1cbc84e8cdd1a79138e3788bd90c2e146c1f7855f0aca14445ea84e509ce138c26f8d7118aa480442486ef213a0f5c21087c310fe4cfc3938bc6849b01a428d83ef049a106a264cf990d690b4664a827f1c35093603584c925060f046d0824d05a234ac13e8d28849b13241e0824d1b410b460348da10c2e0b42264c4c91b4113c6039804900d60d9c2ab81bf1e76440c09581fa899301a428d85650aae1344024806b06ea0dbc30b952109f239742788f691ae2132435c8dfb04ce388a264c4f9099113c63f2909d19de350c0e584c989e238f20e5c06b1b46072c30484c9257113e6a90861700d2547427c86d10e02376c13e8dd88e0309ac1338e028da31b446a882671aa91b46024806b091a488a2f7cddf04ce381a27cc0690c2e01ac03a84f90bde12c425a8d2f236617446d145ef809201ac380922489f301a4a9084f900ea0124035837506de17bc35c8d731ab612c4368870183461b5e24680b28da3139484387348d7301d4911812904aa35fa2f7c0690a36548437584f98c2e01a403591ef23f213e47b48d5704fa355227cc6172329093662d8e2a843706bc91240699b36104c126827b0bde093435c86a70dce36842f9806909f2086c72044f98bde104c651421b8c2e18ec423910f109242744278e6500c61d341e2808909f200dc62a86cf043517be20986b91b4217cc12680690dae317c7318e3f0bde32844318849108e213c84e910f0e9a13e22f7c5ef1c7d1ae603486b90da236b227cc617006e46b40448c7f07b2124c2c3842109f11b4603486d31b651ae674f8e9b0da23a822f7c27d1b0113c613e8e22849b01a46d986db07de3a4c30b8e4d1d2617d403585570aca123420d83c109a23a6c0e586b91a71072e02481c7279a05c2034c3ef00d2072c7498d010835072e0348621078a01ac37084130e0213c46488c9d0bea18d44248847213a443c2ff806d18d231ac6d181cb218e12a412644f180d21c04310806b09e2368c0e585ef1b4218d44248847213a443c8d6806d0952431c6a544f180d21c0427886e31d61005600a8011033d13c601b80630dc20ce431085f50c6a2124423884f213a443c3a691ad07b201b463f842109e213ac381926f108617fc62987fd0ec206ea421c1571a851c0e13f87030bfe388a381c27f1a511c063718e648d731f7c2ff424d8bea01ac2e88609250a093464e8eb71bf646b483f8d12849b17d434a86351092427442183db07ae093464a43d5a32a01b2034cd9b00d236820efc46b0ff901a642d8069082609ea034c5f50c4211ec1e2806b0de244144248847213a443c0348c590826320401b8c7f220e13c427584210ffa20c42d281df0d72390434386850b7238dc71d89970c8220fa0efc48917bd01a63109105108e11ec1e2806b0de201a44ce8481091214cc29e8bd317be2f745ec83d50842160427583f30b4a20c43fe81df03c2003a034cdb90c424414427874d064e01a4380841308f60f1403586870b72361488288490bea01ac3788c51192a1c0c36e8c9c9b0b18848828847221e212484e85f5078a018c8c08c7f108606c435c866d107e265c35791dc80d301a43428da880d301ac7608e010826219c6518069006e023242dce2b10b6399262dc27d1c0d216e7288e4d18b6188423d83c500d61bc434386850b7239547038e590be2216c13e8849108e443c2098c8518fe13c438186dd1cb91c0e3208695107e08744ce89970e063612680c0491c9a17d431085570aca0f042688e9b0c6a2124423909d221e17fc0368d392a663592034c06300d234042098c649b47014c11d4d85876e168a6a0cebb250635026b4ce651d42469476144c986ea0d9c2644c7180d615a42ab84570eb21152264c12b059d117e035837506ce08d411d8609059d091e6878dd88463136c6ef406b80d63612044c05f035649ba035c21f08be343c118860d010618c46b4824718e20a0c0358259011236846d18d5700be13242e24da38b8a213c3a68e2f1a9502260448da29bc741fc2ff40898aae159420384d11cfa00dc71a8eab1d26378c04485169cfb00dc73e8e3d1c66) (ReplayFast.packedGroup 6 0x1d643048d0f0bda18443148cd51c3e429c6fb4231879a1bd4379821f1caa396430486290bd90736003847b18e2087c0e68e550c1201b46878e070552377c13382dd22450736309800700d617d42058635109242748298231224207342719283085d08c603585690abe155c2b2824c839b184c00385f50c6a212484e905300ee01241e6847b18e201ac10f8517000207343ac86091a1e32ec8f68cb6839b0d9c2ab8cd1039a11a468541c981120f34003847b18e201ac37a83750de60dbc2ab8565043e3a947288c910eb218246668d0f0bda385c21a8def0c523aa417e82dd150a2ef420583f9015a098c7498c1715e238d428f81c909a23052044c0891b42362c03584db000e10cc2f8864d079a11ec638806b0dea1bcc2ab8565043e1a3431485ed0c1a08c46ec8dfb081637ac26895290962060c3ee8bcd0b921ecc34987270cb20c3461442318c3208c41338e230306102c7094183830654a2118c6190c5217c437a86f10c72212484e921d0002549c02d40898112001c0358c91193232142f88231242a212484e921d0002136c63c8c7d04ce016c1698d448463324430c861518f2328404190bc839b049405f9139016600b40ae903483074274424921481131934034c66b253a001e0348d95000e02241688e6e8113001c0348e6f000e022472880371b2a01ac0c184db1c6a385c7548def0c3e0b744308407036e3a4a0c1cd95000e060c70b80891d5239440e481cd1d5637bc030918b0f16101c1fb41839c2e09940e68dee8113001c6ca86851d61001e6ca800700d21bd437885f1046202247228e59081218a4642867f05a609ec0e68dde811308c46ca808903050f56039889e830701a46c8840919321a1465140898462365404480691cee1a1474040898462365400385f100d602240e483d51d76136c6fb86190306101c74c427b84da09ea1eac6f50de218a433f82d3039a0f5413f8fac87ab35ec13dc06100b502266ca8407010e08c46ca806b04f6117c30c8615099242742e2884f0e9a0f547198deb1d3e02248fc8d648993021c13d920c88bf021c13d800708be4274424919288bf021c13d83cd000e17c437a86f3043e18e4427874d07aa3a6431485ed0c1a1a146b443d5806e4694890845f0efe0f546d64231846236021eac06b043e183494183d488bf01ac7158e331c7a44849418d2a839301ac379860d25060722118cd95039610246ca81cb0c26001c2f8806b08be321413f8639108e048411882dd05cd117e6ca81cb0c26001c2f8806b124e117c63193b3193a1f7c03584c90a2e000440e84db18f113262038c8c88bf17c449386130c9a01ac13f91c91092427422f93b31b5a060c2038d9a88bf01ac1ba8367059e4b0466c85ff257232aa1eacd0f1a490dde822933c839701a46c8400780d201ac0e58e451ce6182400393e71911001e7378e0b04fe001c8e486831ced00be3ed950a800f17d40358759198600f4424884f213a1d543a6802f07b6024404682a90952068c003805f01a6357c0f58153272a34ca0e5c06b0dea1bcc10f83cd0396394475287590c12333468785ed1c2e00f46f786110c523aa416e823905a31024648423984ca0184924950a83970f3437a86f3043e072c31485ed0c121a1475c41cb843e072c11c8d0f0c12102416842399b02099c6bd41cb839608e2135c0891ad500be035935f00da00bc6584239843e395472c8e070c12343c6ef884500c2102464241cb879a01ac37a856906ee157c2ab821f039654948e487590c1233546879111007a37dc75f8caf10a63aea0e5c3cd00d61bd42b483770abe155c10f81cb1c361d643048cbb1a1e444401e8dd90d0e101c65786e48397212484e806b03963ad43ac8cd5007a101c74c91210a2e35020e5c8470242072c0e6c06b09b5072e0e586871be6102416e82e71929072e6bd82dd05ce102465141c98dc21322036c6f5299d01a603481c900da3a1c0e5806b0eb2383c13f8c8b0092117a0e5c0690d1a01b403481c903963a1c2fa861700d6383c13f827d04ce322c7188de723de18ac746928507aa358a036c23900d613940368759199a119c1358ca680db139411c81c900d20fbc035806d1c2e33342338d0510ce37bc13282631922073471a406d847213940e4826b08ce185c0358d0b09ce33c4315827f04fa319467991ef250a3454671921b00d909ae0e4806907de01ac43384f104d6376413f827d18f207346ed426b839201a41f7806b04da099c1358c7d1c0607360388125039a3cea278ccbb04ce32da272c1cb09e2139470b44f189e2072c11c81c900d201ac349846707de139468288671bde105413186e31c6913c60e582390d02139475844e79a0a33c41338cec8473072c035846504723ad43ac8cd51d52139630b8fee84731934034868c8397072c72841cd839a10520e5c0691c920724035846508ce396467b88670bdd07266c581cb039201040a4806918e201ac2ab85650472183426c84e50c2e139c7128e8a89cf487483f886289cb3a1c7558433096e2f3211cc1cb0bf619340e4804100d208e430b86392136212425984b7213a1a4c90e8e830dba3a2a11cc1cb0bf619340e4804100d231c41f7806b0dea0dd437983671d0e10cc4c383d908321f643ee80490f6608e415491b51d5244ac1678fdd248a37ba0e5c1c900d2072c74386172136)) (q (ReplayFast.packedGroup 6 0x51f23b0c1c702a2242a39ac3a327451cbe2bc937489f3123427c41c78a8e071a381c3a31b751c06830933c8dbb02b40eb46d1a0c640ca367c7690add1ae632b89c08d0f160423e93828cb3425c2d544e7872a4392218c8d7127605f448c426b9db2097c7c241c784d610c41e583d1038e354c0a9892c838f0f3413584310796106c27385d70bd2279c35a86af038e433a273c26b0b7a10c44f983cd07960f440a9892d1aa6279c99e887710121c6420a89f908f63b42218c4310b7a138c465443186a649fc21885fd0b06139c2d48833208a1be435394f88bfb054c4a444318bae17a41e883cb1aa61ad4a7c426b84d610c20e3c1c700d63eca218c43102a617f430f891e8c770ddc419426b8bfa18ec13583cb07a210c46a9861f132a263c2bf933d0c1b4254306463b8b7a10c44cd861f868e34d22fec5bd07960f443e790450bfa187c6a9933d1431187e2fe87d310121f3c822826b07a21be43538f1f0c1a15fc99e8a128c1b139c2d445fd8fa6202413581530b7a0f341e58943127615fc2d4847b082909ae135815307960f4430685fd129210c46a989a3143a0d042ff460d82a616f41e583d1128610c46a98de9143217fe69a83770f9d17f619d8583079a0f4469a87cd208221ec99f86b722e614540bb903109c622622f7c583267d172687185a28b7b1c9424485c08b730e6c94545b78732445a2dac5730b7916ce2fe910a8b630ae410c45af873e4e8a2d6c551206914e61bd91a289cb00ac00c83cb07a213940b844ed82f605fc4b644e589a215dc0b5426b8b3209aa271c3cd0796151c056841a896f14dc8b944af8b0a0e3ca5744ad873e4122245c4651f8911ae6f2903288bf53949e2442f88761bea0a9c15308d610bca128a18885f10bc245845f1b2636542d68fb0891712b41e683cb09161052256d425117e11ae2358539095911ae0a988cb087314f4143c3cd0796123420a426b879a0f441434153885e40dc0a9826b079620cc3b4904503e21bec064864d090211620a9c15308d620cc3b4904503e210e437d446b885e40da135c42f08d616a42be826a88d7054c1e58833096e13b44ff426b879a0f442d585a90a3615fc2c18a05050e283a0a9c5af085e09ac1e5815309da20cc81b848d1195054e0a984e288630f341e580b10835054e2d78481095211ac217826b03d6076c1e5857b02a616042d4883110661da4822903303e21be437d84af096a1ff421884e51c9a392c82d446b8b5e10bc0ed83cf079615442be81530b5220c44198769208a40cc0f886f90df60324326845d0b6212bc25a87fd086213941e683cb204640642358685204116c61e5857d085e15440a985a9106613b4271c5af091a22fa0a9c42f04d60f2c1e88153284a2864271939889db14f427644f9879a0f2c9f7426b89f209ac1e585b10b6e362c6c4905a8b5f10bc27cc3cb1f3d10be273842f09f2054e28d85330a86151c29e8a211216286424981528b5b16d42d7905a82a732940a9876b100e12ea27cc4e70a3613e4278856e89f3139c28d84f90adf20cc2af44f988f60f2c3b481f10192411437d864d08b2139c2d684e5994a151c47e442f89ce139423d942509f210bc2b78833208a1bec1e5876903e2032432684590b5b14f44ff456f8a36157a27cc4e708f614e427c89fe885f28645058575085d157e2c085a68aaf0e2c1d644f98ae210ba278c769208a460c0f844ed8ed241146ae903289cf11ec6e244e5886a10cc16844b78ed2411481984b70df112b61e583d10ade12b4271c4d309931a9c0a48e5a895b0f2c1e8950288bf16e46db85b90b5a16cc6dc905a885f0f3c1e593a908ae19341fbc0c905a33ab437d426b87963e9a126c0451ba5091e09592308473055c0a88b328463443c8fe41cd838a46fa0e5c37d25a902262cb85bc80db17ec256406b80d63c842588f2c80d712d42598fa280d3119c7864007800e01ac916402f88f652fa003c00708f6022404381cb005e18c404190a90a66107a017c06903960224003802f0be201b47038ddf00c209ec40e82d31a8a3962036c00700d202240178d6f213a21246898d7a805f394470b8def006e17ec219802f07b101a6044806d1caa3a9401b85f500d237cc70d81c984da1864664406980da087c37986f503960f340348eb50c5217b43068eb70112395401b8ea500d6219c0e48d0b00ba02343a4874d213a213c8d288531d2a3f0436d8cfa80d301a4036c1cd03960f34044800708f631c403586f3043e1d64304806d268a343c3148231086a333466a8cbb196e17d42764231843e072c3048d0f011239441188e071bbe018442241cd8396001c23d8c7100d60dd41b7821f039a395411886090cd6343c70381c905fa377c16e8bbc839b072c1e68089000e11ec63886f3043e00dc0e68ea50c1201b49a28d0f1c2e18443148def1d520b7411c41cd811200dc04381cb000e11ec20f85f5220e1f8484e874f109207240e691c7049907362fa81c9039a4a4c6f941cd8392072c044821f1a1e183475b88531f821b6c367826b1c6d07260e481cb0112087c70b8e1b04da182412341c983960f34044800708f631c4379821f04fe09947528def00da18c49a240898396001c035821f011207240e68c95190a1d64304824d18c6343c63e8613214e31e20e6c1cd04623694126c3cd000e01ac37a86f3043e) (q (ReplayFast.packedGroup 6 0x1a9c28d84e509ad00ae015851b0d0a11ec013866b0bca177c1e789f90cfe4b541be85fc879f160c2d48831106621ec82287050df21adca2c402b82a61a1423d80270cd600ac00c845507a205ac1e789f90b06168c418883310f6411438286f90d6e1a9c22bc53d0dc90f3e3428027079d0f4623d83d1112625221e8c47b07960f442bb877f09b214b4353918d274e4bcc37c44558d0a11ec013866b0bae00ac00c85e90d6a05c422a893513ce3f7c35c445582ae1abc7a143cf8bca177c0e5867e839b073421580270bca177c1e683cf0796237c2bc84812986115c340901f204e403c81686170bea11547b5875904b2420401b8eef050a19fc80182d32a3d237e01385fd039a2266335889387222042188c2b9062111562fa804304e642020e6c3cf079611ec0e684552986224c91c81531246154444c48d782024af244cc0271292160c23d866b0bca177c33f84f9123e235c49683990f6643941cb88991231235e1c5830d0e1640ec93444ad822612b244cc1132091224e0a988928f67146c6e241cd839a054c32680270cd6235c3d988d1289619ac9b1889891af252448c84e3a8964d8a0e6c1530d02193423d80270cd617942ef83cd00560f2c46b84e3129219fc2c18113073e1bec436841910f61c2c1c5892d041e16e40e648d78c9a1bec0a988930d023f7c013886d10f6234433585830e160e2c45841cd839a0efa462c0c90265138e1e783cb09c522a61bf80e703ea04dc16687970512368a42dc101019204c23f3d39f27891e4615d81f08d732874a6c896886eb001c1ba8367059513b61b4825489c715e435c44618aee4e6221cc113241510c6a71904327d906f61bf87e683370e7438e9366804f071c0de89310862226449880270042046c42d802b0336061c1e68f471e0211bc0838f4b0cf622a2218c1bd10b623120dec4e30e3200ac01088df09c6216c21c8581037a13b41e6802b0042066c0a9893b126a235c48c8431092607741c488f70f223d1c3ba84610f8513b6271885b09d9237e2ce87d72a0d216e38c885a89db1ecc0f187190de200ac01088fd20b6067c2bb88e92a0e16044b2896d12d2108424988df0a4213b46ba8fec91d3161447448fd8b3a15f43d981bd11d225944b688df08fa14842d288efa24e20ea474c1bd11fa11f44c494ad0b520404083883311de411433d8dc721e223a24c4c47d037a16a4418904110b123de29088f729c523f61c48a0511fa261e290817d272d0c061d083008fe71fcc2d14983a1d60eb24a7c581111b11f42d44853891a02b409a41bd911a12340de428787460c0a0dec8530e420e74181888d113e428c0de85df0bae008400c898306a2024c11d82870db618746eb894e930749fc429494f929e247c4718995071e53da4afd0a30032009ca0594b690a7214c4af83a30b3a084c38c888d0056008427187d690a737140ff885313da146c2c081bd0b4a25ce4188943a08234c2429c53710a524c638c802b0042009c2ce883707461f5ca0a490b82ae544a446c88d116122fe84b92e2911b1c842e1889f004200640598bb70e420e74181888d005614f445f83bf0db61b840b8819f0c3a055c35784ed1e3123de85a85a4913f0d4c93f484586fa468a0dec3cd079611ec42281bd11620e743908303118a10542a3853d111a22fc9478ebc837b21143d985df0bae00ac0108019037a24b444f81a302a20cfc27c816b0126260c11d83571e6d06f63d9847b079a0f2c1ce8721037a138c46b830321ee24ec20a864d0a7a3af449a41bd8e4211ec97c88f725c605443b58765079a0f2c20c8415010e146c19f81bc91ef1c843d985d7079a00ac00c83cb02d613e487b8dc90476238c20a86650cf614f447488ef120208a41839466913f23dc27188b0908b11ec405839d0e4211f445c884509f223f485189871262227c4d988cb868a08a499b489f873a1c8423d88b9214624c442288fd0b0250344b28861a5c6528c3b34845a146006401380ad281652d2405c47d13c11f9e07390688ec308a41868fd8897b4f6c40584bc84a7232c12989f3108a1f9c0e3890b0ec21d943e883ac8ec31d841e683cb091a10648d084148fcf1f9c1298de913e5216e18183a310a70f34015802107a2166436581990a3121161c3838b07122764513883712e5210e43986f8903b1abc79647e789f2232a3efc30905df0a5c08382ee8f670f3c1e58579090e1ae6074845684a7094c4a1837d0bca177c2eb802b003217a435c8df525fe232c073949b02e207d235cd1591336094c4a185e50bae00ac0108019004e0aa411e822911961fc450386690d723dc2129d15703d600ac00c825306a605aa129d15706721ecc4ec87610bbe00843ef831f06a2266c12982411e721f961398f3c8fbf455c3d989d90bae00643d8874306a208ec3ef838d052a50d23efc7df06f61d8496e82c88fbf455c3d983510fbd1f869ff831e8fbf175c00c823d138227642ef80211336094c3eec2290fb30c1c1208fcc8f671ecc513871d0bae006498383bf138208f41a981eb0ec200ac00c816b1e3608a41a8899a860319ec18047b38e4e0e6401083bf077a0ce41a9835106c6242c4cd8255037225cc08988ca8ec31d840e3890b0fb21eca3b0c76112851f6e2c781dd092634eca7147d9829214f43bf47b382ae28623c5c57901d207f23bfc3cb07a2) (ReplayFast.packedGroup 6 0x33760a88f1d05723c6a66cc11305f508e601d906b0472264610f8221221908e61be898b12f2246c00b8029043e458c4cc92ff02d6238411c81510a7a3c7478d8f2b1e4e0adca5e8521279215d49fd899093f7121c09b498b86a2506a40ec223044a0dec917932706f108e62ec85eb0d6a262c11c881c8213042491748f991f2055c4fd4cd59ee20c747df4c999e563cb43578c990cae26d212fd5171d8e3dfc12f8f6e99a305dc9fa4ccd9eee33267c2825b1f29330e19d8cb299770d54a0d4bb786aa2eda65cc91910dd32de1aa828b81560a2a659d43927a932c635f943a995f0e241c5897499570e2c653d33d20aa446a646c6af19192f762c5817d17b906e61a581b892430adc49048a58ea22292651c50f0a221adc0bb932899431664a074c9d867e0cec479492191ca054449042bd8cf60bf215dc2bd05763d9264cc6af13f532567b38f7b04b63e1a648c33b2561323619d93ce8e2f19ec38b4c8b93c2482a644c47d14b50bd617a9032990f32cc1034c798036004463c4c85870e0c24a494c819c221d9a63fc39f0226083a381c59d0e0519f6364867d29e531f6184886e98f3165c4f6810f042131c64a4933c8033042c00c4c6ba092491c4e34c69894606542894c658a42215a631d32d075d317e2c1873d8e7a4cf262dc5950e460e7438946d18da2155a62cc769208a50a262ac1492431134626a8c8709a1314e3388810923324643e64c5187165082438c59710e200641094bdd87122f669438206978f1da4822903320ae1be25dbc0ab03ad289e9a390f894430e2c3c044bd82b612f2161c2c3058a0de250ec0a7013a00b2026c0bf009a006250cc28124b5284e8248a0f86be07ea505c6450cd1281e32286290bd91a7634e84c10d69281609391508033006482549ff803238724fcc019291127ce00c93ca93db006474249e78032515a4f0c0191bf9276600c8dd089fb006427e49c7803232e22acc0190ab1270600c93449367006468f49a380324eba4cec0192161266e00c93c0932f0064859499580324ce24c7c0192155262600c933a92db00647f94637803244c22f6c0190bd900b600c802c84eb18640308275006a18dc19f808e8c6f17dc31b49698b321b2c38749658b0623424afc493217d252648c886c817304f40df8047017124ee3ea8935867634d2294c34320f9067e0238073027a067c29481709227001c6e048e9a89a1f3a458c617240d09c612d827118f110c61a4843090fb09cc71c40e58032036c07247b38032038443e460d8c1a1ecc5eb852117a91ece291851f17b5183656c8add0a3a2b6a230d4cb186630dc28f8b00879b300c2918aec87973b2c1e58ed504ca3dfa1e5c27f04ce3b221a6c347061a0ec20efc4a5207e43e20e3c46d1fd9054e1c58e89107500660e38018805748dc41840278b12124c2d1883110f62034384870509ea0d6c0ef4019869a054c015851b00320f3401383cb12910f36015851b0c1a11843d943cb879a0f2c45884148f6700ac01388e90032146c3d988b188f653d2306c6a70056146c01388b11226160c30686f89163006489b86f8805724d400cc019005622c249ac931004e244c2afc8ef0abd24c6637838b125b20ec3ea892786760eb2491c38b0b0643b248fc831123321ec252490198de43ac2ab48e99226148c50e48e3a43220ca434c113073e42ba394c67121c917961cf92c68bbf166c256402b80560d322ebc6bf0f0100ae2eb8833208a00ac37d864d091a1a322ebc5810b52169c23d87b285d311947d742618202098213bc39920f109867c082e880334bfc00c425381ce0b2200cc72700560064059c48d0d21006639385c30e4e00641df402182f612ba00cc021003202cc2ef872704c242ec3948253004e175c11d826b0672008400c80b311c6268ca0889950a662eda130d3070bca09842eb866900561dfa135c26b1eed098624088e884bb21a412e826f04e6096c800425d84c2097413b48fd8e4e1bb21ddc727077523de1ce871091d300ac393869091bf3eac2328fc691a31cf437d48b9857a0adc80645fb8bf6249a454c7270d1d202e3938fde8eff1c9c34547298e52122401586908d733dac76f8ee68bfb41cc87845e98926055c85f45bd84e2096c1398ee284c33fdc13090088b5715142de402b80560d368b18252805700ac44c834c89f31c9c0e544e5815651020e6c3530f2d00ae0e6802b09ca13e43d985df0bca009c33f8113073e0d3433585ab10160e2c87245ab8e4e257a27cc34d0056073433587b309f20e5c87244f988fa2592272c1cd08fa22e226cc17103f911566cf94e287a305448d3434d804e23441e5802b079a0f4420a851b004e0d344fc8681039a283c2f285df0bae19fc1cc847d0b024e0c4e388a90bf90d36015802707a21a041a683cd0796105428d84d90b5620cc3b488d109f2268c18689c709ca032422a44e58bae0064a2244d9804e073423e8a0e869b009c46884f9079a0f2c4d184150832146c0568913069a0ec43e988090abd0f4601381cd141e11f41e8445581ce07c44a443d180563ec21e7c5830e0900ae0e3847b004e19ac01583cf08f6009c3358f8b0bfa0d2469a87cf0fa6411440486f9267a16ac3538a1d0a3611821e7cf8b122500ae23d80270cd600ac4898583079e0e4438543cf879621fc442904510124cf437c85a31202)))) (q (q (ReplayFast.packedGroup 6 0x94145922f059a0dfc064887d139624a40f894250ee2278c43c86f90d4e1ae407b857512dd1ae61c6821f059a0324917837f125207c43b8887901d6458c4f786f90d4e1db43f7942513c650e4419887f111e22542a08221043e1234056868d0d261ae4770866b0e32168438589f4912b27748b189ef002e00a4479816b18ca27a429684d707a620aa447c221043e26a44c0487d803e087c661428b82122284145888f06be0e0c111821f05920324326887d0446087c12982d1003d223e111821f111e094c661801e911f229c2f5837f070e007c0ed864d0442087c37d93bd10da21dc3a1903306321efc16a82d91fae1a047ea487d914e0c2c44d86fb283621e42f0c3391ac10a2e45085e1051517ae326803b20d608846bd8db905ba1a0449b45e181921934168892901ce22b2145c64d1142088c10f82c906fe24a437d88770e864b8c47988ad196e26444c04109914204242f0828b11591786450822104ee340446d83748517087c111825313aa24a44ad8221043e50e443f877519c6098e15e89f482132284131828b0bc207ac44780170446087c01285eb06be04222f5c5e103d6223c169822104460bf42f5821f057a199416680c91fc20e2c46645eb843e4ec416686811f7a3ddc43e8efa8bc317842ec8221044617ac112801f03c60dfc917889505fa276446dc6811b71225600f837f245e19341cf889522ce236a447c223043e094c00f828b043e2754a1c87cf075a0af4657428b874e3272131c8a10442087c131894513aa248415e8caf134a0ce4145894b133e223ca0f8ce2934b087c4a8c9a50759248610f822304a624824a2c2631976226a44ad32d27d9098e1108223043e251415e88cd0716254444a839f05fa19ac2c6870b110e1f5413183ac928b087c111825313aa251448a82bd195e50e43e78cf0928b087c1118253057a254410f8341128a4fb44d2d4390f9d094e1bf825292a3088410f88d706720972450c221033226b46898979061622844d289d5057a25444e1834111af32649f642fb8442088c17e82fb0cd6235a689c19901ea26b216fce1905be4d8a687cf0b05ba3c12137c929002e00a4a1f88f284c709bc1318f62903b20740cc4d0b871238b46984d098d6e3242682c33b06450af61108223057934061cc881c99f70e2c7784cf782a20bd215ec3a1057933ce35686ab0b9d33c61a083ac99ab1da44198c6499371c6430e4937844608946d38da906f1223ea1c87748563076c3e687cf0f7e1da415881f08e3f165438f401f9242234c4479163127e007c4a2858307161f5e1a1911d277a1f34326887b0e16123474b401f927e234c00f80290e32326c48a83a30c3a1f5c1818937068605fc2908f5b0db63d8264dc9bd11a532663e6904110f6338a4dec389136b0d0c4de49219976264448d48f9843e4432444c33b063b359c37c40f59976096400b8029043e009445a88e5283603d40b5892111f21b6418e88891e5a3ca478d8f2f1dea180464d9256911322240a8888e924300a400b816b043e3ddc7ca8f3112423bea18ec31d1f2123e636f941a863b22d4014801702d63c7410f831d1ec922ee3b492e2916b33c445d857711ca506c19c88a1070a4ef4326865712de22d2472c221043e26a245dccf128360ce4014801702e222ec39794bd002e00a40b8821f1932335447c865711ca50b44da48bb911222ec653c385194d33c6a0d85d90bd61ad42548017043e009436f8cf319ee03e46784cf7895209641ef8221043e3ddc7c28fbd246a3e9a679c221043e0a3c679812b01d252f43494cf38bb217ac35a84a9043e33c68ba84cf1eee3bec7de8f951f4e0adc6844ced8b0a43ea673d25d0759338e70c92eb26c5337e2c283ad1fc21f343e980c92082202410485a90202285623d813093ab0884111839f19b126f60bd858f190d26662c1870a92eb1b6c30e496f84be14f41ef94fc91d74e6c22d42398a46169a0ccc98b033208e41cc839d07360e0c47589c312a226944bc81dd0b22090437c896f10da243e43d87bf05b21c2a475c98b04720e641ce890f13b623ac4cf490f9316066411c8399121e25f4114833d20f61be2487c8eb121d25be11087271ffd243e4c582390736252c0ee896f047123ae110821f0fb91b5e338810721850ed611483071fd1066636b823907320e741c1872712ea07742c281991386276c14b87510eea4be487d890e833325d43938239076a4be41cc839b003e00a40cc88eb02f63d3a1dac6d712ea1614393823907360e0c00f8029076a1c249b192f9033208844cc8fff065a3d624ccc1dd0442087c16e82d91fae3d5c3e4817b10f2239415c86fa876b25d439388850ef621fc0ee8239070651341da49758e4e1b5c11c8399073a0e6c1c18221043e25444ba89570b060a5c4cc886d0df619c4385887f289a375415c8e26933321ec3df870b1c4e0b746ff496f8706241ea2688e190fe129236bd16304720e641cd8383137a25bc4ea86af142a1c9c14b81dd0f7e1d9ca2687b70dae24fc66b890702f60cfc19782410b86266236bd2e325f2241a1dad18525f2239212fc4811af108e611c836725e908e611c825f22ae4bd41da88e10c9a0d443498017003e1b5a470d15725ea0ed497c425f84721c9c97a83bf06fa0d4497c825f11c225e212fc221043e097a470c029002e05ac10f891b11c2) (q (ReplayFast.packedGroup 6 0x1747c180bd193e3ea2031c033081a112c2248fb51df23f040318f7504f20cac0d181ad011e3d32031c447089610341f083df00ba3e0c043803300aa00c4118801d00fe075442e816c80bb00cc30c826d00ba018c3a487472192443c03c83df02421034200844b08923ed47d48ef91f823da41158f4d11b63dd2090c07907be018c3a3812105ce0b4c043803300aa06ac7ba8cc71f2640e499284f302e652548f48f0c8357018c3a6884f04da4a8203cc0630e9a213c1368033015233a47e4406380c601e2047c13d00aa0f7c225844710ba440a031c26d0066183c7c989371df2018c1ef8d1903460242031c21f0066108c7e085f11f26019c786826d24f2131c7da89ef24ed01767c98f9b0502021c019805d1df2018c7c182910c3209d449b8f750e9a4a0c12b4063817a3ea40318d0d1eea00c403f8f4d0356023a02ec0330366017405ec083017906ce0438f9b1f060a4413a8f75043e4a0c7e485f3064a019c7a6804d1e1901767d48f9b05020174018807f1e9a06ac17483731f6901767d48f9b03663f1414080870526219c786846705d23ebc2068fb480633e4c13f80bd1f52018c30b82210066183c1188f9b00ba3be40188757011a3f043a6884f24023f240548665190501767d48617010e01747a681ab06e63ed420e844b043612a493c437384fe185c01989e319263f0202ec27f0066015409e802d05d23ed426381c300ba49e2174cfa90c2e021c019851b036e1074048844b0e9a02a412bc84f24023f220d9c27f03663ed40db89b121bd08c61418da28367103417440bd9f2602f42018fb50c6209fc93b8221006601540db81ad1f363d3409e8ce1005a095c85d89e1275502f605e81b184fe3e4a05ec4031f6a18c401980bd1f3649dc0d68f4d19c20dcc12b92a9209102f62018fb5036e49da03cc06f1ee901766819102807f183c6d140339f263eec02e8f0d007e3dd401980791f5202f426e840f1f5e06cc0d88f8310ce122a0d8c267036107261e08f9a836709641428f8303633f3c89640bd80f23ea4019803f1eea183c02b805d1e1a3eec11d825905120a147cd8f83064a17147a68847015e0a1405891d31f0501e620280339dae01e47c180611f7609fc797803324e901e601f8f7500ba3c347dd8f2f00f23f1443382831f3606c404740799f7609fc9018fbb04fe00fc7ba8f2f00f23ebc200840d1f523ed403191d480f309fc23280911f5206c49318f9a807f01747868fbb1e5e00fc01a85f704e63e0c03c8ed703923f0430380bd1092432463084cb1df20aa40288453140a282c7d781b31f8902f601a8f831f7609cc05e41c9806a3e0c7dd8273007e16cc8648849017b481c30992a91f8901e67dd827300f24324424840511623ea203cc27318c2132c2d98ef905523f04229917e80bb02f403c8f751f7609cc797803f00ba499468681c90e921d3477c8fc12192213c303845309960aa4505926b1f8907267dd80791eea09cc797803f0b661e143a69264834b004485d40799e5e01e401980bc80f301e405eced7080a3ea4233840f1f5d01e67dd8f2f011e06c40d28f9b1e9a01e47c184f30f1e1d34a8540798506498c03f80931f5218ac03c408f84fe49da03cc46f1f8901be7c98035806a3b5c0378fa900f210147d24079811e01e47d7408f811e3c3401a8ed704b63a8c7dd92331df1023e7388fba80f300d476b806f08123ea201ac0351f7617dc0e4406f9f7617dc0378ed7006a0722037cfbb0c4a27d47d789db1f763be42fb862500de096c6d78bcf1dae00d46348121105e0b9c78682d3024e02fc08e80791e9a08c405e808e98d317dc8cd4bcf8bee096c9028a0f824249142798f0c93eb189412d84671e1a3eec2fb916b13b6211c9228ef88367184c110846524be18e47d4805f109e3d343a6804d01223cbc0d991d909fe3ed2431c61710c6439c4238f2f221e0f547b48f4c93df06cc0d68f2f009a3d324f4c211041e154450749e3898e36624edc27319510d9699e8b2283cf079c4ca836493b3335497149c38716160ca1849a9859a2696916845893230e2488d496f8d4e21b437c495792de2f4c4ab8ad723e62f3c4c18e69166215044c8833b27d9264624d87cd0f9e33042a88c5893071a9c74886f892df0e242c2896f0676321a4b7c177030e32845e7495b92b64fb40d781b51ff240c24adc7cd0f9e41043b49031035240ca4abc389130e2f3c2c2911b0692321c3e687d302ee410443d8809194208242d48bd308d24d8a45cc8b91df92516243951084bf15d412f42c3800e0b0a49fc33d2a1d24de030950892430cfca0843d5808e0f5248ac59b18d11c5e1d0871691b7070486348d3800e36f2466c00718e902f612d80bc914f491c6fc454b871a152a450c33b276d22562c492d6911f0cfc9e8487d871e467a27ec71909f91db60b28de08d731f3488d45eb873a1c741814019a32e0064905428b9ca64e12130c29f1a9108964c185a682333844418410981d6433207bc8a1021203dc1bd922f0446087c164828b01ce193401d8225044204644ed86fb10da410443d87271f0a3f7c4ab940926fd046611085eb0736046435c868104c2343a35ccf8505b63c3a112c223044a1bc41ce83788517088c10f837b05920324917864d05a21bec436904125fe1c9c8b188d3281a24fc676891481ef04244508017043e) (ReplayFast.packedGroup 6 0x1a40368017004a007a034c06d131622b2031c39520a100964c580251159007e65d83850446087c45a837f05961934631401780da088410f801703320aa407b8d811f2a20741d9828c802f007c00b806d00de087c01283af0f9e50e407a402581ee0aa407a401780ea01b4456801700c6009200bc21f090e04244d68017019200a60578136802f24a416888f31252005c014821f02d63372031c2a901ee09ba012c5e70bb2005c01289ad01fa018c33480691ded01d665d806c80df01bc1c2819900e901be036838500de01d61c6839104c6272a037c383282501b644d807b130201b4111821f13aa25f41c380751236094c4bc806f052e0ebc6be808e80eb01ec4c0806d13aa25f41c3807b130201b410f807512f201bc03c407b833201b41cd881d055203dc6c0406d9296088c10f807b13020664036837b01920b2c32682d11236039c44d407b83ba087c1c4807512f201ec48d808d1eca318c1d782b3011f1d443e7408d8612226c4be82bd133e0bec1af856b29e2261203dc38900ea25e41d3822100f60c244be82bd133e24fc46b407b8712087c03ccf6505620eba03ac21f055203dc63183af0c9a1f3c917943906fe246a037c97913020c2444d89d512f901b6111821f23720662034c65713b9019e1a38cbe803f007c4944063935a24a406889dc80c319ac98c405fa5e64cf202ec2411e21016e2cb84850405010e4f980348083126c29684db0a2100de665805309ad00d62bb8997208d00ce26d900480631a44322869280470a44024828c800704e4032800e80033e4c0018f8300c6000476b80311f4a00dc011884f0e9a4994786807b006a106420f8631006500d60018f8300c6000476b80311f4a00dc011884f0e9a4994786807b1f76212484e9107085643241108db11b6600d403685b11df23dd405f81272266013c08e839f13c244e407c82f306fe0de40a1813f007f16b4109403580c6000476b80311f4a008c427874d109242747e080351f52101c7da91a51f9218140118849213a00c47d28fbb0bea33bc797806300023b5c01b884f0e9a499478690c900063e0c1108091143227bc7cd8ef9046233fc7ba4035806e4f62019c08d00be42a427f8f4c8047018c2e28fba8007000476b806100623e9401b80630f123eec031805c8003018c7dd80311f4a3e4c0018f83006a3dd40008faf08123ea401191c519ea07247e4402380023ebc2048fa91f76000c7c186191f26018c0188fa5108e0104507803d1df100060008fc11f26000c7c180351eea3eec30c806300623e947f8803280033eec0018f830c323e4c03180311f4a17d431c80671092211c786909d00e201b477c9245024a02fc7d484091f5e4874000845100b5000e7c980631f7600c47d280750006184430b8fa908123ebc0118fc108660c447ba82850125008e7dd80030c2e3ea42048faf08163ed43098fc500c600c47d286450b8a212484e90c920a63be40118f75008633ac10c851708560aa47e486050cd1008e14287588007000c03180311f4a3eec2fa8639210210ac0208faf08663fc47e08ef90046102c7d484671e1a484c8bf82c71ee9008e0188fa500c63eec00185f50c7201047d78ff11df242042168849213a0f6c864842b00ea3e4c7da8415095633bc3188f2f007e3dd410c80b924260aac7a68f0d1082008c05680b10402294a011c219055201148ff8023015e136a020c0311f4a3eec2fa8849213a0f6c2548847221e104c2048fb51f5233bc7b48f2f1e9a06fc05c813d0f0e3dd2001c0631f7600c47d2803d00863be47ba82850eb23f0400184331f5e104c204812b1f6a218c7d4400380c600c47d28fbb0bea00f477c80431eea0a143ac8fc10c72212484e80411e5e4a0c7e4800307860f5c25886a91f6a190420584131f8a3ea47d7886700d1018e03780631dad01be0d88fba80c73eec03780631f8209649f5406384b23eec0188fa51f2609fc133827304fa3b5c7c18f751f36018c77c80d50bf63c344338fc480c70f047e480751f7600c47d291f11f8a184c03c8fa90812102c0318fae80f33eec30980311f4a11947d78413048e3ed40d181c5096248947a6406f9eea09cc7c9406383063ed202ec03125223e9201fc0311f4a0f6421984351f8200ce2118ef880633eec02e8fa9007e3dd401887e9109e17dc30b86348063018c01f8f7500623b5c2078faf08223ed402e8fa90c2e00cc7b484671e9a3c341ea812500f1018e01f8f7500623b5c2078faf08223ed402e8fa90c2e00cc0318847221e3da42338f4d1e1a01bc7c18221009a01e67c989db1df1018e12c803f1eea17dc02e916b1f5100fe0188ed7006600fc7e484cf0152320c9419039016205ba01fc05d1f52185c0188ed708223ed401f8f4d1ed21fa442791e6807f00c476b840f1f5e01747d48073007e3e0c14280930c56122a01fc0311dae00cc09e81bf00c63f242f9807300ba3ea43f18259007d018e267878680bb00c42028ed680633eec019805d1f0602f47d4861700c602a47e48079081a3ed40188f7504f20f748e281b7035a211c7cd8f4d221e01fc63391aa806300cc0318079081a3ed402e8f83017a3ea430b860f006208c493c807f1f3612a410d8f4c80f3018c02e8f83017a021c019841d00f2131c93c8f7480c701747c180bd1f52018c7d780791eea00c403d806880f3))) (q (ReplayFast.packedGroup 6 0x15168b18a2507920f1c0ee85850a1b153c3be90fa8973286c3578a1b07860f2425c88071085140633b896883df458c4a081ef0b0605f449c83c9078e140427b85ed122d13de448892b22c625042c183c5078e166c1cd90490bbe040427b89248a03458c4a081ef0b0617c448b817d12720f241e38a211fda1764280834311a914060c883291a8d13de33884a50ff211e20f7d1631282251c0f78917081b16142f841efa2c625042c085a702fa24e41d193a311aa07bc477892a85f70f141e3858108e507be0be8939078a4664390861d0a021434814417d878a05f40f7892b081a245c30b8947233205dc17d859d27fa1c741ff8e7e881b07740c382fb82fa458c4a0857f081907be0be916309ee25020bec17d05f607bc2a286050afe22dc23e83c3078e168c9c1883311461fb41bf936f087913de2bf83c9078a169c2ec8831101a528419484f68c330f0c1e384070df5185e2c483c9078a1afc40a8c968a8b05948b1840b07860f241e283c70afe15147f6440b8892285a0f7c2fb02fa07bc85b81f9270a0d841af80e101ae10d4064916307860f241e3840b141225c44df81dd0b16195c3fe87eb0881102e2bf85f1081510d667286130356083a0f7c17d05f607bc21a45fb878620ac50644358bf605740b184490869184630989e8886b458c50b89670c26482c21a8a1a8bf7458c1e483c50892285c4b389fd0afe102c0fa806d06fe05dc4db84f7212643c2205c0c901c2035c07385a5035631fc8cc840b141a10d635f843488170f0c20589a7138a20ac3e584a488170f0c1e3840a8b4b0f0c1e389530816258a28bc1ab0a2d07be2c581ee89e7458c2fd42fb82fa458c2bc85a512aa03a4397870702ba16b427989710b0e285c0ee82fa89e7052427986108b5b07ec1af8613041e284c0c785ad0355184e087810b005918461e490bf12cd16960be86050afe184430981dd078e0f243e188330b4a11ec15546138c2618422fbc1650bed184e0b288970bef07e438385f68c23112445e41ef87920f140f744f383ba15fc2794605a2c623222fdc2fb142d17de9c2836101be33940d5802d06be15042fad08b041d17ce1cf8183041d0bee1e183c9078e1abc17d443387860f241e3843282fb05f48b189090afe0f241e285f30d6e528439f883522c6169c48445f3a2c624241e283c90be65284407857f07860f1c3e18e7b1cbe100c74e45f389ba1afc48885f502ee06741d185f28beb458c484857f07920f142fb84f7030e17d22fbc3c9078e203c3e181dd0beb466446e45f3a2c624242bf83c9078a0f1c27b840d102607743a088dd0b3a35b4824866b020211e22f8c3c9078e17b60ee8fec8bcf1fcc238417d82fe05f221ac57f07920f14a5084350e7e0d6c9bb45d987920f1c112835b1fd905f60be857f07860f142a2840c8b7f195c22045b38b3a156227ac571241505f68b18921144a13d44b881dd0b1605f420645b1817a45d21e0c58907221afc0bf83c1067e1ef22d6c55d04f115c6087846e8ac74194878455986fa0e6c100454987860f142a2cd971b1a100c6c34517873601a48c644ff82921cba27ac71901fe19ac30e86b707920f141e3858709ea204c3a08e7508f113f61ff8faa89f71b6c9aa44f3830e103221ac3c9078a10d2044c7250111133e3e184cb8eea34c2263c17b076512c69b184ab88d238621ebc3d70ffd123e908903289170f0c1e3843b21e112162b99372881b0f241e2840c88df042c05e872e88cb03d401683eb09a507be0c38d3103de13da228c3b3089713a4656440f87920f1c207444987860f2499e86af2229111e2c787fc886b0ac494043d98e4a0f62219d241097510b69bd93ec88270f241e3858925b6325a1fbc34923b64b8a142c3df050a1a9c69694fd0c9a0fdc87e441181924f8a207c4a50b1a4b6a206c2b1101e13da205d0f10cae101e43a87ef08810f6e35386fb0c9a34b202dc57100b50f662cb85730b7d0f5e3a0847087830f241e286bf09f50ece0ee83c9078e153c3be8206865707741e483c70f860caa1b9c0ad039d0d6649792a712650cae1c4887f0eea1f3c656820706524fb2192c0ad03a50c4635392aa85f74b6440042e98b364c12173c22f05250b7e1c5829711490af6820887b05bd0ac61e383c90f850aae1ef853f0aea05946a9863f093e037c10f841e850b15d472d86f9029221dc8f0863e8503120420f427d8a464cf485f88770a92202411c42798392485c06342759dfe22e2139c15d039109be1ac82b5055e098e72181f084bf3294291865884af00b40b5817101ba5212123c37f03f508c608982fe84571c7447b42238d7e2882044c5450111010e0929230802f005c0214035802e00d20f3c01703cd006600b8018809b005c0264221802e31e210fc0171439086e00b8a068433005c4384203802e322a100c01718d5072600b87b281cb005c07241b7802e27fa0d9c01713f106c600b89f28357005c4f64199802e279a0c1c01713c105b600b84fc8287005c4e3413d802e1562090c017138103e600b89b281ef005c4d140f5802e267206ac017133502f600b89968173005c4ca408f802e263a046c01712d901ee00b85ec805b005c016407980ae48fa03ac64d1d2d01be12f8563259d01b60fa81f706be01a62a88212804b1f94799401f891e04d200bc22111f2005c472806c802f) (q (ReplayFast.packedGroup 6 0x87c1a9937d00590036006819b1446147450d400b99ae002c13d89de8017059428d83c9078e002c0ee858507120ecc3fe81770f9a52cc0e8400b8b020594254851b00160f7c2a4400b87860f241e38d8709ae1ff44b7400582fa160c00580050a3a04740f784510a92001408e81ef0a3a146c23e92ff29ea102a2d2c48d026d10d685b81f9270a228c21a89528a9327f44b188b7098f07e49c2843586c20d7c07080d70869102e4f289df216e11bc4d741ef8a4223ec290851b03de23d4155c47d29e907be3938db508250476002851d0a420f0c08e81ef0b4a152447f88f507be1c9c7d341ef800a148428e811d098e0f0c0f78d8707be22f20f7c58307920f1c3fe87cd03de102c13dc481055504762c1800508a2148408e827a88a30f241e381dd25b611422d2d08f239e27940b288f48a93037c07785790a3606ac2a4800d231a0d4c0ae821f03a915260fc816506be3c1c96744c78ad60d7c074808b11fe15c4241938f21f9022e39780e90af2022a13dc27b270a2372255c1490d5e12fa045c70702ba16b2004c3c3078e10ba002c00513d6230c2c183c5078e1fc4501847d111a20c4419887b10aa4114252847308e243c44e981010cd645244dc40058b060f0c1c588c3000a148c508949b001226e46c3834907be4ef432b8a02800b240c4618583015a0014004c38b07920f1c3fe87c310da21fc37d870b091a01d2002c009000a172c2e38c6d011636743a6919c88a30e5c228440b9186147445e427b92d614744b3400d93d614744f2400b8016160c1e483c7001a07e485b93851cd20d7c06486a727461be443687fd03ba169408ec0e9112d0036005858302fa146c006827b03224e8c9d2806d06be0e0c1cf840b00fa047405f81fb0aa645cc245c6b70e120ddc43f440b8b060f241e283c70a2a1adc384887f1b1a1f0a195c0bf039e422c022802c84f7146c195837d0b0609ec1e483c710f61ff40ee840a86570f0c1e2832b065b36346c3840503110cae2c183c9078e0c463fe827b90da4cf20c4c3c307920d6c0ee895d267a1abc43688730f6a1ebc40384bf0292075c0e7833906aa05dc3808321129a096c197406d80da4e940b1815d0c25003600581a309ba05f428d8527102e207c3af884f034613742c1800d0012172c2e3827b13ca0cac4b38189032218d47a4427b8b060f241e38cc506a6259c0ee839707661f0c0bb887f03aa143438480b107320cb41948d7f1ef5002e2c1817d0a36002c291831104f6259c1cb84c684f7148c13d880b13c909ee1c8858307860f242e383c5078e0d0c88e87cd10f61ed43fe8d8d1b0e10146ce8c6d094a09ec0d6832e8623160c1e483c7062207741cb87fd0f8620c443f877506cf0f5c2d4431187220d9c2f6857706ce4234064837d0786102c43f87ed208a20ac37c831112c5102e25289590e4e4b521b3c49b0aee160c1b387cd0f9e1f4c43d904510121c2437c86b70d4e13540b4840b255622344b1440b8936166ca30836f1a2203da1b3c40b0183166c24d857703c6122c823903509a607dc359835f06ce0f9c34e8213018203da245c59b093605840b4836f1a2203dc01683fb05d10dbe2cd849b0aee078c1089049142603dc1b791cc8817446c4ae43d789561c2a005c3d711f6102c00588e708df195c245400b88160f5c47d888b0b060f0c00580050792172c1e283c705520dfca4d80e703ea23fc0a4846f0fd6200c21e84bf01a61d54424848d23ce04dc80e8405204911be1e483c710f61ff40ee88dd0bbe1294476440b87ae11f447d43d7911640e42b587f111ce0d7c47a838b07ae23742cd85df248e4124476846f06760c2438088fe87af0e2c2c183c9078e07743fe87cd10da49a437d82af0f8d05f61eb840b02f913ce1bf930080db06449d193a500da0da41af810f206a299c0e444b98b36184c10884b9142510ce47785a68817160c1e483c70a923fb20f7c38b2236222a0bec3d703de05f4205442da2c6032407386590c31102e8b18a1f081610b421989710b224bfc27989088a1b1c9c85144f383ba12ee1e483c70a1910ce19c83ba885b458c50f840b067627c2205d163086627c420589710b2207741e483c7085910ce8b1840b12e216440ee84331212335c2794433a2c6102c4b884bb142e055c21945bf8ffa26fc3f585be897744f48b1840b12e216440a49512886716440ee84328817458c2cd840b029218fc4f88cc5073615644848213142e05dc25d8763037518fe1c5840b0292166c8b183ad0f9a1f3c3e8887b100a1d9425d8a1702ca24240dd81770a5a3acc8c344bb87860f2425d440ba2c618fc20546598cae26fa31fc59b22c618fc2ac89f08c7f15dc82386a70639179e02682128973035c07b4447888e21b21ebc1ef02fa12e48b183d7143e13d44b881dd0b32458c1e283c70e324de44b489d70cd6163c083844985621fd423c43d787920f141e3840d0892179c4b587192332187407f83ff0cd6160423e8e7f07ad179e1e283c70e3225a4335858108fa179a224c40d089213d444b89630c720d7c2b546398e320c0a27ac6cb19351126501896b118613d42248a108c4b16047f64617878a0f1c2c084708be31b2c2cc87170e3218744ac45d986761516878830928d912e60be8a2303de12e48b18a250a8a27dc19d85810bb1151666b89110a8a25dc2f6c59b0ab1) (ReplayFast.packedGroup 6 0x3b406e81b713e20c8c48481ab00d208441b4814706550c8e8b18005014e329c50b41b7a2c600144a080dd01da05f40db8517143e147c48442e987860f1c174431d800a458c4a083c3078e40d41bf89bf05d31abc32b840726a1029e8b18005128215dc05388c903ee1cbc2168a0884071c1c06f8019035617d20f9c37f01ce07f20a1c48327c5029e0029163128205f41e281651212029c0a18203144a482c4b881dd0b1e23240649163000a25041e183c9078e03a407385bf1411050e0f9804d028601f40388f47035a3b3a101d163000a080c4b881dd12820594484852913e21c9c20781cb13ad080e8b180051282029c0b2890902fa146c18e81ef83e605a41b7804d028601f417440a7a2c600144a08577014e42344f840a7a2c600144a0816902c2029c1c58389070e28944b8820313ad029e8b18005128205a40b0857703de25c40538a1f09722322053d163000a029c504894102ca24241a4817d0a360f0c1e283df065a53f42128427036202f419183fd202e3d7436a84e920350cb624090fc8647458c002894102fa146c05e808100e6106a18ec3c1143d0bee2cd80f7042d07be8b18005128205944da8908814f458c00289410aee029c32b8247137d029e8b18005128205944848079a65a446a004c3c11449001600280a708fa24bc0048891015a05f428d828107be24cc03c84b5062101e600280a708fa24bc0048891015a05f428d847b083a4bfc49581ef127201e44a382fb2882429437c8e910b5e245a17dc91d06820c720f7c00502fa146c28e893301530f7c1404079800a029c0048891015a11f4497847b02fa146c14087190d9610742b086e50dda42941aa807904d62472053c5810b5220c442a86170cd6001405389390152251c0d7c71912d102a62c085a91062215417d810110f6002400283c9078e12943fe892503ba3f6c48b40a78b0216a441888550c2e19ac43d8005014e077448b882d192e251a053c2b110650026002817d11aa148449c8009128e17ac365892b014e326c48b4009800a23540be85211272148c2c18891015211f400280090c9a1234349868d0e4e19ac7c5892a815324cc24d817d0a360f241e3892f06b24b3c35381490df221b443987fd0f5e077448b8323069213da00cc0df01de00b2005c1f906be4e8a002c17d000a002c00c80a90337066c2918521143617ac508419b922223fc2f5851d120502a600c80a9122223d447f851d12061b2c27a88dd0b0a07bc00040a98a46148450d89e514221b2c0538c9b12cd029e1e483c703ba16141c487fd07661f340d793ec803315dc28d83c9078e006484680c901521484053819b12ee288c0ee85850ffa1fac43686f90d4e4aac2fd419b8bd61c744b58db50b0a12ea0c4c77521f502a648885eb0e3a240c6da8fdf0afe0ac426588dc814f16cc0534019878600640c480a91221062628d83c30a42029c054c71902da0f947d340a78182288a00cc3c9078e00644bb891113ee07742c283890ffa1ae200cc01907920f1c05481dd0b0a1ff415887cd0eea029c698890281532374290896a814f14844c889ea803312a42e685cb09ba1b2c00086c310ca209c40f884d0a4e32840bb858100320ecc1c18638803316041e185cb0b8e257400c888d12c618d41ef8fa080330f241e3883110761ff43ea835b223500361d18018801700340be8005001501ae404894e8017002c215851b078601ac353818914361c647d380a9014d06261e183c7270a03240c486f910ea1fbc2208657086906261e483c703ba16143e288770df101ae005851b00d642dc0b2938509ae032466386190cae271438c8fca80d710ac1e183c514361c647d38fab24f24264202898d09b609aa006c17d000a12a4035800d0312066ca7c89f6831305f400284a900d6003428d8189033627dc662835312ee07442c28177071e0eca0cdc3c9078e166439a819b0d9625740ee85850f861dd438b90f91399062635383c3079205240c4406b80d60c660a4831187860f243578189a67a444c25f411d8e321b92035c17d000a047400584a90856146c1e183c90b960f1c99e886d10e621d443c88070fde1f5403584bf014e36ac7d18fb90ffa49e42d08f73087a0c644ed83b0814f0c44305818907da1a6c053805103ae07d40fb86df06be1544389431187861c647d341898c161ad2035c3c9078a0f1c35384b500d6347479187fd0b421004792411da67a0f0c1e4886d10e6201c08e89c506fe062425581f48313039c467411d8a3a288c1d3800b0a360f241e3846f0b42233c3fe806d015a0622005c51b07860f24005811d0622283450d9039138a1abc99e887310f2201c3ea84bf069a052419689a08623002c08e851b07920f1c18889fd081628442bf845110da1ff438c8db488a30f0c37d86f90c9a1a9c38c84811f4e1a2437283e10ce604f2205c51b07920f1c39a896703ba16143e187fd0f9e21b436593ed0df21c6419c86e88623002c08e851b07860f2428e8311140640e44dc86af267a21cc43c88070faa12fc1a6814913260cb61aa902e8623002c08e851b0e6a16041d383c307920f141e3933d10da0cb43fe41ef87920f1c0ee83890ffa0ecc3e6832907590476006811d0e6a07bc2c285eb12b907be39a83c9078e17ac4f2895d03ba0c4208ec00d0a3628344fb85790e0e423c8c680df02ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c1378750888f0e24196843d151207741eb90410412040418082950f7d10f61848e14881b29f42c78a4d284a2a8422f8a9b065a1c8421a8a890e3e4de4553855b081a1d9c418886d2066169c37c81490a361a9c8e0443583ba10b61c98413a1f2103ea268774881b0e3c82090f915120824080830106c6468a205c1ff05a6041c203c11f1e1d0cb6554832d03be2a221fec39725a10f0e326915a87831c9c47e86931fa61a443138120865b2aa41e083c314fa0cb427c8a93061a29bc1cb81dd0a523a4419d8a39267a4fb446b835515421f343e7823f0a821efc3d688a1269e1adc1e3c6a70dd500de11a92c1006d0f0e55483c1065a0f0c54985291d2228e499e90b715410f0e1e183c7154d0cb652683fd1526101c53e829f065a41d49f0835f0aae1e7c3e6432d872e0cb2203ca4d07fa2a4c1cb81dd07ae3a4437d826f0f7d0ff6526839927ca29f494f83d78ece21b41e4c7910df50f0655483c107922a4c18e8725154d0f265498591072e0ebc3e6887b0e1619ac9fc8c62863b16441cb83af0f9a21ec3859041063a38621e3c72b03950f0627c83c0878b058496743c38732164414f82610f3e0ba454d43c1955216441cb88c1149a0f0454983af0f9a410443d937f1c321c2438580650c3600141d787cf0ed2498463181f12066190405a93f319e50f061e08aa70e563e521e0caa9149a0e5c1e08a931cf249844e1831b063a4fa21e0c7271f290ece820835990f60f5a195c72715250c7623495148633165438d833b27da1f3c822933d0a762a82188c7b5070a0ac6120832e82eb18b4188400982024e92002c31d000a00240ed83c9078e05d42c083190ffa3fb4418851b111a0ac45064319801205d418e85811436001400481db07920f1c18c87fd1fda21b425a86f885d320c444641b78ece20c443681f1230616a20bac17523321c640db861c8563001400481db07920f1c3fe83190ece20c4436814903e216a437c86fb019211ec353864d21c1066e26b83e502d905d60ba80050012076c1e483c7056225ac2bf937b02ea066c49a895c85630ac418e817512ee066c4ae85f1070e249a158c0050012076c1e483c70faa16042a741b7878a13f20cdd2ff033506a6393940c8337001400481db0b020ac4419888d000a00240ed83c7079216043e288770df619340d4819b0a9e1dc40f880c90632052428d86f90d4e535c15888330b5211ec86e815111f506a6004800507920f1c0ed862482eb002420683590012161400281db07920f1c0d4854f0f8a0ac43be877110ee20cc0f886f90df616a4064918302ea19340db847b13fa2794753872126f20ba20d4c0090b0a00140ed83c9078e1f1443b832b268206a21d8c17719410cae0048585065506a600281db078e0f2400485850f8a21dc9848005001216141e383c903b6153c3b881f10192146ca6b82b1106616a423d87c510ee437437d8005001216141e383c903b6153c3b881f1056220cc2d48437036e277c1c78005001216141e383c903b6153c3b890330a360ecc0bb81a911f60d4c0e843598012161418e800503b60f241e383190a9e1f14158840d02921dc443b88330a3607c437c86fb0b5203248c186a702ea193423d8a0d21c2286a0cdc31d03360022192c53f06490cae0a48318863b0e441e483c7001200149d6887f0b061c2435b81db0f8a21dc9a0831c864720cc446431d801200141e483c703b6160c7f6831d0a361c9c372431d800a0c743b8832306b24b8c47a432386460cac1acc3c9078e002400293ad07160cb63e78926865700242c1800507920f1c9d688330b521dd443f84b112b90c8e0048583000a0f241e393ad03b63fb428d831d0ee21f3c19188af07160eb4819841306820ce40a488c3113a0644a034323800a076c2078413064627342ef89ea8647001400481db07220f241e385831fda146c18e8771275a1f3c1d690330672052436e431d800a00240ed83c9078e160c2a74311a1520ffc03e844c85d343e44e840698d9a1b1c03d40098622458c002800913e201a451281db07920f1c3fe87670f9a21b4101c6f90aae0c6c8194009a2c6080c8b182e9143e458c034800885d3458c0348a250b1a181400281db07920f1c2a782e90efa46144b84319800a076c1e483c7091d0c468b180690b1a2892174d16300d2289400281db078a0f1c2dc85df0202275c2c68671089105f60c3858b190d01a638c916300d20e8c2ce87130e2a1adc365866b02fa287a034d16312e2458c03489f1036f00140ed83c9078e163c3fe87670f9a21b481986f906364fb2034c00503b6458c1e483c70bd6287c0db806912e1080e97f8908836f458c2f58a1f0e3a03fc30e866b0d6e05f600281db07920f141e385870ffe05f43a081771cae11e20bec00503b60f241e283c723a1029e822935080d3162c2674005a2c600140538a1700d225c40ee83c9078e111c99e4069a2c600140538a17128201a40be89f1036e07dc0fa855106fe26fc19d88c9095a275c1c383090e0106de0a49163000a029c1888a1682fb00148b1894100d2029c50b83192a3501a68b18005014e285c18c806881df0e6c2cd85e70b7101a68b18005014e285c4a0817d0a3601a4504857901de037c81a836106be0c440ab890903563e3c1014069800a458c4a080c9014e285c0be851b063a154c2a882e9137e) (ReplayFast.packedGroup 6 0x20563af943d1029208e24d81b100d20fa49c6481d832e065431b881c81db03b407b481d832a0dfc07b817101ba07f42aa80c6902b47940b8481381da08b4166480f81ba1f8e0c987e28eab03743aa451987de1462403c5b50b5120162c285a902a7054c418480398e64fb2400d33d18511ffe1a1822480a7014c86847f98692148c11247f38f2230d23f5c36b248e18da29ac53520d91fa63578b9e8bff0cec2ff47e58cf637b23f1c18d0059105e1fd84168fa311f454f47cb831a05740e847c58a6a1f123e3c63706f11f16016821f26f91ef62c0847d00bd1ece1ca84e88f531abc0a4833b264107be1bf85770a5a091c0f790348f3703740638555048d1e4619f942c8f1f0dfc986478995062a5c2748a8e8f0f14dc39593a5032246c448a917300fa154c01680bf048d1e1629b819106aa02c40ea475f803a00440b8422b827a19dc1154759962a148c6254757827a53ca3aac0ed00590f1624f83c48d3f055c0dd41458d3e05142534711927620ea125c24b0cf60e8438c879b0e221b14090474d8492026ca2047498eea41043e68747a7c24fb239fc83310761f541c284668e730e7c14f837f0e5600fc2f981830356494c824403f8316057401f47378c9a4162395c37f28f51c8e23d845a8e3f207c31f471b8d5e2e9a1ddc35307751ba61be86e88e2b0dec37447058e424de2374c353225d18d631a863e8d8f16a484a90f08d8714fc14246b5a43e1dd232cc29d0cb11aa62c686a4800b12945b74003800a000a34ec00519e51a6e00293f28d13001439c400f800a003a32cc005104518fe00288248c73001441f4635800a1cda317c00510bd18961c48387171d11be87a846e8c432f9c2528c068c3341041eb46178d5e1bf2305d0f9181d18168228d228bf70f7c29e82808beb0e2c49345f18cde1c1431084708bdb060c98a45e78cd620b22e7c3872841173623d83da8b97160c2d48833208a1bec326872711321a2a2e3c64d0e4e43da2dfc3431b7d16d6a5188308b6723bc2d443db87b61be22d6c727260d168683a88328b2b22ec3ba45498d6e21f229dc583230a41043bd8831110a16a49b1847b0e4e49ea28bd365049e01fc7f544fd8e4a14ea27dc65721e213de961843e89d319c423e92de899f1dd43bb87510f725152237c0d50d2510362c1847d084243e40838671209d0f2633d85610d921b1406a868a8657513c87d406fa2c601bc2c08aa6811315cc044406f80de458c553426f87161294184903c80df09bc52f832b155216741d1806f081a2a241e48a7d06fe11bc54d888d1066411437d864d1b86482a237c40d15120f2453e903900dd10361958aa904de20dc52f43c988922a6c1e48a93070e0c24631926121de43b432686a708f6146c69686af15410f261378a5f06562aa4037832d8e423f7a195c00500de23041958a7d065a2a4c1c583c91512098454d888d08fa20c4419883b1f1633ec43d90450faa19b4337933f0df21bec1d686950bf2173c3d48341061d0f26255840c865b0cac53e806f20722a6c446883110f612941e48a888657112454d832d15120f2454984cf0c9a0e2c237847b0976146c346866b0cf21c2c6c1887f07be411419544cf8716132e19d93bc8977259403a90e488df0e2ca7a851b08170cec11243c989f201ba196c395094a19c443f881121ca411423d847d0a361be437d8a9b0d4e1934696832ba67a2a82037c32b155201bc53e8a4d065a2a6c4468831106621ec3b49045094a07c437d8a8901921934844820315250cb65548a4d065a1c9c54982030b52169c23d851b050a5094550406f80de0cae38c832c80df2aa4526845f15360cb40ed832b08f61c9c549838b00de0f5c43d870b0cd61a3432682d1076f0ab43df432b865a29341e4832a865b09bc52f846f15520edc2058a9309760cb423e8a9a865b0cb42058a93097611ec25fc6650d2512ee1c38a4d0b5212e6419941d107511be526840b152611bc25ac5a9040720cc41d8769208a1f54101446f88162a4c526846f153613c443f87cf10664cfc2ab85a70d6e0ce428d86ec895711f4247c6711f1511be19684518cca43da205c32d04de503452f43b79efa2a22196ca7d04de297c1968aa901fe1874313867b0ce62a241c68297149a117c54d8a4d027a0edc2d485a708f6146c70443b783b60eda196ca4d08be2a6c1968a9307160f2423d840b00df0e2c52694c91cf2318c49184b50292193428d806f1541102e1eb80610d210f2667d85a910661da482283c8865b4be45269425154228e49718769106616a42d3847b0633146c142426f865a102c553859504de0c64549839d0e46316c27d85b484df2934196871f15120e4c1378a9308a21dd482087cd08cf4f841d64451865a1c7c87c8a8884df0cb429c826e881b40e454d440b88161c64196440b88162a24196826f053e0e8433d85612636371c83c81010c5e42a42068a9311be52b2206c3a1281509be2c7840d154e09bc5498a7d065a1c7c21e8a88881b0cb438c840c889343c4223d09511191036196840d151209bc54983890cf6111c63195150c9a11ec3444447865a1034544826f15260e2453e867b061a29bc22393f90df5111e43688772082202410485a9020211a423382ff278e40aa206c26f152610f453e426f865a1c847f18a4d14fa1034549858f0712077422383af18c6)) (q (ReplayFast.packedGroup 6 0x228e246869281ef03dc109489d817204ca1b7c5770b360dbc0708a1289d30e442c1889d0b3613a40808211032a065c0e4848d02652276606852300bd1536357833f02ae153244dc6530c7d17262e484a4912f2bec5778ac5081a2c0a171c2e3065d1e265f085131815145623e8a8e8a27160436343c180ea1a9215eccc7083509f636c86e30a2906d636c86e30a25013e000804f036a4c1a027c00125fe0f040da827d00020dec2f5852d057a224402742bd800206d41e085eb29ce0dec13e852d22760d4484183830d6e0af451e832b14c50f060da940d00010af61e088fd08f61adca69427d84fa06d497c800084fb00040da940b073606d444b94e704fa226c44e85a7106220cc8228789057a14cc808489d83be531244dca311133209454348978a720002448c52d22f1012e02583ec8f8f0c5c3e3427fa7b628fa124c27f04ca401a090c9cf053e0a0c12490d11a421d54a17812087d315d41f484d29117160497d42c98c6e0b2243ed16110550d3e1a7829090e30a7c1bd91490b6e1a0414182ca8eb709a44bd841c8c672c2ca7d8ba489431284221423b84763102042c3fb0109174e1479519217508ee4128b0a845f08bc147404f877a0dac02786cd07f21b9428a8633278645f4341875a809f21c434582cf059619fc02785d3047521c632e819903621b922b3c415083a012ca7441b58e4e00020d0c1a11d8a3b340da8ed28acb159c2b24865a14a452c28a475b8eb60fe442fc691006219fa351d33d177d182616786090591197ea17865e8acb159435183788f3700b43aa80c68d370a843cd4643a0f61bf230ac151288d0fd61aa9442878f06c40014323820e111a172d0750645047611c9097194902de0838bb28103410487c8a8680a7126c2878081230d000e29686cb023900060298001148e50945488003106220cc3b49045206607c40a492e5151e032c547847d0842053c42a887b0b02076c45584dd05ca1bec35586ad0ffa193c3ca84990c7e1a6c2f883f5152e0a7427a810514b1000e2c0888d09922a3a000c001016e0f1c38885810b4e223425482a909ba132452d88b307125084293881710361e94001874727da0ebc3ba834721f20c3a001c3890b021f343e790410ed240c4104903302060564001429d8b02108423e8472816f0f1c00087110b02169c44681db09520aa426e84c9070a0cec49a84f52842507c7f087cd153e149c3df89c3094a206c05b864305390f1e2c0800100a6222449a86a70fa64aac404888d149100060298871078e217ca1283892842204c2c084dd111a169c54c85270cca207c432884f0c8e1b2c38c80011f7a3f0c30a921490e3014c42f84f50c8e21961018581111a16a423d94251532434c4e148638956292242fc5ff1495217608394ac909b0e3c22344c9a556132497244678716119a424c3852841211e3e78934904714b4a30852d0d9a208a421c58329a920569f08832902720cc41d87d50e8d1e3e12088a08c8f191c5524785972e209456240f181e2505c4d4465987ce106a26ac0f509a9191ea128a50878f28fca128a5c81f703ec5258151146d0a1e8208257a1f22a0a123c37f0eaa18dc0b181fc80a7014c12b87190a6e1b2c1bf906d048e1bb40c681c1078d095e0298257050d190629986e48bc314cc289428780a6166436587190e2e0a1c08f8f0f0f261784a628523020e2a1a2f0c5331f6d095e650852d0d96166424d850f010215dc65a837f0bc2058412b45e186fe40d2223c58529550f1e3aa81f4848f14dc36585990cce144c251824686cf191c062842881db1d54167405386fe014c0fc80ec85cb2a3c22386f881db014c81c80ed152e2a7c55282e529ce210a172c7390f0a2a34539830b28dd03b681c82a901da0b92194c86d10ee410443d880906cd0b962f088130a661e3c40a838b0b060f1c74883290d761af437c86fb075a1a942fc87cd0c8241041fe8e19043a0b9405d86589087111c99e48158bfe2972409c6b70f1f17bc44387d50be91e2699e8a5c8bc3160c5478447042d0f1e1e382ab14b503b6029903927461ce49d2872b0f0e1e141b5838302021adc3c4943d0f1e17bc06e88870bc21f12029c05301da2a5c51e83490e76539c53183891b7d03b60298cb50aee14cc81c837f1026453481a825707f603b428a8177102a160c1e38a2b14b6207688e90eb1119205652c8a8f08fa12ba076c6b701d9204e029873b8a660302076c58301da17bc442888710121f542d4911d09b103b62c18a8f07221cec44640538a6640e402994a901da53d426c85230abf11f454c44d988fa28d21e3c38b0b064dfc6438775067241141e386f881db28f42918aa480a7014ca7385a71066411407684bb94c653ec51e40ed8a6612ec10b40538abe014c2998583108e169c35b8833107641143ea80ed103a085c1c586fb075a19344098347108512ee1c594f508f612ea10bd33d152103b648a859b06fe085c28a86670a260dac1fd875509b24ed40fe405384fa14cc1bf88470d6e245442480ed03ea05c402988148abf2a5c2af8a3c90931454333807d048f1d54123484787221e02333c553247509f651e8aa502ae28f413e8aa48cbf199c32f807a908729cc5348a2d10830e2c88d483f884e02f2417d22d083503b606e80ec904f4cf458844d98aa6128c26c423384660b32412c15704f9) (q (ReplayFast.packedGroup 6 0x9dc00083990e4e428c2c282e9157e117c1728aec85d300041cc872721461614174844907321614558929f036d0ba61cc8585053e0ba213bc2770b6a23bc644903691df16d413b804f1066411473548db891a1e5e33c869084ef253c477879704ee236c000479784ee16d43cb8001106641148788b7d01a70dfc073930920d100f608681110059003e081843f264600f400780d2925705dc9cd4929815e0a42493d0f117e9140e8748502924b43c458d479784ee16d43cb894e91b71f9446d4797906623bc3cb48dba72622323cbc769116d15669c18b7c835f06bc5ae427780020e6428688da82430a7c2ac83990f2e428c1be81bd02421a0413b492386fa53fc8a681c8914b1a1417f479f8b0a2292174c79f05d10b961bd82e491b700042f588db0b5a16d45948b1b123b160c22448db8bd6117c48e85b5170e160c46d92e28b6b16142da888c923b0dec83a8833129d1c162cc8704923704cc09a804501f90bae1c6824105d5018e0838062922f04043d94911815e2b4227bd0f10cae034427b49098d0e2d1a481c58510c123fe0278a808edf076c1c6876f278923f6183945e91f7428c1b588f98b86156247bca49119629aa452c523121518163b393da8ab30df40738253291e546a191c395289900064528605150a18144528001064617ac54f4323914a18142b3832314b6013c0008559052e0e5452484a503b6450a394c3950e510c8e302800103be0c8c2f587d091db521c886460591da2294000860515e223e439388f717163f7c2e18b4b11962ef247bc72711e918164768001114a18142f587271f2a170c1838bd291db229400088ed15e22f8c47b88f98bd6306a47bc727281a2e2c47ac17b20be23ce33580b291db000445286050bd61c9c5858bfd0b0250345d290fb11cf1dd4464d0450d9b4c244514605872a160c37f80010e4e14cc059848d1146217c335864d0d9a1c2c372860510fd229623e88c9009e2294476455986fa0e6c2cd8ffb0ab219248a888e691db144c53a48a5919200042f588a491cf084c472d15d03e9229602788a50a262a0246fd0f1150123762c088dba12e223246ac83110aa222a464c001091a2322467c4230d1923263938fb0918743e4594479b872a2b0a0d3c1a711c518de31b879a86230d04188417d871e05f2445c47d11150f1e28083c68457176c11548ad86aa427a228c72708a117a628f85e889d30e442744897809e01ba280c7190a01010e0388042900f0e4465142e186760b820dfc389190d009e28e8026833f06fc0cf44e982fe32c21e0c38707122e2a060c38707160e245c94001912e201c000847b018213a44568a85078214a460d48ad900e1c3e1c486b9a1f2410435c4567809e29e2274c0c10002225c23d8a35078213a2060c8070182225c2c08ac7171622f444b80c1000211ec64483c1174913a64568af0878314cc2cc86cb0e321c3c37286ed0a0219cc1e383570ace02bc1fd841f24f2174a11dc349078201e2060c8970182201c000804f09ea13a2060c897100e000427a88b30a66160446188c9018208ec1a482250d4a148c3388c14919316044648b4b16ca22f633888bc919322cca1048c38b0222cc299847b15e22c2c33884a50d4a221c19c87d5075e0c2c56b80af0522429420e44e9950a13a43e848b3870e0e2c60d48078002201c459858108fa302c5ca90f9208220c40ef8239185e30a4402c719100a25a2171c39303ba46140bd833f0eea1ddc82f87510f720b8a459c001100e230c27a8533018211f445948c38002201c27a847d18162d5461788c1894a22ee45d887e912f11f4000480788fa2bea402c5010ce60f1a0d7d3c517e9000600081af112e201c40280210b662e4a402caf9100a2b0a45ec3490d49201e44b81af00024e4c5778807171122e637c8695019707c437d80cf0196193c3298634912f22f445c8896917b06bc45e8001272604642d448bd800206bc9c985a9106221ec2528b9c912f06bc000889710ba2b1c2558ace915b077c5854897835e000444b41af835e22b42c285a910761f5441990450df24fb435383390d961c6437348ad835e000445688b9158d22b60d78001115a22e64779036915b1c644b485010b02223433983c710660ddc56441af800206bc577802117111e162c285a91062410487d88aa8ea743ec57d40d38ea6034a0d7c0010b0216a44189041115a43ec0d786770ce60f1c3c248b7a5c62c7a456cac506470e4c19148ab95f61b1c571448f97ea2d7422f8c2e84bf123c2c185a910661da412f8b3d0d8e2d5212fc25f115a30a2247cb5d04be30d2000c001116e13d42478c1b15e216ce2c185b2891f123c2c08387115616a2247c48f161522de00088b5870a1604496888c91371e5444d481d8b022072455c83b0faa446a39dcae108be2aca274c26f14f1052e1c38309075d000627a8001116a302a000c0010b02052c3638a768297052c27a88ab0e7613a2000c14b11560004a4d84f509d222ce6178c290bf3148c62f44e989d21fca0a5c8ab1166160426e8c0b13922d2421081db09ea304c446825f106220cc43d88550ffa1da482285f120661be437d814b0d2e17e432787950c7d22ce45984f5116b229461748b389ea22c62c0888d106220cc43d8769094a4b8c5ae48af8c9a228a456d3c5194a2fba455caef09ea2c0c452c39518a5) (ReplayFast.packedGroup 6 0x21ec82284f901a6325c493409389f24e9c2da8b99095a154423e8cdb0d8e2fc203fc02f000201fc9d380930a42169c418883310f641140d6892708fa12943c441ada74e14842d3883110f6526c64b87f281274e9c049844917e1024e61c8c0f072a526ca658c5d21c901fe00087271fbe06747a7817f0e4e428c7ef8383012601fc2e540938e4e428c1b588f906fa170c29181ad1db235fc04c88ed12462f5203fc8f321c9018603f88a5026900be000802f012610349d38b5d16b2018429085a7106220cc82294ef10aa21ec089839f215e19ac210847d0e160f3c238835b09d61ff2206c001081a044c01a8feb09e34594246891a881b16b4a7584f10b5a10322dbc45f17e1024e45f894e806b31fc089839f281a41c42db90af10e201fc33c8092805f000401a802f0b7e2d745ac8b490c43148439445bf8e4e5034206857f09e314842d3802b121110365b7891d168501865ae8b59081a2c7a017d4eb00c214842d3883110f6325c017440d872e261a030cb2516de10345a740358002018427889d9187206a401a44f18312160c000806109e21c9ca06888d106220cc43d8769278a1882278c8b1181d0186a75806113b253ac2df8bae80c301840c4c02b18c901860308b99249a06da030c727117e16a40c48b8f036e0e3403080b2831313c40c4461f9826003c5ce45cba9f62eba2dfd0fb208206da01ac45f180d00be5a98b29001f0e4c4c3400180021f94007802f1616003c017803514690f5e748933c806b003c017803515ca097c57d838b0002177c56381dd05673a4418e89350df61f3415787be837b05dc11f93b8834f1f341eb83ae806b00bc007825f15f60e2c0008035156e06f432684ca806b00bc007825f15f6000414f81a7158e00d42f241a7805e003c12f8afb0b06054c74885a90df611ec326868d006b19ac4e1402f80021f9400785bf005e00d41c28a9f0686160c2e54035856600bc1c2800f0b7e2a7c01781a706860eb43e790450f9a21ec00085830bde1c2c35b866b268200d2159c00f056600ba2e5c2250a462a622dfc0010fca0004007802f0bbe0ace0c182b303062e94289c5850b7d0ace01785830b95060e1c58389174905a61c485be805f097c159851504be003c000802f0fca30bc1c88583034e16a444994d3106619ac35b90450df21a9c40080358b360e7c2bb852d208e24540298169006a060c9d5402f8002003c12f802f17290ace12f800f00020acc000800f04be00be2c2875302f61dd482287e5185e417c257866b005e1bea159c5df1729069e159800f1492003c1598513034e296c30f84f5153d187e628851384be0acc0078a8e834f16141c4895b0b4e08940d39396856700043f2800f04be144c1598c2f10922d92159c583056617c61c585cba23a0d0c3e986a5277a2024335864d253a16a2159c39f02262d541c885cb17da076c971833f0ece1dc499b87bf10f20acc37d45cb8722160c857866b11761c2a2b3c0750df5144e00087e5001e097c2898ba5185e2d944ad86328a27097c00785830a260e2ca1085291641144e5aa8b950b2a1d4a12fc00f0002097c2898ac70bbe28d2289c00f04be28d4007800104be0e6439387050c3e2c2a247c86d0df5097e12f84f90001097e24780010e0a097c2e580010e0a003c12f8b6525c61d9c8208ced1749097e00085670bbe1c9c247858308f6003c00085130f222a643b383910a5a1e5c43d825f0d21159e393800f0be2170c47b85668be300042478727001e160c23d88f5164211cc08e87670a6602cc3cb83910be22e7a30fd29f10da1b322f8c87b04bd172e2ef87d0891f00041cc872721460004382800f091e2c2c55b858303b616a44198769208a07c406486fb0c9a42241c8927d15c9123e382848f0bbe172c54f4513a5c62922247c48f174a2d942c2939f25c5123e2c185a9106220cc820876921f611ce9718b2084bf19ac33a870d0362516a09dc33f0d3d003e007825f09b2003c12f804f0a2628ba007c13b0002003c6f6866b24160404182c58111aa223209dc81d02750b9619f81ba827711f412f800f000204ec40582e5152e160c36342e59016013c5fa804f1016160c2d48831106621543da904511260e4433594d30d6e0b944128bee85cb166c1cf849b0a5a143ca30805308420fbc0bb833f08e60cbc37c8101047e1a9c18282a3006904ee12f804f0276144c12f85cb11fd097e007859b095a000209dc4dd04be12a42478583084222343638831106626ac59e887b10aa1da482293ad11260e4438485f120661bec34c866d0276226a13bc7111119003e00087e5001d01962468028801f09dc007806500022b3c2c182e508922b02172cac508fa0aa42c188d905a6210c7c58cfb0b52186c419883b208a1f5437c86fb0d2a194c32786390f46187c1874065800209dc00785ad1582195c87888750fde1c9c0e58aad01a210fa007c0010fca09dc172800f147a013c26c85850b52054c455400f85ca09dc000800f160611f42c285a90d8e20cc41d8aed208a1f5437d864d037a1d1c55f400f84ee11f400085850b5220c441d87d5001e200c455400f8b0a16a41cb881129a6111c418904126fe019447781eb10761f5441987ed055206f4326880300ca23c40c0800e91df20c4820937f106641143b4861b02a62ad4478818111710ba626c86c685cb)))) (q (q (ReplayFast.packedGroup 6 0xc242c880628ca348f487842c1858221d231ac5872701018e33880628c6719ec2b086c91b9d18be9a787c88c131ee4a5345b3833a3d6207bc59b01ed16b60ca889c8a3319c489f44bd8f9a0b3a21ac6630d250b3e1c3830b059d0ea635784bc8637495420f42cf86820ea205dd16301760b3c2d680bb059e06a451d8b0901760b3c57b8acd07260dec39388fb157a10d458b85910636146421090f90ce21dd45138769208a07c421b86fc8a332b3435386af161e14b4a2d927286372b342c881dd1626381469886bf234e1dd49588769208a1d4418d81f10dfa0a5497344358e4e2bdc566839303ba0dec1ce85eb077247dc5898e05033a2b748de83391a62133c3cc42cf81760b3c5848aeb09f2117c55e42cf859e2b345758af7052e02ec584880b0ede2af2167caeb086a2bda05dcb0916020b3c28c824b162e163405d8acd06761a943358869147502ee15489051d221bec37c864f05a60cec49a88d70f9a08fc82083fd1142386405d86bd0e5a1a7228ccb0116122bac878905512690b3e5808b0915ee0b3c2ec8aeb0a322c5c48c89348a331a5451d4433a83e1292167cb0115ee2b34219833b0b662bac56681dd070e28ec1678abd21f24f5c8208b0f0f9a0ea4267817719423812167c37f06762b340ee838701ce10842c790f9020e1dd43bc90410ea21f0c3a087cd052a12441d482cf0c12133c16c865d02ee381423c813d0b3214622d9c43d1599144e1c3833b08e723a463e443383be2c5a16fc30906760b7a1b6cc812789079e0f38011053e0db40f38cd326250fce55a815b15f90fc61208ad0848b1d44605829717d906ee3dd82ea83370e14289408d800202341118021048a11cc03785210afe05fc19f85b300de14841f88c65106620d482287650df206ec35381490a7a066a122c24504460cb4239424587e602341728222811b088c00084730b3a023425d9199095a05dc11186ff0042000419682450afe14842198bed18160e3463282970e3220ec6da87c8848b28046158bf9182e0cfc1c693bd11124ee418486550ca21aac122862f06690236111847300420004046852118ca20cc41d87690faa18cc88e87a28c6716741d193fd0e3a4664923940d0b863edc00a8eaf046a1b4c7e5408d80020084239822316c24b8c0a887690f9e4474615871d241646647988015011911ce000819d04460084319852102fe11cc27594fb172918ce5d0817b067e16140df8c2b08e71c747a743f3804200041f9852118ca20cc3b494fb08e50fce5b0890317410fc661585e918510b8e1f883f30c69088e010800105c6088c2758c4484470b8c11180010716160c3eb806e85c700841718c2f0f121c9c7ef800100423114290863285c71e24010800103120b8a401c4a518150b8e61584f90e4e305c7ef82e317411e263c480210002200c5b0822316c9200e2758c5118891e263c48c6510661da4418887b00424b8c64b8b648fe70a8c01647a3a5c62d523c4c021000230ac000802116c24b8c393877110f21b34037478586920ea23a2c7451a091d4e8218c7c8e8f0dec8fb44578362115a394c67b01650afe14b822905620c1c15f87b68d3f123409a45e78d5e5142035c06b10ed16d68788b3a8ab319dc03d4495892a11c2010c81d00410c161c3911a84971c641258fd085cb1c6441b8d8e84030dfc10040cb87e60fc4065402f94964f1453d4021804200bc00083050b6a15642f3857f0a42169c41888552416040417245e78b7e2fc22acc5e700420c142da857f0a4211f43c285588bcf008418285b500022e645f885b78b0a11222dac845005d0c1601080010b6a16dc182802e8b971b6c7db4305a41604042ce897f0cd60c122dbc5b70afe14842d388330ed2411497194ee8b6f16dc5ac45b5804200042da857f0a42169c4199045117e53ec49245b5929e20c445f904119da2c921a2c85505cb179c44542b1871a0ac2010c02f0002172c1a2837f004215fc29085a7106a1d94172817f29f604ec52c8a9104030e8c2ce820085cb12ec172837f01ce41a4326857f0a422342172c0e70afe14842d388350eca0dfc2f485b50aee07f40a4817f05c900861a2806f004212ee073837f2332526c00a88e4804311f401043458d3e0d1425d857f0a42169c419876929f622dc382c67b10d11a7e03789d9148d12ee1a284bb0d2b1c640b686631145172e29c802e8b6b2e5c0078c0c868b23741a244bb8afe14842d388330ed222dc00792e3169104662c2811911190d169718b588183030488d402f89760d1401780010b9613ac0378c07068616d41c283ad0f9a1f4c820880910b22ebc256857d1119172e1c283430b9615fc29082248b9701bca4d8ca7189516fe2c084488b6b176461244bb868a00bc00084ba8b670e1411244bb897613ae2bf8521086512ee1c284ba892b0fcc1f88495019512eea108b6e879f43c45f34345868a00ba111c52104450d1623e85b2805f00bc1a283cf152d103653b93c5148d0d1601783cf00021034037852109750ac61a282b08977202c25d440d800201bc4ec8a50879f00bc000818900dd0d6e01585a6804300845cc41ad8422027c09640d3887e1234462409388fa1722030c37d225e4b5408984ad18fe15448c6809f00c246aa013c47d0d7e009a03fc113253231fa017c001005e01fc27c93a7012614842d388311066) (q (ReplayFast.packedGroup 6 0x271e97f8c28938b4bfc61a49bf861226e619d87f6935302ac4329440927f11f45a547eb967e1fac5a145c9969e24fc0c88355015a12344d481cf25723daa2dac58113720e442da85c893732cfc0498b3a8b9326fc2e445b58f9a1f3c43d9045133219c42da8b4a8b93168c419883b208a1f544dc85c90b6927065b28b4716ba17645a949af8a3a15fc4d78c97110a221c40487d50b4626fc23e8b3e937f11f44dccb4b02962d524d7cb65168e2d745a9833b08fa26bc63e489f913e2a424dbd2ff152126d61c087190185257e28e806e91c314744af4323864623824d9c843186126c6184946e935b0e142c0848716762d3499e833b10da1c0443d830d135a004459680e527150c8e1918bee935f43ac2d149ad992e4cfc5a786b7094612da4d5c30906162caa4d4cb3b04522cb2214c4291c9d258e046896292b7031c4ad811101ca4d0c01649a7872652c2065c0cb0539269638c93789347536c5fa43b38b0a054c2d48389076526866988bf0933f1124590499d890e37724cdc67b0e3202ca4cbc44916a926560568df1040e4d024c9c187037d264663f818f0316044c1cf80a101560952017c02f153106be0d78c2e881b1034547426d9ffa3bac136901292970004a758ac712962b3c47a8aac92c7258c91e8ace926700042c08b0708922ba23acc9330eb11e06564851d1595071e0ee85a7106241041cb90e50f0238640e3937e8ee71dcc1ed4963958e43c4560490392c62c1a06dc00112b2240c55d40c78546043421380db018d263e24190fc931b14f4953498b92fa00ac2d4498587be120c20a49758dc625d24bec08d12f9260623e8b0a92fb25f4576497f8db21a4a4bec08d0d8e2c2a4bcd0c5239525be07c869087c714cc1f142499dca0924a32901485f7044c1cf9267032e065417d80e512dd25de64b8b0292e312043cb80d521ed1fce024928884ab1fcc12a496392c62aea4b7c2a322f525b669d88ea92d706740bf8f4e92cf34c4562496388be2ba24aec7f100dd256e09a8133012a0392175c39505d626622b7c57518b215ba4acc08d160d254e5b38523157525361b5835f25e2225a150c2a102664bdc09b494b811a2b2a103c86d10ee41043a182070ede40ca4a3c08d15fd250e4a181b6928302b44fd473387121cca49fc0ad11b2429427282691659245e23687fc8e671474a58446f8a6e4e1a1d9c5850765071e27781c686cf061c25741b3a332062c2ce83a3248e482c37881e5065a1c7487a83530e6606cc1b3857b23e903f68cc920b021606ac050859d0746491c39a893f11b1006e2ce848712fe19dc390846e801b121c00640118036004404a810f01f91fae48b93a48513145c8864109890e23cc0848289264905862b88161041e46fc097405580aa03da2eac1e50e560dfc01f92970fd607d41bc85d525590a368ae875f22a5097612e922104d1008e1468023290524fe0ba8ff51ad91cde0f886fb01921cda49dc3db16ad24e628e8ab884bf097c077c579231a03bc0fd44df88424eb426f8470926f411447c49338a421474588400d81d21cbc0068047026d24be1c080c292374664905810b035602840c583a30b3a491c07289fa8c23123448d455589e6336c395815d0aaa1842496c0ab09ca475c46c492782920dca47fc0ab269223fca20938b124b4aa44674923890e03ac9c588f2923b11ec142491b815a4aea484c87b034d2416241831892074f14574466189060a122fec48702da1c64330426384c6318c21b90ee800b00142fe8b6091ff121ca4848f98a7a0f6a47bca7b04de2a92324c64922a11c0e18583410fed129e8cc818b24161cd42ce86f103ca15e42fb8703018a15b425385d58baa05b247acc9710f606da16bc87b192e2a92102c1dd02f6133c10282db05ae4d5a25fc487097d23ce24380eb0cca2694084445587121152156c1dd071e34c43ba87690ea20ab40f840c383ca1bc41d180ff0c3a482c061919881fb04d4096848701f923be87887bf10d923b624380e9026523ae1c992ee91d312349ae48e5834e4ef49b08fe091b3123495d47e1871a1f82232c57508c90ef61cd8727077a0d8c03f48d786fa521a337c487291918e6336866f0c7108de11b941926b21a2a46acfd924424adc13448d1830e4b146a748c58ae20dba0a3c361028d0a9e153838106f1030e06192ec9137226c5c24099814a026401648bf802a45ba0b5c01102d50bae82682ea90870a5c4214761868e1d8245dd4ed01fa03d484848b7821a4eaa2abd26d0aad22c6663829291570c341848bc288b3039422c48a5864621fa450c397030e1afc8a09462913b309c1208bde913708a45bd445d998e4d6422e48938a3623aa22cc45908b60fac213802c911b1644a0248718156073a3c2c34920ba1e1242cc0ad1cc1210e3388894907b03d40e747538ea643e241ac29f106a4c3a3cdc29f0f35184607386130c22063c31b483586fe1cac07381f50ef2057401e481d82c607da3fbc38b10791f5e19d946a8f93064473047bb8fee0cca3d1c3470e011e6e63f839f0226062c0c7807f01721de23ccc33b06411b762a086dc85db0d04176478986822dea3bcc0ab02591dbe0bb91e28ecb525c9e2421d843a1efa396c3970f3502fe09b94ed017e048a271c66b09c51b4e31a886c8d2b0a5c18493a08583195c16090f08cab1fbc9914063852e) (ReplayFast.packedGroup 6 0x22dc12a86790cea1a141aa81b10ddd0cb6252832383b6513443f42db801202a62a080ad01510b5e18490ec856f0cf489f4277992e24dc43f41c38f7e037e43688f880b315d42568c7f0226264406380df0aba063c0c581ab038603941f580590ef2117207ec1db1085037e2568c7f018e156c0c7818b08c9002613b800901fa009c15b80df065a2a645438a910676151453d40fd81fa002215bc27700121cd415b806f065a466406f802702ee482c080851d0afe273416b8475176a51ba16bca750d0e2a1215bc27700121cd401380df065a0adc16b91990316482c309816301424cf4357887310f21ebc3ea924f06720d5416d8bf126a62f2216dc86f18fa0c2c5dc42d7982e303c5f3833b269a0f3c210847d0cae1ef4259843a856f09dc00491990316482c30980a10746167492381c90a3a15fc02f847b026d037e41b8008804f022c0a384a6801309dc15b80df004e2a9453d8a87072a129433888830f3a0eec5488309137e45a4004806e805700ac81b42b7804e037c13b81470b5e01bc53d8a9921e20b5c43640df804e0adc06f827d00de09dc9d293a306be37342a983910b06122c25b427da47a4cf206fc02704ee15e40a380df274a4e8ca1e835f03f60064038807d27460d7c0c88cc503461f241aa827d14ca521c80a8fe91dda0f7480540df84ee0adc013806f0926147416d80df029242fa06fc47b028e1c1c2bc91cf206a037c1af81ab041e454c038807d25750b6e2c1805e828f1c1c0a3818b0bda06aa0a3c39f0be6084c0ae803f0ab6051a15bc02706460adc6628a96856f0adc01382db00dd0cc621f8a9e8647009c198806f0b5e0e9c1914331856e009c16d4323951a531ca3742db8a3a15fc3e8805e856f009c13b8579056e33149d28191274616bc29b943d06be07ec00c946900fa0d5413e950c856f0adc037851d092615e485f8149231a2a5a15bc06f0926147485f8149070a0cec45694d10e01009e15b802705b64bfc5f742db84ee0adc01382db011627144a490f1138d0b6e13c92ff1819009e15b827704f201b404582db004e4bfc5f8409397ea024c5f642db856e09dc03682db064631c497f8c38864709e40368311a5fe303a16dc2b704ee14742c0808b05b6325c43f8885208a20242d1847d25fe200216dc68725fe30ba15bc27704f2022c0368385056e0c446018be517fe2fdc25286bf0f660cec4dc888105b6522a188c279011601b41888c1d0bb230f2188c27901160c44184833b137215146204311870a308464b86bf13720cec440830d0f722efc198823f09c90ade13b827900da0adc1888c0718e22f9a188c2790116009e28e802718e21ef45fe402797d6009c5f142b784ee0c444d88279070a022c0368c17084211f419d86af0e02195c95f82b70c850c464d8827901160e1428e833b13a60c349a687bd029222b45de4279895a31fc08985510aba063c0c581c904f22074016427784ee0c8c188889f064613d431e8311064609dc0378a7b0afe292c54383870612321487690ef1532146c23d816d0ba23822188c31109ea0c8a31ec8370645172647b8a90864718f466282770b920c8c53d8aa515221cf61c581db069d18f631e832304ee26da31ec27700de0c8c13b893f15491726191827714950c8ea12832289cf118c3fe43b78716076c418883310761da43ea81f1076e0eba191c5c9064609dc5288a47148a19c4662895f09cd1726191827714a2290c1378a44866f24d417543238b5e0c462c0827712be1cf2175cc9716b909de1758323066e09dc1d3920b021646640d580a10e6a10e4188427785d610e419b81db06461cd413b8bff183a30c42dac38d069f0cec4724277866e0c8c175920b021646640d580a108721cd413b83119236272213bd19902ee10e448d834f0afe0c4413b8bf686230e1c0a58309190a1f3473c8311029222b45e6434f97ca0d3c60a433786460bac5a085c908722d342ec891b16bd0c8e175920b021646640d580a10e6a167c19193db0ed21f3c4199505126a246c4a7880c86470bac905810b233206ac050873508721604191863d168611245b0432392360bae17583370fd64bfc0ed89a90b6a30d41918c0c8b6b219419d83698b064e8c1c1836903224e9436882250292146c9b485b5039d26a60ed89a9186a30344d98bee9353076c4d48c4b17fe0b7c60e49a990ca24fe64b903b126921960ed8c210a26300a3f5c2eb066e2d345b58b4104de172697f8b56866f0bac2d7899118fe044c2c08177066e04d4096847b019216a484b81f0869f0e1419d8cbc866f2dac5b386bf27ea0cdc19d833d047e2d5c1a78b3285d7509417545b58142184a175d2ff05d6273c4d789c10b6a274428d93a5020217243f587b316a91fae13787ea8b9324fc2e442eb939e18ec4e893a50322043c4328b5d167a2d2433884e705d6146c4d48b2e90cb4e8c1c193a5021e06444e7853710ca13944d68b3b1356274a4d6c9cf13ae27544d649d796a6275618489d38d5e49824e8cb59169e2dbc1378b428c7718eca8249cf8226264434f49cd8afe11d454749c99392167c0d981db17de30344e5c297071a23ba4e4c59f036630a2406c1b3185518f62c0919902ee482c080863d08ea167c0d98b548c7b46640bb920b0202272423ac51d08fa10842d1883110aa203423a90a10c7927265a589b1167d))) (q (ReplayFast.packedGroup 6 0x2d742438005163e04044ce8b49072643e45d987750a3641141ed8310828700140048b1f005e040470c8775208a0e5c2438bb3267a146c49d40a1815651da004c0090b0a02840174009800a050c23481430012001449a87cf0fa61da4404903303e209fc0a480c914ba16042d385a90a360f5a0a1c009005e04040a1858507121d2410441438286060c00282548307001400481430306076c2da845f1715060e002818304ab22d45bf4183933600142c0825508f624d43e687cf10f61da482293c503062e94140c5670e15050e004814305020014a1280a917010a0600280a9108e076c3b493e127b62e341c388e4828700244ce8005050224d43e78769206607c49ed81490192050c5c04281800a24d43e780a903b60a2c9f0838b11c9002601782d7001200142c08474801300bc0808281096600bc00482d78b0a028608080a085031614050c38905020822004c0050012267458d8b1d02961f3c822848711f20d92004c0a90142146c00441b389ca4e2c17c82d6805f214c0d9802f0a2a16042d488330ed21032017c1b310a60b7c00284690712076c017894f069e29e2017c831106620ec82087690faa40c481993db27da05dc0a4802f0672500a234c58119124e7ca6042df896616145218449149106ce002885305be06cc52c87191e1e041c541867b0fca3f1c037846906cd06ce429849109be06cc27b427784ee16a227bc38903b650941a78a7a89bf1244429800514aa12de0ed845c89230b7c42984910b0a17fc525833b111206fc3538187000601ba248c00510a628fa16fc85305be0ede523800514b2160454b835927b607c48198a91019205242ba8541076e0f5e23d93e2876f0e5c24843598ece1da416d94de85bf001442983d7076e160452a8a8106b229ec2a0891d05bd0ede1eb84b710a60edc0d9c5410b0a204c0d943b7871216141db8646896f00141eb88530e7a298a1ebc8531486214c2598a5107ae292c18e830d148202c42fd44b3800a28fa122c24508be04645f0424583ba302c1c990f9048a1dd2258c4870d8506be0d788dd185d129e5be84f7172912462d48447102220cc2368bc709224eb2245ccc7269111de33d8541134a1c642ad85510eae4efc3454475933e2c6a101c203129d09562d488330ed207c40ed93c504aa2e9222ec385069d112e0bb81be83d307a401541438a7e050a21fd0f9129e302a21dc94f096230ba21bc005163e50945cb43dda08221ec225937e86b30e242c2835927b50f3e3a490f886b31d9c3b4904110660d621dbc1a7102641041acc3590b510ece49a83b30f990da619d8992850341043e6893480130014056828106ca331c43c93490faa00221a6c34d27b62fba1a6d3c52066056c6144311a67a2d5a16dd04110f612c216bc8cf2691028600280a1051631bc40a8900851750945d540a1800a24c4594400996360d3458c400580160024002854106a60642002c00b07461674002800901420a2c002800b0702028416d943d05ae326a16dd20b00150b5e1d186f103ca453c416419182da1c649ee40a1906e002a015c5750ada109c232400b800a00ac16d80a1001200ac002806f0016166c0c891890d6e0b5c1888515071617bc43f847d14f229240ed93e111c90c46050800900560014037859b0322462435b852f093614441f782d70b064e9408093a30b5e0e0c38488830e8211dc338829d15090b6e662806e85af00ac0028009150201bc0058a5101421f442c082da81430024002802b00de06440f285750936166c411865b084a192a015c2d701420c44015433186764fd2188c009000a335c1888330866f0cec6684331951e48f4a704311a70a0594456854103f20d8c1af84dd06760c44324917f22a225e432c431183f20d8c1af8cd72092083c2ad8f1f0d4e0c4494c8a6486230e2c99842d7814200ac0049385019200145408a9f11be21d432b87ef0661028600485f700574bfc16b80a1005611f4002893f151d0b5e050800500561f42050d2ff01420b5c0028a810afe001416fc4b514ed0b6e3f38a9e85af4bfc2bf80a103b600ac00285a910661da420693c503e2095454f40a1a5fe028212ac38b20ce33ea050c57f0b5220ec3ea883110f60cda015d2ff001200140508255005509de2a0891c84ab11ec13b40a18afe29442a080a1036724742d440a1906220ec43d87d5192e004e49a8a96800b00148cc920b021606ac050800904f2131c2cf82db0025024e1c382d6802706cc4da4005801209e416d80930026131c00282df0722160c0ed825517f22f9c97f8bf1036e270ca29826284ab0e440ed825506d223bc14b831086d34bfc61542df83b6301c62289cb184900165a18005169d024e97f801306d2325c43f904505be0e441e790f10012131c16d83b711061d045f0857f01250f3e00484c705b641141db81db25fe09121dbc3b725fe53ba1dbd2ff16a90da600982df05b60024263836925fe076c5fa8c2f1396304a1b4d2ff16b90b7e2bf82db0012131c009893f06760e1416f81db126a23947f093bd0fa62ff421b949e85bf2d1c5b2854516a509e69d2810f021603d40c8852f06e509560ed83910b060cec1b482df1fc232f41db80c9182e16a408989911429024e049867108fa15fc26f401385b600241cf84ad18fe044c13c89910ab615440c7818b0a8204d409688bb0026) (q (ReplayFast.packedGroup 6 0x13bc34c8498876f200c61740d9800a03641d7c98901ce1692119c4db04d106ce1ca890e81b3001406c8719015a23a44298547091a107405988a3006204dc03e86771fea36640cc8456824705b49059199021e042c331818b035602e411940d9800a06cc05688e910a6151c24688d9026e01f407580e301b202e4091818b039e057c14ec3ed1b3245520d9c005015a23a4429848d11b20f4c0808137019203ac0d983ef053a2cc426d83ca853b21f414e41e98a821bc42cc849b194206340c981e908c90e861c788d084bb096412e43738002251a1b2c57508b10d362aa84ba864300044ac425f86fa097a18ec8f30cdd0c4639388fa8603136405d41838712060a077c37d01dd0b7e2c2888c8457174411542d785520012111c1a3044502360d1808c804310ac01042c1871a133a15ec2590eb50a1e23d85a910661da48228286854b120436142878e6e2f1a13ac2751ed509ee3b4904503e20aec37d4255857a0a4a026d38b009a524205fc35927b502060ad802e800b4bfc002406b815a123405f8852805f161447185a680130024599402b867249fa004d33d0d5e21b443987bf0f5e0a5c0a18b2c800b02040178a77010200bc0158bed001200140288bef00d64cf2002c081005e00145be800917e218ec5f781650a8245d45db89a1134645c43ba8719208a4d047e5402f8b7e00ba0d7c0ad11d1023e2bf8585173100be040802b151e02040158005172a00240478c2b0c7630a40b2854122ea2edc8b88bc523e608a40178c2e811f01440ee838f0a6e30a440086af10da21cc3df87af052e302c0a18bc50142023c5db819304e5050e11481ae810302040a1802b116a29e20a1c8b502860024040802b00a217fc5fb41438012050c2c280810a8e09ec12a85ff17fd09ee05681650dba073c19c844a84ab0acc0a1c081000a2954002808100562dfc056848d11d2331c9a4847d1b962dca040c5bf0012050c152802b010217fc54c408182860024028802b001200140a1808103ba09542ff87e50a26305212ac02b02860014004808104aa310419d8d350f9e411437d838903ba0b7c3a842558a6e0e2405688e9198e4d241888bd30d5e0c34930408194b60204028c1650a5e33f48ba805101ae1f8c1b94081973e020443987af04f609545bb427b8d5e08a41a3832084ab14dc1aa80ab0f52075a0a1c2870b6e0a1c0ee8009028609540b2802b058201bc0fc917506be0d8c070851304f6305a160c287056716141b442878012050c12a816500560014143806f174207e48ba835f06c6032407082c104f62e3a143c57f089200240a18255005600140b2828717160f0418492610d4e1c646bb8cc71f950a1e015800514b6050c1d0802b001209540b281f922ea0d8c070827b8e320c043198a050365095612a8585089209540a1802b05ae00ac399827b087a305213dc7191a12158212ac02b000a095413d871b111109ee23e857f0d8d09561438ba08287050c037825523e60e240158a9f0cae132a12ac005127e298a0a1c143000a53ac015838504aa09ec22481dd0566311216fc2af063909ee12a800529d60da212ac0090056001413d4143800a53ac015814304aa112416bc5ff1879095622491f30e6631020a1c0050056050c12a894f17410956a828254850f18ec5cf427b82ca45d4064854109f62e845d2833b13724fd4186817710e22dda0a1c833208a020687887e90df100ae004808104f616640158143000a296416f886d134a0a1a13dc00905ae00ac0a1827b062f01bca828a9085af00ac0a180091066411416b82df842e39b437c42d7828601bc41890411a62002401580050c7609ec5cb4081801200ac00281432726296454b8081051721b443b824590120b6c2d4408184f6085a015c02b04f60022015c02b028617fc53d402b8012078c14586f105be14dc2cc86cb0102328424d8053031a00aa040c28b05be09140a187e5010217fc16b408187120ebc93087cd0d5e020216fc2450012050c145806f0e6609ec68582d78e320c241e48a86851709140a18009051601bc16b82df130639a216fc537063a0c3418b8a6d29ea11ec16f43178a6e0c46a7a933d05b621b216fc355016222c49ae42d782860a2c03780090bfe2a94152ce690d4e2222145c245028600248f9863b04f62a9212ac93f175509160048143000a17fc13d8a5c835f0cf4190417386be4e220a1c00901d22502017c7191eed0026004802f020200140b9814314b214544264143835e0014004814302e6129c12a802f0e32150412289a5021a04441d0867b0ac2156c2a880f508ee1b2426982a50916373a0d7c0050012050c0b984a704aa12a42c081db005e04040d181af072e386467c844717661dd43bd877d0ed222149b1903308c6053c2a784e10d321f0440b852684ab05cc004858102860d343b48771106621e42d4847d100105ce002802f04aa047c88c817305160e041d087190ac236dc18b912508ed05ce12a802f000a3d040048143223205cc14587191e62056c548428b84aa00241db4255828612c412a80090286076c145942517de10b4606428b8012050c01781010516267413f428b83b60e5c70c87750ed241140f893db17de49f437d427fa84a30d212ac009000a050c52c84b1086d060e1cb83931825050e0048a47000a002458f8585167a265c004802f0286) (ReplayFast.packedGroup 6 0x262a030c0b501220004a4d834d00c102d6048808d016a2b1406c8ac3012202345568ac7037a117c56041bd8122080c1258ace81b302440468aad158e0e1c065c4b9129d02d60658113011a024406c80b50cf6113411881bd068902d606c8091011a0d14000808d120615fc17180b503b60c3c23e8b0b15ca0e2c23181a7283e12e438487fd09c2169a187c4b512f90b8e000808d157624fc55f40d98122023443487050b0219ac05a8afb11e20dcc55a8b0308fa253c21081b710664eb442a8769208a125c24a40b5811a036405a847d13862c2a05ac001011a16042d48f8b106220cc5858b15121a21543b490450842222c0f890330df61be423880b50072053c32786530d560b8a06ccabf01b23e2a065c0910002023406589030afe0d141db8387061e1c440ed85a908fa0d3c57243b78e762bc21a2cafb15c6117c55a430f956e176455840cb81220c3c9059199020205dc1a280cb08f60b1e38c843502d9032e04685810b520b1c418883310aa1da48229033029e116447883730df21aac0658afa868b02342c08af115660d140db430f81220c3a192caf515de24fc57c430f811a160416b85a901b2060c4a78b0b15f622cc21942d7906221ec16b84a51606116455f42d790761f544198aef1566119c57c4233961626e457d41ad8122202c046800115921e043de8ac680bf0244000808d069a017c5748af515fe26c4586405f812200041a6920b02020234416866b05ae017c5828afb13622b9202fc091000202342c0859f08fa017c230851d0bb22b9a030c091011a00040308af5161a31c458a4061812202340d682330202034c0bb89e90422083c064855106be018481a814911c22c441878afc84670244046858104662bc45858afb0d2a2b92119c091011a1604119847d00bd08ce0488001011a167c230851d0eb22bcc246823280bf017c9c18ae6835b0244000808d09e6039c66d81490aa206b4080832511c22c12192c8e116221ecc579430f937e2b9a030caf109f62b8201ac091006a00040308c7f022613c2069c091011a00040698b0716160cc457d40d38122023400082e721e221d43f7865701a50b9e5768ae906622b8a16bc08d15e22b8444590c121e10b362bb86f12332482c2ce83a322ca043c45385b121d220b2163c08d156e023455a8387105a1c64335861d11160cec35b87ba857b043c7f580730269081e046809101b2060c4c081db0122081c046847d10862b9214ed073293908ce04884a50f6621fc4438101208a1f5409a90f1059e2442103c47d0641060e23e8af081b311f455b4091a5fe01d6002892300ea00140c18091053a161406c824b015a23a493c943910fe1dd4419843b0b5101d605480ad000a060c048829d0b0a0364125848d11d223641e983ef040e30bc0db847d08422154217807508e1081e05688d911d200140c180d9053a081c1aa922d09b650e443f877519c5060e0c189230009081e14e83970a8e161406c89950d6e45dc656817710fe31541924183830602b4048829d01b20014474927928721dd4419843e830702b4048829d040e060c23d88e907ca0f0438c8dc9045b00c433b8209827a115a0c1c0d9053a16142d488330ed241140f886fb01921934056829d091a228c09887190202060c2234207815a024414e86ff091a081c104847d076d0826442877b101210fa103c005072e161406c85a91022111c419866b020250e434682c70261079ea128c20820b1c643494091800a248c0028105015a0a742a380d90712337c19c8585041216a4048847b11b2079c47492790b3e07ac2bd8995040e18b41ff86fb04661934a4a83750d1a0b3428190a8841320c441990410ed240c48198177029208ca082c091053a0014491800505ae11ec23a80ad0a8e08b415e83890b0a036410481050d4508b61738293083e08b41f642d781b2161440985a8846702b47f3409188da11dc14e846908f611d416984dd0a8212a41c480d905ae068c05688d9081a149c40d8821103e1e943a7884f012209641194091861e02442e28ee888db0014491829d0a8202b4234847b08ea236415e8f7908da11a223bc00512460a74234847b08ea02b446c91d709ca09a42364475871203642c28339294a4e447f0446d88fa255a234c58501b216a44188833107641043b487d5206240cc9f6817702920ce4192429d800a0a743cd8581124611a45ca842108fa02b447488d9091a0f4c1f7842f0c9a1a3433584710fea1fb48d4882a88d30364002829d0f36160405688e908d249e4a1c88330b52509423e8b9e88d30a742c0846909520364002879b049616040d183850972507c2d3838508fa25845d2870b0e1224fc44486bd0d7619b429386ad0e3d11a606c873f0b5111962a08436853b001414e81230e32036405688e90a8e236424688a30166429421a821b09ca09247e9922d16ea0ce46594459870e12e2224c0ad11b20c941ff8df0853b00144918449053a2e245ca8b9d0f66112e0808852853b001405688e90a8e123409b843701c60a72224c0d9000a0e1405688e911b24294272922d0676254221bc135026e042c08780e3035620f2206c02f0ede4e5a104c86d10ee41043a1820910b607c21ebc48d015a214c09b810101921ad410443c19826046461741058726161487c81070eea4f84a52410388da041408187fd0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x95c52c4099a5ca14ac1ef83c50132105c05e42cd912e001215cc19d22123d3a0e3c66b21f21864177417f8fe20052011c793080d006e422802302fe006c00a417f80460cb41724023865a17ac390839d0b0205fc00a8061090e267425f8023291a46f40e38b4f16860ed459a41c785720b345f388cb15e905fe19685eb0e4201bc0e3811f033a3c3c7a7817f0f250d16a068004865b14e4002432183ba25b20e3c5c304560e7433d81c725a901de1118019890217ec1ef853d078a105403b801921fa20fc9f141fda2e24ae40fe403f83ca0dfc923872b007e1f1a153c227245a540415341bb83760c3a12ac35508de092c33e874d2152151c058825486332a0c0838a58832305b41d1859d152206441f2947908350c3e19e930283ef45c495c81f685e30e6c95242e782a2056c56c42e387d24704358896e859b0ae43ee8ae910c22e0a15ccb7910c22b6a158c7e326d600b2157c2af1ec90a9e9e99032853b081c0ee829d08262bbc3cf8c0c853b2b8c3cf8bee840f2b145c48b7d172e0a5c291854c8043008461584bf17e20a745ac838125c61d9c820860b040e2e6214ecc0f001a2e640ee8393081e182a0d2c33d0539008e1a886930d22008c31581a4853b041c12083a084f71ddc3dc82b0834b49c401185e3034a08f2090c121155908ce1f28d8284071474101422d9a62061c0ee8d0b06760b02103c4bf0185080e24983a8838f0d8c6e7417582ea18720e1c48d016610d411641bd8cee1a420c1c48701d217ec1ef853d21fa261403b883f236d0586056848d2576236c8e58852820b0d241c3822480c30184290857f0b4e20cc82286fb0c9a058400a84870209058603085e90a420054243857f0b4e20cc41d90450faa060c3f88161223a23e461a41ad8a4215fc2d3883b0faa030430f418380c214842bf85a71066411437d864d002a121c8ad806113b205842758b5c82c3062403040df813217ea049c56b06be1cbc074816080c30054030899d012601843908091002a1fc424384dd097e006c0ce80df0242060c0c382ad1eb1060e0ee8ae121f2061c3ba8f5927c20b02090c1dd156610b455840df8c7600540488aad15922b0c56081db052e0e340e140618122005404987f1090e018431d812101be2afc588831912e6215a06fc0610c760054243809301be048604980b7002a1fc40488aad159e2b2448280930e4e22bc4b240b7a2b20ef2030c091002a024c3f884870c7601840908af9157e2c441c98319016d048600a84870126037e393812107ba21b417886fa80c3005404880930fe21c9c25f8061155a2b3c5618ac10e5a0cb2030c01501261fc4048803522b20c7403040d98e3212fa049c091002a121c04980d9133a037c5628aef0c7643e457e89370ee9037e00a80d90e3212fc4ce8093090e15fc31d8369002a02445618ac91582052c49b87ce81b3024c0488015090e03645818ac50c762bf409083dd01bd036604980d8824315fc0e340d9812215fc49f8369159d027e8b2931f054d024e00a84870126003404f80b5822623b2049c091002a121c26e80930872044c2568c7f026a04cc2a8855d02ee011406480eb05ce0364a408f0304f60b4443f87cf0572349c4bb4093802a024c24382c71369024e00a84870afe13740488121030602d45818af9157e024c18c8758816b04840c18091035a2ad457781db016906b60908183012206b4137857f002a024416b95050b4e241457941ad84de2aca0c1c09115c62bb45588ae1025f19c44e14121802a00a624380eb005223ca030c727077e0ce48ac83bd0a2e0184090812f076a03f4557412f8a322b42090cccd15a5042648c82ce813f00542b5835f0e5e052481c80e90afe137404888e10212083c04f812e821304042b88ae715fa2bcc34a8b1081b32ad41988abe816b22944bb403581d61994084922a802b024400a805f006a023429c8932802b017c01a87210e52017c01a87210122023400a80b515e2239c87c40b58122005408c808d03060d9a02fc035002a0244000808d016a2c5402f8af501b2048449940d992064f9455d405f8122005402f80b5816a00d427c80d8816b00d40488015011a0364393831122b20efc46b80b481b300542c2808d012203645858943157d03668f98014816b0ce4a35806195f22bb41da8ade806b02440468061006a02d44cd8aee816b0244046806115f6046400a40618122018400a80350b0a0da4046824b1265018604880150002023405a806081a7041ca5240b585660052030caf500bf046419040358122023401a8b030122023400a858500020da458a4035812200d400a91f306e500d61d9801580be00d4048808d002a00045658845035a526c4b140358122023400a8ac700be00d4390894f119220ca01ac091002a02344a5401580be00d402f839b0a1a017c048800100c214e43909199077e187400a88bf0daa3f2c8ac823480c30244046858100c224cc103898a80c306a402fc05f0122023456388b51589017e05a805f095a154466d8c7f02ee10e408980d280bf024404680b50002017c1b98061059a18ec57e40618122023402f837300c20a744bb405f80c2024404680b50002017c5788b0715ca052c18487d31012541458282cd0465017e048808d016a000402f80d915ea12ac58a405f81220004166805e81b3018423e857f0122) (ReplayFast.packedGroup 6 0x2d3c1038b4901821f3412287d2840f0054243800d0e4e04720f3c00f01a604840e38183830600520e3c0bf104a16141ac92e3169a05fc0b48c0c817f161400a8091038e2acc05f8359206601840a492e515e9071e048801502fe2bbc0c18af3267a317c436851b05b653d20cdcc1d0ff2303a05fc585012202fc579412181a6003c00a8091001a2be44128c2102422d4c04784c91849048600680d3001e024457c8825184200540bf81ad01323092069c1df01a5047629683df273a217a08cc64d09c5034e007806101a6046400a8091001a2c54a1284c91621034e0078061002a121c006811d0242034c5b788c30a561dca069c06103360e4c2c280d2833705fc00a800d013230e2090c00f023a00344128b6b001e05fc0068825033630d208ec0150122003455f90f90eea41140c1882682333204971409981d2120c04c40d38692034a007c00f14ae003c08c8121147e071c2c1800d1456088c08e89d902ea29720e3c00d159e088c41289d9175606462648bae8243003c08c8121000a28fc0c8812f08a229620c8c00f023204840028897147e15fc47a8a5a8243003c0068a628233003c00681191456088c412801914b90466007800d14c60e5408c817114b904660028897001a298c28e85d6811f00345a989d915f1003e09081190b0a00340078a45151a28c4011c35925c5003e08c8121011e077c006802314a2003c0bac4c900dd04860028897001a048408c808f03be00345288175054a2a7a0bac00d000a225c528858512850466047811902ea003403b8a3082eb001444b800d024347cc5464119811e0464037801905dd04660478119000a077c00c8022801f00340078a3c823340e48f9800d02322a7a082c7271e61027e00681e716a5023e047809f150e5094522409f811e077c0068646811f023c04f834d03be2a1c2fc8a30813f0034552834d104a28f2047c08f05de47cc037408f85de01bc0068aa5151a14744d34023811a00860068a3c80372bbc4128c0c802f061c190400d8e32008c0468017069200344ce87e50ac201bc7ce85210b950036011808d0e32068c006801b0de200840f283a3105a13d4172861d233219cc25f809e8043005c01188490046209438c800d1b6a005c1a4808d011e008425f8105100a2d342898b40820b2c945a7875316850086006806f100a292a00bc719004602340d18017133a1f9441b896b00dd005e011808d0e32068c00d8017097e008427a8303100a0a7200bc7190046068c00d82e5002d023e2bf84310a42041458e4075a1ae14b421287a10c521e32011c023001a006c03a871909ea0b9400a8061097e2bfc55d84b715d101d601183a30b3a003400d800500ea013c38c816d106e18740ba883907ea023c0908005112e15fc1c2833b0972089467385a90a361a9c23d86ef28f24aea090c6b7148a1e3c520408f803601d400288970e3218ec0278175062e15040c84023811e1c640118091002a267425f8db502420cb42898ac28243023c0118091002a01844ce8719097e00346da836312d20484339942508ba0f1c57340238e32023c0e380230fca0ae20e3c00d000a225c2c081c70c7628fc1038a5d0e2209da103c34f038f085c0024141a84a2b22047c00d00361c640478091002a26740108ab5158a2bbc25f8969038e2b8a047c01b0e32005c12580051465005e08f8318801b050400a8183002e20940478141002a1c6425f899d00c200342bc80e9040e1b2c1598b81171a144c1848e26802f050400a8719097e2674030800d0122023c1b3801706c62b2a1b3c08f0282024400a800d0e32267425f836715920cb44d88ac286cf023c0a08091002a00340308719133a12fc243857901d216141c483630d960c0c1af833b0f164ef4112875f21721934449436395ea10f457442b3869216141c493ed037e01e411287d302ee193428d880927361c8c2d4420786921604312911b044a1f342919041174e43e460e4141840e05020b8d0b7000905060b882b3000a050451582e9803202320b8c2b30282023c2c281710b0a0014517801905d228d2159c2b32072023c1a7c8b514b50ace04782178566225a0b8c349086206fc1d8806e8283085c2cc86cb009e0bbc00285790e320c0c1af8829206a45740b881410bc1085e037808f042e001431d8a5d086228da10bc08f00de40e4125863b0abe297442e8a86811f023c00a8217002e13d41a740178d9616640f186f10936435c296850f084a109c0298017017a18a4a5c878a869f085c04780150122006c3f28719060612fc14ec3830539085e0478021802a024400d80610e3226740108afe840f081c172408f811e13d410b4257946620945484217811e081c12b8019042d095e00d808d1465085e00d831700dd081e1d1859d0de2001439c85d4811f078c3788207011e166436582ef0936435c2968053084e02f42d884452159023e00d808f04ae0d3c38c85610d6e085a1a7c01b023e1c6418cc3191e1d095e10380050eda092c00d808f0a2a16a4418904104ad085e52c832b1465081e00d8217009e1c6418183830fca001408f8f0f1506041c1034217803616042cf806f042e11842d3883120821c644b58966842f085c1a6d03900090c5e31d8a90842f006c18b8833208a085a18bc2ef062d02664c7842701310cb60028ac085df0004027800484af)) (q (ReplayFast.packedGroup 6 0x126c72d80758d4e134202ac00f003600840bf807900de248403a401b801a00841118009003601542c1809306920e2c42087cf0fa61da4822880925c608e45a682250b52146c2e6409380aa160c00d800d0042088c0048b4925c61da441982390b4e30344828a8280ab006c0108009001a304c4248b528037003401082230346003c0658487012601d400d80cb001a0084111800f0ad60d7c1c5858300aa068c004819b1a0603dc052c0a507c5032e010800d0446006402f401b801a008411181a30012006400d407580aa003401082230012003c6128075118a2a3202ac0211242034a010c009001e008405f8af50002015403c8ab3284a039202ac021017e002457a800100aa2acc06580e589922bca065c021017e002402a9425156501560048021017e2bbc57a8001001e0154462872f0f522bca02ac02100a902fe0028091112d0086004806100424bfc518402180c2002451880d3004202fc03080e50716032c2bf800902962912065c38b001229140658a8481cb01840048a8281a70184004800d1519008601080bf89ba002400680bf02e20c9205fc061017e002449f8a82817f0024006863b184101d6004800d104a308202fc0091131015600482cd146100860048061148a080c543400b906620ec3b487d525c621044128b568013003400482230042002c02a805f090e129443f904507861bea02fc00d0446160c02f88c100690156004800b001e0034111802101de1fc4310806e80170024010800b00ea02fc48f800d0446121c2c185a70a36015205fc583123e08e445e88c116ad01d600580090042129443f88870ed21f549718841148d002e005800d0012088c0c8802080bf247c2d385a90a3611ec02ac4a503ce21fa005c00d0012088c0d180210b06003c00580610ad61cbc681835f123e08e425288870faa210461880f7008e0f8a005c3950b0600340058897123e08e42e4400b8a42002a01ac8251495002e0d187ff04ad002602a800b00420e54007805f001201d400a803522b21c9c18e85171f2a3ddc7c2825b07e20b745578323133101d61ca8a290ce2129409080be8013017c02a800b00420e54007816f00ea005401a91590e4e0c7428b8db51e623ddc7c28cc907e20b9c00440bf8b060bbc51a88f500dd01d65149425146d017e97f80558016008406980e500be015405f8075025e09bc5584075801e0034030858305ae16a423d81e501d619944a68ea721ba0dd4212868d0cd619fc4e1862700ea2aea05fc12f14510156010800b01a6039402f8055005202fa02ac00b001e008406980e500aa28a41018a3681cb00840028091112e039431d8191025e292a072c091025e218a069c39501a628cc55a8671094a005440890e510fe11ec28d8769206607c40a4841107e5034e1ca80910146291c338881108f61b0c28a405f872a160c006805f146a28a451981b704c6076c0d940a38122001444b8a4704062a42005c00f001605fc051834d003206b2051c00b001e05fc1cd8021072a07341808c5280170084007800b012200540309039090e028c05f8093918a024a05fc4a504de21fc1bb8ae681472bfc25288c510fe0ddc57e400b8042003c00580550c76028c1a680f30cca38a451b40a3801e008402a863b014605c451984ab1469028e18b84ab153101e6662825e80ab225c005c00d001628bc1378a328043003c010800d0446015403c80bf01a60184243803501464b8c3b8887911f1028e15e8b6f168e0bc42dc8177032a184c1b280e50c9a04dc15f80a31671034e006822314a227640ba40bf834600340b780d3020901e602a8021104a003411180bf00f2018424381c7070e0c14a1087cf16de14b40f3d04507b5071e006822316ba132461c4079801a30d42e78b6a80ab003c00680210446015407787f1207225745408c65052e20c43938db5286d015601082e9001e0084412800d0446068c5528c35070e01e42b5872f1a061934030835f128a015462541ad873615e41be908f231a20a414640d382ae05445b540bf801a29442e78a968043003401080bf01a62afc51e800d284a2c4403084c91629034e97f80bf0042034c1c38091000a225c2bf800d0c8e29440a5c4b904ed034e048800d152d02fe010800d00be030406980bf070e2a7c0658a5081a7003c3938344817f003402f8a968043003c00680bf02e2034c01080610ae20dbc58a40d3817e05c4060c00d00be28f205fc00f001a008c1a68b110c764cf458a887904be1f54581814b20722bb2011c00d00be0bbc037863b1549003e006800f0122005401180bf17262b0c2c180c1163a4b8c3b488330472169c4828b8c8183008c00680bf1726160c0078091158600540bf8b8901821f4c4048239171a018404c8b8e817f003c06980bf002a06461ca8671094a0486408887f08f624da069c0d3017e008c0078121104a2304591412182fe160c41288bd172d034e05f8023001e024400a80d302422ab42648091030701845654121801e008c05f818301a702446388ac8817f008c0078091002a00345678581017e2eac0698b2913b20642069c00d0046160405f8bab001e0244567801502fe06b404c8bae817f008c0078091001a2b3c11c883310761da43ea92e301822ca40bf8b9c8047003c2c280d3024202fc011800f01a604840e38397017e261c2c2800d03ce) (q (ReplayFast.packedGroup 6 0x3400594251622160c00480010026076c2ef814106b24f940f8903315ce1c9c066814f11460084326848e80270184048800d0b3e2c343ac92e318a21dc423088790e4e1b32007c0a505f5002e00080050026006400a84870012148406380910a36003c1ef83db01be105443c849f0faa4e3435986b101f225c4346872701aa0fe400585f516b1006600a84870012148c048800f0046023c2c1801916ae1c9c2ef88a3016604645914019871608ea009c005002a024400780611576004c37c933d0d4e4aac55c4013801a003c0488abf0b0621b443b88090b520b6c00d4005805e00040028013003250942c1803500de013c9718c510ed21dc441988790b521bec23d864d0992456c548404f899228da01ac51b0a4228dc142857507be0a1a017c001000a004c00c851b001e00245148521006a01bc1ef92ab0d4e1acc35886f910f21f5424080f910824e7452380d50efd0066002801305de01bc00c808d0b0623d451a4019811a003c51440138002001400c8079001e00343238a3d0a4205d2002c001005e004c02f80050a36002438a80bf127e003c02780a280bf00140048715000200bc00981db017e15fc28d805f0716270ca7a941f0e1219ac23d84e10d1a193437d84e710d9017e05f8013005e15fc47a8a8e809f15d405f857f009d004e009802f000202fc2bf851b001e00343238575009f0f7c14386c2802702fc00280090e2a15fc00687d10b5220ec3ea8012805f000428d802f00ea0014027805e80eb02fc28e800f1495017e1ef85fb090202748808ff5082900be000851b00f20014007800914920aac38a8a468047254c290893880330234060400b801e00345ae94cd157e24d419d85210f9e017c5b740018012000401780190b06002c0ed85a7106220cc3b492e327b60e4487287bf0cd60a542f2802280170064000801500160e4404040558cd6399a005c0010122006401785830722015419f809900120e7c0c480930226499c00780150b4e20cc00590450aea126c29680750df102660078225163d024e007822516b10156007840b1569006600c802f0002003c004800d1652177c02a40198032000401780910012003456780610bbe2c5202ac06116dd00be000805529f600ba040d0e50cd625943268487115100be01783970b0a024400780090b4e43945d9883102a619ac08083fd156a0a54969402f8b0a0774040802f0b4e05640a78021106101562c28001002a0244007800d00aa020401785a702a220cc58880610aea316458a4055801a53ec55f40238b06169c41990450ed200540488ac90aea50a40c1402190f641041cb8e1926fe4d8c656821d0205006e048800f00122ab403085df1575006636792e2800300042c180190b4e20cc3b490450df21a9c010806f2556006a010c055000300640118079004201bc2b7800080f3003c0068a508047008c05f885710661da482293e127be1be435385411f2e3db41aa82a68027003400940558afe0d6a011c0bf0afe00140078009001a169c418883b10f61f5449a871505d5008600689d91479006601185830b4e20c443d8019192e01e200cc0230b06169c41d87d5106221ec0108935192e02fc00c800f00162ad2011c08f0046023c00680bf0126015413f40238046160403c4093811e002400280bf06f6168442b408f801e00345b588250c7602fc55f4079817e003c2d388330ed203ec81940558afe0e142054023801a27641018b1080430bbc037857f0b4e20c443d8c970045006e046800f017e225c06d40198b8e2592007c0550012003400782230032006c05a80210b0617c2010c00d0041006e00d8019001e0d24006822300f2160c1c586a50cd61204a5f93bc80f300344128baa80ef045498a4021904a2a9200dc00f0b0a05a400cc00d001e088c00c80770036003c4128021001a088c0bf818912ba01e452e4077801e008429d801a80bf1eb497291fb2555008600d800f104a0034111802100be0064006800f0446002405a851b0b06068c2cf8461172e01dc326828b0df501de24380e90af2251422d868d07c2109433580691256417a02fc019152100860108055801a01dc00740218036259432685830b4e20c4004800d001e088c13088250346095c5f780e9090e02d44a28b97198e0b6c13a401b801213e4007800d104a01dc61a400f8012003c0488021002a006c05a88890d5e0064564402180420ecc00dc01b0042003c00a817f0122002457f85df158a0264048858315fa0a2c99e4021801e024400a800d00362c5401086af01322c42010c00f012200340bf88891605006e030800f801e006c010806f000201e45158019001a28f41cb8583146e0ca499e40218036003c010880b14550086007800d23e628f200dc00f1466006c0378001003217fc51b401b801e003451e893f1465003e0048005017e1ce438a800f00360e2c01090390d7e3224a694021801e47cc05f401ba3e62962007c009000a02fc39c800d14c640e40c387d1095d002602a801b001a008411181a30012003c04785830e4e024c4ec92e302a21da441985a908f6017c2e18f311f2a0c7428b816f1eee3e1412d811d1781017e010809313b20034111817500bd024e02a801b004200245228061104a2d3c1038b4c811f015400d800d0042088c0d18009001e023c6128b53013e0bc429681510aea) (ReplayFast.packedGroup 6 0x12fc1168d0b055a2fa203ec0010e322e8c4ce84bf1722144c5c2407980024bf403c807d18922ea4000822d1a160ab460f824b180101f6000947300024b3403f8bad180a092c03e407f8d5e056c24985870e8a180a03cc00125fa01e45d68c431892267403ed3db1902308a03cc001191a2ea461f899d045a307a02cc019006b1c64091892e80330064008803500024bf403c8b71189e311c626892302b61abc604805917be0c743b0830d04523f9479a86d50dc207047a84079a5fa01e44968c8d00022f5c61f8109090e01f460f4079a5fa01fa02cc48711fd00d6000801125fa00d45b88c4f176252646264035a5fa00640088035125a50940008c49175230fc479808f180100d60008b6d0fae2c9a00cc00125fa004403c805928fe00d45b88c4f189a076c00c4035800201fc01a93d7189100d601a93d7000204243288c1f0f36300203fc00116da09f45b44059800251cc02c8b71189e3134210808c80b300047aa94730b1a0164a0f9425267e1afc624405980022db402c8b6880f310ac055934924f223a202cc4210da64cf2008c0010122150497e809300f251fc000807f17be311c491831d00b230240088c270452093c3ec407f800201fc5ed8c430212248c02c8c2280ff000404c807f124601645f48bc3061a1fda03fc00100fe306204cc0010e0626fc5e88923177501e600092fd0122024c04c8bdf188e248c18e80791811026600092fd1eaa024404c8093127e00045ed8c43068e248c18e8fe1277a0aec6024099800202a45b14093800215045db80a1029205dc04d80991eaa024c16f91a6812700040498ba2813700045b18093890e0132048c00125fa15040488093070a076c215809928fe01fc04d8c27113a313c5ef8587084212f43da87fd061e13bc197409b8002026c5ed81091845026e0008541015a026c246865108ca2fa204dc001015a15143818bbb091a10da03fc39f022612b44c8879b00fe04b42ad8551054622ea04cc541176e057c0b3861310a5024e0008f550a82024c5d68bb10d7e0cec4dc8c97066221fc44081770f5a1ee405094a716f6096c493831e81270b7c1eb409180024bf45b88b6d0a8202443288c9706622d1444381770f361f540508b51059e2cda048c00125fa0244593404d976e0134050409180024bf45b887d716d9023e2c4838b03b6069c820887b26fe3864656936309de245a046c6350c0901f663f818b12b501e6186945e809f01f47fa4019884218d43d5936c802b000401f801500de023454e808f009e2aac00c886d10f6129454585af00f1013e0008a7f002a013c037408d800200fc53f801500de0244555804f8e6a1f9438c8a61009e0e14545896903ba0a5c083808c8123000400a806f007e29fc1c5858d21e221b443d870b094a19ac54585af00f207e40b9938480f3000455186af067601e2047c16525c9023633592a28047005403793a500464e8a044c001267a3002042c58f1a9902069b894a680f3000454a8a7f14c20064551838503ba21cc43c87010f5e18ba03ac0010e023002030c00128ea2fca02fc0011135013e0008a9514fe0c24545403fa5fe00be00a806f0a6e013c00a806f005e1ce414f872b06fe14dc01f819920d20b2c06e805f06aa0184158811b09d901861fd809d105d017e00a806f0f961f1201fc01500de0dfc29b803f00be05740e0866703f614d43aa405f8e560dfc81a81f5101e199a01fc01500de1cac1bf81f90a6e1f2c3e280dd03ea05240008a950676017a017c37f03f200fc044802f06aa00045458a9514e20c2c03c402f802a01bc017803f03324e8c1b593a5287a0dfc29b946901d900fe00a806f0a6e00fc027c593090900fe00a806f005e1b2c1d281990e560dfc0fc8537023e1a6c3f1806106aa477c03a804f007e40d40e785510a2210244bf407980022a2c54a946f154501d600a806f003a087c04240618002005403787e30f9607440ea802d0292026ca3f805e805f00540378787023e0054037872b0d361f8c29b866727360dfc81a8535005d017e000934d1545013e1bf81e302c6057401785690f8d00fe1bf85530946091c2b2401980020062017c16302ba18da00ac5ab002a1ba4017403580022f5c13e8bde805f00040098015067600bc53f8035153a051c530818728d62aac38c82550ac229c435b830d066900d600083850cae19449978aab061a1c6412a8a70805f000400a873904962984a358aaa80530d543774027a47a1be2011c35f1b99005600a808900022a2c0008023070e00540138aab06761afc4df854b14fe21b485b8018804f00043788027233216741d18719153a05dc729861d06764e1435b803f15460ccc53f86af014e1eda011c001002a0eec54a4019a67a2a8a00ad163000229848b18001151608b400a4017852e041c007c1dd001d00568b192ff0027000454a400f8ea21dd46a7400d8b16005a005c48701d619942dd813301e2042c07b4009873e083c1098115022e156c2a884d4800b0d7c10940018002146c00280150016198400c800b001a31442c192e30ee221e437d864d00120014000942500260d6400d8015001e2e5a00dc72711450036005801925c61dc443c86fb0c9a0004002942503b60054048800d0052228c1e6872708ba30d200cc0050122002ca12801503b6006457e802908ba2b9a00cc0050122)))) (q (q (ReplayFast.packedGroup 6 0x70408a80c303760e042e180a88043024400b8021022a00e411f807f0161047e19b806e81634bfc009839f016202a418687f7019f4e8c03740b18162510203fc03901224bfc009838b0b1a032c08a832712121c2201cd2ff00f2024400b802125fe004c2d7806f0d7e325c30488808043032c0ed809103820e544838114802f005c97f82b6802f048c01c8091002e069c06580130b22076c03c942500fe4fb40df86d1019e1f3409c80208073005c0d382b7019600e409181e900260b4c0ed811f0b1e108408390f90eea1da43e193db031215044028f0900de138464841e986a60db43a381148073005c0d38123019607043f2824b00de1d9408a401780721c6400b83c90381005e0658039056e048c00b801321f21dd43b493db031207a4116806e802f0e4c1a985eb0e8e01bc00b8114829f4f6c83b861680730adc065809102464bfc00981db284a01e403f93ed0da21f3401c814f00410ade06580a702460adc15d82bd0b2a0ae215ec013100a14a404842bb831232943b390410572323400942b98bd6461404842b7856e0e3c09142b78246029ca7b806e84eb0a5414b808f065e0e7c13a42b3870a4cbc3fb86570119020621c883880530d542729349005208fc11386ed0d4e1adc0408798856300c403442ad891a02bc03281350d221a4c089810f0846174a127c2d30616093c70642ab8b36043c87942a78212202c06f42a5871e07743df829527ed0a26144812085471b7c8e0429d91a6244c13288cc851b08d48b88049026d0a2e322874b0cfd0a263c88172850f0a1c04e839501350a1e1c58387011d0a160d6879102e109fe00981c1061602a2108c59b0b5a084213bd32d18f909d611f8cd8804316440104273813a26f40d94267870a02741c9812e84c721b443b90410e8635349c881f0825304a49054261811a071c49081668443245430941fd895a154466d41638442165c2b9827302c6184c50941cd8a3e07f2012d163004a037c08481cd04c603ea0e6c15120661d9c8208191011a2014698816683230544819924d0ecd009606f80250a36458c130826301f6064413385c3016e00dc14480ee8323037c97181a305ca023406f82630ed61ebc3b387b510f609840e6851b072213a430a824703221a9c30088190dca1adc355858d0c721c32131c33f27ad0096131854304ea098c06f826102a2099c2e180ef022a02dc1df81b70a2e25d41208237004a3ce213ac263034614f40b742678206037c1c08c5101860232131c0df02a2068c793816f04c6165c27e426381be3edc130c7190e4e0234628810284bf05ec170425b8b1e242a0fec34902ae2f7206fd16301bd07e64288c8f18ee099c63d405d9016048c1c781dd06fa0174053803f03f204540c486af267a21b443987bf0f5e0a5c0a181c120de02a202ec05d0e420e741be880b02461e440c4857702f6068c2f5913b033a02a429c811503fa08a47a9405d8f2206240d1880b02460df412a806f0a5a1c9c2e192d5015245e40e0811f020e017212bc33f0d5e4b8212ac0a712420242123c151285509160d6810703a908ee00c83568473181c349422584820272111c361241100060008e20843f0004a134217800222aa107c0010f1102ee00080ba840f00047024203800251fa0fdc0011ea907d6000947283cf000486a41e3800249620eac0011599073600089ba838f000457541c38002231a0e0c001151506de0008be8836700045c841ad80022bda0d3c0011539066e000847e83230004292418980022a8a0c1c001187d05fe0008ba882eb00045874173800230ca0b8c001183d059e0008c0482cb00045d6416180022db20acc0011885054e0008c3682970004627414780022c9a0a0c001174504be0008b9a82470004530412180022c0208ec0011859046e0008b128233000458b411780022af208ac00114fd04260008b84820b00045fd410380022fca07dc001180103de0008adc81e700045ed40f180022f0a077c001177503b60008b7a81cb00045e540df80022d1206ec00116b5036e0008b7081a7000449e40d180022d8a066c00116d1032e0008a4e818300045ef40bf80022f5a05ac001166d02ae0008bd08153000453840a7800228ea052c0011831028e0008b50813f0004611409d8002304204dc001187502660008bb081270004623409180022aaa047c001184d02360008c0880ff0e2c7f0407d8de61bd403d407980020cec54a406b86be48a2006c001003200d45cd8c3718220e4c035800d002e2fca006c001182230dc5cd80010e3212fc616800d0926070c619406b8002006461b80351736304436b8c3a806b000400c8c37139e00046088001006a30ec33882b71796019e2a38059891a013200cc00100321c6497e805928e6019c5b68b2700fa01e45b481c30e320584035407d80021c6403c8b63084218d443688af0c2d01e600083890e32267425f8b51002e2d12033c00100b24bf400c8079070a150438c947300fa0234621806703863012033c0010cae034403393c900fe2f6a046c0010e32267425f8c230a26301203ec05925fa006403c871900fa02340e180010e3208b46858c91055a1adc2b08be8811b00041c285410e3202340e18b84811b000432b80d100ce4f245bd807f8d4e00a203ec00128e601f403f822d1a160ab460c824b17f501fe0008719133a) (q (ReplayFast.packedGroup 6 0x2ec3f8801303ea075410380b30cd6430c44a935b020250020a5c4510175051614e8271244d04e609c813f237602ea09fc13f027205140e3814b035a0a5c0ea800102360914007414b817626740044145827202ec06c8008827f04e405d85fd05c904e68b18118825b0d5c7c34123891a12240044037867e00da024c423051d011602280490445047e35f809a822b421496441138026029206ac025038d033e37e886d10ee41043a18ca51c8e032e8b1817e817b21ec05e40c5883a131420c40bd894a036a05bc0e501ee03cc22a80ec814f06cc22a809e812302b4134406b86d64fc40354089a2c6020e0568008801f0e3c007407582ba058a00cc3a70031015e283814480ab0e34102405384b2235201bc33b067a2b5200ec01d02d500068b180090fca0002014c1d52842051a001c12f0242009c06e40018006000440285370d961c6425f803712d20c0c372835f06d602b49e186630d060c6a000c4f50002075401480030b321b2c4248791028e05fc2bb852d230e014c85c81f2800300a400081ad0692163c402817121f61abca2e400189ea000c01480010e3212fc35c80ba8053000c2f5809d0bd613d40978719100a0c0c0b9835f06d61abc0148121006e4c3c10192e901b900a619f817b02ae5124475400389ea17ac0018029025e027408181dd052e201401b8173024250dc3578157067e4a52014c4f50052015402b81090e1e071a02bc055005213d40008719100a25a433580570fbe075202bc30904be05fc35781570f090156001803786aa1c64237402989ea17ac01c833b000614dc38c8028800713d42f5820304ce020c01e803726621c04353800302e100de041803d0bd613d402b8267040614dc8bc85990d9600dc2f584f504ce080c3808088806f14dc03a80ef2312014401b8e0d038a015413540898a8a09dc3268719100a1a4c2438182810717ac02b853722f2039404e8103044a0c1c38c8ffe80af13d42f5835700ae1404128825c80af03dc07280ed01e2097c01ec217036e0c2c077403984e606b2016c29f06f60e641bc4015892600e2003c0070802101400a81350011001e20090a505f2001c34640158c1e015c04184010c6242a48a28530800f18c48e5803d24f2113c85282f305ee001c02b8cd30c1e18c400a855b005a08f4162865e802b001c00a40778a0a142c221403d80ee130c048800700ae334c200860f214a0be417b823d014e00b66698083005a00f40628009011215b2053c13f05861a3203bc4db0506101420183df00ed02461ef840309b60a0c20284cd00ed022631880830b2642a203bc1d7034202ea037c0b90591015606f810901de0e241a0817d075a059c3e687cf0a6e41140448c590936154438c8cc10119009e0a8838f02f6163c8d340179fea1a3200ac4a101a9004e05b801318fe05dc2ef811324164b2c00a806e8027177c63f92cb022626440094015a596177c089920b002e4b2c1a181a3022631fc0bb85df2416005447681fd04c201540a58093004e0c3415940558226482c96585df034607f413088ed06860e141cf90490afa31fc0bb892102b243c4436887b0f6a1c2c02a832e804f044c90592cb070a31fc0bb85df03fe052c04982b30cae43c443687b5287609d419786c10f7e08fc0f082310eba345c3408d06802b0054013806f82420464198811a804f212400bc1531242026a00ac0dd01b60cc40b04013825a062c0c781c9006900260138013002e06240048015194e029a00bc077004e004c0048015014e0d240e184a9017a048c81c81dd08624fb40d3806f0f9a1f3c3ea904110f6411440280910b2232b49bf86a502f2186c3368016817b002406580270026005405e800903de01da065c009040201de00480270026033c00a8077017b09540374077819e024401380090026005405380771956062203bc0270026033c048838b019604540048015014e0d2424d811f02ee0eb42b187cd034e41049bf8123032e065403b802d017a0fac29690ac823f00240138013019e02441c58015014e0d241d687cd10f6163499f86b72846009c00980cf0122002400a80a70a52048a067c0cb004e004c0048015014e0d24067812308624fb403787cd0f6a166401380090026005405385490e2d033e41b80cb822a070406780270026002400a80a7069231f43e6887b094a032c04840cf804e004c1c38009002a029c1a48ccf0245032e00480270026005417240c38cba19cc34740b186ae3b32008c3a704f2131c00840a986960d24072407f843e045c0ad8174805f4c4401740798b0e180a02ec135001100e6210933326a1005e30186f90d2e005a013c05d001100860a392c902fd005e3ca86ad0c7d002600b8021035201e40658017004200e403f809100260e140ed93d70312150400481c1094a21fc4408887208a1d443dc87d50df2349c353827f05aa0d548654009873e00243538027019d00262a085af023e002203fc07f0496070203fd20b020246640bb801305a620e4416816d0e3219ac1fa861d015209fc35b82ec8073008400b81a90196029c00b801305ca31440484021819600840538039012201fc628801280ff0454010803901220e4406580a703b605448ac80a90452091c3d587b10f5e1efc3a1887303da0ad437d403985ca005a010c021002e0e8c38c859d0e261adc416866b106e) (ReplayFast.packedGroup 6 0xfdc0d480e4806b0014005800900264bfc006820304f24f5c05f402f800a0024091801300f2003c017803504f21cd41468f6500c202d401e402f8012004c03c800f04060d5c03a8053005e0024009800f000a002c030838507ed01e697f800902460a340028727077e0ce406a8005001601d4004801311fa08a499b81ac80eb0024002800b03b6004c07780f101ee0a5ca19407392e212744c64071a6161a4a036d041071e34fa012c2a703d6009202dc30d07561f3c82290f10126050465c811280af03c404781a9037206ca025c38f03f604ba023c09b0ce20272021c88f011d00fe0bd812e807b03bc078826f018100de38c8ddd0d2200c42f18558803f000400f87190235007e37f813f007a211401b8001003e266c133803f08c204bc12d8172807f00fc387810902ca0a5c065851f0a9900fe04f8171039a06ca01ec001003e1bfc01f80010032002c00f92ff025e05cca4c8152806f00dc01e814b0086007c000824b006e1bfc09f803d04ce081c023804b0dfe04fc10381650bce1d8c09d404b8b1e055c5ec4047807a00dc37f813f0496007c06581730e1e05c2021c01f049600f401b86ff027e0364000819d040e118402180e7008e3d1418580650c19011e04f817103661f6c05240438002007c37f803f827e0674103816f043e3c4a01ec0370dfe04fc125801f000206741038845045600ac1dc800b02de087c1288f1723d60bd478a82650c1900de1d792ff0002092c006402381861564348401f8012482c08587190c3a466402b80ff0ce616740f286f1003e1c641568004803f17f42144015a28e012a002c015000a202c00f81e7004640e401e812c805f03dc11481c680470054004401f8116002200ac05b000b202c00f8015005e165c2b9802300ea21ac81a80e101ae06ac0024015803e00fc00a803d0011005600f880b0012004c05184c700da35f400a80371f1a010c08280fb036e059c24982cf0faa01e2021c6570a26029201bd3591eca02d4040910c802b02ac05f80ef01e6161c3578014803f007c4058357006e3e1a00fc01f22c6002200fc04701ce00f400f80730429007e02380e70086021c070803d01ae007c039918e803f15cc81a8219041a007a01ec0130079010e023807101ce004c021803d807a028a021c80b0ae6010c05040719016002403880a1806e02c2023d163001202ec4058013008e028405480a3007a04b2023c5970ae64ad44358a1306be042c10c80472669010e021812b042a463c0cf903480e7049c1ec407180e201cc1ea923110d501c62cb918f042601c41af9242816b004c143803d04521e8c07d40a39016004c0728103013a0c1c0308f6503ee4b0491092b70aee09b43578172807f00fc050d0391016526c2798555029202ec05480a1269a02fa050c0130aaa13cca4d880b0ebe0d5c144824f0509013e348804f083101562e88232802303b406081df01e1003e01e809d02060c1c072400b8016051c2c7800f01ba002402a80df02d2045c0518161015a00440c9818d01721692008c011110e1f5443f87ad001e0374004800b028e163c0b48117015a028c0b085370712028442c81cf016a0ce40a483ab0c220c7c26d85bc8023003c06e80090016051c2c78169022e02b400880db0712015406f870b0cd6248c09181af01a21a341e984210c9a1bec43a87ef23521102051c01101b6003c06e80090016051c2c780bc8023003c06e80090016051c2c78169022e000400c400b81a6036c0048013014619c400780dd094a04a4441874110fe41142c6805501be4cf40668011022e24840b0859b0556002c24d852d01a2201c21083ef08e211e423d8101042104a6007833b01b9034e004801300aa037c38c82c702da20e4094822f049202d2003c4e526921074003841e80ab003c06e80d3000201540a380db0a52045c0fa8009070a0cec0ac80cd02aa11cc0514159801e037419d80d3000201540a380db0a52045c29b8009070a1c049a6830d02922edc05a41558002036c007814d02b203420a6c49b0a6e121c4ad815f031a0b8c15181d081a701540a381f5001e03740b080d30e320cec95885130d6e158405141438012046e0598853009e1842069c055028e05842c58009001e037406d80bd82d2325c08b88850ef6112c6a74055801e037419d800f01ba002400980a306120e142a283ab01a21f342fe80bc801f002400780a30026051c2c7805525fe045a02ac009001e028c0098147071e07d41cc805501be034c0d1833f02f60cac87d82a50eea1ddc3bd87ab0ea21ee4442829505360a64197823f0c460bf408d866b016a4d8c1a880db0e3a00040ce8f5a82370cfc114814304860c7c34e8155029a1a22007c00900aa037c169800e80ab4bfc08b81a9028e0cfc0ad80a302ba036c08d8055016a0d447c3411b828e046c13d918482bb056c051871d07720004a0680b502c206940a3415b82b6092c06d415b8012004c0a3838f25fe045c08d8399067e46143bb87b9065e08fc779410784520c1c029400f801e028c154872722b202d411b88fc801f028c390800f01fe187433586b703760ab405a400f8146051c08382970002003c0b041598026051ca7880dc82970cec19f8120823705ec0a340fd8e4e052c0e3811b01fa05640d640fd827e1b5c0ea880b01fa045a0acc0090732046c09f86bf0b0e))) (q (ReplayFast.packedGroup 6 0x4e00487f10e4e4bfc0088007063a12fc00981ad01ee23f40e34013801600440038013002e00940dc808c802f002c00288fd0452010c0d940158246456a009c00501da064406040118012048c0088d5900360032008c1230c9a377400692ff0e4e072c005801101fa004c0a890330d4e492a009c1231bba003497f801101fa001410387270396002c19f8cf70a36004c00880090246377400687270c9a00ec059879700e6015401886e500fa19a407c86a10059004e0918ddd001a4bfc00880fd067e0052008c1231bba003439381cb00164bfc32680130d2200c433c80108027048c6ee800d0e4e1a440098339002a14b40918ddd001a1c9c0e5800b0c9a191437280690472135c0a4846a802b048c6ee800d25fe1c9c0e5807f001640cc3b3864d0ee221e400a8399000a095c15280ca802b185c0ba4013824637748ab800c8023001435381b1019e053c0ba4007800e0e9c008800900ce048c00e801f0e3200040de80310362004c00a807b002e1b6c02a40178012019c00383a7003a1c640918031037a115c00f40158012048c0338007074e007438c8031003e06f4362845680271c6401b86c50dcd001e8ac800900ce048c002812f0242001c0a581dd007a1c640008ddd013a23ac16080288023048c34987270e320036004801500ce080c0068009000e005400b83ad0f9a41042258084801b00e400280070066083c076800d0012048c00a8017002220d40058135026e044408680c901c6006400287e3022a032c29b883c8023001404c800902120c3402d83ab0fee1f3c0b287690012048c0028137019203a40a68020801b001c0068005013206cc019800501da083c009400d8012048c003801500220034017800b29761f343e790410ed202140f881010192020c098400d802a020c0088123000e00cc01f800d0082107c6658eda808303bc0788063018100fe2a3801480670024033801480230054004801100ce003a008c015000e0024091802f003214dc02c8009002a048c01789230016080c008402f81ce262409b4011802a001c017858f03ba005c002855727da3a4400881bf0d7a1f343e7830b030a060410e876911720292017c0090246023c184830b011a03043c183cf0015001e0048123000a04bc0038153005e005403380331a9e040402e8039801202b400a4033800a04bc0038153030e047c00b87770f72080c1994007802a002429b8059002a00bc0038123001605cc0048203022a03240568136800f00240918007010618441fd803901e9001e0048041000e02b429b81230066142c28481d30dbe00c499584568067184400440078012048c29b8083000e0024041853701ca00cc0fc81450a6e06bc1f38091098200fc36a939a8083011c0044033893600cc0204047a08e154429b84d70246126c1f283e7089200fc8c481b5056100fe05681230fc600e69578852805f0054004802f007201440b94039805e005400b80050012048c29b804d04061abc01c8835261e039c1504039800a04bc0ee8009020601841468643055e0d72017c09b02a600bc13e8172805f002400a809b000a04bc36b809d106a040c4aa865102390056002801d013604bc00a91f302a5005600e8121007a0014097809b0096005c004802f0cd6011c3388123002a0964057868d062619343d387a50ff6212c29993bb0b8a107c20e83d30c0e01f401c86fb10da21d401f86548073193401d8123023a066c03b8f5e802b007404d802f024619ac2c68121007a00140978017002a040410587750ef6411444287090d6e14cc346864d0dee1a9c1ab86ea802b002400e802f0246011c33582ff026a04cc8d984db019217442ed868d0a66193420a82d108a60054005949b0cd100be00e8121007a0014097905f01350076024801d0246052c74b86a8803b002409180050c9a007400580490df616341318c5103a9007600e804b000a01248b681d5038e018c1868039005e02ec004814b00a605d427f934c80a7002405d80c701d2048c04b85b0803b199405d8017137a0072025c1230092163400b800500960484097805310da0a04442877b2309014e090803d000a04bc01f8f88809701242c68049002e349c3e687cf10f641141404049800a026c04c89bd023100fe2c6904110f64c5c105403d800a00fa01ac69307961cc4886402f81ee001407680e50a520302014c005040e16ca00ec005001200a43c8949b0195005e002804a80270c2c65c400da14a35fc20e4005800a00240918013002e04d409b800d0521005e00480af0009004e0048013000a048c29982ad015e019412686d9044204d2009c0050012048c00982ad015e019409a810f003a1b8c20e8017214a012200ec0af024624a4006c92505250016017800d0352002447980bb000a002c0918013058e0a1c00e942101c90076017800d035200240098123058e0a1c10188f301760074002800b03b6508404e809b28660b6489f93d702a600d44488172806b003401781a906ae080c00488f3017600140058c95044e4cda006c02f000a002400992ff001a4e9401a93a326ca0d7c1e5812500d500760028009002600f400e92ff001a4e949b280890795007601e8009005e23cc002800b0246004c05d81a904060d5c163828702a20fdc79f8225003a3b7201ec009005e23cc002800b002603c41c680350176) (q (ReplayFast.packedGroup 4 0x2c06480030202001c07681f100da1d9a006c0090246000409b80030022001c4bd8867083210740ec868c8007000434f80088003003c00980070012048c002800d003e1c6400080c3086a04f400a86b1226a0c541b08371008a01c403782530dce025411d8002802b1c6421a8022801f001c0098011001e00240918005002e006c37f8719000200740f381390032029c00a8cc7046a488402787f2802b00147b2805f08aa005200ec01b00021c640a1401b8026003200cc017002600440038123013a040c47e8107198e4d649108c57083d005e00380130022001407280ed0082001c0098011001e002438c80010236004c003800503ce02da009c0090026007c00b87270456048c06184350411005e0038013108a002c00281f500224bfc37f81390056009c0d9802500be054414b87e080271c9c00480130165005647e81668027002497f8011000e0014335801301fa081c8ab8339002a005c188800b00ae078c00d80190372059200cc2410031006e002809905be0f4200cd0ff28c5005e003866b0026455c19c801500224c7439381230069005600280ed01822284079401380260054008828b002a0664393864100120c44005801506f6198c3268727000e048c35386fd10ee1d0c0f880c9002e51c410d80c500d6502a00bc0110bb9) (ReplayFast.packedGroup 1 0x3024600142e08000800b150c00040038e4a00060018001001a0f2a001c01d001e00240918001026e03ac05d800501ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38531 : (runProg 6 (evenMask 217) (s38531,get4 s38531 0) p38531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h27 h39 h46 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u25 := (R u29 (R u27 (R u26 Z1255 26) 27) 29)
  have good : Claims4 f s38531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R Z7582 u116 116),(R u1 Z3 1)⟩,⟨Z741,Z4597,Z741,Z741⟩,⟨(R u100 Z1845 100),Z5489,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1009,(R Z4812 u8 8),Z1009,Z1009⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5988,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u120 Z2868 120),(R Z6600 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5007,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,Z6144,Z2225,Z2225⟩,⟨Z3228,(R (R Z7053 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨(R u27 Z524 27),Z4270,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5215,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3489,(R (R Z7419 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,Z7750,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5571,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2589 49),(R Z6482 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z178,(R Z3990 u8 8),Z178,Z178⟩,⟨(R u93 Z1076 93),(R Z4883 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),Z6024,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6652 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4130,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R u26 (R Z1329 u25 25) 26) u30 30),Z5064,(R (R u26 (R Z1329 u25 25) 26) u30 30),(R (R u26 (R Z1329 u25 25) 26) u30 30)⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨(R u120 Z3299 120),(R (R Z7192 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z563 u91 91),Z4311,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1594 93),Z5279,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2440,Z2440⟩,⟨Z3545,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z941 27),(R Z4752 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1949 u46 46),Z5801,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u49 Z2682 49),(R Z6532 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4025 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u30 30),Z4922,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2170,Z6066,Z2170,Z2170⟩,⟨(R u27 Z3019 27),(R Z6700 u64 64),(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R u65 Z441 65),Z4171,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1418 27),Z5095,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u124 Z2284 124),Z6220,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3335,(R Z7242 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z594,Z4352,Z594,Z594⟩,⟨(R (R Z1658 u80 80) u88 88),Z5334,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),(R Z6356 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3591,(R (R Z7481 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,(R Z4779 u8 8),Z993,Z993⟩,⟨(R u39 Z1978 39),Z5954,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2772 120),Z6562,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨Z2192,Z6106,Z2192,Z2192⟩,⟨(R u124 Z3094 124),Z6811,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z492,Z4217,Z492,Z492⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6262,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,(R Z7382 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4520,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u100 Z1750 100),Z5420,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2514 113),Z6414,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3641,(R (R Z7506 u88 88) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R (R Z7637 u88 88) u116 116),(R u1 Z11 1)⟩,⟨(R Z748 u16 16),Z4603,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1851 100),Z5502,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2555 113),(R Z6458 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z162 u8 8),(R Z3974 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,(R Z4820 u8 8),Z1029,Z1029⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5996,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6614,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4103,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,Z5024,Z1203,Z1203⟩,⟨Z2232,Z6150,Z2232,Z2232⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7075 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z534,Z4285,Z534,Z534⟩,⟨(R u29 Z1556 29),Z5224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7781 u64 64),(R u65 Z31 65)⟩,⟨(R u26 Z894 26),(R Z4733 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6494,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3996 u8 8),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1095,(R Z4893 u8 8),Z1095,Z1095⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨(R u62 Z2952 62),(R Z6660 u116 116),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,⟨(R u27 Z1370 27),Z5072,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2269,(R Z6188 u88 88),Z2269,Z2269⟩,⟨(R u124 Z3309 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z569,Z4316,Z569,Z569⟩,⟨(R (R Z1627 u16 16) u30 30),Z5293,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3551,(R (R Z7459 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z968,(R Z4759 u8 8),Z968,Z968⟩,⟨Z1962,Z5838,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6540,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4031 u8 8),Z247,Z247⟩,⟨(R Z1142 u88 88),Z4930,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨(R u124 Z3030 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨(R u26 Z1425 26),Z5104,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2302 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4377,Z606,Z606⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5367,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),Z6374,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3596,(R (R Z7486 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,(R Z4788 u8 8),Z997,Z997⟩,⟨(R u39 Z1987 39),Z5964,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2785 u126 126),Z6574,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,⟨Z1167,Z4960,Z1167,Z1167⟩,⟨Z2199,Z6114,Z2199,Z2199⟩,⟨(R u124 Z3101 124),(R (R Z6823 u88 88) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z503,Z4228,Z503,Z503⟩,⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6272 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R Z7402 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4530,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,(R (R Z7511 u64 64) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R (R Z7672 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z4651,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1859 100),Z5537,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2575,(R Z6466 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z3979 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4852 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2083,(R Z6008 u116 116),Z2083,Z2083⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z6630 u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z332,Z4119,Z332,Z332⟩,⟨(R (R Z1225 u8 8) u56 56),Z5041,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2237,Z6158,Z2237,Z2237⟩,⟨Z3259,(R Z7106 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z545,Z4290,Z545,Z545⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5230,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u45 Z2398 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3506,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R Z4737 u8 8),Z925,Z925⟩,⟨Z1934,Z5732,Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6504,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4008 u8 8),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1101,Z4906,Z1101,Z1101⟩,⟨Z2150,(R (R Z6042 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z2975 124),(R (R Z6672 u64 64) u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4156,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 (R Z1382 u25 25) 27),Z5079,(R u27 (R Z1382 u25 25) 27),(R u27 (R Z1382 u25 25) 27)⟩,⟨(R u124 Z2274 124),Z6198,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3319,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z579,Z4334,Z579,Z579⟩,⟨(R (R Z1631 u16 16) u64 64),Z5306,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2469,(R (R Z6342 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3569,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u91 91),(R Z4767 u8 8),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1968,Z5874,Z1968,Z1968⟩,⟨(R u62 Z2743 62),(R Z6548 u116 116),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z267,(R Z4048 u8 8),Z267,Z267⟩,⟨(R Z1147 u88 88),Z4937,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2183,Z6084,Z2183,Z2183⟩,⟨(R u124 Z3079 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4194,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u124 Z1457 124),Z5110,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z6244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3366,(R Z7308 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R Z614 u80 80),Z4395,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5385,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,Z7492,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R Z4794 u8 8),Z1001,Z1001⟩,⟨(R u39 Z1998 39),(R (R Z5972 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2807 39),Z6582,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z292,Z4077,Z292,Z292⟩,⟨Z1173,Z4970,Z1173,Z1173⟩,⟨Z2206,(R Z6124 u88 88),Z2206,Z2206⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6863 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z509 u90 90),Z4235,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1493 93),Z5186,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6284,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z7406 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4535,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u39 Z1782 39),Z5458,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,(R Z7546 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7734,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5554,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2579 49),(R Z6474 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3984 u8 8),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u29 Z1050 29),(R Z4869 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2107,Z6016,Z2107,Z2107⟩,⟨(R u49 Z2907 49),Z6640,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z347,Z4124,Z347,Z347⟩,⟨(R u26 Z1321 26),Z5057,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7185,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4294,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3528,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z4745 u8 8),Z932,Z932⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨(R (R Z2651 u36 36) u56 56),Z6518,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4016 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1108,Z4914,Z1108,Z1108⟩,⟨(R Z2157 u46 46),(R Z6054 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3011,(R Z6688 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5087,Z1413,Z1413⟩,⟨(R u100 Z2279 100),Z6208,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3327,(R Z7215 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z586 u16 16),Z4347,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1654 u88 88),Z5321,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2478,Z2478⟩,⟨Z3575,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,⟨Z989,(R Z4773 u8 8),Z989,Z989⟩,⟨Z1973,Z5910,Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6556,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,Z4053,Z276,Z276⟩,⟨Z1152,Z4945,Z1152,Z1152⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨(R u124 Z3085 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4199,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6254,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,(R (R Z7342 u64 64) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R Z1735 u36 36),Z5402,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2510 113),(R Z6404 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R Z7501 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R Z4804 u8 8),Z1005,Z1005⟩,⟨(R u39 Z2003 39),Z5980,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2820 120),Z6590,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z296,Z4086,Z296,Z296⟩,⟨Z1193,Z4978,Z1193,Z1193⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,Z4254,Z513,Z513⟩,⟨(R u93 Z1499 93),Z5202,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3464,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z720 u80 80),Z4552,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u100 Z1799 100),Z5475,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2527 49),Z6438,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3684,(R Z7570 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R Z7611 u64 64),(R u1 Z6 1)⟩,⟨Z742,Z4599,Z742,Z742⟩,⟨(R u100 Z1846 100),Z5493,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2532 49),(R Z6452 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,(R Z4815 u8 8),Z1017,Z1017⟩,⟨(R u100 Z2069 100),Z5990,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u120 Z2869 120),Z6604,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4099,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1199 u88 88),Z5011,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,(R Z6146 u116 116),Z2229,Z2229⟩,⟨Z3229,(R (R Z7068 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u27 Z528 27),Z4272,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3491,(R (R Z7421 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7753 u64 64),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4691,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5572,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2590 49),(R Z6484 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z179,(R Z3991 u8 8),Z179,Z179⟩,⟨(R u93 Z1082 93),(R Z4884 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R Z6028 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z6654 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4132,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u26 (R Z1330 u25 25) 26) u30 30),Z5066,(R (R u26 (R Z1330 u25 25) 26) u30 30),(R (R u26 (R Z1330 u25 25) 26) u30 30)⟩,⟨Z2255,Z6182,Z2255,Z2255⟩,⟨Z3300,(R (R Z7193 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨(R u93 Z1595 93),Z5280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3546,(R (R Z7450 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z944 27),(R Z4753 u8 8),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6534,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4027 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z4923,Z1128,Z1128⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R Z3020 u60 60),(R Z6708 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1419 27),Z5096,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6224,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3337,(R Z7291 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z595,Z4366,Z595,Z595⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5335,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2487 u80 80),Z6362,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3593,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z994,(R Z4783 u8 8),Z994,Z994⟩,⟨(R u39 Z1980 39),Z5956,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2773 120),Z6564,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,⟨Z1161,Z4955,Z1161,Z1161⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨(R u124 Z3097 124),(R Z6812 u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z496,Z4219,Z496,Z496⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R (R Z7398 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4526,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u100 Z1751 100),Z5422,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3642,(R Z7508 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R (R Z7659 u64 64) u88 88),(R u1 Z14 1)⟩,⟨Z750,Z4604,Z750,Z750⟩,⟨(R u100 Z1853 100),Z5533,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2556 113),(R Z6460 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R Z3975 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1036 u88 88),(R Z4821 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z2074 100),Z6000,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6620,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z328,Z4104,Z328,Z328⟩,⟨Z1206,Z5028,Z1206,Z1206⟩,⟨Z2233,Z6152,Z2233,Z2233⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7078 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z539,Z4286,Z539,Z539⟩,⟨(R u29 Z1557 29),Z5226,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7793 u64 64),(R u65 Z32 65)⟩,⟨Z906,(R Z4734 u8 8),Z906,Z906⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6496,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z184,(R Z4005 u8 8),Z184,Z184⟩,⟨Z1096,(R Z4897 u8 8),Z1096,Z1096⟩,⟨Z2138,Z6036,Z2138,Z2138⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z6664 u116 116),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z392,Z4147,Z392,Z392⟩,⟨(R u27 Z1377 27),Z5073,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u100 Z2270 100),Z6192,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u120 Z3310 120),(R (R Z7197 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z573,Z4325,Z573,Z573⟩,⟨(R (R Z1628 u30 30) u64 64),Z5297,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6337 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3563,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4761 u8 8),Z969,Z969⟩,⟨Z1963,Z5842,Z1963,Z1963⟩,⟨Z2731,Z6542,Z2731,Z2731⟩⟩,⟨⟨Z256,(R Z4032 u8 8),Z256,Z256⟩,⟨(R Z1143 u88 88),Z4931,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2179,(R Z6078 u116 116),Z2179,Z2179⟩,⟨(R u124 Z3031 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z460,Z4190,Z460,Z460⟩,⟨(R u26 Z1427 26),Z5106,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2305 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3353,(R (R Z7303 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z607,Z4378,Z607,Z607⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6378 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,(R Z4790 u8 8),Z998,Z998⟩,⟨(R u39 Z1989 39),Z5968,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨Z289,Z4066,Z289,Z289⟩,⟨Z1170,Z4961,Z1170,Z1170⟩,⟨Z2203,Z6118,Z2203,Z2203⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6826 u88 88),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R Z506 u90 90),Z4231,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u93 Z1490 93),Z5177,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6276,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R (R Z7403 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z671,Z4531,Z671,Z671⟩,⟨Z1756,Z5430,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6424,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3671,(R Z7516 u116 116),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R (R Z7675 u88 88) u116 116),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4652,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1862 100),Z5541,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2576 49),(R Z6468 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z3980 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4853 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z6632 u116 116),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨(R (R Z1226 u8 8) u56 56),Z5042,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨Z3260,(R (R Z7173 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z547,Z4291,Z547,Z547⟩,⟨(R u29 Z1567 29),Z5234,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3521,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z4740 u8 8),Z928,Z928⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨(R Z2626 u116 116),Z6508,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z188,(R Z4013 u8 8),Z188,Z188⟩,⟨Z1102,Z4907,Z1102,Z1102⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R u124 Z2986 124),Z6674,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4163,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 (R Z1383 u25 25) 27),Z5081,(R u27 (R Z1383 u25 25) 27),(R u27 (R Z1383 u25 25) 27)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6200,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3320,Z7202,Z3320,Z3320⟩⟩,⟨⟨Z580,Z4336,Z580,Z580⟩,⟨Z1639,Z5313,Z1639,Z1639⟩,⟨Z2472,(R (R Z6344 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3570,(R (R Z7471 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R Z4768 u8 8),Z985,Z985⟩,⟨Z1969,Z5886,Z1969,Z1969⟩,⟨(R u62 Z2751 62),Z6550,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z268 u8 8),Z4050,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1148,Z4938,Z1148,Z1148⟩,⟨Z2184,Z6086,Z2184,Z2184⟩,⟨(R u124 Z3081 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z472,Z4195,Z472,Z472⟩,⟨(R u124 Z1458 124),Z5114,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),(R Z6246 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R Z7319 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨Z1712,Z5389,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6394,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R Z7495 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R Z4798 u8 8),Z1002,Z1002⟩,⟨(R u39 Z1999 39),Z5974,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2815 120),Z6584,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,⟨Z1186,Z4972,Z1186,Z1186⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6873 u64 64) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z510 u90 90),Z4236,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u93 Z1496 93),Z5193,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6288,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R (R Z7408 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z714,Z4536,Z714,Z714⟩,⟨(R u39 Z1783 39),Z5459,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R Z7553 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,Z7739,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5558,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u49 Z2586 49),(R Z6476 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z175,(R Z3986 u8 8),Z175,Z175⟩,⟨(R u29 Z1051 29),(R Z4870 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2110 109),Z6018,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z6644,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4126,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u26 Z1323 26),Z5058,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨(R u124 Z3296 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨(R u93 Z1582 93),Z5263,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R (R Z7442 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u90 90),(R Z4746 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1945 u46 46),Z5746,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6520,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4022 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1111,Z4915,Z1111,Z1111⟩,⟨(R Z2158 u46 46),(R Z6056 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u27 Z3012 27),Z6692,(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5088,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u124 Z2280 124),(R Z6210 u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3328,Z7216,Z3328,Z3328⟩⟩,⟨⟨(R Z588 u16 16),Z4349,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1655 u80 80),Z5322,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3577,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z990,(R Z4775 u8 8),Z990,Z990⟩,⟨Z1974,Z5914,Z1974,Z1974⟩,⟨(R u120 Z2763 120),Z6558,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z277,Z4054,Z277,Z277⟩,⟨Z1154,Z4946,Z1154,Z1154⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨(R u124 Z3088 124),(R Z6794 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4210,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u29 Z1475 29),Z5143,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6256,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R Z7352 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4418,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1736 u36 36),Z5403,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2511 113),Z6408,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R Z7502 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,(R Z4806 u8 8),Z1006,Z1006⟩,⟨Z2030,(R Z5982 u88 88),Z2030,Z2030⟩,⟨(R u120 Z2822 120),Z6593,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z297,Z4087,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5003,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u27 Z518 27),Z4256,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1528 93),Z5203,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u126 126),(R (R Z6300 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3465,(R (R Z7412 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z721 u80 80),Z4594,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u100 Z1800 100),Z5476,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2528 49),Z6440,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3694,(R (R Z7572 u88 88) u116 116),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7612 u116 116),(R u1 Z7 1)⟩,⟨(R Z745 u16 16),Z4600,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u100 Z1848 100),Z5494,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2553 113),(R Z6454 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1018,(R Z4817 u8 8),Z1018,Z1018⟩,⟨(R u120 Z2070 120),Z5992,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2874 120),(R Z6606 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4101,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1200,Z5022,Z1200,Z1200⟩,⟨Z2230,(R Z6148 u116 116),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z529 27),Z4278,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5217,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u45 Z2386 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7770 u116 116),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4707,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),Z5576,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R Z6486 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z3992 u8 8),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u93 Z1083 93),(R Z4888 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),Z6030,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6656 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z380,Z4135,Z380,Z380⟩,⟨(R u27 Z1368 27),Z5067,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6184,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7194 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z567,Z4314,Z567,Z567⟩,⟨(R Z1604 u91 91),Z5284,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6332 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3547,(R (R Z7451 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),(R Z4754 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨Z2176,Z6070,Z2176,Z2176⟩,⟨(R u124 Z3026 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1421 27),Z5097,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u124 Z2287 124),Z6228,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3339,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z599,Z4367,Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5364,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R (R Z7484 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3856,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z995,(R Z4784 u8 8),Z995,Z995⟩,⟨(R u39 Z1983 39),Z5960,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2776 120),(R Z6568 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨Z1164,Z4957,Z1164,Z1164⟩,⟨Z2197,(R (R Z6110 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z6817 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z498,Z4220,Z498,Z498⟩,⟨(R u93 Z1487 93),Z5164,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6268,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4527,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1752 100),Z5424,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2516 113),Z6418,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3644,(R Z7509 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7662 u88 88),(R u1 Z16 1)⟩,⟨Z767,Z4619,Z767,Z767⟩,⟨(R u100 Z1855 100),Z5535,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2557 113),(R Z6462 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z3976 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4825 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6004,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6624,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z329,Z4117,Z329,Z329⟩,⟨Z1212,Z5036,Z1212,Z1212⟩,⟨Z2235,Z6154,Z2235,Z2235⟩,⟨(R Z3237 u61 61),(R (R Z7080 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z542,Z4287,Z542,Z542⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5228,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6313 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3501,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7807 u64 64) u116 116),(R u65 Z34 65)⟩,⟨Z921,(R Z4735 u8 8),Z921,Z921⟩,⟨Z1925,Z5720,Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z6498,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4006 u8 8),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1098,Z4904,Z1098,Z1098⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z6666 u116 116),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4148,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1380 27),Z5074,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u124 Z2271 124),Z6194,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,(R (R Z7199 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z574,Z4326,Z574,Z574⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5298,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2466,(R (R Z6340 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3564,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R Z4762 u8 8),Z972,Z972⟩,⟨Z1966,Z5846,Z1966,Z1966⟩,⟨Z2734,Z6544,Z2734,Z2734⟩⟩,⟨⟨Z264,(R Z4046 u8 8),Z264,Z264⟩,⟨(R Z1144 u88 88),Z4932,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2180,(R Z6080 u116 116),Z2180,Z2180⟩,⟨(R u124 Z3033 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u26 Z462 26),Z4191,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1430,Z5108,Z1430,Z1430⟩,⟨(R u45 Z2308 45),Z6238,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,(R (R Z7305 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z611,Z4379,Z611,Z611⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5383,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),Z6382,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3614,(R Z7489 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,(R Z4792 u8 8),Z999,Z999⟩,⟨(R u39 Z1993 39),(R (R Z5969 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2801 39),(R Z6578 u116 116),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,⟨Z1171,Z4965,Z1171,Z1171⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z6828 u64 64) u88 88),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z507,Z4232,Z507,Z507⟩,⟨(R u93 Z1491 93),Z5178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6278,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (R Z7404 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4532,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1763,Z5455,Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R Z6426 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,Z7518,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R (R Z7677 u64 64) u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4654,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5552,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u49 Z2577 49),(R (R Z6470 u88 88) u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z172,(R Z3982 u8 8),Z172,Z172⟩,⟨Z1042,(R Z4854 u8 8),Z1042,Z1042⟩,⟨(R u45 Z2095 45),Z6012,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,⟨(R u93 Z1299 93),Z5046,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,Z6164,Z2239,Z2239⟩,⟨Z3261,Z7175,Z3261,Z3261⟩⟩,⟨⟨Z551,Z4292,Z551,Z551⟩,⟨(R u29 Z1568 29),Z5259,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3525,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u90 90),(R Z4742 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z6512 u116 116),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4014 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z4910,Z1105,Z1105⟩,⟨Z2152,Z6050,Z2152,Z2152⟩,⟨(R (R Z2997 u90 90) u126 126),Z6676,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4164,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u27 (R Z1384 u25 25) 27),Z5082,(R u27 (R Z1384 u25 25) 27),(R u27 (R Z1384 u25 25) 27)⟩,⟨(R u100 Z2277 100),Z6202,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3324,(R Z7203 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z581,Z4342,Z581,Z581⟩,⟨Z1645,Z5316,Z1645,Z1645⟩,⟨Z2473,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2473,Z2473⟩,⟨Z3572,(R (R Z7472 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),(R Z4769 u8 8),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1971,Z5890,Z1971,Z1971⟩,⟨(R u62 Z2752 62),Z6552,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4051,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1149,Z4941,Z1149,Z1149⟩,⟨Z2185,Z6088,Z2185,Z2185⟩,⟨(R u124 Z3082 124),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4196,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u124 Z1459 124),Z5139,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2315 109),(R Z6248 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R Z7320 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z616 u80 80),Z4402,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1730,Z5397,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R Z6397 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,Z7497,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R Z4799 u8 8),Z1003,Z1003⟩,⟨(R u39 Z2001 39),Z5976,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2817 120),Z6586,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z294,Z4079,Z294,Z294⟩,⟨Z1190,Z4973,Z1190,Z1190⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z511 u90 90),Z4250,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u93 Z1497 93),Z5197,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R Z6289 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7409 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z718 u80 80),Z4550,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z1784 39),Z5463,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,Z7562,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7742 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4672,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5566,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u49 Z2587 49),(R Z6478 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u100 Z176 100),(R Z3987 u8 8),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1065,(R Z4871 u8 8),Z1065,Z1065⟩,⟨(R u109 Z2115 109),Z6020,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z6645,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4127,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u26 Z1327 26),Z5059,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2243,(R (R Z6173 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 Z3297 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4309,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1583 93),Z5267,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3540,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u90 90),(R Z4750 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1946 u46 46),Z5796,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z6524,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z218,(R Z4023 u8 8),Z218,Z218⟩,⟨Z1114,Z4916,Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z6058,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u27 Z3017 27),Z6694,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u65 Z434 65),Z4169,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5091,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6216,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3331,(R Z7221 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5331,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6352,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3578,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z991,(R Z4777 u8 8),Z991,Z991⟩,⟨Z1975,Z5942,Z1975,Z1975⟩,⟨(R u120 Z2764 120),Z6560,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z281,Z4055,Z281,Z281⟩,⟨Z1155,Z4947,Z1155,Z1155⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R u124 Z3090 124),(R Z6806 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z486,Z4211,Z486,Z486⟩,⟨(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),Z5147,(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61)⟩,⟨(R u109 Z2319 109),Z6258,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,Z7353,Z3385,Z3385⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4518,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1737,Z5407,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R Z7503 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,(R Z4807 u8 8),Z1007,Z1007⟩,⟨(R u39 Z2032 39),(R Z5984 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2831,Z6596,Z2831,Z2831⟩⟩,⟨⟨Z298,Z4088,Z298,Z298⟩,⟨(R Z1196 u88 88),Z5005,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6974 u88 88),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z519,Z4258,Z519,Z519⟩,⟨(R u93 Z1529 93),Z5211,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2382,Z2382⟩,⟨Z3467,(R (R Z7415 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z722,Z4595,Z722,Z722⟩,⟨(R u100 Z1801 100),Z5480,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3697,(R Z7575 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R (R Z7622 u64 64) u116 116),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z4602,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u100 Z1849 100),Z5498,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2554 113),(R Z6456 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1023,(R Z4819 u8 8),Z1023,Z1023⟩,⟨(R u120 Z2072 120),Z5994,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2880 120),(R Z6608 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4102,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1202,Z5023,Z1202,Z1202⟩,⟨Z2231,Z6149,Z2231,Z2231⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1555 29),Z5221,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6309 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3496,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7775 u64 64),(R u65 Z30 65)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨(R u109 Z1906 109),Z5580,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u100 Z182 100),(R Z3994 u8 8),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1091,(R Z4889 u8 8),Z1091,Z1091⟩,⟨Z2133,Z6032,Z2133,Z2133⟩,⟨Z2946,(R Z6658 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z383,Z4136,Z383,Z383⟩,⟨(R u27 Z1369 27),Z5068,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6186 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7195 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z568,Z4315,Z568,Z568⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6334 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3550,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R Z4757 u8 8),Z959,Z959⟩,⟨Z1961,Z5810,Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z6538,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R Z4029 u8 8),Z244,Z244⟩,⟨Z1140,Z4928,Z1140,Z1140⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨(R u124 Z3028 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨(R u26 Z1424 26),Z5101,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z6233 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3351,(R (R Z7298 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z605,Z4368,Z605,Z605⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5366,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6368,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3595,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,(R Z4785 u8 8),Z996,Z996⟩,⟨(R u39 Z1984 39),Z5962,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,Z6570,Z2779,Z2779⟩⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,⟨Z1165,Z4959,Z1165,Z1165⟩,⟨Z2198,(R (R Z6112 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z6821 u88 88),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z500,Z4227,Z500,Z500⟩,⟨(R u93 Z1488 93),Z5172,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6270 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R (R Z7400 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4528,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1753 100),Z5425,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2517 113),Z6420,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3647,(R Z7510 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R (R Z7666 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4620,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1857 100),Z5536,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2558 113),(R Z6464 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z165 u36 36),(R Z3978 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4850 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u120 Z2076 120),(R Z6006 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6628 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z331,Z4118,Z331,Z331⟩,⟨(R (R Z1224 u8 8) u56 56),Z5037,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2236,Z6156,Z2236,Z2236⟩,⟨Z3258,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z543,Z4288,Z543,Z543⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5229,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3505,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z922,(R Z4736 u8 8),Z922,Z922⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z6502,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4007 u8 8),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1099,Z4905,Z1099,Z1099⟩,⟨Z2146,Z6040,Z2146,Z2146⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z6668 u116 116),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4155,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 (R Z1381 u25 25) 27),Z5077,(R u27 (R Z1381 u25 25) 27),(R u27 (R Z1381 u25 25) 27)⟩,⟨Z2272,Z6196,Z2272,Z2272⟩,⟨Z3318,(R (R Z7200 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z575,Z4327,Z575,Z575⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5302,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2467,(R (R Z6341 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3566,(R (R Z7466 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u91 91),(R Z4763 u8 8),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1967,Z5856,Z1967,Z1967⟩,⟨(R u62 Z2742 62),(R Z6546 u116 116),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z265,(R Z4047 u8 8),Z265,Z265⟩,⟨(R Z1145 u88 88),Z4936,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨(R Z3051 u91 91),(R (R Z6784 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u26 Z465 26),Z4192,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1456,Z5109,Z1456,Z1456⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6242,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3359,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z613 u80 80),Z4388,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5384,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1000,(R Z4793 u8 8),Z1000,Z1000⟩,⟨(R u39 Z1996 39),(R (R Z5970 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2804 39),(R Z6580 u116 116),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,⟨Z1172,Z4968,Z1172,Z1172⟩,⟨Z2205,(R Z6122 u88 88),Z2205,Z2205⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z6862 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R Z508 u90 90),Z4234,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u93 Z1492 93),Z5182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6280,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4534,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨Z2522,(R Z6428 u116 116),Z2522,Z2522⟩,⟨Z3675,(R Z7533 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7688,(R u65 Z22 65)⟩,⟨Z776,Z4655,Z776,Z776⟩,⟨(R u100 Z1866 100),Z5553,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2578 49),(R (R Z6472 u88 88) u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z173,(R Z3983 u8 8),Z173,Z173⟩,⟨(R u29 Z1044 29),(R Z4858 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2096 45),Z6014,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2901 49),Z6638,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z343,Z4123,Z343,Z343⟩,⟨(R (R Z1304 u90 90) u91 91),Z5050,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2240,(R Z6165 u64 64),Z2240,Z2240⟩,⟨Z3263,(R Z7176 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z556,Z4293,Z556,Z556⟩,⟨(R u29 Z1569 29),Z5261,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R (R Z7437 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u90 90),(R Z4744 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1940,Z5738,Z1940,Z1940⟩,⟨(R (R Z2650 u56 56) u60 60),Z6516,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4015 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,Z4912,Z1107,Z1107⟩,⟨Z2156,Z6052,Z2156,Z2156⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4166,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u27 (R Z1386 u25 25) 27),Z5083,(R u27 (R Z1386 u25 25) 27),(R u27 (R Z1386 u25 25) 27)⟩,⟨(R u124 Z2278 124),Z6204,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3325,Z7204,Z3325,Z3325⟩⟩,⟨⟨Z585,Z4343,Z585,Z585⟩,⟨(R (R Z1653 u80 80) u88 88),Z5318,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2475,Z2475⟩,⟨Z3574,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u91 91),(R Z4770 u8 8),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1972,Z5902,Z1972,Z1972⟩,⟨(R u62 Z2754 62),Z6554,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z275,Z4052,Z275,Z275⟩,⟨Z1151,Z4943,Z1151,Z1151⟩,⟨Z2186,Z6090,Z2186,Z2186⟩,⟨(R u124 Z3084 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4198,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1460 u90 90) u91 91),Z5141,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2316 109),Z6252,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,(R Z7331 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z617 u80 80),Z4403,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1733 u36 36),Z5398,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2509 113),(R Z6402 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R Z7500 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z4802 u8 8),Z1004,Z1004⟩,⟨(R u39 Z2002 39),Z5978,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2818 120),Z6588,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z295,Z4080,Z295,Z295⟩,⟨Z1191,Z4974,Z1191,Z1191⟩,⟨Z2211,Z6132,Z2211,Z2211⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨(R u93 Z1498 93),Z5199,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z719 u80 80),Z4551,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1789 u36 36),Z5474,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3683,(R Z7567 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,(R Z7747 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5567,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u49 Z2588 49),(R Z6480 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z177 100),(R Z3988 u8 8),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1070 93),(R Z4875 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),Z6022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4128,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R u26 (R Z1328 u25 25) 26) u30 30),Z5062,(R (R u26 (R Z1328 u25 25) 26) u30 30),(R (R u26 (R Z1328 u25 25) 26) u30 30)⟩,⟨Z2246,(R (R Z6174 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u120 Z3298 120),(R (R Z7191 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z562 u91 91),Z4310,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1593 93),Z5278,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2435,Z2435⟩,⟨Z3542,(R (R Z7445 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z4751 u8 8),Z936,Z936⟩,⟨(R Z1948 u46 46),Z5797,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z6528,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4024 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u30 30),Z4920,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z2161 u46 46),Z6062,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u27 Z3018 27),Z6696,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5093,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u100 Z2283 100),Z6218,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3333,(R Z7227 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z593,Z4351,Z593,Z593⟩,⟨(R (R Z1657 u80 80) u88 88),Z5333,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),(R Z6354 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3589,(R (R Z7480 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3852,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z992,(R Z4778 u8 8),Z992,Z992⟩,⟨Z1976,Z5946,Z1976,Z1976⟩,⟨Z2770,Z6561,Z2770,Z2770⟩⟩,⟨⟨Z282,Z4056,Z282,Z282⟩,⟨Z1158,Z4951,Z1158,Z1158⟩,⟨Z2191,(R Z6100 u64 64),Z2191,Z2191⟩,⟨(R u124 Z3091 124),Z6810,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z489,Z4212,Z489,Z489⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R Z7371 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4519,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u100 Z1749 100),Z5411,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2513 113),Z6412,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,(R Z7505 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R Z4808 u8 8),Z1008,Z1008⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5986,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R Z2839 u103 103),(R Z6597 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z299,Z4095,Z299,Z299⟩,⟨(R Z1197 u88 88),Z5006,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z522 27),Z4260,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6445 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3704,(R (R Z7577 u64 64) u88 88),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38531 ok38531)
