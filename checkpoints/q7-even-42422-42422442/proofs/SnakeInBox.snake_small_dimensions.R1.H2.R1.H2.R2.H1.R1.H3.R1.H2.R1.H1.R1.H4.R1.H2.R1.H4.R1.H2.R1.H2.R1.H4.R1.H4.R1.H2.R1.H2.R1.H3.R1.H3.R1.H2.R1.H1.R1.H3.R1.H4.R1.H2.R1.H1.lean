import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s31458 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244397) (lf 936830092259754004) (lf 90119)) (node (lf 103915728511141) (lf 117653516173328) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9298239977124063477814) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 138001997561926) (lf 7584211053) (lf 7584211053))) (node (node (lf 42333143965709) (lf 5235040284) (lf 8560081973902582349860) (lf 42333143965709)) (node (lf 3691405331) (lf 1135012667535654940) (lf 3691405331) (lf 3691405331)) (node (lf 1108003719927611542) (lf 8855446078252865290324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 8781316786604770230280) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 918839882200670272) (lf 1044943972181000248) (lf 1237015)) (node (lf 2056371) (lf 963857187447881758) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 137998105247756) (lf 14967038111) (lf 14967038111)) (node (lf 1024065) (lf 666609714423037964) (lf 1024065) (lf 1024065))) (node (node (lf 1466531) (lf 95660598853648) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 9298239971626505338924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 1062939682415673380) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 7674521152677973508110) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3391869) (lf 8707601875600417259542) (lf 1089541)) (node (lf 61026049777679) (lf 1135030259721961488) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 9298113881832055013440) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 129752774836312) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43431850270731) (lf 878296495940796446) (lf 891802892078989348) (lf 43431850270731)) (node (lf 1499191) (lf 1135023662652096540) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 2039929) (lf 8781388844198808289288) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 112161125417036) (lf 9076689904751377694788) (lf 963870385950048390)) (node (lf 16980091053) (lf 9298239963929923944478) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 882790748645785614) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 963857187447488528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362498449544) (lf 8855355985369596788782) (lf 114362498449544) (lf 114362498449544)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 7305703364793423233038) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 95668450738192) (lf 1062931982679736342) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 819749693805658140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 1135019264605536332) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367650955440) (lf 1130537662861443182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 95668115988618) (lf 864785697394393132) (lf 882796790993584166) (lf 95668115988618)) (node (lf 105015642742935) (lf 7895981169550786134046) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 936833943771676680) (lf 1663131) (lf 1663131)) (node (lf 66528305946681) (lf 891787497708126216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1261056277933621256) (lf 136347495546947) (lf 1107999865461997648) (lf 1261056277933621256)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 137998641856532) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 882782497342423052) (lf 3457297) (lf 3457297))) (node (node (lf 3825508361) (lf 918829986595848208) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1071953478740197424) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375445) (lf 9076734911060837531662) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208417415) (lf 136347495456784) (lf 9076843001849941131286) (lf 11208417415)) (node (lf 3288702993) (lf 1008901980485435420) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1008922871206674510) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 5460875831733246869512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389090457605750792) (lf 819750800632234030) (lf 7674728336952530599984) (lf 10035389090457605750792)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 1071931485487562760) (lf 8389566573) (lf 8389566573))) (node (node (lf 86441664369572064459407374) (lf 1135024764781297750) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 1080958476085739564) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 137998776336406) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 1062926485121859596) (lf 3490079) (lf 3490079))) (node (node (lf 11745452171) (lf 918839882200645648) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9150503894947532996662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 138005084799032) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 7674584206371291693076) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1071938082557329428) (lf 1204357)) (node (lf 130304007577741) (lf 138546787237904) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 7896125303430559924288) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 123151745310748) (lf 891802890870915108) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1008918473160097820) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 9298239993616737894484) (lf 5973401685) (lf 5973401685)) (node (lf 113038991888536552793096246) (lf 7305586267904576503816) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 1044949469739221048) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 1134993975838097438) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 1130533258238197772) (lf 15101321425) (lf 15101321425)) (node (lf 925793) (lf 8707529812508821061644) (lf 925793) (lf 925793))) (node (node (lf 15369347237) (lf 5234720784) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575395639430) (lf 7527136368864564609070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1130500274633703462) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 6125057700878335901710) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 8560036930209727168534) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 774706000279355420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430988) (lf 9298122889031309770816) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107217) (lf 138005084799064) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43433863553039) (lf 918821190502998046) (lf 1044925280483475492) (lf 43433863553039)) (node (lf 65424767508503) (lf 1135024762163740700) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 1130484879457419272) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 7674593206973476683784) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5972877333) (lf 963882476215304259) (lf 9076861041537218084932) (lf 5972877333)) (node (lf 532543) (lf 783720898397323308) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 137998239465486) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 738667310608580620) (lf 3449251) (lf 3449251))) (node (node (lf 3825524773) (lf 1134993975837704208) (lf 3825524773) (lf 3825524773)) (node (lf 127557309071496) (lf 1008901980485697582) (lf 127557309071496) (lf 127557309071496)) (node (lf 68727060930605) (lf 1130538757541249062) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 891790796243009550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 112155286855696) (lf 882787996242837526) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 954857684640038940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854093) (lf 94568939372588) (lf 1044926379994841126) (lf 26939175854093)) (node (lf 1107989974220161190) (lf 9297933719155262193694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 1044920334828765192) (lf 6510321741) (lf 6510321741)) (node (lf 66527500640313) (lf 1062924286098341896) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1302683) (lf 963886874261880899) (lf 1062977062656868440) (lf 1302683)) (node (lf 12953575601) (lf 9150449846254446313516) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 1044920335634071572) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 1062926485121597452) (lf 3473689) (lf 3473689))) (node (node (lf 7046897713) (lf 1008901980485435408) (lf 7046897713) (lf 7046897713)) (node (lf 100344827939109294114947084) (lf 9298239972726016966702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 107762541953080) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359063) (lf 8781695092272004923406) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 138551552344080) (lf 747687701855387684) (lf 1122313)) (node (lf 4362477585) (lf 918834384642424860) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003847) (lf 1008923970718318670) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 6493893499862860808200) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 936845485422542896) (lf 10134659219)) (node (lf 11584834534455200006170) (lf 864777995108745246) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338135) (lf 1130494775330652172) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 6051171644292049518604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140077751713934) (lf 1135030262339436640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 8265096202707324796972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1130533258909286422) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 9076861010750892507148) (lf 3326247) (lf 3326247))) (node (node (lf 26941055082509) (lf 1008911876090232848) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1008906378532208694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 936856485035114564) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 9076536755975767752724) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 6125057705276382412822) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1117009263874179088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 954868679756595264) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194665) (lf 1130531063778312272) (lf 7584194665) (lf 7584194665))) (node (node (lf 112159649513604) (lf 136350381572124) (lf 1062939679261130788) (lf 112159649513604)) (node (lf 16443138197) (lf 116553870327836) (lf 16443138197) (lf 16443138197)) (node (lf 6510288981) (lf 9150666042126304673878) (lf 6510288981) (lf 6510288981)) (node (lf 136905775440055) (lf 8781325793804024987656) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145171) (lf 1080969471201927232) (lf 1107999865461932088) (lf 118209782145171)) (node (lf 4094009373) (lf 9298113863140357341214) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 1107970729880502284) (lf 876645) (lf 876645)) (node (lf 8389599329) (lf 675616913677795340) (lf 8389599329) (lf 8389599329))) (node (node (lf 3691372583) (lf 136347495137296) (lf 3691372583) (lf 3691372583)) (node (lf 15638077639) (lf 8265006131814288850990) (lf 15638077639) (lf 15638077639)) (node (lf 1117024664621465828) (lf 882796796832153638) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375425) (lf 7305649321597894688782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 7674638250666331865110) (lf 10000343173)) (node (lf 131403519221931) (lf 86866653331484) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 1071984265065775208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723237347941498886) (lf 1080971123556745246) (lf 8781695104366632828964) (lf 81605370723237347941498886)) (node (lf 93694038668630720082395158) (lf 1117024657037197340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 9076545756577952743432) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3825377289) (lf 1117004870861127756) (lf 1071965570348023878) (lf 3825377289)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1071941932995690510) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 9002749775282748817420) (lf 3195149) (lf 3195149))) (node (node (lf 3288653833) (lf 94563234840592) (lf 3288653833) (lf 3288653833)) (node (lf 1053954476615417994) (lf 8265096203806836424750) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1130511270421233712) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539277) (lf 1071934784022183950) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4765048839) (lf 116553870237712) (lf 8560181045397803286550) (lf 4765048839)) (node (lf 62125695688749) (lf 1116987273641295900) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 9150548943038434689100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 6493884492663606050824) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398543) (lf 963864884029186092) (lf 8560226090190170095654) (lf 44533509398543)) (node (lf 4362543159) (lf 7895990176750040891422) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1071941932593037320) (lf 8389369941) (lf 8389369941)) (node (lf 16712122612) (lf 7674728314962298044424) (lf 16712122612) (lf 16712122612))) (node (node (lf 10478164980977407000588) (lf 1080980471888609364) (lf 1108015258624950360) (lf 10478164980977407000588)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 7674737324360576057356) (lf 3440925) (lf 3440925))) (node (node (lf 10920940896786848202760) (lf 864791188308672528) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 10402594872) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539287) (lf 7674521155976508391444) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 107213926793244) (lf 747687704002871332) (lf 9597722763)) (node (lf 132503030849709) (lf 1080963973643681820) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 8559928836122088685576) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 1107982273275953200) (lf 14161207443)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 137998104985612) (lf 6376054863) (lf 6376054863)) (node (lf 974959) (lf 7674485122781442850828) (lf 974959) (lf 974959))) (node (node (lf 15033958558) (lf 1135039058432458864) (lf 15033958558) (lf 15033958558)) (node (lf 15369609413) (lf 8265105209906579554348) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 666610813934665742) (lf 3375405) (lf 3375405))) (node (node (lf 90671650296583557193433100) (lf 112155421147152) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806735) (lf 9150539923744552026166) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268774) (lf 1130531062973005892) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539297) (lf 7674638249566820237332) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335435) (lf 3277175) (lf 7305649325995941199894) (lf 1335435)) (node (lf 1433647) (lf 1117010363385823248) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 1135012667535769664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584194609) (lf 1130537660848177232) (lf 7584194609) (lf 7584194609))) (node (node (lf 112161729912964) (lf 138546787147804) (lf 882795692824231972) (lf 112161729912964)) (node (lf 134153036513444) (lf 136347495546908) (lf 134153036513444) (lf 134153036513444)) (node (lf 778333) (lf 9298240000213807661152) (lf 778333) (lf 778333)) (node (lf 1117028513516142774) (lf 738665109437841416) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118209782145159) (lf 1135012670153392192) (lf 1062977062656868408) (lf 118209782145159)) (node (lf 12953559213) (lf 8855446048566051340318) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1130494775464869902) (lf 1892581) (lf 1892581)) (node (lf 8121098337) (lf 8707538819708075819020) (lf 8121098337) (lf 8121098337))) (node (node (lf 127005875364007) (lf 819741997224149008) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366537) (lf 918829986730311726) (lf 14027366537) (lf 14027366537)) (node (lf 15906726091) (lf 137999850078246) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 6494001589552452780046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 86865915133968) (lf 891795194289520662) (lf 11074117765)) (node (lf 131403519221903) (lf 1080950779503951900) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 963882476215320652) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 1071986464089030764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 7674638259462424887334) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 137997836550152) (lf 1728715) (lf 1728715)) (node (lf 8121131097) (lf 8560081958509419560968) (lf 8121131097) (lf 8121131097))) (node (node (lf 1261038683465875464) (lf 116553870327875) (lf 1044949469739286608) (lf 1261038683465875464)) (node (lf 12953575599) (lf 7896026213243641315372) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1130494775867523092) (lf 7852597349) (lf 7852597349)) (node (lf 3244303) (lf 792710503989641228) (lf 3244303) (lf 3244303))) (node (node (lf 7046750217) (lf 1080958476085461008) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 8265105211006091182126) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 138000521166896) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539279) (lf 9076689875064563744782) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 123158389325840) (lf 9076734915458884042774) (lf 13355786375)) (node (lf 35737416622097) (lf 918829986595848220) (lf 35737416622097) (lf 35737416622097)) (node (lf 990909030104334484) (lf 9150666036628746534988) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172250681428) (lf 630578720528236552) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44533509398537) (lf 1116999921515298860) (lf 936845484885475376) (lf 44533509398537)) (node (lf 532537) (lf 9297942726354516951070) (lf 532537) (lf 532537)) (node (lf 8389369885) (lf 1130538755527983112) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 8560226073697495678984) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 1135023667417153620) (lf 9076870070726705397868) (lf 1302559)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 85222217941014) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 8707800028486463782924) (lf 3359007) (lf 3359007))) (node (node (lf 90068884478223274941366282) (lf 1008906378532012048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 129752774836280) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391835) (lf 6493992585651732906004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7453250302387237781643) (lf 112161125400604) (lf 792723698129174564) (lf 7453250302387237781643)) (node (lf 131953275027628) (lf 105558351282204) (lf 131953275027628) (lf 131953275027628)) (node (lf 135804116066455) (lf 1135039055815114830) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 666607515399782408) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704491029) (lf 1080963977066709046) (lf 1062957271447273528) (lf 5704491029)) (node (lf 1564827) (lf 8855355976573503766558) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 936833944040112140) (lf 6375989279) (lf 6375989279)) (node (lf 1720439936224313406) (lf 5534689831825006821388) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 352291) (lf 1135043453861691459) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 137999715598372) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 6051207674188580175886) (lf 3359023) (lf 3359023))) (node (node (lf 90673421238059478307602444) (lf 1080976068271767568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364581849158054887438) (lf 8855446061760190873654) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131957436235950) (lf 1130534361507938372) (lf 131957436235950) (lf 131957436235950)) (node (lf 3178857) (lf 81369766494228) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 123151745400848) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 9298276005921082507318) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 1130531063107223622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42334217707533) (lf 116553870237724) (lf 8781442902787499622436) (lf 42334217707533)) (node (lf 1499315) (lf 112155421147164) (lf 1499315) (lf 1499315)) (node (lf 1108007568553853078) (lf 9150593983432754987092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440148023) (lf 6124994647185017716744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080563219) (lf 105564055650368) (lf 1071965570347876408) (lf 2080563219)) (node (lf 1400987) (lf 1008893184392675358) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1044920335097200652) (lf 1843297) (lf 1843297)) (node (lf 991345) (lf 7674512144379207122956) (lf 991345) (lf 991345))) (node (node (lf 1351717) (lf 100059182235664) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 9298276000423524368428) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803303) (lf 1071946881670430756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 675618015336906766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3416479) (lf 9076536757075279380502) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 1117024657037197328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174948557) (lf 8265105220901695832128) (lf 16174948557) (lf 16174948557)) (node (lf 7583965233) (lf 138004547862616) (lf 7583965233) (lf 7583965233))) (node (node (lf 43431850270727) (lf 783715955963707422) (lf 8560181053094384680996) (lf 43431850270727)) (node (lf 31339772796967) (lf 1008923970718318620) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 698136016694919176) (lf 680011) (lf 680011)) (node (lf 8121147509) (lf 9076536749378697986056) (lf 8121147509) (lf 8121147509))) (node (node (lf 963870386419851398) (lf 112155421147203) (lf 936856480538820676) (lf 963870386419851398)) (node (lf 1564735) (lf 9298275992726942973982) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130511268139532302) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 738667308461096972) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 1008893184392282128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476048404616) (lf 9150503890549486485550) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1941613) (lf 1071947981182058534) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 792711605648752654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 105564055535632) (lf 1071939182068695062) (lf 1105927)) (node (lf 8781442908838841073806) (lf 864785690750451740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135158341) (lf 7896161338824648720460) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085497268139327664) (lf 1130538762373087342) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 95668115988614) (lf 918828892922937388) (lf 891803990382542886) (lf 95668115988614)) (node (lf 135802505322663) (lf 8264916051025648255006) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1130517864806744072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121032793) (lf 936823494652919816) (lf 8121032793) (lf 8121032793))) (node (node (lf 237595) (lf 136352529055822) (lf 9003056057440805912656) (lf 237595)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 936825693676175372) (lf 3522833) (lf 3522833))) (node (node (lf 7046897701) (lf 95662746484752) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114947140) (lf 9150593962542034059310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 1130534360165761072) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 1044913185855569934) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 136352529055760) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 7583703085) (lf 1080959575597105180) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254343) (lf 1080980466318344270) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114419) (lf 5534662808028219293704) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389090457605734408) (lf 918841538044854318) (lf 7674737344151785357360) (lf 10035389090457605734408)) (node (lf 516147) (lf 8855256897381701435422) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 738675560435449868) (lf 16980353237) (lf 16980353237)) (node (lf 14020088509751603462204) (lf 9076861008551869251592) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10671546511) (lf 1135024762163740739) (lf 10671546511) (lf 10671546511)) (node (lf 46734412128261) (lf 1116987273641574444) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 1044920335768289302) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 1071933684510818316) (lf 3522847) (lf 3522847))) (node (node (lf 15772016811) (lf 105558351282192) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 9298077847537477845046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 135250333057080) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 738671708655091732) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1107966880113164308) (lf 1335429)) (node (lf 130303739076749) (lf 963886874261880848) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 8855355995265201438784) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211025) (lf 1130537660177088582) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552835723) (lf 131952334995484) (lf 936838887815708708) (lf 112711552835723)) (node (lf 16308953267) (lf 1080976068271767580) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 9298276022413756923988) (lf 6510288983) (lf 6510288983)) (node (lf 136905775538391) (lf 7674521149379438624776) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447049751) (lf 1008913531800387648) (lf 1062963868517138488) (lf 47832447049751)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 1071941932861472780) (lf 15101305041) (lf 15101305041)) (node (lf 925761) (lf 6051207673089068548108) (lf 925761) (lf 925761))) (node (node (lf 15369281669) (lf 117653515763728) (lf 15369281669) (lf 15369281669)) (node (lf 14027382981) (lf 864786791201767470) (lf 14027382981) (lf 14027382981)) (node (lf 16175145189) (lf 91263223513115) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 6493992582353198022670) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 9076545764274534137878) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 783713199668314140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 138005219033176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43433863667727) (lf 86866653634590) (lf 1062939679261392932) (lf 43433863667727)) (node (lf 30239992635415) (lf 1080987063388209180) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 698140414741495816) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 747672310840082440) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825393673) (lf 1080976068271767619) (lf 936857580050448454) (lf 3825393673)) (node (lf 4228309039) (lf 7822203208151649861676) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130531059349127182) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 8560027917512914272268) (lf 3482023) (lf 3482023))) (node (node (lf 2617548809) (lf 783720896249823248) (lf 2617548809) (lf 2617548809)) (node (lf 5302231115) (lf 1080959575597367342) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 96767425577008) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 936826793187803150) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617368583) (lf 112163272884240) (lf 9076680872263355498518) (lf 2617368583)) (node (lf 1450033) (lf 963864884028997660) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 9298113888429124780108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 5534653800828964536328) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 107213927071788) (lf 1071947978161717286) (lf 44531361898509)) (node (lf 1107989974220161174) (lf 7527055295275178770462) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 1130531058946473992) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 1071931485487300616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269907) (lf 963886881576763476) (lf 1071984262045827160) (lf 1269907)) (node (lf 12953559217) (lf 9298023798844391161900) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 1071933684510556172) (lf 3522841) (lf 3522841))) (node (node (lf 7046832137) (lf 1080959575597105168) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939107644646129676) (lf 9298276001523035996206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 138001863180344) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408215) (lf 9076861011850404134926) (lf 3408215) (lf 3408215)))) (node (node (node (lf 139273) (lf 86865915133980) (lf 7231871364596804927524) (lf 139273)) (node (lf 7583703057) (lf 100060793061404) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 1080981565829988430) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028053) (lf 639585917635510280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 8560226095687728234544) (lf 12013707411)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 792718755963994124) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054703804) (lf 6124958620587021942796) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15101075615) (lf 1135030264486920288) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565910645915652) (lf 8855392013067104190508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1130534358420930582) (lf 15638257863) (lf 15638257863)) (node (lf 3375401) (lf 5534689832924518449166) (lf 3375401) (lf 3375401))) (node (node (lf 59926672416805) (lf 1080969471201902608) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139655) (lf 1080963973643878454) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 1130517868833275972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473761) (lf 747678905762365460) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 6493992586751244533782) (lf 1335431)) (node (lf 8707709976289488486540) (lf 1135023662652096528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 963875879145553984) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1062963871671484496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 136347495456796) (lf 1071946878650089508) (lf 918828891447050372)) (node (lf 16443220133) (lf 117653516173340) (lf 16443220133) (lf 16443220133)) (node (lf 8120901717) (lf 9298239994716249522262) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 9076473698983914684424) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488007) (lf 1080971125838446656) (lf 127550328864824) (lf 100615985488007)) (node (lf 8389107757) (lf 8855401012569777553438) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1130538755796418572) (lf 942181) (lf 942181)) (node (lf 8389599297) (lf 7674521151578461880332) (lf 8389599297) (lf 8389599297))) (node (node (lf 6912663591) (lf 138546786828304) (lf 6912663591) (lf 6912663591)) (node (lf 14027382921) (lf 8855301942174068244526) (lf 14027382921) (lf 14027382921)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 738668410120208398) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 792716003695263766) (lf 11074084997)) (node (lf 105015240155303) (lf 954849988058529820) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 9298239982621621616704) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 1130534363923857512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81605370723245044590043146) (lf 1116982328389730334) (lf 9003074047650059616292) (lf 81605370723245044590043146)) (node (lf 93696104730989123407855654) (lf 1135039055815114780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 792718755695558664) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 792708304966385672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5972860937) (lf 1135019267223158860) (lf 1107994367903858758) (lf 5972860937)) (node (lf 516143) (lf 9150368781461153497132) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1130534357884059662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 9076536751577721241612) (lf 3244301) (lf 3244301))) (node (node (lf 7046832167) (lf 954857684640038928) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 8855392014166615818286) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1130512369932877872) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359055) (lf 1107963581578018830) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 117653516083216) (lf 936831191771381782) (lf 9597689991)) (node (lf 4362477615) (lf 1135001672419213340) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 9298122895628379537484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867123) (lf 630578718380752904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175837705) (lf 1080971124496269356) (lf 8707800042780114944038) (lf 26939175837705)) (node (lf 466999) (lf 8264925058224903012382) (lf 466999) (lf 466999)) (node (lf 6241820701) (lf 1130534357481406472) (lf 6241820701) (lf 6241820701)) (node (lf 136905708437736) (lf 8707745983091911983112) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478164998020038606868) (lf 1117009263874179139) (lf 1108019656671527000) (lf 10478164998020038606868)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 891789697939456012) (lf 3473693) (lf 3473693))) (node (node (lf 10920940896786848186376) (lf 918834384642424848) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 130305886871693) (lf 8265006136212335362102) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 16845045816) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211609) (lf 675621313871790100) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11476770955) (lf 100060054863900) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 132504104607919) (lf 1116992771199516700) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215052822) (lf 1117015860944044110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114389) (lf 8781289765007005958152) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 954863182198366262) (lf 8781695110963702595632) (lf 7748434236364146507923)) (node (lf 2056381) (lf 918821190637289502) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 882790748511567884) (lf 778327) (lf 778327)) (node (lf 909407) (lf 639588118806249484) (lf 909407) (lf 909407))) (node (node (lf 1835200) (lf 1135039055815114819) (lf 1835200) (lf 1835200)) (node (lf 13758931077) (lf 8855401020266358947884) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 7674512145478718750734) (lf 3391789) (lf 3391789))) (node (node (lf 90673421238059478307651620) (lf 954875276826345488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 8855401025763917086774) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 1062957274601717828) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3162467) (lf 792714904183635988) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 7674584207470803320854) (lf 1597579)) (node (lf 26941189316623) (lf 1135024762163740688) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540220432) (lf 8265096213702441074752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722499121) (lf 1130538760359821392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 138551552344092) (lf 8560172045895129923620) (lf 1171471)) (node (lf 134153036513428) (lf 138546787237916) (lf 134153036513428) (lf 134153036513428)) (node (lf 761939) (lf 9298276029010826690656) (lf 761939) (lf 761939)) (node (lf 1117028513516011702) (lf 7674584199774221926408) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 819742003734659206) (lf 1135012667535679552) (lf 1108015258624950328) (lf 819742003734659206)) (node (lf 16980123837) (lf 9150593953745941037086) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 792718756098211854) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 8781325796003048243212) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 918821190502694928) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637979273) (lf 7822338317239982850094) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 1044926383417786406) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 747675607227482126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 94568939094032) (lf 936831191234314262) (lf 13221601413)) (node (lf 96218744414351) (lf 1116979577059786780) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1008918473160114252) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919587536) (lf 1130534364192292972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 792724799788285990) (lf 783713206178758790)) (node (lf 100617327796375) (lf 7527046288075924013086) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 882790748243132424) (lf 2056403) (lf 2056403)) (node (lf 8121131065) (lf 8707655911099364409352) (lf 8121131065) (lf 8121131065))) (node (node (lf 1261056275651919880) (lf 117653516173379) (lf 1062963868517204048) (lf 1261056275651919880)) (node (lf 12953575583) (lf 8264961094718503436332) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 792718756500865044) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 7674638245168773726220) (lf 3375377) (lf 3375377))) (node (node (lf 3825606693) (lf 1116987273641295888) (lf 3825606693) (lf 3825606693)) (node (lf 59928820162629) (lf 8855401021365870575662) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130531061630828592) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178833) (lf 936826793724870670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134610055) (lf 131948912074768) (lf 1044917583902081046) (lf 10134610055)) (node (lf 62126769446959) (lf 95662746484764) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 9298239989218691383372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724918087124272316500) (lf 8559919828922833928200) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035244958226898321416) (lf 1135001675037114412) (lf 96762929283120) (lf 10035244958226898321416)) (node (lf 991289) (lf 7527091324072197799966) (lf 991289) (lf 991289)) (node (lf 15101305045) (lf 698136016963354636) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 8707800026287440527368) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 1080981565829988419) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 954857684640317484) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 137998776074262) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 8781587004781436207116) (lf 3408159) (lf 3408159))) (node (node (lf 11745468587) (lf 1080963973643681808) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 7896125297933001785398) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 138004547862584) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440987) (lf 738671706507608084) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155085) (lf 112155286855708) (lf 7231916400593078714404) (lf 1155085)) (node (lf 131954281685166) (lf 963875879145439260) (lf 131954281685166) (lf 131954281685166)) (node (lf 1108007568553951430) (lf 1135043453861691470) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 7674512142180183867400) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 1116992774085738550) (lf 1107993268392067128) (lf 14295408787)) (node (lf 2056383) (lf 9150503881753393463326) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1130517865075179532) (lf 778271) (lf 778271)) (node (lf 1024121) (lf 6051198665889813790732) (lf 1024121) (lf 1024121))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 9150593961442522431532) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 6493929531958414721038) (lf 3408175) (lf 3408175))) (node (node (lf 97318390292645) (lf 1117004865827602448) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 9150593966940080570422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742)) (node (lf 3211625) (lf 1062930883168108564) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 8707800032884510294036) (lf 1106053)) (node (lf 130304007577765) (lf 131948912164880) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 918839882334961728) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 1062958374113345606) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217805837) (lf 116561319460892) (lf 9076590807967389319204) (lf 42334217805837)) (node (lf 1466515) (lf 954875276826345500) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 9298167936022699835476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 6493929528659879837704) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691241495) (lf 105558351306816) (lf 1107994367903711288) (lf 3691241495)) (node (lf 2056363) (lf 1080950779504345118) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 1130531059214909452) (lf 6510288977) (lf 6510288977)) (node (lf 991329) (lf 666609716570521612) (lf 991329) (lf 991329))) (node (node (lf 10773348923200854310916) (lf 105557411463184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 819750794927980590) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 1130534359360454692) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 8781325797102559870990) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 6494001593950499291158) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 1135039055815114768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 8855401031261475225664) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225344864161882050265136) (lf 130852286480472) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 25840603766799) (lf 864780749256523806) (lf 8781541981979301953572) (lf 25840603766799)) (node (lf 31339772698647) (lf 1080981565829988380) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 1130481580922486792) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 66528440393833) (lf 6494001586253917896712) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675913) (lf 112163272900684) (lf 1062957271447437380) (lf 1543675913)) (node (lf 4362592311) (lf 7084333445201925619756) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1130512367651176462) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 7231862344203410636812) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 1080950779503951888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556637982856) (lf 9298077843139431333934) (lf 127556637982856) (lf 127556637982856)) (node (lf 68726792478797) (lf 1130534359494672422) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260743) (lf 8560081961807954444302) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 105557613084688) (lf 1107967979624529942) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 918828887084204060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 8265096220299510841420) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 918828887084392492) (lf 936839987327336486) (lf 783713206178758790)) (node (lf 135801968320663) (lf 8855211861385427648542) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 85221278679048) (lf 1810525) (lf 1810525)) (node (lf 8121032761) (lf 74772696727560) (lf 8121032761) (lf 8121032761))) (node (node (lf 253979) (lf 138546787237955) (lf 9076843033735778336848) (lf 253979)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 1130517865612050452) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 76971719983116) (lf 3408153) (lf 3408153))) (node (node (lf 7046733833) (lf 954858784151683088) (lf 7046733833) (lf 7046733833)) (node (lf 100344237589254090412032012) (lf 9298167915131978907694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 1130537658700693552) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424597) (lf 1071934784022446094) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 138549404860432) (lf 9076870023447705403414) (lf 13356032135)) (node (lf 35737416605713) (lf 1116988373152940060) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1117009263874179150) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 6051171642093026263048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 963865983540813870) (lf 891809489148756016) (lf 1204243)) (node (lf 516139) (lf 9150404802561591132190) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130493675819008012) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 5460875833932270125068) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095695) (lf 1080987066810892384) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565911115702338) (lf 1135001672419491884) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1130531059885998102) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 1107962482066653196) (lf 3309861) (lf 3309861))) (node (node (lf 8633859947400709554314) (lf 954868679756480528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 954863182198456374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 138005219033144) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375457) (lf 8560027921910960783380) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8707908119275567382548) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1008922871206674448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434513) (lf 9150503900445091135552) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210993) (lf 1130538759688732742) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552835717) (lf 131948912074780) (lf 90165859516452) (lf 112711552835717)) (node (lf 12013838485) (lf 1117004865827602460) (lf 12013838485) (lf 12013838485)) (node (lf 8120901719) (lf 8855446079352376918102) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538359) (lf 675614716802023432) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488019) (lf 1080969471201902627) (lf 1071971067906097208) (lf 100615985488019)) (node (lf 4362575917) (lf 8855392005370522796062) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1130534357749841932) (lf 123709958095056) (lf 123709958095056)) (node (lf 794689) (lf 6124994649384040972300) (lf 794689) (lf 794689))) (node (node (lf 1026915284114751620) (lf 123151744991248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 7822284274044454305838) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 91269867438118) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 738668407972724750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 792716001547780118) (lf 4630814725)) (node (lf 97318524510375) (lf 819741997224149020) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1062977065811017832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81604190059559036492267526) (lf 954849988058832926) (lf 1071946878650351652) (lf 81604190059559036492267526)) (node (lf 65424633258023) (lf 1117015860944044060) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 738675560167014408) (lf 2056413) (lf 2056413)) (node (lf 8121147481) (lf 8560036922513145774088) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972877321) (lf 1080976073842098252) (lf 9076734941847163109446) (lf 5972877321)) (node (lf 4228309023) (lf 7895990184446622285868) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1062934733740933134) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 8707601870102859120652) (lf 3514795) (lf 3514795))) (node (node (lf 7046750245) (lf 864785690750451728) (lf 7046750245) (lf 7046750245)) (node (lf 15772262603) (lf 1116988373153202222) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 138000520904752) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 78071231610894) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 5235040272) (lf 7674737329858134196246) (lf 4764852231)) (node (lf 3288719405) (lf 1008900880973791260) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 8265105227498765598796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 6051162634893771505672) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 954857684640227372) (lf 8560181054193896308774) (lf 26939175854089)) (node (lf 1107986125593821334) (lf 783713201815928862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1062934733338279944) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437736) (lf 1098953083654176776) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269899) (lf 1008922877850550356) (lf 1099005860212703320) (lf 1269899)) (node (lf 106115624304816) (lf 918828887218683948) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 1062934734143586324) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 1107962482066391052) (lf 3375389) (lf 3375389))) (node (node (lf 7046897673) (lf 1116988373152940048) (lf 7046897673) (lf 7046897673)) (node (lf 100344827939109294114897932) (lf 7527136373262611120182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 138001997414456) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424599) (lf 6051207677487115059220) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9195012228) (lf 94568939094044) (lf 7305658340891777351716) (lf 9195012228)) (node (lf 62126769446929) (lf 963870381587218460) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 1117010363385823310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 7674485120582419595272) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 8781587024572645507120) (lf 14161191059)) (node (lf 1548467) (lf 8855301933377975222302) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1130500272888872972) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 6493893502061884063756) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1573022) (lf 1117024657037197379) (lf 1573022) (lf 1573022)) (node (lf 97926681115943859833552900) (lf 9150539918246993887276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1130537656955863062) (lf 15638257831) (lf 15638257831)) (node (lf 3457321) (lf 6051198666989325418510) (lf 3457321) (lf 3457321))) (node (node (lf 59926672416781) (lf 1116998268757737488) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806791) (lf 1116992771199713334) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192090799) (lf 138001863344196) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490145) (lf 747678907909849108) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 738672806019235862) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1008923970718318608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1080969471202017344) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1130533262801600592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112161729912970) (lf 136352529055772) (lf 1107975676205924388) (lf 112161729912970)) (node (lf 16443023509) (lf 123151745400860) (lf 16443023509) (lf 16443023509)) (node (lf 8120967257) (lf 9298276023513268551766) (lf 8120967257) (lf 8120967257)) (node (lf 135805189939383) (lf 6125057697579801018376) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 1116998271643877440) (lf 130849266401336) (lf 118208171532423)) (node (lf 8389107741) (lf 9150548917749667250206) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 698139315632504846) (lf 843811) (lf 843811)) (node (lf 8389533793) (lf 675616915825278988) (lf 8389533793) (lf 8389533793))) (node (node (lf 88859811120685952352403462) (lf 774706000279355408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995657) (lf 9150449847353957941294) (lf 15637995657) (lf 15637995657)) (node (lf 7449960491) (lf 1130512369261789222) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 4496523280) (lf 9076590800270807924758) (lf 13221568645)) (node (lf 97318524477583) (lf 963857187447488540) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 9298276011418640646208) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 1130537662458789992) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81605370723245044590043142) (lf 1116979577060089886) (lf 9076861023945032040484) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855638) (lf 1135043453861691420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 1130500272620437512) (lf 2056415) (lf 2056415)) (node (lf 66528440164409) (lf 7674638242969750470664) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5973155861) (lf 1135019264605519939) (lf 9076843028238220197958) (lf 5973155861)) (node (lf 516127) (lf 9297942734051098345516) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 1130538755930636302) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 747674507715854348) (lf 3162383) (lf 3162383))) (node (node (lf 3825524745) (lf 963864884028997648) (lf 3825524745) (lf 3825524745)) (node (lf 44535388921925) (lf 9150539919346505515054) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 936845489918836784) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408207) (lf 7674737325460087685134) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 117660831105040) (lf 8560226081394077073430) (lf 10134560903)) (node (lf 3288719377) (lf 819750793317302300) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 8855446073854818779212) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 7231754255613330292744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 1116987276527599660) (lf 1044926379995103270) (lf 44531361882121)) (node (lf 8120639543) (lf 8855220868584682405918) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 1130537656016338952) (lf 8389369933) (lf 8389369933)) (node (lf 16712122600) (lf 891787498916200456) (lf 16712122600) (lf 16712122600))) (node (node (lf 10478164998020038606860) (lf 1117009268907638868) (lf 9076861061328427384936) (lf 10478164998020038606860)) (node (lf 680003) (lf 8855355984270085161004) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130494776001740822) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 936825694213242892) (lf 3490077) (lf 3490077))) (node (node (lf 1400875) (lf 100060793061392) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 127553751547960) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277145) (lf 8707538824106122330132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476787339) (lf 105564055535644) (lf 8707610890496253411364) (lf 11476787339)) (node (lf 132504104607917) (lf 1135007169977434140) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038389123694614) (lf 1135030259721961550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461525) (lf 5534689829625983565832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 963870381587324982) (lf 9076861030542101807152) (lf 1220629)) (node (lf 1564851) (lf 7822338308443889827870) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1130511268005314572) (lf 6376054815) (lf 6376054815)) (node (lf 909375) (lf 8559928838321111941132) (lf 909375) (lf 909375))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 9150548925446248644652) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 792723704772952100) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 666610816082149390) (lf 3457325) (lf 3457325))) (node (node (lf 90673421184014633310388236) (lf 963882476215304208) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 9150548930943806783542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913796782) (lf 1130533261996294212) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309923) (lf 891794094777892884) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 738672808166719510) (lf 1335443)) (node (lf 61026184060967) (lf 1080987063388209168) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078771728) (lf 8855392024062220468288) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584161873) (lf 127553751547992) (lf 7584161873) (lf 7584161873))) (node (node (lf 17043571204107) (lf 774708756708950046) (lf 8781532974780047196196) (lf 17043571204107)) (node (lf 134152365310100) (lf 1008922871206674460) (lf 134152365310100) (lf 134152365310100)) (node (lf 761931) (lf 9298276037806919712880) (lf 761931) (lf 761931)) (node (lf 1117028512710705334) (lf 738665111585325064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963857191810515078) (lf 1135014321366990912) (lf 1108016358136594488) (lf 963857191810515078)) (node (lf 1548461) (lf 9298167906335885885470) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 1130500273023090702) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 9076473701182937939980) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 86866653331472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077577) (lf 7896125293534955274286) (lf 15638077577) (lf 15638077577)) (node (lf 16040943819) (lf 1130531060959739942) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 8560036925811680657422) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 94562496643088) (lf 82469278122006) (lf 11074183301)) (node (lf 131403384938639) (lf 1134993975837704220) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1080976068271784012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8892402629997261095088) (lf 1099008061853302892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86871016292486) (lf 878297596391964716) (lf 8560081975002093977638) (lf 86871016292486)) (node (lf 135801968418983) (lf 774706002561171486) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 1130511267736879112) (lf 1728667) (lf 1728667)) (node (lf 66528306077785) (lf 8781442887394336833544) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1261056277933637652) (lf 131948912164931) (lf 1071971067906162768) (lf 1261056277933637652)) (node (lf 12819292335) (lf 9297978762848117375020) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130500273425743892) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 792710506137124876) (lf 3408145) (lf 3408145))) (node (node (lf 3288637449) (lf 1135001672419213328) (lf 3288637449) (lf 3288637449)) (node (lf 44535388872717) (lf 9150548926545760272430) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1062946279485440048) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211601) (lf 8560226076996030562318) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 131954482479120) (lf 1107967979624792086) (lf 11208351879)) (node (lf 62125695688721) (lf 954858784151683100) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098995421161226388) (lf 9298276018015710412876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250566740) (lf 8707493781512778776584) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035389073414974177288) (lf 1135001672419401772) (lf 1044931877552980016) (lf 10035389073414974177288)) (node (lf 516157) (lf 819741998834958366) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1130481581190922252) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 8781587002582412951560) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 1080981571400237142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130512368188047382) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 9076734909961325903884) (lf 3440927) (lf 3440927))) (node (node (lf 11611234443) (lf 1116992771199516688) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 8265060179407863906358) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 130852286480440) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473755) (lf 7231862348601457147924) (lf 3473755) (lf 3473755)))) (node (node (node (lf 42332338626565) (lf 112163272884252) (lf 7305703376888051138596) (lf 42332338626565)) (node (lf 131954281685164) (lf 1080969471201902620) (lf 131954281685164) (lf 131954281685164)) (node (lf 999917328870719638) (lf 8855401042256591503444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1135007172595253302) (lf 936857579513495608) (lf 14295408773)) (node (lf 1466539) (lf 9298077834343338311710) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 76971719745548) (lf 15101321431) (lf 15101321431)) (node (lf 1024113) (lf 6124985642184786214924) (lf 1024113) (lf 1024113))) (node (node (lf 1368227) (lf 86863432089616) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 9298167914032467279916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 90170356072484) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 675618013189423118) (lf 3457327) (lf 3457327))) (node (node (lf 97318390292621) (lf 1135019264605519888) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 9298167919530025418806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385)) (node (lf 3228009) (lf 1071938082557067284) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 1138821) (lf 3285391) (lf 1044916484390453268) (lf 1138821)) (node (lf 103915728511117) (lf 136347495546896) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523155985) (lf 7822338327135587500096) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211049) (lf 1130533262130511942) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000833945388945089052676) (lf 117653516083228) (lf 882795691481956388) (lf 81000833945388945089052676)) (node (lf 1990835) (lf 963882476215304220) (lf 1990835) (lf 1990835)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 675614714654539784) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 954868679756505152) (lf 114355115524152) (lf 5838725143)) (node (lf 2056347) (lf 1116979577060179998) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 1062934733606715404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 991297) (lf 8559955859918876213260) (lf 991297) (lf 991297))) (node (node (lf 11611185285) (lf 112155286536208) (lf 11611185285) (lf 11611185285)) (node (lf 15503777927) (lf 8264961095818015064110) (lf 15503777927) (lf 15503777927)) (node (lf 16712016103) (lf 792724804284579878) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 9076473702282449567758) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 747680005273993238) (lf 1409392645)) (node (lf 91277957880799342247591950) (lf 1135043453861691408) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16175079633) (lf 9150548936441364922432) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 138004682096728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789811215) (lf 864777994370547742) (lf 936838888352776228) (lf 43432789811215)) (node (lf 65424767508519) (lf 1117010363385823260) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 698139315229851656) (lf 1827037) (lf 1827037)) (node (lf 66528440393817) (lf 747672308692598792) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3825393685) (lf 954875276826345539) (lf 1107993268392230980) (lf 3825393685)) (node (lf 4362592287) (lf 7527055302971760164908) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 936833944174329870) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211))) (node (node (lf 3288653861) (lf 1116979577059786768) (lf 3288653861) (lf 3288653861)) (node (lf 127557309087880) (lf 963865983540903982) (lf 127557309087880) (lf 127557309087880)) (node (lf 68727060930637) (lf 1130537658029604902) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 8781442890692871716878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 112161125400592) (lf 7305793441184017317910) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 94563234840604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 8855392030659290234956) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 5239505895649074839560) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 918841537910636588) (lf 91265371144230) (lf 9346855575561)) (node (lf 855784546461073558) (lf 9150359766565317345310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 137997836812296) (lf 6510321749) (lf 6510321749)) (node (lf 8120901689) (lf 1044909887320424456) (lf 8120901689) (lf 8120901689))) (node (node (lf 221203) (lf 138551552344142) (lf 9076861048134287851600) (lf 221203)) (node (lf 11806208975238779568176) (lf 8855301941074556616748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 137998642118676) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 1044912086343680012) (lf 3424537) (lf 3424537))) (node (node (lf 3825606665) (lf 963865983540641808) (lf 3825606665) (lf 3825606665)) (node (lf 100344827885064449117683724) (lf 9150666020136072118318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091565) (lf 1130538758212337712) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539285) (lf 1107963581578280974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7305658333200028598407) (lf 138546787147792) (lf 6494001601647080685604) (lf 7305658333200028598407)) (node (lf 62125695672337) (lf 1135002771930857500) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 1135023662652096590) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 6124958618387998687240) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 9076689893756261417008) (lf 1543675923)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 747682759690207244) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 5534662810227242549260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966579343) (lf 1080987068958376032) (lf 14966579343) (lf 14966579343)) (node (lf 11953868503918561476612) (lf 7896161321232462676012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 1062934734277804054) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8781713105571002810380) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 963875879145439248) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 963870381587415094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 1130512371275055172) (lf 7449927759) (lf 7449927759)) (node (lf 3408225) (lf 8781388850795878055956) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9076861015148939018260) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1080980466318344208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 9298077853035035983936) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 138002668650576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 94567463469188) (lf 131954482479132) (lf 1044925280483213348) (lf 94567463469188)) (node (lf 16443138213) (lf 1135019264605519900) (lf 16443138213) (lf 16443138213)) (node (lf 66526963769429) (lf 9298167937122211463254) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440087) (lf 8707538817509052563464) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118208171532435) (lf 1080969474624847936) (lf 1098992666072973368) (lf 118208171532435)) (node (lf 4362575901) (lf 9150539910550412492830) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1098963530625744908) (lf 843877) (lf 843877)) (node (lf 8389599345) (lf 6493929530858903093260) (lf 8389599345) (lf 8389599345))) (node (node (lf 1368103) (lf 131948911755280) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 7896071250339426730030) (lf 13356277897) (lf 13356277897)) (node (lf 16712081641) (lf 137999849816102) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 7305703369191469744150) (lf 9463472261)) (node (lf 97318524510351) (lf 918821190502694940) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718215763) (lf 9298167925027583557696) (lf 7718215763) (lf 7718215763)) (node (lf 132507192074417) (lf 1130533264412213352) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370651179753903570950) (lf 1080950779504255006) (lf 1107975676206186532) (lf 81605370651179753903570950)) (node (lf 65424633159703) (lf 1135030259721961500) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 8121147449) (lf 8781397851398063046664) (lf 8121147449) (lf 8121147449))) (node (node (lf 5973155863) (lf 1117004865827602499) (lf 1044943972181147718) (lf 5973155863)) (node (lf 516151) (lf 8264925065921484406828) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8781388846397831544844) (lf 3547567) (lf 3547567))) (node (node (lf 3825606695) (lf 918828887084204048) (lf 3825606695) (lf 3825606695)) (node (lf 13758980235) (lf 1135002771931119662) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 882802294390292528) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1044913185855307790) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764917767) (lf 13086867472) (lf 891795195497594902) (lf 4764917767)) (node (lf 26941189365777) (lf 1080958476085461020) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974708232082422267924) (lf 8855401037858544992332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 6124949611188743929864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 954870334929666092) (lf 936839987864404006) (lf 44531361898505)) (node (lf 1107989974220062870) (lf 7822203200455068467230) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 1130533257969762312) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437736) (lf 1107960283043135496) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478020865789331144716) (lf 1080980466318344259) (lf 1108013059601662040) (lf 10478020865789331144716)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130533258775068692) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 882782498684698636) (lf 3391773) (lf 3391773))) (node (node (lf 10920724719606016802824) (lf 1135002771930857488) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 130305886871749) (lf 864791189248278582) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 138002668585016) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490135) (lf 675621311724306452) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006739467) (lf 94562496643100) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 106114751783085) (lf 1008906378532012060) (lf 106114751783085) (lf 106114751783085)) (node (lf 103366625961301253300994070) (lf 1135024762163740750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641205973) (lf 639585919782993928) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 1135002771931029550) (lf 1071953475720118320) (lf 12013723795)) (node (lf 1548459) (lf 9150449838557864919070) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 85221546852364) (lf 6510338079) (lf 6510338079)) (node (lf 1139548160517701820) (lf 639588116658765836) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1835166) (lf 1117024662070427760) (lf 1835166) (lf 1835166)) (node (lf 14295867589) (lf 9298113870836938735660) (lf 14295867589) (lf 14295867589)) (node (lf 16577847527) (lf 1130538756467507222) (lf 16577847527) (lf 16577847527)) (node (lf 3326251) (lf 6493920524759159963662) (lf 3326251) (lf 3326251))) (node (node (lf 59926403915789) (lf 1135012667535654928) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 1135007169977630774) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 1044942876092203076) (lf 132507192058031) (lf 132507192058031)) (node (lf 3514795) (lf 792714902036152340) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 7231862349700968775702) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1080981565829988368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078771788) (lf 1116998268757852224) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584194641) (lf 1130534362313244752) (lf 7584194641) (lf 7584194641))) (node (node (lf 918828891447050372) (lf 138549404860444) (lf 7305793448880598712356) (lf 918828891447050372)) (node (lf 103366039732372) (lf 131948912164892) (lf 103366039732372) (lf 103366039732372)) (node (lf 12691900407449987498068) (lf 9150666047623862812768) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1117028513516142806) (lf 6493992579054663139336) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 118209782210711) (lf 1116999922857476160) (lf 135247849783352) (lf 118209782210711)) (node (lf 1581245) (lf 9298122870339612098590) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 747682759824424974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533761) (lf 8559964867118130970636) (lf 8389533761) (lf 8389533761))) (node (node (lf 100617059360903) (lf 783713199668314128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077637) (lf 9298023799943902789678) (lf 15638077637) (lf 15638077637)) (node (lf 16040960235) (lf 1130517866820010022) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 8781388847497343172622) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 13086457872) (lf 882787994900561942) (lf 10000375941)) (node (lf 131403519221927) (lf 1008893184392282140) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 954875276826361932) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 1130538761970434152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 792724797640802342) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826971) (lf 85221278416904) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 792708307113869320) (lf 8121131113) (lf 8121131113))) (node (node (lf 5973155849) (lf 1135019269370642508) (lf 9076861042636729712710) (lf 5973155849)) (node (lf 12953575607) (lf 7527091331768779194412) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 738675560972320788) (lf 7315726437) (lf 7315726437)) (node (lf 3211535) (lf 747674509863337996) (lf 3211535) (lf 3211535))) (node (node (lf 7046897703) (lf 1008900880973791248) (lf 7046897703) (lf 7046897703)) (node (lf 44535388921869) (lf 9298113871936450363438) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873069) (lf 1130517867491098672) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457359) (lf 891790797451083790) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 123151745310736) (lf 8707800033984021921814) (lf 11208302727)) (node (lf 7583703087) (lf 864786790262095900) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364932) (lf 9150593979034708475980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250681444) (lf 7674476113383164837896) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398541) (lf 1116987273641484332) (lf 9076861025044543668262) (lf 44533509398541)) (node (lf 8120639543) (lf 9150368773764572102686) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 1107970729612066824) (lf 6241755165) (lf 6241755165)) (node (lf 16712106216) (lf 936823495189987336) (lf 16712106216) (lf 16712106216))) (node (node (lf 85837127663780156267462668) (lf 1135023662652096579) (lf 9076897090125446414440) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9150503889449974857772) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130500273559961622) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 8560226075896518934540) (lf 3522845) (lf 3522845))) (node (node (lf 3154485291) (lf 963870381587218448) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 9150449851752004452406) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 138004279394360) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359067) (lf 6125057704176870785044) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624270987) (lf 105557613084700) (lf 8781397866791225835556) (lf 13624270987)) (node (lf 105564995961004) (lf 918839882200645660) (lf 105564995961004) (lf 105564995961004)) (node (lf 122609976533143) (lf 1117024657037197390) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 6493920521460625080328) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190509587) (lf 1008906383028650038) (lf 936856480001851448) (lf 46731190509587)) (node (lf 1564843) (lf 7896125284738862252062) (lf 1564843) (lf 1564843)) (node (lf 778319) (lf 1130512367516958732) (lf 778319) (lf 778319)) (node (lf 778303) (lf 8781289767206029213708) (lf 778303) (lf 778303))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 9298122878036193493036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 90170355810340) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 8781316789903305113614) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238059478307651596) (lf 1008918473160097808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100948774286038799349235726) (lf 9298122883533751631926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268718) (lf 1071964473856475204) (lf 131957436268718) (lf 131957436268718)) (node (lf 3342691) (lf 936830091722686484) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8560027923010472411158) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 1117015860944044048) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078755344) (lf 9150539929242110165056) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584161841) (lf 138004279394392) (lf 7584161841) (lf 7584161841))) (node (node (lf 25839664226315) (lf 774706001822973982) (lf 9076680879959936892964) (lf 25839664226315)) (node (lf 134153036398740) (lf 1080980466318344220) (lf 134153036398740) (lf 134153036398740)) (node (lf 778323) (lf 698134917183275016) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 8560027915313891016712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386419851410) (lf 112155421147171) (lf 891820484265033796) (lf 963870386419851410)) (node (lf 2072765) (lf 9150666011339979096094) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 85221681070094) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981531652258) (lf 954849988058529808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557309087940) (lf 8265060175009817395246) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040943787) (lf 1062940781927301158) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 792711603501269006) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 107213926793232) (lf 1044917583901818902) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 783720896249823260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1117004865827618892) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 1130537662727225452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95667109314694) (lf 819749701120606252) (lf 9076590809066900946982) (lf 95667109314694)) (node (lf 135801968418967) (lf 7822194193255813709854) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 882780298319167496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1261056277933637640) (lf 131954482479182) (lf 1098992666073038928) (lf 1261056277933637640)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 85222083723284) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 8707655913298387664908) (lf 3440913) (lf 3440913))) (node (node (lf 7046832165) (lf 864786790262095888) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162573) (lf 9298122879135705120814) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 1130533260654116912) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244369) (lf 8781587005880947834894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 136350381572112) (lf 8707908120375079010326) (lf 13355835527)) (node (lf 4362477613) (lf 963865983540641820) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653250196) (lf 963886874261880910) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 8781280757807751200776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389090457605750796) (lf 1135014320024813612) (lf 1107982273275691056) (lf 10035389090457605750796)) (node (lf 499763) (lf 7896026205547059920926) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 698139315498287116) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 9076734907762302648328) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 1117010363385823267) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1008900880974069804) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130517865746268182) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044912086343942156) (lf 3473695) (lf 3473695))) (node (node (lf 15772000427) (lf 1135007169977434128) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 8855355989767643299894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 138004682096696) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 7305649324896429572116) (lf 3490139) (lf 3490139)))) (node (node (node (lf 24740957921293) (lf 10939383836) (lf 792723700276658212) (lf 24740957921293)) (node (lf 1466419) (lf 1116998268757737500) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 9150548947436481200212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 8707529810309797806088) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558232961156) (lf 918839888039215168) (lf 108857557303352) (lf 116558232961156)) (node (lf 1466523) (lf 954849988058923038) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 85221547114508) (lf 15101321375) (lf 15101321375)) (node (lf 1024097) (lf 6493920523659648335884) (lf 1024097) (lf 1024097))) (node (node (lf 1400995) (lf 94560953008144) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 9150666019036560490540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121098345) (lf 1044925283906158628) (lf 8121098345) (lf 8121098345)) (node (lf 3506479) (lf 7305586271203111387150) (lf 3506479) (lf 3506479))) (node (node (lf 130304007577771) (lf 116553870327824) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 9150666024534118629430) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 1130517868967493702) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 891794095985967124) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p31458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a94cc5970ba548ee91d837ea52f015494ac06d252700d41cf529180624a3e02a806c8f030cf43c047558eaa0ba43f7878ca51b00c4945c05700d91da63c78768a5130d040b85287806a01b2942c053250701b400380bea503191c34f51af82fa0b148d751d780aa475a8bbd17700d949fe03a80be8f87208c3e15227869e14ec9135173a2e60d1a93bc35124ed49f6104827ca46f48dc34b436b869e0daa92fc59b24bd49ee18f8308a4f3136c286527788ca0e0293ac05f234d491692287c2a4e71664261525580ca4692242c5010909490e270845aa14f0d0c0b6508b82b2047239ac81d0e69201640b88049fc3058c08e478790561e1c1744e9b9d363f82837c0b902d9406e32386969d373a6c8458055214e406a74dce9b2116495403081b520dd17662b083f306fd117e0be85d888bb1174254845ea14f04bc8534fe1a4863a6c84590a7026a3f82938c37f24df02c4936c7390f453f867f0926b806201b2934c02f00d9499e177823ea4cb164c2d85263846a476a930c0370121497e11781ff00ea079292ec0472481496e324830885870af416183088f3b18d42c846e78ba6175c37391ea8e4b1c943ce52598f4e17ac3f18808a4af00dc03981fd011d495680d812d214d494e2a28590a4a3165c2eb524f843a17aa926d22f0ba5492e3a7875aa493078c1845247804a48b2922c8230fce141a0d1c17d0345490e8538137211549061a8856308c60e0291fc23723b548f610381fd061148ee3cc87a0a47312cc1ef52378a5617ca91ac20907b6024a919c56f0d3e48c629585faa45f14ac33d522d869e1504222836a8907281c2f08a22890312042588482a45710c423f52298c8e154c2995227888e0daa912c03724190b3e2b1846b07010b3616682f5059d1f3e143867a8e73205c39c45dd8012001408d429f800a047214ec29f05da0a722ecc0650f9d048e017806d001e024a08fc1230022047a28dc5dd0a361762911c42109ba0fa23bac80f0ee948860eb8228a43f165c2f9514380e2023a887c33d058d1b0688791430d8244e290ec0e90239179620685e4a287443c88446c18d82450a90dc6c51f8548663d688230f69179605485e51f7d485e2068415082630ea89fc0831511443e887913f0d7e441a887c6c90d7a443a90ac5970bb5484e03880ba8d3b01c4049469b8d36149434e43cd86720f32908c0bf03ba01c410a520f86ae136c26e837690370ad4417878590361e12906c0710121482e0a68090886710cc32752098f42204e40f8812a40f01c405e520582fe077400f5203802614ca900c56506ff0d441bf51ff86a201441c051fd85060c228fdc03f01fd47e60be85730a6547de10d89c2a3eb1e7c3dd51d5802247528f9c1db047d1f1640d87c48c9714cc36d864b098547c62b3859086d30d3c1b4437b86a20dea3cfc81d0f3d47be25784c107c147b61a7853b06d147ae0ff8308a3d319e4376409981d203fa04ac095000e02628f3c4e106de0f828f2c145065a04140ae51e3828a0cc4055815ea3c3163c21186428ceb19d43328532879b076c1378244878f0f1c24e83cc88e311c4394875ca3bf1bf437d8c96a3bb1bf458c4c2ba3ba30ac37e8c2ea3bb1c2c3808c988ddf139437747218db21bb437786470a9a14ca38fc0030e421c7a1c4c06307111d1e40d874687130d6423c85750711476e0be856d034147662a38590a3af058c08e91d5802e02f28e9c28b0611474633986d2a39f0a0c16451cd82c6473405d5145a28a441c88486b1222145168e791390d6a45128e7c6c90d6645028e6c0170239472e8b08a8d010629428e4c0e9024120561ab817b0082007a149c28f05260c22401c81d10051c963928814a38f34cc69884c2a38b1f8c3ce51c382c603028d9c163236501e60a68078846708cc1168308a38302040418a4e8fab201c3ea51bf8ae215e412051bd8e121bfc5c051bb89b213345be51b986720d328dbc72b0ebd46d62a885d6a36702f400b811aa363165c2f851af8aee068a077c0ef023546b6074811aa357076c12251a989c211628d3c359071146961ac8579071106960be85790349468e26e842107c146863cd8733902e1cca3d9c82b0f65200640b8800a33f05ac57c519d8c8e19ea8cdd19b193217245be519b8b8a17445bc519989ba0f828cbc4df232b0c7c8c9c6d90ddd1e6640f87988f9f15e40d147c990561f223dbc74f0fcd1cae39587b68ee7208c3b947cd8fde1f3a394c7290f9946463ce87e30ec91f4e3cc881f0fa5463e3cc881f0ff546360a4814d0179462e2cb85d4a31315bc2f8518783b609028c2c5190d31460e292852b0be1460628c851b0be120963968824a2ff15bc34c480d8e5620328bec2fd049145ee0bf8181061145e60ed8212a2ef001c05e51758e561d0406f51738f261d3e411874ea2e3121c216844c8fe710b4238478185061d9e0ed831d061117e60a184d902a517de40e8766818717dc29185f88183030400780c28e5f1cbc3c0471d8e3a1fcc28b516f845245b6418877d901e1df23bcc82b0ef145ae074801ea2d310c422d4821904620823acc82b0eb11d863f78760905320ac414472d8e5a1d528b3c14300fe05548b2c0df22c71d3c411873ca2c345845ab80811375458603f808513f5457e1d683dea2bb457462c840318ed4576204840f187d456e2d083030985) (ReplayFast.packedGroup 6 0x429495a80cb212e3f369728fcca57b18bc8f852b59d360fbc05792b5006201b400792bb01220ecc97552bba59a280295ace9b212e4b447e6cfcd0056111c1b383b30776048c1049020a12f4bfc84b50a58f461efc39c87a10f32012c958928f004200c48ad80cb2149456e05790a59df6111c1b381352569425e785915b1f993f7674d92b30f4a1f543d1873900960e6c84c901901963c9401792692562004480b8465212e125c9848fdca12f141484c50198736426474d83ef20324b4480b501980aa4ac49478f25001201bc977811c9fbf151c2b486cb0b2102b67cb8395015a4ac480c92df211102b67cb83950736425c8508e9b1e4e02b480c812f211102b61de802900de032c025817700aa4a3c0048031023a3f7c0ac844706ce4ba43cb879b214a1cd4399862f015a022410c81e704f13e5e7cb92ca815f01bc1de80af0832056491ac50302dd040e025923502060d3c0258177257948d603792bb23993e5e7cb839f006a48d47c48f9125c24abc9478f7900da00447c8846507021e943ea8e9b02523db42828497261310fc07f4be7960204145f352fba3061a7a91acf97073e00d474d923520e641b41f7804d0aba0dfc3cf87f9260e41d4947901125f6032c78f820907b6048a97dd2d120d948d67cb839f006a48d4847806d00aa4bea91acf971d3648d41f781b7211148d67cb839f006a01b402a800f25c23a6c0db9089202a4acc232879f0ff228040658f23246a4244983c5370c261602982c05524394b462328a009f2f3a6c02c838f1f2e3e24839907720e23f6e9348f1f019614148358f1f256e4b427cbc38f00b23a6c7ed8f951f1e157c29d92691dd247343cc87fb0b0218247cb93038ae2469a980c3f1234e15c485652ff82523bea97ec15902d94be697e8f2aa1170d3c03791cd0052422c3cb4fdb809605dc1c780591d364be496593011fb649a479592fd25fe407a97ec02925d210fc2238fe500620262974c34f019601bc1de908b25f93f6e03680310a76157c0db8fdb253a1e643fd92e8a603426c0db9086a5ff01bc01483bd000649ac7f24003869e039c223800325fb1e5c1b3508b8e6a000c05780e521154bee097901ea5f30fc485891a70ae206dc84952f78d8e41e297ac4db08b14bce09a8f6ca5e313741ef507787e2469c2b8907681270ecc1dd8093041242aa977c159015d42c61f891a70ae242c295ec06f00524af2954c0b125520d9a972d2e51fb604a484652eda032405c78583ef009a01bc1de92c5a58a02c27eecfdd02524262079c0fb01e5473601491cca5d7141420c52e98c3a1602973d07f08ce4212972c127025e3f8a971c53d0dc21972970c55f0aca428a96fc12f21414b7680a9011035e404a96dc46b215d4b6680e846320454b5e258850ca5ab15a4365901a902f205c8479069036641e295ed2bd23994b4e02b880ea5a300a48e68419259f1efc3cd52cd9e16119479452cba11a42a40db9070a14b0fc41f790a4a5930ebc03c450f87de013495c92c7235e15b40d08219016a1cdc39c87990f460dfc2878563213e3ccc1de8368a58f01341f78f1f20d64adc03780af258b1cdc39c87990f464b0e1b4850f06fd4b068369089035e41f295fc0d101963c8295ec0030f2d4aee95480aea573013495987a30e7202bc05a806f04363c8295bcf1f077a41aa95ad087077a3c8a91bc55d06fd48a62ae862106fe47d420e51e98c42183c85851cd877a47b28d9c6d70c8e1b528b3d0a1026a3f7a8adc027088e0ef41b3482b804e1c7a40cc81920fd208e8c18696903f159c8d8481d87de0fb47cb481988c6421240bc817210206bc8394817836e0724833480f846e201e2b981a08fef0a8408f46e78a9a1b9a3fac31122cd1fbe2b792368fdb016c8e647e380b646ca3f0c6dd22b51f7e029806c8f3b15143ce479586ae48a2167c351059d061636c91e882a7050c0a9415f828a057a0bac175030905560a1815482af050c0ab414f8286053a0a8c14302a10d961a7836486cf0d3c1b3436d869e0db20b0c14502c105760a2815c82b705140ad419582ee06521c0c35107010df61a8837c8ec71e543b147578f2a1d5a3a5c7950e951d0e3ca87428f171fbc3c5478f8fde1fb20ecc78f03b11c9e3c787268e471f8c39147a78fc61e9a3d7c80f0f5d1db6407876c8e83203c3a0478990461e2238dc8230e351eb641187ac8f1b20ac3c6478390561e0a3eec80710311efe40b87be8e63207c3984003903a000a28bc7f70a2d1f6e3fa8516894b1f8425247d98fb612923ebc7dd09491e363eb84a48f171f7c25247898fb21292174c78d05d11dbe3c582e88e371e2417441d98ede0762001c71b00051c8e39180028e4f1c9c00152b38aca01441f7837e8bb301342ec52b180aa49a2219c6db0865480602892008ddf1b6437751e389f2478a079c14b01e5193e36d864e83cb05fc0f241a182fa06820cfc17d033d0ec61ad83b0831b05ec0c6419d82fa06721bbc35706ed168636e85a08ddb1b6437646eb8db21baa374c6d90dd110f61ae843c82d305240b451af80c246ba92fc17f24bd498e02e9262834b01940d252af809a01447c452ad886211ea955c5fd0be14aa639a8796a54f14442f5421780ae05f411a81a0842308441778216a54b1a4c36952a380b201b2950c5ff0b014a7e03780b0a53b00ac913529b802e)) (q (ReplayFast.packedGroup 6 0x48041f680bf0472456278fc053046a4a0a774c05307d1208e9439128903308e405f4803a4d23da21f4c03300d90f8e1f184ab07d11da62e4863c8a1f08f44034263a5b2119496d40e5867e0b2a059c04f24ed012632f85328007012400180571f263e3493592f28093000c02b8e9b01ca0e542b6839b03420864934804901964afc935806d1e4e3c9479482631df600841f785610bb2111c3d087a30f3220141b3836b08264a9a024c00301ca015c934856d034208641cd83951d363ba41f7804d016601242878f2900de0ef401492c48a1f015c2b681a1043249a41f78049259a01341f7806f005202c4976873908ca1e8c1be4049809a208c024926d06f902ce774804d1d360fbc00180e500ae49a42b681a104320e6c8d78769247e02cc79490af00de158c93840b3809a0fbc40c8803243a0564059850f0e7200a43d192411e65200e798804d07de01bc01480b110061ce422387a324823fa240cc04d1e4a427c037926f24811da600180e500ae15b48d78ee9009a3a6c1f79269034208641cd8f2b251a1da48568f1f1e511da63b488191e633c8c797c1351df5206602683ef00de00a440187f7088e3f9a3b4c3ef1402118c40c876921293cae026909d1e4a3c7e2ec806f24dd3ba600180e5072a015c844926b22cd20ae2329014904742642329016900701bc1de92a88ffb0cdc1a647bb80520ef420d87bd0f761e643cf92c28fef01342ec821f24dd1ea6310860921051da616982d913aa278c1a5873585060a5a2fac035251514562bb81a08093405c7928049253d02d60f185328097012c20d40b3816a000405940e58006015c07292948a2319cc338837688ab11541bb42a18a46174a131c057101e49a479740e58006015c8d2404b8ab61eec3df88030ffa17ac28885808007012c7c480031f1606bc7c640ad8ade208a025c0ad20e23a6c00180ad20ce034402583ef01ca4b4480841038ce6115a072c0d100aa4ac4081839b01ca41ca081cf1f009a0fbc83592b700524b1c0ac921d1fae111c97483670a2a48ea072c0d1009a0fbc2ae862106fe1e8c3df8505083902b6025804d1d364acc3d487690aca039410d819507de03443d18739016a0414025804d1d364acc3d487690aca039410d83ef01a21e8c39c80ad00064b72072c04b1d36000c072907f202604bc83c40e5a5661e840bb804d07de0d4402a92b1257e4ae4790815900de487408e8fd901ca20aa056c0ad0169012e0018e9b0096419c83680d1072a01641c7907720e649a48358621256e3c7c20d92cf2399039e29f806f005207b404491a106d1012e74d800325820e5402c838f24d2012c85481b320fd012e95f805901ce06cc10d804b2162426c795806f00520ef405887370e6a1cc43dd808904c6106a073c059210241ec790855f0d8642048e687990ff614ec2c086092606420a057d18123e102b60ac87f70329024e2b385450c4e1642001c0ad00063e4c3638f8c80073a6c00183950736024c836907120d60fbc0268fdd202211941be87a10f461e6439c87bf21663c7c0179269001e00440948fd7012203fc04783b3087e08241b2853f20e9027e23290108127000c1cd8395015a3a6c02580af214242641a883ef0aca4acc3d087a30f521e6439c87bf0ed242cc794802f24d24ac40078011203a024c081809f21563f8a04fc04b02ee039c015871f013e0654152908c82074acc3d183ef0f7e429438c841a815f0e6c3508e9b0206159495987a10f521e643b480af019617d41508ee9006201b400780111d364acc3d08799259a024404780ff0766082421f83650a7e408409790909dd31a842b292b30f421e643d4876901960a847e680cb25661e843cc90968543012c02a92b1251e00240108121245a0a8479881950a8e088495e8f2e8beb3c949589017025e421a057c04b02063a6c1f792b30f421e643d187bf0e720e6c80c80af0bea125485283b3257620760179269001e02422fac04b25624a3c010803122b5040e1ca86c72111000e05680030bea040c85481b72119040e1bc839f006a4a3c361901f025e423a001ce9b000641cc836907100b20e3c83b8fda80073a6c05680031dd242a408190a100b24c02081c81d203a428402c92691e52032c0814ee9a5623ba40658f288007012c0bb8e9b0d86428c02c838f216249a4036909b1e564be4010803100de0ef480f80031fc917d683985f520e13db6967841a9dd341c440e8055009605dc8548f2921424c04845481da1420e3c84c45f58d9241a2056ce9b1f2e0e541cd80ad1f123e4c7c88f8f255e17d47bc812f1f1917d62b2805525624a3c7748009004200c41de81211eda0a8422383670f2e17dc3cf81952402086440e85670c5e17d490f827b04f2167c1a58214a14b48048fa8418815b3e5c1cd83951d3602b483690711fba404409790689fbb0154958928f1e3e002401080cb023a056496340ad9f2e3a6c02580ad07de4acc3d087a30f321ce43df8fdd214a42cc794802f24d24ac40078011203a024c97290ab81fe023c21f820906ca14fc85550b3819602ba852ce9b1fba4acc3d187bf0e721e843cc83ef00960e6c85292b501964b2c018806d001e004496680ff0122023c21f83b304120d9429f8541204242cc232867318d94b36785812f1e454b2e74d804b25661e843cc87a30e721efc7ee839b07de) (ReplayFast.packedGroup 6 0x344446c86cb1a1d086e0f4887125b6341a062c1e9029a052445e80c51c72087c05d8d2c818b22f40a68149018a052c0a6821b02fa007c1ab88a083d307a49658d0691a7231c41f82f10606084c260814b05f212bc0a683e706ae007c0be824111c6086c45e81e911a6341a0f4c1e903da360210dc8f1043e086c6d148f1898212dc25784bd1a2e08748e348e3829a052406248c7907e0bc418182130982052c17c84af029a05246de8ceb1b8235d447881ef07ce0d5c00f817d0482361c45e8221018a346a41fc2f10606084c260814b095e053441f8dbd19d6231c6ba88f107ca238c1f348f19aea07bc0a5814d25ca0efc1e08db51b5e238e1ab801f02fa361c1cc81ab1965231e6758dbd05e20c0c10984c1029612bc0a6817b102a007c1f38daf0782231c43e807f1095234e6738cdb19c6086c0f588bc9197052c0a692d8907f234c1788303042620fc0a5814d119607ac0f68ce302f6007c0f6814d029607ac6718815095e13041f38ce706060be48c6823f19b623c410d85af11c523c6673830305e20be4257823f19b6086c8c988f0a5b306340bd851f003d232e1788303042620fc46992d9095e13041f3918d11954b960a5814d1186231c00f4d219a420efc1dd8cf29a4333e41e08de891970c0c0a582f9029a052411f88bd1142007c464889d1a42230a450c1491196231c4508d21815634841e08cdaa5b30bc41818213107e13040a584af029a0d5c40a801f119221b496c83e5118620ec203808119f14b8697081a7037a32ba970cd71036232b296cc39725b206fc0d98d70a5b335fc0d38d9a91a70bc41818213107e052c0a68d9f11a6007c0bd92d891a70bc41818213107e367c46992d9834e3602469c51f031920fe260814b095e05340be801f06ae147c1f3883f1a0e234c0c68d8091a707a496f483f895e13041ab83e725b207ac463883f11a606fc68148d3895e13041ab83e703d6231c41f8cf30776234c67c483f83d621c4040883e91a718b430c88d2907f07ac41f52d98a3e4b640f692df918e4b7643892db810220fa966c2f10606084c675814b029a4b340be801f037e147c96cc18d19c54b3667581b319cd22f60a5814d117a22ec00f52cb83d6338a0adc10702b50ab637c82ad04490616271831f03093f9e2bc80651fcd4b1e04281548b6b16d42e08532a553100c264808502aa41ac95452c58a9e153422b52c38a021a4c08b847ea5831b742ce84c2a57b05fc0be823ea57703f4339845ca573043c08a801ea56f13b40a184cd0f114ad62188458a55f078412252a989924562953c5bf0b6614ca94fc6670cee14ca94ac261250f01ac071528387520e842b591a68fe3133492847438e861fc293dc58507060e7a0fcc4b9096611fa0fac1f905c207d2928c31100fe0552314c62924a149de216848908990ed63e78296848f128c1da844a8487091c17b8242a4e309340eb81f6a4df168c8c9526d885a1e3291dc0ab045317a4114522989be464a8b7c5e922de1be2913c577033d487e18d9192a34b12a423f51a180ba06728b5c55103191cbe114872f07f5456e11488258ec21dfa0abd15b104a055a8b3c7770e5a055a128c1d704a207da8adc5af09aa1b8a8acc3ab0791455633686eca21f065c88745b78b8616dc299511b8642446a8a8c37908f5451e141829aa26f12cc1f251298f0a1d7288dc4df215543d62b9819ea1af06ac85e50b58eae1f1a0b0c4f901560582859c43108f942c617a829aa15f03d414e50ad81ea0a6a855c5c7232542968db83faa14315bc97d509f8efa089284ec56f0d2d426e34086871921426625083c8a12f16bc55950918f8a1122845c1090569421e83583c4a0ef15b40cf472f8e5e1ee283ad063027141ae3d787528f9b1f3441950638e9e1d12810c1df0ba53cb672e8f2d03823d2280ec7410ebd40662a58f78a02f016c8b5501181da007a149c67b050649ea03ac0750525403e39587d68a1f01742874fe9807206327f3c557008217d27f2c005031911de23b91a69fbb155c02083769fb7463c1b44fd787923f363d787d69f97150c1b44f97875a16827c9c28305953b8e0b1805b240d009e0138ee3223604dc8a84f918af206827c7c50302e5275608289d49ef300cc0c64f6d8f8a1f627b4c05707d13cce28c818c9e4b0c748bc4f1f8a96063229ac3ef2451009e01385349007111c1b54027804e43d440190b5104700cc94748038376446a39cc02f0fbd17d60d181a10f02063229ad0631e3e4542013c53521ae4b4c8ac805710463f2c4019137009a17641f987a10f461e6439c8f331ed201bc0139147019602c410c91db22aa47342fa9128804f454429a90d7073244a4792900f1e663da401388231f964b4c8ac8803226e17643d08799244e0e748aa4f338a6a435c798c05724d13c9e2ab818c900714d486b805710060e4c29a90d725a64564792900f10463f2c8a383f101960e3c1ca912922a2455494e83bd0c123db229ad1511e4a403c4118fcb1e4e45541cd91290056111c1ce8395228e44dc95987a10f320dac1b385350a860ef485a8f6900663cae101818c9e4f4544792900f035a42d4019928f0252418a792d15100623c7c94790629e3f04bc88d482380a6208c029806d1e3e435c0298007004200cc01890b5201e150c0d69155072a0e748a89137228e111c1b587970f3e))) (q (q (ReplayFast.packedGroup 6 0x20fe0e181cd1959205666481c11afd1ef62a8820b03191cde3de881500aa052c25b84af02921d9408e80c502de143439b91af108d205641f80310f7a205241fc83f0f7b12dc2578149073a1ef241fc83f1029211e4238dd51afe06a46cd4847908e070c0db8d70908f35dc0d68d8c907f20fc4238d591a7e04a46e848478066070c6a981271a6d20fe6b18d49024e375240ac8151baa1d940628d7f03524a2c6cd48158eca031440a81c3035a4a2c6c648159aee06dc9458d708e6f12dc25e839308f503160198087840a45aa011c0231c2603146c08087199a0e7471681c31bb11cc601880fe81ef016c8c640c5818a12bc25e80f708ae22f407b82f105fe0a6a07bce211bb20a5409a8d4c818b008c7098399199a021e71081371bb1011612482788047021c01180451b020e6c71680f719ce015c06240f7810e008c1cd8e2d008a36040be80c5835a367a058c14b029a05f4032801e8047100425784c107be008c683814d010e00bc0484087999a37646bd80458046341c20084c1029612bc0a68039008a02c470280871b3e008c683830305f2031469683ef01ee36f411f80d123ed03de01c814d01ed03160118d07007205340628dbd01ef080c04740c580a6333404381b11b3d02c602c8ccd010e367c0118d07080202c410181b11b79021e0118d070802021c02b8ccd0162080c41f8dbc816300e426084af029a025c79383de810f008c683814d0072100425784c10296011640a83df2415008e03d80231a5a01140438d9e808b011469d8ccc810f05340a4805d018a08d405d40458046345c696402388021304257807b07ca052c0a680cb004633340228d9f010e0fbc702835900b20e3c6f98395077a38b40588847003d02c60198d26810f008c66680cb096e12f4043805900aa38146b3847d25a23882043c023199a032c20084c1095e01ec1f280871be60ef44f8408780f60c0c0a582f1029a339c40a887f1242085404288c8808b008c66680cb08021304257807b07ca05f402b8ce7018a37cc96983bd1c720fc44f840238eca35d40118045019601bc20084c1095e01ec1f28dd90e6e38e41f880b10f321cc46bd8d7d1be60d3c1de891f06d2021c2a080f71c7a0a546a64d7d8296053440a80611c4204b46b34d7b8382360239bcdd91aea203c030812b1acd02c63d08737008a0fc4058821919f217647024d759b3e34ee0da8dd89a4f06b46c04d2189f6057a68fd2cf06d1346e2c0918f2399345e029918c99f301947c84cc1a2c22642651cca319f2031c0658cc099f3327c0678cf89947328c66d80d51a4d34560a4816e9a230ee43c64d0f8b2e0be417f8545012647e434682ca99e72b440548b0099d706fc74d4001877a0002673c14b029a0d5c01a801e8f7b14340b740018052106c3dd87bd00021cc4044471f8b2e159c31385f081ef1e6438f80f706cd338e6bb81371af9197e32f86ec99770bc417c834c91970bc417f8cbb1195337e17882ff0ada1644465866d197700f414d4cb38ace17c2478c47b023a0b2a469c0851355231e2b885f08fef01bc06483f30fed22f60a5803d01fd22862cb91f88ecb0bc417c8149069a05b21b6c35706b20e920f7c187041907b633586ec83d315ac1d040e78a46176a062c0c501ce07a46d78035196600fc0f641e981ce33ac6de80c503d207bc1b68d7483d3039c06281e906db00cc01e8cb303db34ec0988daa83d312bc260835f07ce039c6758dbd078214fc06282f10606084c0f48cb31aea07046d541e99aea00840188d3b02ea1d948e288d306d9039e06282f10606084c26084af01ce341c0f683e71be62284666803303d2360445e8e13073a06fc71648bd81ae0ef44d748a181ce20fe0e38dd883db010401a8d81037a3332073c0c505e20c0c10984c1095e12f407388a103da231c01a803107ce1164478883f117a0e740df8dee91e307b41e08b4f135e234c064918d1a29234e07c8a44918f031407382f10606084c45088c7098212bc478835f07820f9c46948f1907e32ec1cb81bf1991234e06280e705e20c0c10988a103da463465180c9135d231e66281ed05e20c0c10984c1096e12bc1f28cc1077e14342828b52917b34846f480d7135d228626084af193e00d4019803107ce07a467181bf1a060e746908cdf19e612bc25e8cff08b2111c5a740e781ce071c677421b87820da2073c1bd01ce071c0d88d8c81cf071c10d80d31aee143c0a5814d102a347c6e483c101cd20fe41f8041006a32b241fccbb006635ea10dc30305f2086c8c682448437086c41f88a1195a4b840e581a10ada35fa450c83f04364b840de81bf034215b4664483f843620fc67181bf034e340c8ed8ce6907f12bc26080c5006a0f9c17883030426086c45081e9006a22f441f8d7a917b00d40df81a7117a0f046f791db1b2122f65938255135d22866c181bf034e228210dc0c505e20c0c10984c1029612bc0a6881500660f9c10d8df71a1633441e081ed01a626ba450cda323b638c210dc4af098205340a5881507ce031401982f10606084c10d8c9f0362339c0d0856d0396340a10dc1ed043620fe1e08b270bd22d3210dccbb036236440d0856d039637ba062c2f10606084c465883f05e20c0c109814b05f212bc0a688c711a607a497280c5048205f400f821b25ba342c9668d032326237c37886fb0dc2) (ReplayFast.packedGroup 6 0xb240808113022e476c64793250d9e19443398c8501f2134c09d92770f861d129a8c70319354d3e64c8bc517fa4c3416985e3269e378c87a8ecaa69f32645e285e30186432a9a6c05500a605a29a5c0570a294d2602b81a283df49a40f753479aea17b42f78d630db645aa992c489264a1b5a963c34302e51d9e1a087669aeb170c6ba47f389121fca159c2b305ce088c112809b0de24b1c0b442b385620acc08086f102d2026c115533d8bd24cf29a2c693022e0b2a9a1c4fb23c94d06002819c9b1b06446c6533f84fe0a5a0d2d227034a06740308480a67b02a41155329850606243c086db26514cb607a932ca677029c27c8d06a67300c414b530da61a2ff299bcac31c422cba99ac0db036a088a999c31f26214cc60548c72a65f171c671532d80f6053a995c7070e16325a994c2830f020cf436e8d80a64f343c642477780fe050c3bb81f103060a5c14e827f0ce61e1c642874d1a1d1dde0a187710eee1e1c396827f1a1e0a6c992c67319094c8e2b7869e9aff0c746bf8296a6431c1c64d531b881a4c6a98fc40718e14c762098c4ca637375405391748ba3104c26785d0a633492c15c531783060a6298acb791a1e3202989c08122c94c462e286eea61f0c3c15c530d83222f12985c57d03a14c261938dd4a6030e1424052ff83060a728e2c181238943de1e090f6a26f129c89b52fb8dba077c1844189863a06243388298a5f32c0c69052f38df62dea710c4fb1c414bbe3be822aa5db28dc0528a60a2eb45d43af52eb965e361c530415f8662057a974c14b050a1d9a8fbc0b923ed4b967cf91a1216d4b869588168a5bb1dd43a952db94de0ae45ee52d994c20ae45cf52d188461da2966c0610341426684c875aa5971de43a652c782020ada954cd49052d37662708dd8a5430a746a4845c9b7b13542d78dbca52f1684299524d80f6337a91fc1d5061148a61b88de886070bf417783030169480e17e82ef053147de05b801e8c9f0a1c32751ef85320a6c01e818ca39325944b38532a38b0a1400f518f8ce21b3a8b5c31d0ece45ec1438532a2b7478c198915aa1331d3c6c34fe183c2007a7e5cde9000a00d48d383a69c73090471c824483cb0eb41d781e49f2f07841244f9180760ea205ad17b016a0c22795c0391e3d37065a98b5f165e01ac6e04f278072450a5f4cbe901522e1a71ec7411ae138e602e81a29c63163c3204e2d8f7a14cc00d80be9c4b0a1c1844e21814a057a622ca9d0572311270ecbc3014a2c6a709c30922f6077c2994b0396062ea40538ad2960702940548b029c0b4a5c1d34df78ff21e7c2ec4df380760dda6f7c017024137a61d4839f00b2469a6f1c0570339377617382249bb30dbc1ef4dd5814e13e40af4dc9830e08426e0c0a9080e03826dec0831b6b101c8ac4daf83be3e5a6d5c33f0611368e16c83469b3f077c2d04d9b80723caa6c8c10b09ea05726c6c1cf03060a6413f82b30cfa1b4a6c3c4d924a1360e1b7845c9b0314cc6be8199059135fe17e82149afb1a343488532829b0b440a64d7b81ea09fc14d40e5850603926bac31d1ae935de2038d669aeb09c40c481db041d35c603580e09acf020c94a4d638bda17bc299414d84d20d1a03ac14d00e914d60688534848f12741234d5986224aa2662c55b1989056e27a815a9007016c7f041d98056200a0bcc17903b1354e1888d3a99c70c7c6714cdf862a337a3cec02d1f9511de2b88476859f15b43ce404f809e0b3a6a6c3f30c0a158410f85930bd511562a9845481630d640584d4980823c9a69fc31b245134ee26b92c69a6f135c8b992c69a5b134407c831502a5349e34686910b69345e26e84250a190c361868265068d343e26992508573135c15c4d018ce6116a67fcd0119fe130a238c47102b9341e0af901d01c1339e27a810702b9338e33686ea99bf13640aa4cd78b92084a666cf871993118c7c145d181be1cec39e87590f5a42640af42e38ba21bba15cc08102a90ade15c82e3056d115601f8454998b14dc9504caf80aa4722656c10702122b92463c597118d24862a6924c91e30f542e948cb868a244a41fc5c90121205602f918c8f7b00549014045808a1d9239bc0390f790116011804510290be61f68c6c808b232c02287371191011641f85df1196081404380050c6a0c0c17c918d008920fe31a881f119620fc6d181b51bb9232e4658921107e23c46c181c11bb924862b6880f046e00540308d0f033d23c60438005247e389409b8ddc9197151431a856d0b22052c25b82f905fe12f40a48921010e081401c88bd000a068c65691ef11960e4436588f0924320fc65791af124207046714caf907e338c41f81c10de2378a655c061023924866ac812d1ba120fe41f8737195e32ac03091af19ae48fc4904caf8e6e32dc0978cc4907f1cdc41f88c9194f00f404348bd8082021a41fc737194d205640a802287b308241ec8094902b1cdc657883f102a22f241fccb7107e3322657c737010e00f46578ca7996e329c09a8cc4995f32bc70e81371ba932be0e68d3f02663742423c847199232bc0db8cb6995b08142a8863519be146a490c6f119a123264648cad195e06a465b491f982a1c1c63b487f8e0a31da423c84710fd232646481c1036a35c2464cd8d035635da45ecdd5038a35da40ac1cd102921fe6ea81b91b19211e0e681b51b35)) (q (ReplayFast.packedGroup 6 0x2cbc9b485af173d4db625d84ad08b14da65e28a61165e4bac03f93678ea61dd40fa4fdb87823f6a9afc7591c414d7612a8261165d027604e8172a6ab15dc367534f885a11c627a8470a5cb458c0715063a0c6050286bc4d325c92ee65dc908121ae3ae25dccbb90372071483353358b0a18f2998c4d3061e4b9607c8152a44f060c9b350f59d9e489c7534feb80a6015c11f4c97857202041709334972309a412a8b90990b325c6408aab05ae124c269814120c60542615c06b26e92ee674b81ad1d492c765d88a611772242e07c9276813b0c7404e87ef867209bc1a646258a4e14b42f8457f863a061c64241d18cda338c2d18625079215f4250934f0d9d02760b7833b02924b1c13a809d0db20c740c282e318560744141890b247a0c2497281fb25b62c742bf87ef26be058c2148bdd80d639ac72980cb1d851fbe14182c92716058c08b87ef00d63a9c76582211cd515fe141831d05322f749af8b1b02c615fa5eec28305924e2c0b1811725aa15fe03582db266243020e8c09d030a052436c8bdd163a4b640e8857f21ea46840ce8011000a03fc9b4806b1cd515fe9ab8bfa83a34b641258de325b64b9413f8bfb065606447f581d121924ce42bf9347990603e45565339955603e464041d180d215f40e890c70ed604a43c182b0a5cb0c7418481fb052d4b6e9358031002203fa96cc2d326dd2c7658e8bc097bb0274615831d05c6061436c814922f6092c3368ce312161bb42dd8205050e0a1425384c5053a03d407f800d000a00c401f8533033a2f7496c806b1d323b1c0d68ea6a5b315a42b3806b1d9e1bc47654bdd8b0e1b3c3478575024205a41d1809b080201ac16980e114de2f7439e874f02e14b1e18e928982de477619d834c99af15cc2f94c2b863a19dc2e686ea97f72fe43818bfa963b1c0c5e14b1b8ada164258ccb190e062c6a485c31d0cda338c10282989017003c0ce472d8ad24d7434c41718102054204ec171013a0ce494445eb862a0ae22cac1c7039606c48644323a70e1d72155c3150bf102760b98171066e02740c7890b033e46840ce8de30ada018419b833b06462e1c57080a505550c8e1918b0305550c8e9bc8ad285570954972409d9856242c0b8833b066e0c8c17b8b1d063a02745c38ae11c421d6c3a78a6f062a337c66b92da813b30ac485817106760bd404e936d15a60b4c0358105204e4ce47534193886e1a2c331864e813b242c0b8833b06460bdc58e831d0322064c56984fb028a17f40f38a6123ba0c543a6872d0eb220a46908dd502ba027415782ab0df20ba42ca85eb02f2202a8eeca61062a337c96c8cd780f6335a615cb1d02e20cdc19d9355121630ac8ee935b0322029412a8f98985705c419d80c092170d240b841ef8d0e04247494171a6fe07bc0b842c5885a11c20f7d37f258e242448582c5163a05240f79329185907be0a4937f258e4e3c9c8890912160b140ed8bd318564d1c71c8245033615b4484890b03b607bc03582d326f63b1c75992e9037e4e348fb4c2ba6fe30aa9c8d37f02e24b1c9bf890b12120b149c7918702924d1c615538fa6fe0b141388c2aa71b061c74c41ef863a07ba9c5c283058d4dfe162826f26fd4e267678e87055e3a9a9c3c747027d4e160358be923914e0e41386e2a7031bec5e1483f907e0832162c2c502e54db612a936c858b0b149bfc31d069933366668f7ea6fb02a454a537ba6ee32e40e48ccaa6f301ac16981051d0d4dde65a8dad039a36ea9bace691ca2032c75a52e59cd24b940e68fa4a6e7015408d5371a6e236b203ac07501754dc66c481b519694dbe16d8bfaa6db0b4c85b5359900216c2860ce651cd6070c73842c5858a05ba3a4c7410e910b169ac90c1058a4d7e0a48283063a0b2c2bb81a10022001402e8169096a140418481fb24060a5c32380ff0ce61a5a162d359218205cc58e82750226045c16291db23be1b3c32886730dfa2aac6468c8109b234b407c935ea6d715dc02e81a0a6b343048d08de302e609d458e936b26b24d6a9b5d35500d60b4c735536997d202a454a8c6105a603e47fe85e318e14306860816ea6cb014c9b2806ca6cf03d414b5365800e02ea9b1c109204d4d862ee928ea393337c8b180daa18305cc13a8b1d029243048e491dea6bf42d493b51c985060b2418e92fb03121a4434686fd23914d7628e8590a18305cc58e90c104ea4d6e37e8bc0a0eb0c5483a85f8a18305cc13a8b1d21824d52146c28d06114306860935780d64d4a860c173163a430413a93558dfa2fe2860c27503224d549ab8055251e49ac0c38035053a19cc1698feb2182431c22386fd19014d5e0c8827526ae4d6605486fd18e14d5e16990271f36014c9358feb0252431a9aac27523bd4ce618e8055267201b2616c6fb185945b62f484f7267a45b437c5339830e4ce29a9c19105a63a9a992c05502414bbe3818c98990b00bc10641ef83de01b258ed2c7185e0c746428b1d264a0a0c19b834d049609bc13a8bc519320cc427d8e2125de178c3b0818f10660b249a7c67d0df14c966428b1d258e30bc18e8bfd264a0d3419c8bc5261a029412a82d325c94c966428b1d17fa0cb49638c2f049609bc13a8bc5261a3264977c0a51c42178c977875e990b25ac4b492c7185e0c740a4833b069a09bc13a8c99155e01ac9a7828325f64d440c48d7d0596) (ReplayFast.packedGroup 6 0xa8c5e0826700fe073c18f8075030a1bac5d885a31a1e1d4c3ba81f503060a6417a8ac28547073c18f8075030a1bac98885a3054617e4474c31100fe093c0eb8c450ee34b740fb45f9854601d40e7831f0dda131437585a32622027419985f90e7a1d6c99b833b069a092c6e045f9813a2d4c04087ad1b6a2d7a151c075039e0c7c37684c50dd6168c9888185013a2cbc5cf807f188a1d4c3d78db51751073e0b9816f039e0c5c557809d149a01d415185f905060a643b8829a8eef045c9c54771807a1bec5568f1f0dad17e653083330626075c1278a6f14c231a403582d3032239ac6f18f9a8547073c151434785a20d1a0e7c1730bf2073a0e9c05b0235073e0e98317028601d404e81cf16fa4dd4188824f03ae1dac13f87711c3a2df40eb832b0f0d1dc6188874d0ee2053c5c381f08ed70c4414c829b030603d43bb41cf83a60c5c03a83150ed601fc12781d71b0e1d4c3ba81f103060a6414181ce8edb0b6c03581408ed7027497945f983a60c5c03a809d0eda4e3c3b5828305320a6c0c180f50bf22df49ba831111d117e69c783150bf21d4c3ba939100fe075c0f8476d83a60c5c03a809d02de0cec1a6824b0ed60a0c14c829b23de060c07a85890d9e19f4349876d062201fc474c1d70eef4e340a7476d813a2df45b883150bf20ccc279874d10521be42f48b5e8ed70c5c0e9816f06760d341258075013a073c5be9375261a2ff418881d7065601ac3b5814f01ea1dda3b5c2d306561d343a987830eda4c2c6c641cf82860c540e7807f03ae361c3a687530eea07c40c1829904fe1e1c1959384839f027459d806b05a6064447483150e9a1dac2fc81cf170f03d497f48e986561de499e8b5e83a72f140e9938091cf00ec8a141d3a6b62f1404e8b2f00fe23a4473831700ea318417a82fd050e0a0c1a68b87049605bc03582d32392026c64b80f5053a060c0e94c97a0ea040436b81690b1212cc94b41d3978a4bac3a9876d03a615f436b4c738a0205a2630c09d062e01d414c829b03062f1497587530eea1d04597831302de345419d834d04964da40f88d49194e075494a8309080212b425f83de9787163c36b407580ea05ca58ed213000a450a569cd87264d08a619980a904510ace16d8eee80eb0acc33c866d00ea2ab454e849315a61c0c5554ad3813a293418b9311012a2a2404182db1e890a8e9be8a6080eb0acc03a833b0cf219b418b809d163a2b4c5e18c61054601fc12790f498e30eec3ce4c6180fe093c98890f518892f0e5bd8b6909a603e464b9311069a2d4c125808121ea05c2569c317013a026c0548ad3049e075c5e18c710e0631ca5e1c07f06220cec9888c450ea61d443ba874703ee168c8c984a702d204046398c6101f2124c035813a963b0acc03a833b0cf219b418b8651013a2cbc5e18bb100fe134c07c8d0f09261d4c3a887410e8e1f1458e8501237605a404d834d04963f928ddc101022e04f416b8b86a1eb1d4c3a08fe580d6036a70ec28317f9362e3a887470275320e19d8ac297d30b6c09f42b382de0cec159809d062e2b0e13c834c85672b0c1598aaf26fa2fa2634c33b062e058c9bc8a6f2342064416993570446362c029806d24d61dec38d8033267d2fa65f486fb15592fa604e8a4d049e075c1998a9509ee45bc581c67d0edf163c36a42b3958605bc18b81430566093c0eb831100fe2c0c199806b01b61d0439e87530ede1dcc0a7827f244e07c2581cac301522c0c3398c750df631ca581cac3015231d4561833302de2b0c159831100fe093c0eb8d870ea61dd40f881830ea21f143a6877909b2050c19d83170f0e09fc14b92db01ea02a404d86511606318493b8c691633140408b816896072fa4035819105a643d4378822495c315d434c42b386760c5c328809d16fa46ec570834d04960acc5b4867325e50ace03591c901022d4c03d8333062a34b407c874d0ea61d443ab87790f061d043e2882701c249dc371840116e21bec2d1850116f60f8c1af845108564b0c59d819105a60aca570c09d15a702a45af4ac382de0cec18b8651013a2f145308b2f25d601fc3a887c5069a092c03591c901362b0c33993809587298426c8bb1163a03e428081690202045c83a82d3170d01d65618ad30cee19e43368317013a0ccc03a8b1915c238843ad874f05452b86555870315590a8e68793150e06320a03ac33303ae093c36c9311012a0a8c5708a3725da2a2471080830ebe1d043be80db044606d40d58eef1e463f9403a4ae1a6220ccc0eb824f062201fc622874d0ea61de43a0877503e22c0c11181ab01b50a8e04a824f066e0a8c5568a6f1512020c16a935c85470cdc04a833303ae093c0a1831100fe4d7470e8c450e9a1de4111935f15c20a8c3c34c458622343c6224e1d814a387416a8ae095a72b0c33c8bb114c2343c3a6875915a60cd497c535d86923ce2561c66d013a2dec5618c978e062de2561c09d165e2b0c5268317262202545a98b5f23c61d6c3a782b905c21d7c3be8741010202745978ac30662029436c935d01b6088c64b818f032206ac79c8eef16763c8c1a4938b00b601d29c8c6fd16f14e3e12e824f16f14e3696e81f0a70f070c85e53838eae4e0a9add35b17894dfe03f91c8a6f30a0c9c5936b05954dd65be807f155d4a5e31a862f0b064a5a9b7cea71d2a070c7565369978a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c00280bc81771ef400d80ba918f43040e688c69f1b3e347d781c5218119a62e686690dd5042e196810aa2db45b43a9516f89ee02a48b740ef80c203ba640c32f190146a60528d069c430ccc710519ba36e0fea0f6c31b03d9461621b84c2a2ff1a2c21b847a8c9715d4325516f8bd20fea89fc525246144a634986d0a15f4c646ea465f8642197a6d5c019002636aa856c32106113fa62a885d29c4b006400980ba9b23005c00880be9b0304947594d3b85160b2240dc32f19021a1c084881a9a431b5494086d6989b31340408aa2990b005c00480909907005c0484c8189e6320a5fdc6510dc50b8e19082e297f31a4c36a4bd39c4a25a20f6c4e303d90fee1d5840707f52f1626b8db49763168c90f4b7d86361bb2024c4e50dde1bb42dc85cb00912c662b585328dd319ac3744aad800a02fa555c33f1631094612892dd1a7525ae053815a827b04f43a849678516198421942e5838a4372115c26126fd089e11582e5044d25962f48fb0918f07047ca466f8cde1b5a15ac32d1b21042e08584f5056a44a40ae476b84e646e2373c009002201b2372c66f0a65197626c83152706337a32cc35d06ae115a289c039006e0a5a1ecc65d0a261962118cf431d86031c7d5407580ea05ca07dceb50c3a3ae204ecf450d863d1a049c00501fd01d604980fb013a01d419c8d15063e1b641418c6122f60f64119818527160b245e28653046215a42ba83a51a9200fc14b4653813236321ecc31f237108c618f800d253e059e14d803d0531024e4b38075067203ec18f809d030a0d3404986ed0dd613943298095085208c40b38f428463485c98f8c5482cf10a44b2921704620a7496d8166846303140b3c06b1cad024e07d866d04620a4433b828712ce1b7c04e86e701261dac329409392ce01d419c80fb063e0d3411882870cda19dc14886e7030a0274372809507b22e1c1ed81670126231c1d146e5a5b23c045fd93470e062aaa0b3c0fb12ce01d419c831f069a08c4143866d0cee0a4437386e502de4b6414282fd030a1b6468a917b013a02541ec8b87155a0f6c1e985b9253e25ac124816702c6130c21e8383074615a45fd806b271125ae22f82cf07451b9e96c80fb030a0c7c04e86ef16fa025432991f122fe3c047a38f4d0d564d1a118c0fb063e027411882d50dd508c603a833901f60c7c1a6866d1a2a1b64184823118c206144b386df013a2df42d186e712d61dac96c8bb117f52f1696d85f897633d2c555860b0c0e3d0c7a3839d00d6394a5bed2d901f6061418f809d0dde02543298f4b1e922fec3008aab955601ac64080f919092ab600d800d011d1dae556876b0e062ec2561c4fb066a0572557c3351a4125ae5619257008a0c223b5c76b2335259e03a833901f60c7c139834c92cb0b4c5fc45f99b1a00cc14b418b8ce642b20a7c2d905a62f4a07dc17302de052404e80fb16fa25ac4b48075029e0cf41418bc504960c5c1398c611fd232640359375155e259c0c58c6926a1062e8f78299053617e42a5926b1996184466740fb82e605bc03a814f178a027413991df05060c5c139833d029231844b38fe900d625948f782990536147c0c5926b193608cc07d80992715326e66a86e1199d259e7f082d492cb198c33882830dfa0cf44b389651b0131d61c183a6829f053c0b94ad38ca242ba0a7cbc500ea09cc0a78c9b029e01d45e2827323bd053e03a8bc504e6027489f8b7d26ea2abc64c831118ea103494a873d0e9e2b4c0a7867301ea4a8289fc06b178a05bc125807504e60ce437e913ea2db1d0494a513f813a2de45fc8aab227e01fc08081092392323404d8c72a27f02745fc8aab05a641d407a93390ce64a8264dd2ef193543d6218908b86de46a27f4c113221d3f862a685d49f37160c9aa41ef80d607ba712c701121138760bf817d0481370689482b09b5702f495e4d8d852e2a540c64ca780a6481a64bc5510ba92f165e2817299071a1c37c4c69850619c43318d8098c31b749244c45886230be270836f08ad30b6089810d003d2ff65bd8061047d2f1603a8317237103ee19c831722f60a6c18480fb1fc12f061968dd4976301fc5554ba98db638925bdc245047e15cc0d14aad96f601fc5564b53863e4552329c653149a02045a94b9fa59e105a5b8ca3716e12e1e934802f001e023a329c07f227d0a06329871c828f051c140878696e34c846174b698c8e461433d46838d06422a5afc43909852cee3ae813d8e8e04f2597c33f26892b0e54a8fe9052d2a763289316952b0a5c2aa829a94df0cfc1644a61866602a42f484f7080e0eac3974a378e0230b2474c2831b55203624982db1f591dae3818b7a858b13d424482c48ba313542d386e285ab0a642a891ee854713dc8b741f590661be20e8c1e50611073e80e80da80eb05cc0e881cf00ea0c7c37684e5151207d4555809d149a020c37585a3030a2a74530824f066617446418a3683eb073c03a831f0dd616fc04e81d1149a1bb42728a8901060254530824f03ea18d48f7828314de064415186cf155a1a0416a8f4c85470ccc33e916d152907d60e7831f251107460b9809d054607d49c781cf063e01d40c286eb0dda168c26284e511d22de45a98081082602740c28b690666178c3818b7b01f205c43a6875310521ebc40681d08ba302942e845f9a47e1daa0fac09d165e) (ReplayFast.packedGroup 6 0x196492e87a10f32071c35392471b951a9e316828103b214f42a5922d0cb2071c6f04659897612b422b84b506f219f423d8db11b721a9c6e2453d896a0de425d867d08f6152c36e86db095a05ec2c785870a661ef400d86590a7a36c46dc84631296111c2228d3d052a371229ec4b506f212ec33e847b0a7a118c42ac1c71ba514f64ae826b10a90a060ec862d00d20a0429e91af26e238b60e381b11b1d14f69bb81c7026e36e2140ce2b026e37920ecc62d0a960d4425686d909764df431c8e2d23e2164458d85590ad207649168457273e164c9c9853d0de237f47228e2b1b5211149238177190e322414087968a7b14fc29e8dfaa73f12ec2568457096a0de423d8e3f1bea388c3538026a727152c316937d0c7247c42c885690c020762916c6db0db20a549b6867a83b337e47138e3b1c86009429f925d0f421e6491681d91c820a546a84e2da6a218e49be862d0a961b7436d86d902f6161c299939f1c5a4e4c03593a090330f040638df91032348a9d0c8690b4e212a9c9c6dd27254e7e035885c99ff0f0467f4e2d8bc201ac427497b83623692316c39d0c5a18cc9be87370dba32846598cb50a961b7418286db05f605ec66987f7194a25ec2998e2d1c7232e465a82f30ffa1834465497b8ad225663788cd88c5b0e742a58379096a12b425d8cbd0c5a25ec66a89590b2215a422b8cc708f63364353c4450d4e118c63f495999aa32f42a586dd0db612b436c84bb02f64e7c66c85690a66115c6638c9b088a25629cfc67d0da125ee14a8ca9198e04d465c462d8a961b7436d84ad0db205ec3168cd30de233642b4853312f60a5496a86cb256a19ea4bdc6d919aa326c2c7897b0d72331a9a8c3df097e12b49be935107cd0f7e25f84ad07c21cdc1ef5397963205ec2ab92f3272e36729cec4bf095a22f49aa83e48b63164c2ff85b0a73737d49be8db0a73332c40d98cb4963305ec2a58b18a72f06c46dd53958c6217c29c9c5f11c754bce36e86db06b24bca9c8c6210c12370a9c7c6db15c315dc34b48f18db62b8230ac6dd0db217f43108615198623c46674c978dba1b640138d130416325a9c6c75702a1200e8ea880296331b7436d835916314e2601c82030d394df631b937ca70b04dc0988d46a70706dc6d0537d8dba1b649be53818dba1b642fe85ff199e4df61028c96a6f72f5c3808c02a6ef356c0968dd2a6eb1b143558de4a6df1ac43648de4a6d337340288d8ea6cf365c0288dfe8d671acc3588dd2a6bf1b7436d817b06ae155c29943658a7a11141dd83649a3f14ec29c8dfa98e30eec29f8d1f083d2e7e63883bb173d4d769ae8a250b5e27e29aec5ab0b5227f2344c4630ac61a229adc4fb0666478c2f4876103e904f607c813d21ad455618f84df22a94d561018d48a6a3080c79551ff8aca47fa0bac12b20a500b601681749d9b1114766534783523aa29a2c331014a13bc683533f89fa42ca99cc4db25ae115a270c4e108ad4cde03a89f681270044049532b82a21edc283523989ba48e4286532786361baa962c4c709d2491493b516989b645a2939d2c50ba61b7493953218556492c0ae4f8d86364c42239c67f08e5231e4638f8c82e3135c0b84a378dfe28da98fc70d265514d602685348cd30c84334447780c611da69bc3111a6d4aee1ba80f3003d40460df81a721a1196633986592576040c808845ca633005c07f53178622055274fc1c9038e06ec74f53158aa60dda193c32719cd4c36030921c82bf02940af530b9856033406480d11cad4bfe06c80d71c8d4be60078005011d4bce2bc8532a5db4bb48744df387b637ca592cb2525da03647374df79bee3312976cb251f7503b607680fe908305ec976483b907609344204ea59d4a4dda977c513228503ce21a80f291d3052447447f5899a1fd2752d37b038e072c6eb45958b2a3a92976c17f041d4bae2a885daa5bb168c02252d98992131c4f9522f8a9a48bc2ed52bd8a8e152c14c52a181ae396294bc6810d0e309a542c4cd0992131c5424a6d8d0229b2768ce531d66035c7614ead9cae3b6c1e08ed08b2b165475681b303923a9a756c5951d5a06bc763528181fe363292bc081145103ce14280f2a493148429785da9ef315447bc40e78a32039a265c4cb099a13245474e13863a384a87bd0f7221548fe3a78d529be7153c6f943b5863a0ed285ec08300fe28ba839d073246242f40d681c526dd48c683981cd036e4dba85ece99037241a2839d073217a06a40e0936ea17b43240d58ec6a0e7423c83981b51d3d3a9691890b7217a07347525231a4623ae40db8eb2a46306e40da90dca44f016c02e938a8dcb0204521425384a61b92592c0cd01a23b5a372c6e5164a09844df425384d2094a90dc5250a3219ea7f9c1912189097e86d8eb702623fca129c25304be26aa86dd0db1d6604cc7f752179f5a3b140638f449bdf003c6f746e584aa09344d646618cc21b92374c4e30dd1484e04285ab26ce354a128c0850b5609428ddc33119cd377612691ba857b4d0c3af877d0bc6095c0c88ddd057946ee0eb8224a36f12bc5d88044a317138c33a86ec857b0cd408282bc9b8312340838b3b19cd0af66e0934284670af41194323820e0c8a7d7c545231538967128faf0d863eb2712c6c7243502ee71280bb0a653c0e72b8f5502663c0a8bbc05322ed2ab60038aaca183)) (q (ReplayFast.packedGroup 6 0x2260378001005606540448cd306fe10746e181c71bbd10762a580250bfa366c68680d518e21414713437f86f20e8a044c195077614fc2d1806f000200ac1ef84bf096a12b425d80891c6618f477491c710461e843cc821b02463432044c5fd0dba1b6c0bd854b0bb20fbc1bf406f80020de4015819507be1b7436d84b5097605ec0218e3b07761074719854b00de370c30d892d0a6615a42c38e4318b219fc23d8c4e80df152c0218e3b077614fc36c8d9b1a1a00a410d879b0e661a2466980d500de34cc9318da5036a377a037c3ef00de30f462085a901111a262a58d9b1a1a12fc25a84ad097640640f38ee9238e032c0378088883b0654000802b07be010c71d83bb06f215f43098c3d07de0e8c1bfcee91a650006015819507be0fb463f80011012010c7178609187a00ac1ef819506f231fc1f680011012010c1d183bd1a12048c798841c80871b7436c8fe8800300ac1ef819518fe0fb436e86db0db205ec2fe8ce10e6e15442ed8cd703ce000402185b706fe2492021c19507da1cdc01583df19ae1b7436c85510bb6079c000852700860dfe1de837e808706541f6873700560f7c66b86dd0db215442ed81e7000214ec1bc83a30d120da43cc8042800334146dd80d700011a2666b873700521a241bfcced039233c2021c3ed0ac21e841bf804307d1338601583df032a18ec63fc3ed0dba1b6c36c817b0a9631fc299892507760ef440286dd0db2174c49f8d090c1e366c6df4c7f8a960fb436e86db0db215b42c285d31012368490087a1083a1e646cd8d0900520ef41b383690b0e10fc2a0867b1c7d107618282fb04821072404c3bb0c0630f220ecda11b7e183c10e8baa832b00ac1ef86dd0db61b640bd8deb032a37c42a5841d1bea174c3138df907da158c402c805128d10760ca8df1005637ac36e841d0bfa180c6598df8883b00ac6f5841d1bf20fb420e8df90ac231fc40487a706fe010c0238ce0883b10742d181951be2152c0158deb07be1b7418286db05e605ec2b38533001a063467f8cf504260efc317892c99ff06546f8854b0db61b742b3850f1b261ef46cd8db1036233861f48cbc98ff06546f8854b005637ac1ef86dd0db605ec2ec83bf19ea366c6d88c7f0ab2159c2b68df91b26164c9274c7f8dba1b6c36c8533128e24fc402c58f0df6250a2eccc3d124a158e2c28532883b06546f8854b005637ac0bd8d2307de158c3d187bf083a106c6d88d9b19e9158e02686dd0db60dfc1be85d90ab2158c2308df91bfa17c42c78696883b03441f786dd0db61b643df8805083a35346fc85670a66252e37f8946832b00ac6f583df0aba252c63f8d2310461e8c3d387bf0ffe06546d88cd71bea184c983841b19ea366c2aa8dfb0d7e372a20dc3bf0196106a66bc6dd0db2154410285da98ff15f4015837912bb3ba41d1494b805637ac1f683ef1bf2348c2878d9303723ba465e4823809a0fbc91b47f99c1e04d46e746898dba1b6c36c817b0e6e154468285330b0a174a091c2030245086e014821a842f10b47b6927683b31554916404f999e072c6df402b83b20de41d2802b03b200cc10b8555052a48b40c686a10d121fe429d804f1a8206dc0e48d391a7a4df496982031a9e35446708cc500523f6a3fcc1d9005600cc3448dcb036e4a2c6c9404f83b200ac0198217052a155491686890aba1a849b6853b253a111c3cb87990f3e1fec05985810ff2208c0278d8f036618444ae8dac90470de436e86db096a12ec23d8de508c649044a5837b26d247e42f08dde8ff304d401546899bae4a3c0978d64842f00ac0ec82170d12208c6b24689825e375a10bc02b0066157410b868901664a3c6b646898f4e1ffc6f081b703921b246d38dc526fa4b4c71f8cc51c81085e7b482170d1200ac2ae80b30f4e1ffc25d8379096a040423e86bd0db60bec18082c70d3e15bc3fc81b70366377c6d68cc512bb4df46ed47f9825e363a344cf6900664a3c6aa81b71ab5085e7b4802b042e111466b42179ed21a2425a8379005612ec23d86bd095a115c01981d90ff2118c10b47f9a51e35ba3eec4631b511a2625a8379005612ec23d86bd0aba12b422b81d908ca02cc3d287dd0d12111410b46899bfa364c32282af0d11085e3668c7e809f46bc6ad81c9009e355c2ff92d31ad5013e6ab937d1ad100ae027802b0ff2374c71586bf039a06dc0e48cc71b3236e42bb937d25a6085c7118e271bee34a23fcc1d91c3d17de31886588057076470f802b0a7617dc0cac1c91b9500ae3fc87fb0f3237b46e98e290aaa0a546a3802b06d206540e48db8832b12fc25a84ad09764df40ca47f98aba374c7148555245a1a842c085fd0c0e257471346b39a3e15743d387ff0d6e16020cace231b3633fa027c1950bfa158c0ec83791bda387c359853b0b021fe43cf804f1ac2208c1d24cd79b2606dc6e5495d839206dc6dc86591b3106560ec81951c3d21566ce81b51bad065637881951c4d1a9e1d982030129196636e823719ad065635585630dba030c2f882190ae606543fc86591b2614ec2c086110c3e36849be8d888cb31aac2b181b30bee16043088db926fa388a316cccf26fa32d22fbc53b0a6e4e6a0cac79f0bee158c6cc8051032a1a1c8ff453d9c7a1faa140cddb039a333a0ecc62d0a960764140853d245a196442a81d9050218b429e854b245a) (ReplayFast.packedGroup 6 0x106e665855f196201944078ea482471af4663404f80560f646658cbd083632d40278ca1239a1e6c3df8123194a16c4658823519f116c60db8cb88247180c091404f805632f46cd855519aa013c663441b87b2092c75243d980664a8a091c3f10835013e2d883648057000401583d9009e17dc0918e028bef2c641ce8cbe809f0f6401580010bee380c0008dcd0c0a00046e6804f02f61b6c36e854b0a6600046f381c7036a36cc6ca935124c6366c6928cf70782031c42546058ada06d46ca45f787b22c6470f8b19026e375a1ecc3d9005618142be80010c4a38246e681c9036e17da312c39319a61894752460587b200ac00086051c12072c0dc85f79b6617dc6ca460587b200ac3028625039a377a312c6dd0ae24e52302c57d0bff01a475243d9805615f43028ea50056013c31285ff0ab618141ec86330f32073402785371b96009410d91ed0d4e33c2319c55b0bfe14dc0bd87fb0b0206e40e68d8f25e615546f086bd1ba50f66027853719720f643fd85810d92331a1ecccbd009e14dc2d187991026086c6508d9b0aaa331c66a86c9088a326c1ec46258c0a000465f81cd1b99181602780010726379c7008dcd0d9233143fd879910264a746a182951c16111497145b18f321af43fd8cc4868b15f4752404f8002013c703937d1b660d14701856183923732287c7df1a490d169be8db30e6e33dc2a886dd0db605ec319839d197e034c0d88d950ada14cc312884f10ba1784704417799663822027c17b1632013c717855126fa4bcc6dd8d9d0362048e1c98cca809f013c9be83930501013e0bd812325e615441c9804e8247048c6c481b9072618b2091c1b303960e4c658402b800205ec1ef8dff163238440158e150aa2335c9798db70366365a015c1231bd600046ff8b191c2214ec0bb8e190056373c1a28e17198a1fec3cc821b19f6080c0e48db6868b373c0008dff163215847084177800237fc58c8e1102f61554979850e824700046ff8b191c220f7c0918cfb032a38540bb83451c3115860e481cd036e36dc66192d31b2d065636e86d925d505de6f583c10dc219446f584ad0db212ec7078457088a312a091c0011bfe2c6470883df024501be2d2871c80571af4707400180560f7c000806f1c2205dc67d81239b9e07340e48cc3024636da0bbc02b07be0654000806f1c22158470c81771c2a14ec36e821b0f321fec6e781b703921afc6cb8db7198a31fc70b417799ae05dc6db45618a761b742aa81771b6e335c6cd8e1519f60f0410d879b10020d140f385b11c2e31fc287cd97036e373a1a2c555031a00cc6e781cd198505de0e48dce80df0004015806f052a1fe46a2406f805600041ef854b00de335c36e86d90ba61b6c0bd8e1902ee15b42998db705e60bec6e7834d068a1aec2874177800200ac1ef806f19ae36dc32c8d9680df152c000819500561b7436d817b1c2a01bc70b85610b26181429985690ada386c6cb817719f63cac1018db70cb306bc6e7417782ee14fc1a8821b0f2e1e7c38e868523fd1816000802b1c2a01bc70b8593032a14fc2a583df001a3c7c0f386051b3633ec1e0821b124a1e6c2f093588c0b00040158e1500de385c6db860505e60bec31f8dcf069a232a037c0010056152c36e86db05e60bec36c817b0ace14cc037862f1b6e373c1a68345123a1bec287c58f122d01be36e8cb28003065401583df0dba1b6c0bd800100de152c2b387bd0a66003478f86590be20c1417986d90c5e084c28783bb06fd143e3178dbf0d3a143c6d081b124d2333a34ec6d91a5e0fbc40246598dba1b6431385d280df065403783bb077a196471787371a09196632c8001032a01bc1de86dd0db61b643d3869d0e6e154467687a319ba47e429a83ef12951a7632c819500de0eec6df81c91bb51966000819500de0eec1de86590bfa00ac1ef8cd71c5e34246cd93890aaa34bc71f86b31045196601583df008638bc684869d2302366a037c001032a00ac1ef806f0f76196420b8dbb0a1e1ccc6ce4659808638bc32c82390185196632c8d9d0a7e34ac8c092b31b361e84682879904351eee0158379074600cc3ef802b00de0f7c30e80010ffe460461e8d9b07de1eec66e47ff80de000434ec7a7082f1b7418282fb0be2030c2b9823e80df00040ca802b07be17f4037869d0e6e335c682841719ba1e9e28787a71b12072c7748cb08f4f06e40d98ee919691e8e67681b319d11a7603785fd0002065401583df0dba190c63f869d082e1e8c9c48ce903723ba465047a39a3233740dc81231949105e29d855d07de208c3d187a70f7e1ffc20b87050b011a7636c8e2f1a0a00e41018d9b0d3a15546958e3507de1b84620406f8bfa06540158379011201bc32187bb12ba34aa404c6af1bad1eee36e800118fe06548e687bb0f2e1e7c4044c7f846e15cc2fd48098d421b6c40491ff08c242749ba406f832a17f4044800100560f7c66b806f0f7636ec3998d2b0a1e36723ddc55d0bb714ec68d406f80560f7c66b8551000201bc40487bb0bb520266ce86c51b1d1eee0d98733835e375a2edcdbb083b36240db8dac811301341f780cb0f7501be36d86d911421bec49b4001832a00ac1ef86dd0db205ec000806f011238ec39b85510bb6335c6868dc3077a107471986898392377a20ec6db0db20dfc2c285b686ff24dc2c786fb1261))) (q (q (ReplayFast.packedGroup 6 0xe3c25d935f03b215dc23d8d49008615f42008fdd273a1b741ab86db23f24b449c88c6b009608767048e4308c6389a025c0430002155c012838f08023f749ce935f03b215dc36e83570db647e425a84bb08f64e446a4857d25a231ac10d8c63076600ac10e821903322fac3438c971c56035c243804a843b2eac12a8a04843736cc6e384631b71076600084011fba4e7402181b3883a06560d981c91b1d013e32292412412196a021c02500020e6c0158e2f117a36ec70f83d91c0610049af85571a920d5c36e86db096a12ec6eb81af1b3a47e42bb8e331c6e11ec30783ed0d6a118c6358c6d0ed247447ee4025804a00042ab817b009e065465f8b19008506560278025000206549cb8db3038e37320cac345009f009401580010aae05ec45e8e071bb62c6497993831c5d0096015800126be009445e8ccf1bb60a040da8e2f0ada3682012c04f0dba00041ab86db0aae00948fc935f0aee15b40ca81cb1c661bc471b41959b861bc46e3404f8dba00041ab86db0aae00948fc819526bd0096000935f0aae013c0128cb50c2a183c665856719a5009602781d90c42183c1bf8001004a4d7a0ecc04f00024d7c2ff85670c16370a027d37100024d7c0278e2d03b100962b3802483b30c1417d8cb51962332c2b3824119a60fb410e85851755013e2be85ff2731010e65a8ccb25e60762015c02b009e086c0218ccb196a0764027804300024d7c2ab83570dba1b6c8fc81958aee256466940438086168c015821b08023ba41b24043800235242d1830505e600ac109821b080212d417d80430c7a0654774824508362eac50282551a3a02949708b04832b00ac10d8001071e0654701441780020e3c02083f10a1d086e000802b009e4d7c2ac857d1632159c2b6821b0736105a20dc3ef07da34ca20bccbf196a334c658859307da087492c92008057013c200800126be155c36e86db02f64d549ce802b07362c642b38cbf1942334c1df860307da1762015c401096a12b4286800108024e747ee802b02ef19cc36b402b800210049ce81770c2e00aa183c41118b105de0008177080201041d3928b080200042d1935f060e15bc31d43df88fa1a6a183c00108024e747ee9355096a12b48e8850d082e0c1c1df83de882f4dd44048e36860f315c4fd840b187d05de000804f0aae05ec979838f196216c4665404f8b461004000935f0aae35241ab86dd097e0c1c25a84ad02f601a4027817726aa4e7413a85851fba0e9c979864b23a20f7c1df80d513f61c1c4f043df9a0a33a40db8cf082ef00049af85850802190a027c069080200049af804f02ee4e5c10d83a7096a12ec2b385690ada11ec1bf83df036236e46d98dc707da118c63543df896a12ec23d8d951b320fb43ee8c6a86ff25ec6e1421b8c36180c6dd85671b8505de034840100024d7c0bb860304360e9c2b880428437159c71381371bbd05de0008401273a013c9af8557096a12b40bd81770b0e1434015417780d20e9c9798854809f100425a84ad0a1a15f4000804f26aa17fa027c4b500020d5c0bd8557095a1b7425f830700d210042be83a70c96184c2d183e51fba474401540438c26180c719402b8db200ac64e8705193100ae8ef871122b900960d88d9c8003013c0348001163200ac20083a8800300040158401009e01a41d14001809e00046f38025005610041ef817b0a96010c703853f07760da43cd880102ee079c1bf8e090c2e086a1bfc60324c905de000804f0a961b7436d817b1e3e0034299856d1b2a06d46e6404f805610041ef80010dba1b6c0bd804f0a962c646f38cbf02ee010c70383bb043638242ec8ee9082d086e36e86db0ace14cc49686d906fd010e0008b191bce152c015840107be1b7436d86d902f61cdc0218cf7077a0dfc2b141778002013c58c81771b6600ac20083df0bfa186c0218e0682ef013c0008b19197e40640f38de70a9600ac20083df0dba05ec66b8d9b1c0e33dc29f83bb04361e6c400841b0bfa180c0bb441b8dba1b6c9328e090ace18bc4968532809f00040278cbf1c0600cc036800100ae365400081b71b99105e1f88d2486cb190c20b41958ac236ca027c02b08020f7c0bd804f08360654667855119ae4bcc9cc41d9836632c20cac0590c0a18940ec86050c121894711817b0db61b741ac8e3b0ae214cc2aa8e3f088a06542fb853b005610041ef83bd239a1e643fd92ab02f61b6c36e83590ae214cc2aa8e3f00b216042af8da125a60d92312c359005610041ef86dd0db605ec2a88cd725e614cc2b88dc303663692304c3590dba1b6c0bd8df51bf215442b885328c0b00ac20083df02f618146fa855119ae4bcc6d881b31b2518162ad802b0c1214ec0ca85810ff61e648e6805908020f7c0bd81d90e6e154466b92f30f4507669348d08832b0d64015840107be1b6c0bd86a103b2181435e86b11c7e391402181950aea16da302c3590dba12fc18384b5095a05ec7118e290aa21a943258e2a8bef12b425d936d052a115a20dc04f06b200ac20083df0dba0c1436d82fb02f638bc6f887370aa2335c68292f30a6636ec1de8d9d0ae2035c7198241043a2702027c3d9009d0d960bd92f30aaa117c2bc91a702461af49528c48824736e40e48dd2809f013c1ac802b0dba1b6c0bd8ccb19a632f42b885330aaa3354091841b260e1fec3cc8365198d) (ReplayFast.packedGroup 6 0x90430481ed05c614ec2d8821f0e9e12443f384ed0a0d08760d9801b043a01ba1b6c26b1ae10d5e19b8f928367003413a801b258d003600d806f001a184c006883710e217dc28f8f8d10fa020c00d806f09da14ec1ab840103da22142488015a52a1d0c283400d8a3e0054006836d003617dc28f8f8d063617d400d806f06ae10042fb851f1f1a14ec32285370a0e1f9c3a7925125be06cc0c288ce8c8b13b403745f580de125424889550bea138c937451f803601bc30485f719c6147c5a945f786ae100400d806f0bee191444d88df0c671334319464580361bfc0374633a4a201fc8b6462d8622435a312c33519cd185603582611a0d184e38288948c07205c30181bb037e069c86446038c0606a49c346098e0a1c244b745d3860a174a302c001041906c6834907903623a62301d0b7035a43722ffc0ab09f2466c8f14247885a03e4123878c8bef1bfc43445f59262225446c8d591285176618b87fc8b030204296c49103650db6036836c8a3f14b428f85810bad175627585068ba7000410745c781ea01ec0a845b180de087c384892d111e21742c9c0f902e109461888250868b09bc1a2458189ca17522bec1311fa515ce18b834c843b08742048415109d158e1418d8c8ac3435c07c90628abf48fc3f345598642464a2abc3431f1d154624885070f6e435a29fc0a907f514ee26684c910f914e619891a882bf1d640af45378e0a218a293c0010be9148e19085c70dd5143e19090aa86db163c1b6448783ae02ac8ad4445880a456220ec5c7243d106e18b9146882f13945a943d589c611621bfc283066e0b1a1aec58f0c850d661fd87b30e99087642e840b127d06ce07c932a803706cc00d835709be087417892dd2325087636c821c80370f5400d835786b20d5c1bf83a0803714b428f801b0842174a00dc52d0a4e17c400a800d003608740a4918d00461084905839d082e217449688b1111e02041ae8cda882f00349058015231a4e843008d0b1a62031c668401b88420e7400d893f0dfa251a00dc4170a5a149c2f8841b12ea006c3808912803724b400a800d003605ac05e88b10122223c053808119b9106e00a800d06ae006c2f08cd31c76186437e8dc3126e20640488d0c882f108429685270be2213c42e93a10bc238ea1eac35706b20e941bfc015001a01b21b2c4fd08f50d76053893e808f011c872435b89fa11f21a2c33923e50be626f828189fa1432120c7090dfe25d210fc9510e12253210ec35b06ba142c28484c2843709c479241d9862e1daa0e6c0a7155d06ce1ac8015001a0d5c213806d074106560409086824703d415540b18ea21f14225406f80ea2162025c02f1f21011e878846b2065010e2cb859b0489010628c85230bad00ae26f8b7c804b010400080b11fcd000600080250086373c015843f1fba4e746db804703923842023c043004a0004015843f1fba4e746db8dcf26be15b40d78d968057010c0128dcf1c1e00049af84b505f60c0425d802b1c222c642b4856d08f60b2409781351abe04dc6a28caf198500ae02180251b9e383c0158295026a3512015c043004a373c0238e0f00024d7c70c85390096385c0378cc5039200ac70a406f804a010c000935f008e386429c8dcf0ff6204c32d86451c3615dc0db8d96809f32243808c1c809715c42b9856f1bfe4d9c0278e1a808f00940218e0f00024d7c6e786b50d92386c2b48e1080870654037804b008e010c14a812280df012c023800100860a541cb806e8097011c02182951a82012c0cac3990001048e0e68135195101be09a8d4a809704cc65c40478002010c6e9829507324e14663404380020e641cb804b000235240218fdd07ae0c1417983d50426108c1c5839707324d7c2ab83570dba1b6c25a84bb008e335465c8cc7197e1afc0db8cb123f215dc66986d308f633649c084631921011e000935f00860e5c1c58fdd07aa108c0e684b50976374c6f08dcd1bb61af403786d31bca11ec23186111921010e000935f087e0e641cb838b008632e46eb8dd31bc2373435e8539008e013c6f2806f8aee06e46c7404380020e5c1cc935f00de15dc02181cd036e32c2037c001072e0e640218ea5049600041cb91d106de0e2c1cc843f26ea073425a84bb08f600049af85590db218b466a8cd9198e32fc29b864506a2118c32d8c5112be325403788108097375c021ce1f026e332a015c8bd1b6d0096021802b00024d7c0128577032900960ec804b0002010c2be91d1004a00ac9af84b50976086c09188bd071e381c0138e3b1c4611ec35882f8824715f420084b50976048c9c8936f036615e423d86411921086e021802b00024d7c2b98195832a086c45e841c843736840db8dda83b3010c015800126be0a040ec8571043622f412041d983b2010c01580010aae05ec71d88bd04390766140821f03b1087610e8dc325e6065210dc5710ae6065410d42818002010c0158e23117a048a10fc025071e00020ecc4610096010c2be8025005600040ec82410e6e22f410d82811c1a1ac42338d5d23ae177c18282fb048a349410f91d117590a06230846508c635bc68987f723ae34d2120ce0708c6009a0ecc461004a0fb41f88e0d1a4a119c8eb8d5c809700042ab81d9008610047ee939d0dba0d5c36d91f900961a246e1404b804a012c1f68416809712d40008557004a)) (q (ReplayFast.packedGroup 6 0x1c043c840bb855e2f4a00cc01d04ee0d2c44a834910be14bc294800b0032023c0f788370be602ec8bd822111b625c403f85e31a190886110885e81770074290852f00160064047885f0a5214c40a480bb111e088640086ff00e907be005827706960d240be801302f607bc8bd806d119107be13b800b0032023c1a4834b1122007444a885f0a5e14a40be8013097e02fc2fd82210c6a18e41f281ef19d220640d48cf0844312ec4258d9d044234aa448c4ad095e45ea400c2770696217c0b587ff0df6235440090991121225647686fb0ffe23aa447c8ed11b6225c45b807f014a336a445c5d50df62452432c4db1021217e00e886510be1c04421485f803a21941a586fb0ffe217a425c84b1bbe06a46d24885a2aa05ca157c70d055d012618d80488dd319042cb86428d9b061c38e42c185820aec184466b82f6007c0f086451e660682165c68d05160b2a2dfc4b30962479c996908a8867138c33586e90b7e16cc37686cd05da160c21985328cdf1634337487d89aa0eac252487989fe05b2438c27122f104860048005024121b67fc81251d8911ce27984729027102c409421f89a6087a0abc4d702ad1d9e0a4876690d3136c14048638c4e3eba3f7c3190fdd216619b91ce8483136c120402d8a8600b2181c2f70605174e17985d290ab16f46d7484b8002361240cc00119c90af619582bc8d7b0cf435e468385ae1a0a182c33326790a8e19982a286070c1418141c7886a11620ddc6d9215906c60dd800b0026092c03681b0837705f4005801302f606bc0dd81c700da3a5240bc819102d06c60be817b0362069c0de8ea690773ce47a186390139204e12780a90fe9060679d86171e7d00760c0817b063e061414b800b003a03fa0f7c1ef102520064758e2111651fee989930e8f23025c4b4477782fa05ec83941eb863a1ffa0bfc33f0eed025e2ea817f09fa2004005817b00321ffc175831d0e020ca446d870b12e2345c4998097249202143c888fd05a23d2469b81eb1e451e460be81810d260b22186d1a50a1907be03f8081118505fe16c85d50a5205f4298818103de19f434f87ff05d60b1c00e8013023a1ffc18e870112c213cc46d88010e020ca43ff831d05d605f4005817f0032216404788651e6a0c340b187911dde20a437c85df0442092447641ef803a004c3fd81211076002c009806d0e0223f40f7886490771c044b047fb82fa212c16645d58e0e1c044bb42ef892604f2157c6ff12310a9e20585d4854b0a9442a833906761fec41d42a590aa0cec19b82a705d606040bd8299052e0abc431817d054a1b2c30142af802646b2153c53110aa0cdc294869910c60ce419d8013003a046c15382ef02fa05ec1578681020a408c0d3902a855f235412688ea854f05f41538681116623ac0c8810520490a9e0be90bf206a064408288a2854b21a415282a720590a9615782a5216d21a686f82a52069218e42a8337117e0bac3ff8337067223841268869066e14c4294869902f6421447d817b0df6218c38186ab0de223f469f88f92102189c8414869866e23ec29885290d320ce4470824d02fa21a485f86ad217521a619b833911c209341758013030205ec0d581a9052e49ac759486391f61c1447b485590aa2176179834c90b301fc4324855862e05fc0c0884f8eca0c22420c00b002601b241fc319001605fc0bd801904ea20fc420484b82fa004c00e8181023a29bc09048198e02206241bc8970dfa222a40bc8171231208e2138e3090331c2c4b848178dfa243a409c86d010621e2408c4270a192026210850c900b040456148018e02225a3ffc00b003a06040bd8299052e19cc07f47fb84c209a412a88c111760ce46d544ab895616823fcc56b24e91fde615930b25fe39b40698ef08fbb287c34089d88f7f4d744d789b90b4e26f23dec7bd1d1640ec0988fd08f7b1ef473d812b1fed1ef609381251d851a76122869d047d1eee0078b7a8123091470e86b2801f003c00280908f4f0a0c88744b989b60dbc8d184b908b11e8e268878886b30d6415c45478a8e46723d0c07f0ee21fc2154d2770552339a3cfcb3b02b91e6e18f86ec858b041c16242a98f8a1d72152c2a9054a42fa153d035054e4092006c071006e003232fc3210cbe19a48c985bb0a651e662b791930b2e17da0aac0db22c605523cbc58f0d991da618082f300020a5a3a1c4fd2559003600690168e67003495d4721801a384a38ec00d23891b4e006918a8cc3003433046bf801a30b2024c00d00911af60068c688d6700348fb46b1801a45aa05ac00d01690c0e00683028d4f003499446a5801a349a34ec00d114116de00685b68d1300346b14675801a35f232dc00d2571196600692a68b6b00342da464b801a4a7a322c00d2409184e00691f88c13003433a45f7801a1c82299c00d0a65007e006801e8beb18d493e45b18b623f141f791308b630fb41f88fb68a7700dc8a145158a2a0b2c0ce44bb800212ec29d8d78897700040e181b71ae50f7e25a84bb11e20f7a29dc1c3035a363a29bc56d2691147e59489ab014e2ada177c8a3049a227214fc5190d2d09062188456843f03e40a84157862a02140ab421d85fa0bbc14b41b380120a7a037c7050e1a303200dc01b00de3d541dd8f4e80df0efc1e09122803744ec7b083bd2249003600d8173043a06cc006801b00de) (q (ReplayFast.packedGroup 6 0xf1c35f83f702d622e21fbc3f702d60c9c3ca88ad09b6143418a84d902860d541a984e70f1a1d342df85eb11511e5619384d902860d541a98d2d0e9a1e3427b88aa8d7f0f1c48d890510ee13dc1a7835506a6050c26c878d0f561e5448084070d7d1e5626c835506a6050c3c6874d07660c5426c8cdf02a601ec07a80f9106d1afe04083c4878f0d441e38327114e11be27f843389be14321e3c327069e34fc0b585a3115610cc88d8f8d113e22a40418407078e1ec43ab8d5310d510ce0b58327115e137c3818b5311690d4619384010842109c21983511a7e168c0b588a9115613dc1fb81430f450d461a883531202241448884f70bc20fd43da846f09ae21da237c6bf028621da219c34f06a20d4c219891b12022414237891088670d541a8835308661e5449a892b09ee178443d83f502861364807479582d60d3c1a88353117222bc237c4d50b4e178427b83c324320fd2219c9450dfa24f21fbc32702d621aa0cac34f06a64c3c26b8194864f1ee427d835106a60c9c20084211246210442443278f32137c3dc850d09fa0c9c1fb843312510fde19387950f32137c28684fd02b210cc49d880107ed10ce27d833508650fde27d833506a20d4c0538dd50ebe1d74395872907ee10344ad848908dd0c9e3ca879909be143427e87b9064d1f5e97c9282864f13ec19a815906a20d4c3eb80a71baa1d7c3ae872b0e520fdc20688171252249c193846f03da12344974817830a253c400cf8d02d91f5e0c289388867339c244883e864f13ec1aa8351125224044938107064e1c2c23a892f125619f421947958f32137c28684fd0f72214c4248795108a1c2c999885a8f2b1ee442484fb066a1e6436f8f8d10b620d408387031086218426987948f731e6426f87b90a1a13f440b47b990321c0c2fe87990f7213ec36f834f06a6100442687d710c234fc40087950b461ed426787ad0785205e3dc881690331e643dc87ff09be143427e881789f60cd442981071086135c41a47ff884e216a3ebc8450e16216a3dcc79909be1ee4213850d09fa1f5c053893b09f60cd4083884309ae22023ebc4fb028a2abc3ad875f0d7e1cac26b888106a20d4c20383f68f730ecc27d835106a620643ff87b90fad1ffe05387d78fae24f23eccfcd07891f5e3cc84df0e062d4c4a047a386aa0d4c26b80811fad1e6640b87990802108421384fb0fad1e663ec8817028a0d541a984fb0ffe041c3cc89490f461d6c5578853014e24ea3ccc7d90ffe041408388f509f6205c0a284db0a1a24ec3cc88e5110e12dc25a835506a6136418a878d0e9a16fc49487811aa62342402c05924d11ffe40b84fb066a210c262850d0962135426c87ff10f61bec1b7810311251ffe40b84fb066a210c26887fe8fb313f428684c5095221a440b880509f605143ec86fb12a51f661aa83530f1a1d34696889309261f62402c4fd102e05141aa835309f61e34252874d0ec6479442f8693100a11fa42fc8731a5a23ca421c14506aa0d4c252876302b9205e40b896309fa210c286886909ba255c49a889910ce212e07c84c5069e0d4c04081710ea61ebc1e284071289210e1a883530802251443384f91083029c3dcc3f70f721d8c5574817820e13d41aa835106a60cd4673875f0eba1cac39484750de2251440b83fe864f13d4193848d107f1d74394846e906f241c25c89009033206441b892b081a212241bc407080a216a40cc923127a104c426480989ba202240bc0a710cd1f5e3eb84d909aa21ea3ebc14506aa0d4c25287d70eae1cac4008923109a17ac440480186a20d4c1fa83f7014e178442d47ff89b2220a3ecc34f06aa0d4c32a90910fb111be1aa8351020e11ba3ccc35309f202ac1a891e30ebe1cac2f483fe8f2b219c0f6885088a70c5c8fe444f889e126c22947918f2202a40528b048f232eac0538ad485db2dc43868b710dfe0bb23bbc5b502d11d264fe840314111cce03a8a208da701ac09f874901c50bb63828c348513076c1768289041e21c401c801e8d7f0d4c1aa87888d7b16e40bd46b38b1e108c1d446a794fa1bf454046a5806e320c07f468983ae093c530467588ce118c81c41b5836a3b140d5908c836b06a40da8e9c8cc341c40e090c68cbf0bd48be465ba0724114231903c809315342cc817a8017002c0244433801610ca006c00b0019196600587988c97002c32f460980161cca2fbc00b0da517ce00586608bab002c35f45b780161af22dac00b0d6514ce00586a68a63002c352452f801616da294c00b0d11148600586748977002c32d42af80161962152c00b0b690886005864a83d7002c3ca41b1801618220bec00b0bed05ee0058532803f002c00f4097a4b61bb200ec5e9090d002e00e800b012e0a9418c85290a4205f40bd86030ffe20fc2c840978362002c0be817b012e21045dc4097812e163c40b40bb89fa469a04bc88b0baa246200cd0931d9606ac865401389fa345a005c0130032002c139801d012e02ea009c0130032002c13882731086230448181eb121221d46c3874d0ea61d643d781cd1b7a229447f81ef89fe345a0f5c019001609cc00e82ae80270064005801d04e6246415787908017007440b85290a42002c00981ee803314a4290800b002600640f581ef869601b43ff85910eed07ae13d8019803209d400e82af03de24640f5888a83df) (ReplayFast.packedGroup 6 0x5ac2fb8857062a13641148213111a167c435807f1095084e2fb8229084a05ac1094229884a05ac18a88511a2e08a44408aaf0eb61d3c6c38d2d0b7e2d9a114cad116022b0441a81d71b0e4b2c114459f8df62dd2109c31904ea172431f86430ace22342fd88810b3e2abc10987990eb521de3398d170962490a428c27510a121c642983c710ae13742fb831502d6108428688770dfa31ac0e6875b0e9e34b42df8c7c878f0f1c438885310ae0f1c2fb85eb0e9a05ac4468759039a1bec636488d8df62c52438c6fb18a121ae37d8bbc90970294035825502a90f1e42983c710ae07642fb884b173a05ac57b80a5155e1d6c3a78d2d055621ac62180f50632216c33990b0909717dc2f5874d0eb205ac425887086ab0c641aa48718bd61d343d98ad122de2c021e3c3c710ae1ee443885f70bd602043a687590dfa2c4c56187ef0a3602545b985af10eb3d240978f60878f17dc42b87b910ee1bf41e38bba90e31bf462743c79c421bf43ad83c7189d215e429887103b2223454985f702d628d452f86fb154e215c43a8a4a90af0ecc13a8856911b17dc5438a9302d628d40e6875b0ebe1eb43958dbd22de292c3f78a5e90e31bf455247b982d6214a10dc85310e2086c60484dd084a1ee2445c34102d1086e2fb8a7b0bd61d4c3d7808109b2086c5c786fb184e222c5a18dbd1825222e1388c131b6a168c441c42706b9086e4418c1281230d040a485c9063a076c1388d7504362ea42e9808d0a524ba40484883815202042038255110522261968105110f03e49904883a2ca337a440c0a5014e2e9a43dcaaf203a037243cd175155d21de37e8b1290eb093c00e4873873e15d46f448718dfa3092437c36f0d65214e4378c8f10a61c04611486f8dfe214c3868c2890a7214c03a85f690d7361c2f58b5090cf17bc6f4486185a63fca429c6ff10a5217e20a8411189d215e4288a8690a7215c0ec816f0676214c42dc2750ae5214e42985f690af1c24649485395522efc5bb881318dd21462e491e0909b0294198806b04aa341a158c1910561212e71081cd174d212638486ff192521160828bf490831c1437f8c94907b2c543408ade906f09541308b2c906b2b041278ad090030d5c9868858851314bc14445f79002286c2fb88352236285c3818836906b200450d89b5106a17dc4f38707106f455450c48359002286c2fb8d3f02d6168c4d084fb106a28643818a171f1a27d44c58311010a354c3a687530eb21dd493889c704e647942ec89d6906b200450d91550bed20062fb86fb0e021bf450c89e7142e20044da831904ea1ff44eb898b106a0aac3a68759268605ac4d0483581ea03e4505867321620d32400c6fd142e1c044f38835134220040ec89c6906b05ac2fb4801940217a412684868bef200450d8a150e121c1450b8a190bee4cbc4da45f7942a1c1450c870d13ce1c2450b88011436262c7c681ed25b2282c4fa84ed010a17dc296481989da100c40bc3ab23c602ac2f490a490031bfc50a443d801210f23d1cd7f052e173c3e745f788062802247c76f0b1e190c8d986410ade14ba1aac2750ff90d4e3498356869f19cc622419590022104266835306aa065441a84ed02861e343e088370eae20642fb88171f1a24bc1a78d5311ae107429184e30ca2254c22485050f46123a41ac7051081205e0ca88351081123e4208851091e21823c5d0b51aa517de0ca88410bee1c144bc45f78dfe2102263c31b0bed0f0e2c5864285d319cc20d419587862104263881710321bfc3848973106e1d5c400814306a60d5442084cd09da1e2c18b867303b223bc199819511ba0c440eb81531af60ba20cac317032a09d494444c790022104266814306aa0d4c276878d0f82124426343c387861d5c41bc801108213340a1835506a613b425243c3903207b4400884107861c244a78f8d124e354c99788cc898f03e426343c3900221042668143069e0d541a984ed0e121e343d5883719c62d4c2d184e512560f0c208885a906f210440c84911f1a200442084cd06a60d5427681430f1a1f0495b87e7069e141c22486510a4620dc4629251109120de42088011aa6104441e4819908a210427686ff123620044208143030a241c41b80f9103120de41b8840908b1c3442047958f2a1d4a421c68f0d1605ea420c19500ea215a400c1951002222241fc467224120e628084bb02d12006400849511261244441870d0dfe21dc0f68898906f124448348358e0a1c244b644c7869e0d54263844a900306544448801032a222444084eb069e0d541a987050dfe1c244498899111a07b418d8f8d11062a1443d8403106a20dc22486510a461bac43780950b46020c67e8fd6906f0654922888890330d3c1aa8353098e0d4240bc6ff12ad20063868876856f064415b47ff84de176232ac65502ad1e8e1a7835506a6050c04087d888df13f4915446d8cfa11b21a8cf6d08950c9e0ac90a6832b0c9c213846f06a210043ff842112560654446446f8e160d42193c327100221ac3d1880108de2262400c7a306a20d0c19388011172137c3dc48018f4613fc400843310cd200627f843309fe1e8c28684dd09b624d442589568f7321e428647a38e020d423ccc74f24991afe1418b2e86a31afc0b58351064e20e23cac7af07951afe1a8884487ef42d486b43c78e9e17aa1a8c351064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc13a88ad063214045558169022a06741d3907308f24514489c28f12090c1e1838912851f1b6410281fb051d243e38289148dd74044487428f851e1baa183c705060d245e37f8c5c922b1bfc63d49138e0a1c242c049119f163e940d68f98921f42e40d690ea89df13bc45049098e221c645e44581950a31645588581190d2416482871518064d5c5e54905978e4d5c5ff484f909e1c4438c8c8889df13bc482884d120f2f2c38a8bc6920b13bc38c8711109a2f22427cc8b0e2a321a144c1970512213a145c1351cf50a2614581990511240e1358255178d160627685809203133429643d588620f5247fc3830ad2120247ecfab01923d0a47dd26b07d20a7247cc3a7074215248f848f79d8a39f40938e8c91eb029c7e1483995564d0441c48f39f5643640668ec28d3343ac76c80cd1f7910de21b869888b300d4018845891db015402c90b291c3177400788ec83bf3e3c3f781de802f02944704009802e00246c8883883bf3e3c18c81df11e3140c944484390861b5a477ced71eaa034c87448ed9906046a472c40b082a236e37f8c7891671b6c2de85d2914f1bac45386d090870e7c32483a68cc3198474d41df83be48d2330c6611d8606ac862466183824d1a0dac8db036a1982334c6ff18b5192601a93148bcb3a6c2e6c5cd038606a486845cda21206b4862428f851e0c220efcf8f04ea0c642f280c303be161c2f9868b1fbe173437545f38cda1b422f2cf8f067614040a482750632140c06185e5086205dc9618587034a17cc2148649250a0e541cd816908f622cc7ef845c8be7311442a85f28c93140c21488ad00d63b0c7548ed7026a06a473d8e9b03f60a322f2cf8f04ea030c19d85010bca4a140b4811507d219248ed8395073a45fc4548855115a3a6c2558491220e06a486744ab8e1212aa324c5e51f1e0cec280928502d204541f492b125b609d428186d523661a3c32484290b7a35fa324d28f08f24a4a2f2cf8f04ea030c19d850102920c6428186690b1a179442a88a910861b6c8bf86d1071a0e443248309247a07fc1f145e58a063e3c13a80c3085222b40358ec31dae04bc16984911d1612ac46e88e5022e17945f246698a021b5436b91b30d1e19a42de885502f607ac2aa83a5070a11e490881688cd3140421483a9074e154c1bb8479155a05a2255c6ff1911077e33486d523661a3c42185cd0c96077c25548eb87d2083212fc25f21b604dc09a8e768543146415048e582c605ba470c0a7175d17ee32086e90bf5237e0548afe91bb1bfc5db48db836a3aaa46ccfab026a3dca46bc1331fe203347b948d59fd649a2468c0a9014a2c1a467c6ff181d15462668550919b1c3437f87091865232e38287091861231621881028c7f0e7c01a83a68b07190431f85830a5d230e33885890dad23062ee8098917f15d42b483a691771c1464348b988624b0a457cc0d010229fa322c14b16bd103e322808b003d10262078409080627e2207ca05081e27c20cfc3a7074215241bb406780ce22bc0cf851906ed22de02d91ac916b3d7476f80c71f8122ce94883a0860f105418348b1975e029c56c45cf8922284a2dec5cf0b7a05ea322c645003d22be0339077074522b620a840b082230f210ac52f042922ae0c48720851b000414648a98b0e16340bd477786821dda23fc43708fd229e34585cc8c8b191496448a597321d640e648a38816104460248a191422c8c38c8b2091431c543888b1e913f1bfc3828a26913b1bfc3848a248423083410885452041226e38686ff13dd220602f801e842748d40f78811042609d418d91dc8e4f07bc9978213912a07bc40881ed0bee0b8c42585030e4e2204109870918fa13b42964213989a084c04088998e12313a44bc70918f9225638287091921217e7aa90e901923eea393c72710be3232442c5290c7d20460b6817309fe22140f784df1021224e03f931a911b10841b783a0910b223444288930e0e3242442c88503dd224e385888c91231d046b3488f814e13e40e685e123352236612817303de45543818c26910313342648a868b9b17342dd817a90f31c343848c2490e34a5c5e8486ba1362fca42bc26b04c22dca28bc00f240d086e10d851690971c24552468196ea1a0459c483594da2a9a3edc88119e5084e1098aa4840307ec10083088f7331443408bda8f331e64041808114951e665a8807f150d1c9e20a931c84271c2455141ef8bee084c0f7872704d230a2393c255177e1fbc3cc41ef8f7205b410988530fb6324c0f787268fb7084c3dc870b18511ee63dc81d90bee214c10987b9192605ac58b8335155231bc3f7931b00fe2dda3dcc213177e1ee441a8b170fb61c1c64a8c6f16064d6a3edc2130fb61ee241ac2130f721c9c42984ff1a2e1f6e3858c928f73084c5df87270bee30a43dc8b171c421d7c3be87db18de00749ad830516ee19f40c78851192a1a0442c8bf68fb7084c61487b9177e17dc3938853192631bc06080c308421792393c2130bee1c9c6148269042617dc3938c2918a62aa4187930f0e9e1e4c1948da28e4f084c62985f70f722c5c3938aa88f3309845bb4727810231bc20380a700d621ea391d2191b6916fe20380a710f1167e36d91d2832b06543934517832a1f6a1e3c1950a2d086e0ca872284271c0410d887103b2084a114d29b0239084e1e3885310e2) (ReplayFast.packedGroup 6 0x2d2a49ac50711221faa499c1d903bd125626489bb16da125445a8a509263293c8e0890116d524be382870916fd24b637f8705170524ae38489b892531bfc4ef4927958a16bc59045f9a4d617e2492c97d010a2652491c98301062902456c5ef1159066e0cd82428513000414449218dfe2a02465c503263e232a201c1850e1a1c145a48a7f182e100c60f491d8e122aca201c4030a592426382890892370cac0c88ddc9233191400f49178e0a1c2455849158e0a1bfc484c709193923de37f899283bf077c7c788f712121bfc3848ba503262e82484c8f703be3e3c484891503da13243848bb30922272c45a8a62922b23dc48481931f1d244e37f8709179124260ef86ff139e10440338b35090a299a47bc1df11ee1c145d148f783be1c1403389cd166623dc53249078e0a1c245e346618e0a19820efc1df1f1e132c0ef84c9099a24163828a8c916b104404080f91202087c250849f0ea61d443d787c5116923ee2d59096916b0f2445a844c91ef020c208916d1aa51e7e08282d70f3d22d62d188f68d13354c04287708447040499041df8e12077c033822313f22d5454588131879088e7c7822303261a223aac3110ac11a2603381df0e0a27ec5ab8a8d102630fa111c06703be1c1437f8f8f18ba27f45ac822317c61a2457e833b051e025454782d3032201fc79a474982861d5492846898dfe077c0338b5913fa093c00e8c408447075c199869304462bf45978a8f04fe050c92883110ea9088e0eb824f06663884052875f0efa088c207c18f10b1077e7c781df00ce09e420744859ace48fc39e41df9f1e077c24281938cda064c67188b5055e18d434786ce890b077c37f88fb090a12962088748890b019c24286ff094a13b42838b031209121637f848509222dbc3448c66920b0ccc3f287e710521d3c37c8d530bd22d9247dc1df101719cc5e144a59536294c3448992856f0b4c15b41df894a1c140ef880b082213b437f88fb030a24144808a990d122942482cc650d122db247dcc7b0d122e0a405c08301022942252c7050a06019c4dd89911aa6050c3a6875710521ecc47589a70a02281c27683ab08061294215880a91d705640b7444f877a113a46ac8eb1881132e46a84ca91ef194499348eb83da30da46ac1ed1509125624a849116d9234e041925691a3169c2d58ac8916b0c6c3368ce3265e15cc17a82d4915b161432048a7931e354c4dc48a3843e2caa450c9891aa626c2427c84f0102020c51f484f91a6260241cca970bd2298a393c5e115991026456840888a7019c39342bb866e114a077c2bb01dd084e03382128a8f1b2c2a347a189164b1215ec2d3057916ee18887a086c713342834225844a0fc41114361914616ea110c31f04421bb210dc36306c2086a296c4c90a59206637f8c1890170ccc2f486f907ea19f48a8471986221542296c0850a591c463848c0a8ce328142f189c28b9f178c60a45cd93e216bc4d845bb93c2100c4f1457f832619c40bd40679f1e1fbc033428983b60a22033d2351f1e0cec42d8066890b1bfc2e7428fa3421c620d8c033036108c69a688fa836300c410e857e834b27340558a0680cf3e3c18c823119f21c4417180670862138c8c986ed0b7606c42bb81a50b9a03048e18484834b069411840678e220b8c281842904623e3c03385cd23864dac1ab406799f246846f1819d000a0184033423184620a3c3d145cd84622aac2e647a38e0a1c2451146eb8dd63a6a2f9c03506ed0a3e7c7828f081f48d419d8572851f3e3c11883190a060d24061871105c60a3c21484090bca103c2f986cb114d0a3e68a828e8e7f23b422c806c8e332aac4058838881f0e0c2c3840e8e2308c444e45cd8e2217343848a05103227e2388c7091349173638489ca881f1a3c2bd42319f1e1fbc0ef422783b63fac0ed88d511d5077e0ef82271f1e0c648ee80c083bf089c1188f8f0a06103c2e680690462089c17181df1f1e0c648ee87108b9b08c411382e303be3e3c28185cd081f1724207816e8b9b173412a806b1cd202a448747118b9a228438882552689103e280833b02d2002408a840f011a3722277cfa3019e3ada113c23105c6077c7c7824b04ea1734388822700d213bc9a288a089df089c0ef823105c63e3c18c850106764a140b4811525624a4487a87a2844f077c11882e31f1e09d438884ef03be08c41718f8f04ea1c442e6824b0e32026c03580e102c61cec39f87790e8e213c0c782270e0a17a448a484f80d6213c07a837f120a12543b6484fa1ea213c24888f68e23102c20a8c790e2231da38cc06b067614042e68aab02d204540ce890526a61c6445a47a387d21e8c47d48b58e223002357cc770bd22f1a118c503046205ba330c6ff179517364848906846308c47c7831923b910de382891687ab10dc240430780ae476a146c8d1175a029c56b42318a0605bc7c7834904624a1413a88ad0a0610a40ef8501155605a46f1805525224a3c1f480351d36173414683d5060d0a361ca83e9103a23ec6bf8fdf255a2482118cf8f04ea22b4281842906320d2468a823123860a3435792630cc11abe2f2847999f20e9a146c1fb051a1ef2118c50302de11e47c783490a06345413a88ad0852077c18c8501155605a408a819d0cc2080c2a582310b2215a445a86af122511e67c783490a06345413a842903be)) (q (ReplayFast.packedGroup 6 0x7c418f84e505c61bbc9888b5316fe168c3d1824f0b7507c637f8a090dfe0ccc26682d5121e206419d8317064215cc5b286cf04960c440eb807f0b761d243a9875100d6168c13f87410eea1d1c07181f1080214140c182970532163c07a86730c76050404992db101e48c2397cb531199127624e872e8e2300bc8a146d3a622232a367cb650fe22a6a2ddc1d70b751a3634689668d1348843bd877f0e9e1e3c3f882a71535058619881608cd313ec19a86a30df106e60dc8f888c9f3f2c98a46379e6a06ac7294535a26243bc8a58fc50a6a44f2309c6130c6e04d409b8e808c6f40240988ee08c2744547fe81331d95162607491fa8ad333e4839455f850e1f34640452d8ade05ea143c4f3050d148e19a867f0589143e2ce86128a0f075c33f82a289c70c4434444cb89f6205a264c333247512960209252892b0a0c95e8591163615a442c42d7820a0b5c1774011802200149404485a13e20c2156c4f70bd220a43bc82ad0f0d11ee0f1918888b70eac222c4f124d90fd619784f707ea320437c8379102219f423d441189b6116a1b0c93305690abe2c485c30c850a1634682830cc6193c8a3816701d9085e33382ae83d3137c110411389ae16ac0428d5320d61112037c1e90751019e084810715b50056037801500ce1c34388406780ce005403782170226226414281ed0e12132c24584ed17be2a2c62381090d0e03e43f987cb0fa21ca43a7874b0fd2087c09d850701aa27e2142c01500de0d82089d235042e0c6c36c806f002a0d840c3866d0226338a10bc01500de1c24334406f8e1a01ba0ddd32f092901be10b84e9246a00540dd88cf00de29dc9978185092a2cfc6038bcd0c5a042434380eb81d61d320ddc0150676104442d828503760cec42d81d90dfe2e945ac89fd1026310221bc2db00d61d52208c067002a10dc0c2890509161c1462480f908221a6c5f081090d0e417480581210131104662480f913f6176413a9161012a01ac78292db1cb10ede4e9807f166d0d460f0801e842f48d400a806718121c1437f8c5118a6084c14241bb8dfe2a3a00ac557002904fe123821f077a0edc1a84015802a3e3a075c7c90fe500560338217027e138c07581bb0e1207b427184c9090a13a4252898f149e10448e08014894b13a426484a50822141c2af8930894b13a4264892b141e229c123852c890b138c264884b0bee22d444b41bb89922254497891709d2354c3a787e70a0e10443d140eb80ce085c09f92350e12084c27484e306760524264848503da1fbc0c38b530cda338c2b984a703fe081412581bb053a03ac07f8005024206740b4809b094a104429e8506894b272c4ed82d303224d8a123c74d048e1d42242c21309d213243d184110a0e1f943f3874f0f86245c2528185117504fe3848217090a019c424848b09d2100c09f84c90a0e1f9c3a78d53237904fe10b840300ce212424584e909920c6444e84110a0e02043f387eb0fd201ac3a787410e8e038c2f5813f04961ff460044e38916124443c889503da225a242c4111139100e37f8ab285ab1c2446d428782121a1c3f942478f8a091a10bc217080648d41438f8e848f050c1234287890a0a1619d831b03da19b46718b530ae60b5431a8637094e0a1414386cf04620abc2ba83a31fba47ec14e448580ce07bc24584e906761bfc27185730496121447b8a5314ea1044041810905a61b4a271c6ff09921764271824b0dfe121624284c90a0e1f9c3f5874f0e82354c4de8081250d138e47b84e314a5125618f866d19c60a0c16a440380ce085c28784ed0f42100c245870509da019c28784c9012a061424a852319fa1f1c24584c91aa61d343a8874f0f8a1f9c2838411048e28423e3c4e313211e863828b75154e354c2fb875308222242291c0831981143e4968841091613a4264889f09c7104449a4217842e4cbc0339235042e0c8427184ed0dfe122c49089ef08220d8c3f48747021a04fc5ec44e38dfe30a2190c33b10b5085e10989390a1e138c2918651064213a4264870514fe307c0a180f9042e1e8493b83b7271a1f1a190c939064209d447849398992019c28182ed04ea07bc44f8411091613a444f85070fd21d1c28182ed0e0a1bfc2ec813f180524ce3b088331901096e12d8259144924261338b488e3301ac5f4466b85ba0ae2302c109020e2662158c32b056107ee0fd821c894b050c216821f01f21c620eec31d03b618143b3418785060cfc0a481bb03ba0c7497d84a4822723a42cd91b52405043619f828303120c740a492fb0a423e4c08681130202473c035813b01ea0a5c3b481870cd623a2158c2d3056104fe084813e8e333444225458186ae32ac42c43b98772112a252c66d0312059c29085d51f25102694b867f17ad077e56b85e9160d019e7c7893303be129403384ed0e121bfc5aa8c5b03da311c54584090e3104fe03582d3027d129649981df06c31c143848c5883bf12940ef870d06c112960ef89330811121637f84a483bf3e3c0ef92350b02121449c85030a0210a403381ed1212025449d8083068219b41188f431cae04dc7aa493b89da1c244984909925614b62768709141e14b44c744859272140c214889d00ce46f4041851b012a3d6424288fa8b0324e403386ff0e0a1c2448487a3125e31dc2c0891709c62ec46ac493992663e3a49bc70d0dfe) (ReplayFast.packedGroup 6 0x1f7c40d481585e20bfc97740f781ee12dc25e881508f9206e4648f1f108d0b9e37e881285471a1c2f482a305ce206a424c25d0a71153e2a4854f0c8510de24984368d2b0a0c2ec83370d2a0b240cc82788a6b13d40838886802b005429a47dd802a1f72420c01518e120d600a8b9e9063005499b414f802a053a415c0151721206600a89d8902f00544e44419802a1062409c01514391fd600a8c3a8fe300544fb441f802a107a24bc015092d1fae00a8a0c8fd3005458547e7802a306a3f2c01513451f4600a89b68f9b00545bc47cb802a29323e3c01515111ede00a898c8f47005450147a1802a287a3c7c01514411e1e00a8c548eff146c0114775950202046074771a00e3fb40d68fe28dcb1b943b88775035a40fc23291008eeb430c23290268ee3444c0d690c68dcb423441590888da71b9437d86d28ed71c0455a420f8b46170c022820e8eab136c95a413f81f2134c244842d09ea051409f4245860609123a5c2c505521aa46e0466989261e7a227c669089d07d63b084fb03e91d262a292988893112c56984488e672bc437e8aec8e5f1a1c16990448e4f1b6c36e817a8e470c3c8b993308e2b22844f8464b89be192a386c72322dd1b3e367890918611c2675990d901aa3ce2382c0cf1f3d1bfe00a8b4504c227a2376c8f301a20364735425b84b6273a35bc6b7229d1b9637287010dfa30c2372cc9d0e1630d2369c7030e0e30ca367c26d04ca2dfa366c0150e651a2600a86fb143d01d600a80751391167e00a80748a5f075c151440f881e1a220eec1db063a0774366820c85132ac42f08a98841f076c19e859f0a5209c40ed833d0b3e14f40cc82890a5e083a344cb930bc22e2a2e7c5cf133d19c64be8689145514564d4867115b1005e00b85148d1302a45184677916219c605480a5161119864c480ab1301194e152842307c918ce3728b3e8be3108c2f841d183a220d22f8c58f06de21cc3b745158a2a273a2e7c8df159d16e67e08fbb08c63ed22d0c055023913ae05380a517590d8e1b184ea8a7b09c48c344ef8a7a13bc56a4495862e1252204c46108110806269890a80030004100450386361daa04bc6db012d13be29e872689d7248c53444e981ea4c8202ec05d081513968e58cc0899b40c4874846521c512ae82c914108ca44b224ec6710bd217844e544538a32114a245c3030b41074634381d082a713040a9441591a642f455d440b88be068c2b683a6860b117c18281a2880718bc12443b781ce18ea1b1c081076d005600a9234869f0c443b89316860b15dc24042d583663632086d15f0be102be9b08480802b043416a80af01220052057c2d5015e043400a87ef06090b5600a8415030a02bc08682d503b2226c49b84ab069e13ac20581ef0916133424e836285ab10540c2889d237a100c16a87f100fe102c8b64415802a140c20a8172899b1c344904415815e105c08681d9082a13ac16a44ab8e1a206220ac0af082e100c255889d237a01fc472890087872c9427792ec85db31842db40af802a04340578503266607641764351884622b415283c311090bf61a88b7a854f078c1224221a0a611ac895419b8bde066a057c221015e13a408688cb04de1e8c497848b122e13343f8874f0fce0d8c153841510fd08867c78317021a0d041a64213a24e11ac82440af9f1e02bc0ec810c815f005444a89151f1e084c31980af013619843d18917125e09843fa40af89ca0c5c0c286ed243e19dc2dc8221021a0d046398115062e0e0c70280af1636092417e85f90b9e194a330c7a3082a102c43f4633842610043d189170c6624ba1eac3d508f9173e1b9806e8b77147428c869e8afb15f47464557800208046c64403923a1c54201453d8bd214f22a8c2a522bd14f62f18b048a2b02ac0528a088a0b299c0f68a5c89db354c4e0410d821a48d2248c51506fd0436248810d002a241c20b8912893b1edc3f84491821a124400a8f8d0cc23e342818321093a214c37f89cf14ce2cd4266848b0fe21d3c3f382a7175d12761908f8d069e237437f89cf14ce2cd45d784ed0622102c2a84491821a155c00a84910e0a2e52248c4170dfe2e5a158c2e70561114e2c5922881d703ac86b43c388460f0a207c5e90b9d0c7e2048870860b2334272872e852f0e2436a4231917e1a7a0e8c67f14e5043608681d1062e005411884e526222d4c48b4231867613b419987050dfe247455a8993064215cc529824b03ae08c40f7848b15360a5c2f4840b0152127214bc333153617a405486888463264c03585010d7e0a3c53a819105a64d4c11886731542124486341d1802a0a5c18f84e526221cbc0e842978aae043449041f18cfe1a1c4ee41d18da600520a9c4bf03a104362ab81f1002a04340a9831f09ca4c445a987a282a713340a1889b113e227419d83210ae6092c37f89bd06220a5c3a6862d02a6284c07a86731b050a5e0eb85e90666226c27588290ef20ab437c8ddd125219f4207410d9026114c2f486ff0152102c40984eb099a0a5c28283051696084c24582a70fca1fa44148747190204345ec43058bd20ccc054833b064215cc125806b01c21cec41487790df20c1433e818f0322473c59e45058a060bb4190892c88a70c7c1718417262224ba14bc40b099a140c48a88cd237a114c18b848b25120a9c125853c83e3155c00a87050e12))) (q (q (ReplayFast.packedGroup 6 0x1e3a43fc0f501f20ba43f5412382460ba23f2c24d03ae1b340c884850f1317a43d144858666121437c41f389b21d3c0f982ab19be168c07a807b25520f8a1dcc4d70f8603e4244842d07721e223eec05f26051dce3808c8a8dff28dc2814583855e14a42c146cd89ee1e8a316cf9f02c640b2281c19302e50b9e13486fe83271b344758879030a167c3f588190fca1edc197832105ce18b43a688290f920a1c2fb81930fba1e8c27b86f90bd2140c40b41f390421dcc18986e3153a07ca43cc59f03d10b0e11d82c290e309c48d5450f820241d21e2c3ab080e0f1203cc1e1255e01e411f91812306143a430d09b17fd19e6083810915b9019e33c806717b5216e37e870316450a7e28e829e8f531ea4840447b847e11ec12140b58e4e02d2423c6fb161d1f1e3e387f1010a1eda3e3c08300fe1f1a20fc3bd239a4b3c20f48159e8a3c440968e529027204c09981291c95204e77c812d1c911f2e0f4870b0f951e7e0f4879f0e1627b23ffc6fb181d1f3679e8eff02523c3a319c6bd0c6601fc53b47cb8dfa27ba3cfc70303d107de26b81d7010a20540fb47838f06413c87f812b1da91e0e3c19039025a3b023c1c12f026e3a2235ec081010601d22e5c5cb0d791de60378590865740ec761812d220d07163808c78837312cc28641ab837239c47ce81ab1f2906e60dc8e67035a39920dcc1c503710ac62028860844b064419587790f060ac411246758cea44123cdc46308ca41823c3c0f102391bbe16c82db05a62f5a34ad0f922160ef47a4467980ce041457b466d871a018c94146558e022c8231bc5e1175910de2f185e117310d4e3c3865518b2455462d8353181610dc627863715f2041c19a84f3151614d49908c4701ea19cc174845d0dae047c3e5443786a6302c3c3919f0cda2f7c197843718b61e1c27d81050df6316454588892642311c07a86dc8cdb10dc62d835318161e1c0b58af9066a13ec32a8c590d262a2c1ab86d1020219cc99080f9188d195632a84378f0e0d4c60584df16a605ac0c28c5915f2311c19a84fb03d22a2c24980f90f3e2f7c21b879b16a9195637d8c5a8c6f1e1c1a9816b18150d4e1a9870718b245543c343538e02316a0a6c325029907a640981e9134a0d4c512816b13d61c1c32a43538dde07a431b89a483d3204c1a98a2309f60cd433689eb03d2276c34a8a25005619e4507898f01f219a234ac3530df6288a0f4c66d13d60d4c51188130df6289436c84df0056487c33c8a0f0a4617dc3e6869503d2166c8db82ba8f9b204c3cdc7ff066e0a0c18b86d909be487c2ec91b723d609e238cc4df0f351bbe38089ea86a70d4c33689ea86a70d4c08081590e321bbc2fb811f1586200420d82e90eb6194450787c30402263a1a9c33509f60d4c4c7881322aa289499080f501f2283c339845d0dae1f2e1cd857c86a7041408389db06a617da38cc67d0202056419a84fb1026455451286ef0bee047c1628a0f05d213a44c746ef95861d6c3a7833509f6204c8aa8a25131e4c8469680f5141e1b7633991688cdb204c3808707144a19568aa8a228c6f05ac409438781f21952180c0f9169d0b9e2cf87d083070b9c56287cd0602060c5a3430182d61f32173c30105ce2d1a180c3350f9a45545c08b73020e01d427a8159264214d407a8b6b05d219cc08f829d0dae40642be42e78f9a060e8aa8701170101d603a8a290f9605ac52184ff0e02294c2198183060101d61c38a5105ce290c03a8703149d0e1e1738a4300ea293c1c386fd14a50e1e8aa87ca85cf1c2c1738a4e86031c2c52742e7a5fa01d60ac82e706020b9c03a4301870e25fa03aca4b09ea01d43e58a4712fe25ac053875f0e5618dc5228425060118de3e5916f07f628fc2ef827310450e1e5148a4b020e291c4b5875d0e8e2944246871886030dbc26e886f1a2e163c6f484b1073e11641c3806c80eb1f2c03a8a4905ce292c18081d9147d0b9e3e584fd03b228fc68b82e6860325fc710875d0e520cd40ac8461058a0a1c33e8a4105ab0cdc18b828310020b547c942e7948a25fc710875f0e5645bc5234183884e1f2a03ac16b145101162cf807503061bbc02282e705b60b4c3d0881905db0ce418b828305da0a62173c26f04e6060c377831706020b9c31b430186021b6436e8ddb1fc20a6231bc183053a09cc40988470cda212a173c85b0f421bbc022826f0fa209cc409818304960b9c67184170cda06143f880950082480c04992db0f6e021490982bb034618da42dc2730e06204a377c26f0fa209cc40985a305e216a43c7831b0ddd07de188916703ed214e11682c090971bf43c742e78f1e09cc17341838b3e09cc40981830dfa1b320c1c59f04de1f4413988130306092c3db92130fe2105c423c7030f41206e78488159e9204d47b0415781f2055a3dfc7bf1faa41040988e8e8f7f1efc7fd81251d911efe09581271cfd15f63df857d026e04d473a47bf9d0e40f40998fce821b46c408647a7948a16a454745f991a22aec2d48afc87cf249c57c42ff949e23ec54542f18f7e34fc3f887d10b56204a07bc10702122b8a02dc4250c85004600882f1237100468c6823504de09cc19c80f707ce0bc417f805b00221e9c2dd869b0ce647ba1f3c81509820bc425782ff239e01142d1881b000a17e44648d49236e0f9c3df806b196e327c16983629037) (ReplayFast.packedGroup 6 0xeac43e846907fd07ae97a81eb082114b6323852c83d715bc0f5466b906e1e64776464f8e022aca31bc081014e101c06e873b0e7a1d643a786318cd63752316cf511eaa119478942138426447a313cb8d04aa27922bec1090e5d06d62be81b48bff47a43d4458384e2160a275c62f01850bc62d182f088a71dd44f744238846114a0d2c4eb034917f631387488bf31c640b344cfa2aa059a123c4cf048d172639387208b8b1c9c3584301860201d228ac6fb182d1286383870118b90ff6383870117950fe6383870118f5005e00b851486570ff425083f882eb05d419545b7a57a463a2cec811243e07ba23fc68b08fd011e023846508c640d22bec79b20b611ac8a742eda05e011c23390e6852f076c18c8339061106d6828912f08ce44d200cc14b09ba130c27f91d480030004002d2910dae0a5c1d283a708421152000c0050b1a163c3658019057e148419b83170bb20a648f782050fde000406184c11b3d00660b5811f1182136c4348397118900160b5859d0afa02640da80190fde163c19c859d22aa146c2b986d109fa0a5400285dd239e16dc176880f097a12bc26087e08afb21a41c88742836b20240b584fd0af900662c392cd0da20a54948858f018606d403580190de23b3c75881a91d4517067358e650352399a0dac0c3093a00660da8019026e3abc0d48ea08b3b200408f457d823e06cc2ce86d10ce615f22ced28f08420e2436583a106de026420d457d823e16342c7859d0fde030c2be459d8366026408f818d01c915f619b85870fde21549668d3b115111d624d847487cf1a1c29743d38bf20f9a079c11101e504b6048816c81770f4c09640658af2019405d45778dda23cc3828eb28a77034473144178e12105c76840d38a7603640698f028a7715dc09a853a8aef39ec06b8e4887a70f4c2be453ba54223ba293c7010e0e31040d08c3e8a0739dc73d80d11cc112a613484a88a0309841348b3e851b0a340d289a689773dc40948f7c895309ac12a8b928923178c31b412d8afa21b4094812d1cf10c7e3bc83a882eb0c7c09b81748807048461343dd8e162bba1e9c127025e04ac73e4383877e43da19dc4d70f2a054218fced7025e3a2a170c12f1d21083e0ed85c3041e02dc34e421d89ee02a412a85e914c20b841ac4121891a122460f410f83e217da048c5fd06aa024427f86fe8123043c04883db0b9217042e28423063e0d0497c8121234e05a429d87111e4e0e8c31a8863043a38e218fc3410b0a4be409088ad02d2366c934823520e5043e04883d307ba0524280810f0b0a0e0c281410f8b82124415240918846024418f9255067609cc087805f068a4be219dc091063e108c1a0833b09fe100c0b487dd0ff218ea201c3410242018c3f1930310e10d560b58166863f140417ecd1702cd043e9819335234d024617e8273021e024421185fd0d361bbc4088341170e04840b984ff02d214ec4738f2704720c7c3df87bd080611ac1aa9015106a40da201cec1207204947fa435588d60fb4821431f804e44148889095223a43ec1f6883485fb043c04884230bfa0d040b384ff02d61a6c40886ef170e04840b4809b0a76450c473802105fa0c7c0f880272222210487d431f8d360d54134831e85fb18b46c08fee822b0d043f18bfc821f140c2548423021e0dcc1d0410f8b0a0d0429387e3022a043c25d81a305fa078420145278a021ddc21c847c8a0712a421183a6895314041a0802f251e1ce40b444918e4e4612090cdef0242023a242cf4d01ae4442214c429144e1c1c4f744298df61c044f6441781b2034c7a14355a2220364767433b8bfa1bfa190c8fd061b034406b8eee858f1a547a083bb1e8501de03b888085873d543529000856317242129238818f027465b80c71c490ab60408bc4854f200c7dd405b8b92016a14fc29f0d721a8c35b429f853e455c356914c853f1aac3619152851f122407c8d8b21ad094625492d6847713f418641f3882a24944cd41bb90263c120d0c6df0bfa06ec8aa8502832711545e141918c9e37a20c7d35b1361061e2f485fe82ff0ec42ce82a682df01b402c839e82cf167c004412385060cdc248400982de05cc19d81670f1e0c6c1a681230f421edc0c287eb01f21c0c0f485031f1a09d400487f10f161f420b3c1230d11039618b873480131b643db84d3087e0cec0a481230f420aec004865122e217dc555817f244e08ec93f400985060c6c36c833b0292106c0b382990126026407f837f01ca15dc004829f0a4d00260a48aab05860022091c173031e061c091816f0fde205c19d8879103206442fb87a30dfa1e3c17187f108520a3c15841918fde205c2f1855f0fd607b4425418f824605bc1908172830f05cc091835510f2212c0b781870247048c43c87d102de1edc37e878f02e60cec20b88310ae60944022412382e605bc3db81230cfa063c19d81d903761afc43f91cf1f261e3c2fb82ab00c2068426c87511f361f14328867324ee1faa0c7c12302de0cec3e885fd0f6e0c440a1819310320cbc34385f70f46076418b8573102e092c0eb85e9051e0ab448d82d303221d343bd90cb19be1c6c31887c704fe07ca091c12303b2205a091c7d10666075c0b7833b0d9a1edc1888143049a1f9440c87890df21214416882f031e1d3c38d872904fe2cbc16385f702021fcc3f581ed0246)) (q (ReplayFast.packedGroup 6 0x271429189cc808b00e40048427086601120afc1d702ae266c0aec4e312f9055e0eb91bb0eb61d7c3a7877d09921c5206dc9951376148c4d9404584e600e4004816b0182011443282750496055c06d818f02ba26544dd89b1136602ac406415d84e609d401c818f012a092c0eb815f037200742f489a703e63d2c35d81a502b906e612585df0c56121c4cd897d0b5e07da0c7c9c5130227344e083871355055e2c78bc30daa194433e815d031e26044e089cf02ae26aa0c7c1a5031e26520d2c1d702be00744d4899b02ae25f20afc98913e228242e684e282bb26cc4ff899f003a27120aac0bb08aa0ea206dc095144e27f44de8993002e021415940458072345c0044039808a059c26e84250a1a00e406d80a502ce01147c684fd02b9054e27d888881b7059c06d80130089036e0228f8d03de00e40b3816b0496041c0ad875f0e82054c08f815500f61a7406d8f7d026e3e0a0aac273008a059c0b580391f1a07bc0838153023e05520a9c0451f1a07bc01c815b0ebe1d04125815300f63f920a9c153008a3e340f78039020e059c0b5827302ab109468b80c109663e047738f7d1f06035409a8e6308d24b6c7b54153808a059c212816b04ea09cc0d981530fda4a3c6518155097e079415d4155808a059c21284dd04ea0a041f28635118d054e0d992f9045100e60a9804502ce05ac13984251f1a09d401c863502aa057c5c387370ad20e8a0afc42509ba06e48cc41558c6a19c42128d4907b60f3c0aa838f006a11a4947928b012e4b6c128835b01f207bc244877082ab109423c90728073059c1398275008a054c0b58039084a18ec7c686770df6163c1464039884a13ac31581551a9200e41f1415589ba055489b850c82ab2e1c97c880720e5054e0228167084a13747c6815f008a059c0b582731f1a09d4125846102a62c2456c8ac90a5e19f434382d515cd054e0aa827304ea059c0b5846104960c5c0a992f9034a048c15141a5823e06cc90e856282a709cc13a80451f1a059c0b581a502aa1184125815305470c045158a3107ce28b20aac275062609cc0228f8d02ce05ac0d2846104962adc55e807500d613640aa807b02a62ae416982a282a70c5c0228167084a05ac26e827504e60cdc14182d502a614c41f241a58496069437d8ac714760c06035822a8503352497887372331077e33f935a834b2b645648b230a0e2c220afc28103dd05761d781ee808b059c0b5816704ea011435e809500d605746a4815f04e6394c2138e551cae0eec72e86351cb60e8c0db8cf91c9d057e13a815d1a92059c80c8033084e05ba0aec06b02ba09d402286bd012a39340d2815f1e450696139936482bf057413a80450d7a02540b3806b1c9a09d404a8427000621a496d8f2f1e5105760228275012a1af42cf815f03be109c18084070b3e057c0ef806b04ea011435e809504e6296c5948acd09ae4c5c19a84fb0e9a0d243ac81a5268605745c2810106ae4d2c9c543019eae070c7a141df80d609d402286bd012a09cc31c86350c5e34fc2c781df26ca0e5418084071eb63bc41f98f5086032ebc37d8bac83bf34fc72f8e591ca60b6c09781350de61bd456b8a6526422f2a0d2ce530386396a0afc273008a09d404a86bd0b3e01ac0af8e53038606a416d8e5b1c9e18bc2c792631cbe391c0d281de82bf1af49b2815f1dde070c0d48ef5060e3baa0afc6bd014a02a4518824b09ae2af40eb834f0b4616bc69f8b08808b057c022827504961a8c35c84150602007403a430184ea01140af80a90b3e1a8c13980c10d7210548f1875b0e9e01fc13a830109ca0b6c37d8b591a7e18ac4b2430183422d64155880b06011ae6351815f04e603040358275012a0114054824b01b61cec3ac8eef23c60b6c5178afb2392068457e46a382d6167a0afc04504ea092c3fa8b4d00d62a0c188807f02be05ac579404584e62964139804502d62b2c35188a50e991a8e13a8273164e01fc3518cdf1749057e05280db02aa1cec24c815e8d473e3413986a31a1e354c0c28b9a8d4709d4139818511450ebe312875b0e9e09d4139806b0d720ebc59a86a305551ae613982750c4a1d74394875f0e82041c19a815900ea299c37d8a650d722974244934f050e19f416a8a548d73296c6bb85f114b11a8e07a86250eb61d3c07c83af16562cd437d85eb166621dc59343af8ebe1d043ad874f02b2092c03f8d87002e036a01cd35500724bc41d7808e8d3b09d41398b1c8d173bcc0978ee68b9f09d42b982f50312165e0b381d590462f0c44185970a5a1dba04bc09715d607543808b1083ab075404b8aeb03421c1c58741d5812e2bac3858b0c812f1a2c58885cf161e267c03586a3157e09848db80970e062c3204bc7e9005634fc2a685a30636137c55f899f1f1a2bd40f98a3309c6135c188815503aa075c04d8acf067209cc04b869c8d471a8c58685cf0e062c3a351c7e922362c44345c8470b9f173c58684cf0dfa2c422e7c5cf15ea068458886a3157e16bc3458a328d47173c57a81a11622267c35185a31466020435bc65d0d6319445e146a384ea220c3f445cf90a2267c03581a116222afc1308a330d164dfc2d185ce8d17267c13081a11622136403f834f03ae076456745cf8b9e09cc8f04313862a0c4c03a46898dfa07a2234c42123cd0f2604285af07910a9e153905287ff) (q (ReplayFast.packedGroup 6 0xc1c377807100da0fa4935803524f64d2404887550061024674d81a7218901c60298055033601641ea406f811212a40ed84fd001a092c43482511012034c0b68341022a3fac182835b07d20e542f2400d839200343f1817480331a6c00c8fb301a2444202fc6ef10221a6c00c848480631bbc018800c80bb108428b82d4803f3ee47e384651f0d00661348408801b05cc20081c900ba01c4078800d0032007c02f80bd02c604b200fc3a106ea483200cc86f06de0e8402f8071012202fa006c401039203c426d805d00e2092c04481af06de02341d0806f0752017c459801f038e10d400684e100324a0c7ef81f8835f10040e4830d00b904b693080ba81e303c402ec24b0802105c0e480d701b201740d78e4e81e305cc20081c901a6092c07886ef077a0ccc254906f011a01c438e812d074237cc2e981658ece05b2096c071011a1c740f0812d237e0d04903412d91661d9c05e40f181b210040e4805d01a613741258ec5025a03c403781b1077a0ccc0b68165021a461a0d8c0d901a61004762812d01e23afc1d4806f036207241c3805123b23b32096c24b09520d3c0fb8493060103c61e8840101b204b47628cb9039201c40d8801f003210ec07884391d0e204423382311d9d06c6200906f039104b604682e704a602241de812c806303440d8873900623eb20d8c0d700623d120a7c58f10462f0c36a82af0dd214b2069c0d101ae100412583af029e1bbc06983bd036201b43ef8055001e1a2a1dec24b04a60c1c04440d3875e035c06c84010496072418680d31cb204bc7258163116d0ebe200824b077a00c40e48417061b48941d7403181a2035c1e0830d0fbe00c478081291e22058c9b043c18e7249a402a809309750ef606880d7077a3eb439c8f44877b036476243af8fc602ea1d1c34117fa05a21c3c0710123024405e43079046163c5e188ad0bda15fc690428184d20a020e4c1c9070e092c18386430496034434c87f70e6e33aa183c3870496163c18341c984960c1c0358387049615dc0e4858f1ce10e1e254808903b605b41c0c24b068204541bec16906f713fc0b343678a763a2a1a7c58f10460e9c1d486e90ae2153c89f817a86671acc1ed8882866302540ed87ba860f1bbc2bb430184d209545ca42d5849610842138089095209a4135827515da29f45ea8353065a2f04857875b06161eb48bc85a305590ace7da84651f010a8e1348275014e0a061358aec84eb09ac60a4217842e17e2139c25514ad08a65a4911b186107860f081db011d07de134862680ef136c21890b300ee130a0ebc08108a6069637e835281d309ac12a8261166102ce33f8860811309a41358261168d0146134826b183901360268e9720fe04dc83c404d809a0e3c83e839b210215740fb907f20f204bc364813520263f6402880e90f4a1f5424b843f23f5013602692f720fd01460fb82291d360dec1c083ef07da01447c5908320ce08f48e1404da0f607dc83f804d1e42201483e808901661e943ea8497087e111c96d8fd8816707dc1148e9b20fe02cc1bd901307de3b8c7c54089809a3c84402907d005e15949459066809b41ec0fb82291d3641fc01483bd009a3e2c0298089088e49ac7ec408984e6125a026c2291d360ef403d81f7257e0224026907d072a075a026c04d07de06941be408984523a6c044841f20fa0e5484042738fa60d9a0fbd079045211840018e9b20fe07dc83e8395071e1f74840907b210617fc36481350ab6176c7ec8f21001a404c43992e683ef08a4230800303ee41fa114d07f073a420483c81b720ce04d49468fd883ef11948eb901283cb09441ad41df82d603020ebc61d210106e6203840503d106968fa8418831f415430b905e82df1bf457341618cb6058487f846b222d0586232867482bf03d4680415d884e0be20abc3bd07823b6a055c3bb1ca9011637d8992807305ac004401d8072002413a8273084e011425984e709fa13fc2fb801d1f1a0a040ab80ab132e26a44ce899f066617a42af899902ba1f0441486fb0df22c0c4d3415d801213fc4d4899f09a213f42fb8489085a12dc25a82bb01ca1124400920306be151c4394157884e3764234836f0c6a012c0a2c16f075102ae01c8009008a13f42fb8107015600747c680390012011427f82730496055c0af8157066a02ac00e80390012011427e85f7049605740a286fb140e0b142f889fe82bb055c19a803904e6057437d89cc82bb09cc01c8009003a011427e85f7058a17c44e24157815600e4004804509fa17dc139824b0cfa19fc0ab81450ede27320a2c1d70289055e01c876f140d05160b08825099102ae00e8f8d0072002402284fd0bee13fc273827504e626544d889ab137a041c0b083310bd21d8441986fb0df22c0c4dd401d8072002402284fd0bee13fc273827504e6055c00e8995135e26c44d589bd028a041c0b08331015617a43af87610ec61cac41983ff0df100760ab80390012011427f827504e6092c00e815c82bf273c50480170a5d007600484fd0bee18943ad874f0e2a0074276898082bb265c4d4899b03ae16bc0ae4157834200e4004804509fa17dc27f827504e6055c4ca89bb1362077c4d54157830a00e40048d3f0b46011427e85f709fe09d4139824b02ae057c4cb4157807200240d0804509fa17dc13a82730496055c00484fd0bee) (ReplayFast.packedGroup 6 0x21940b343618972059a1aec74302cd0d3e91c816686674ce40b3402b8056059a196cd3f02cd0c8688d8166861b483c0b3430ba446059a182d1a302cd0c0627e816685ff136c0b342f58842059a179c50d02cd0bc6285816685db14240b342e789be059a16bc4dd02cd0b564348166821b059c26e856702190b261b28166857b02144c242b780b24c0a15ac06f00ae18840f442b383e21814822419b83361cca157c1a91d050aa68c8836a85471b940e181a920510a664468166850319cc617426d875235245dc416f80a20d72068ce9301a2035c7c38ca71e390426084816f01ed096e42d8b1f0df62c8212ccfad02663dc2067c259019a033c7f842599ee603647b742418786235c06780d902663dba0e7c3671d0905ae3f3911b02d630720c4c1cf155d05ae2678703183d054e12d825904da2f22085c70b181d03f625087ff1819018624886ae801303f437e81e90072062c08586fb001200e4030410b8012014427d86fb13ba22249a1810514221d6c3ae88690e9e1e140878d5301b61fbc15b89cc81fb1bf405e81e880c305ac4d3403980c2002401c80d38d1a0cdc0b583170ce60a0c2ec82e901a603f440086d705321a4433780871e3e062429087ef098213ac6cf40f18dfa284a030c10b03d20024350831702d6133c01c828500c217dc14d86fd0052284a030c31705060cdc267869301e22fe42db83570ada01848ed87ef016a0bc43bf4039899e042c0f480390dfa277a085c1d5001100e600481d50012054c0f681e900720c5c33986d70da20a6c0858241072e21a2085c67d031617dc08583610bc228220a9c1e902a61bf42678a1282a700240b584cf01f20a042e787ef03d2054c15e829b8dfa26a2140c43f012a0b4c1408101020a07cc78092db10290a06267800903aa0bc428d904100023fea0eac01d118607520a9c99702a6273a13fc3190fde0d3400e80c282170c54084832d09ea0ad4990875b01ea20842e88651053609fc169810a83170a044f08987051e266c004818b13f61bec38189fd03d2061488d801d13e626bc2ec831105ae274a0c5c28f133613ec19a828113c2261c18b84cf13fa1bf40f4801d0ae61ff417a89d3020a2224990818b13e50a3e004816b13c20a0638089fd0e161c1c0f481a113f5036e0048281137a036c2fb89bb0e0605740f442818df626ea06dc281135a0a3c004816b01b50a3e4dd81850df626f2140c707137509d64f182738e021c1c50481a1140d09860d08707153108c635e8b4d00fe2a0a114c0a7014a056452d8b99170a4d0c040875b0e9e354c66f851f223619da110d11b03421392092c1251e29083e4e684cb140d08364fe8993010a26f205bc0b71f2d06260c485c88053122426980f9085a13cc0a183350c4a0b14154875b0d0a1d3c3e1821f08960ee42a0802906d21c9432b41f9866a14d20fbcf3921b2032c7cf4047808e0bb20eec00f190a04720e4c8751e31071e37d867683631c3c50341af951e1c8c625414f829e31042d58b64834f0e2492a82c883371c2c32a41738e060f720b4c6510bf1053e2d485a7169904b61a98c790b5e2d8208bc041232904561688722816702cc43540f38d2a0e0c163407585fe01d42d587a681e31a4c8e740d38ce644a205fc0511c6102f600e85d88173135c6a9906b0791024618c87fc81130bac933405f9f9218747df405d87da0fbc7d84051884e059a00cc16d001b092c00c817304d209ac130806b001a02240288b4b034201d411480f905b6124c3b685610e8a0c2c3a7931102e21402028c0510b461bec4418b4880a3134403a83130df634b45a48757104e1ac4371400d80620524006824b00be014413582690062052400680b9186501460188149001a092c36f85330f020174369401982e600c40068149049602f400c805100bf01743c0401980620034048824b001a00c402f80bd09b613fc13582691022034c27880bf0032143426c814309b61b7c27f814908420d4c2f583ab0e9a1e3421592730ba61e0202ec33f05e61b6c02e40d389fe09a44328274817b13fc1308269017902fe27f886480bf13fc130826900be02f604488651681017e13582690062003419f81490496076c05e805f186502f6018800d029202e636c87808123045c55580b70172136c07986090b6a03f495a405f8f020c745d4805d841e174a018c2691056003412982730952446c27f825500d62e5c0188b89010217ac3a9874100ba204402f886503ed017e18a833f051e04049bc816880bb2aac04d80dd080e2e2a018c82b09fe345c254400d801a05cc21384a90112076c125803102da13fc1d14031801a05cc21384a9011210841258031017202dc0ee8739241a00dc77180ba8063003402e8172803309ac53e400d82e6092c0068031003201b49348007006a017c0489285218202f40ee8088817b163c4338822812300c4006801924d20fa4373932502da092c27f816905d60bdc1a0820d04a501c61598fba80df007c06880578956088423384632099007e00f805708ce11ac7db405799923dfa00cc00d00ae016402986e700624c94408824b00320ef40a784a90486076c850838105460a040838ccc803300c440886ef003100c6006824b09fa01bc0ae807104a64a140a786ef06020c84934805511da0164240803107aa2da447f86c080e301bc27e800d0496))))) (q (q (q (ReplayFast.packedGroup 6 0x163c0288155034209c469085ef076d01662c780510f2e01642a980e71f960c3417984b30a22039c3cb85530cc60a92037c06f008d0a96152841081cf163c0d080510a4a17bc2c1843f0c76039c17e821586f605b202cc58f034201441d4839f1bd2016415b85250c76160c93480e705fa12cc18241bb8b1e01443b783891c0900b62a182a900590496409812482ab163c02886d502aa11ac179923306f610fc0b641558b1e1b545e1805105fe0b5c421838902aa20742c786d500a20bfc16b8843071215d42fd801d02da2f0c0c881bb18e60bdc175815500b20fa48d9821504ed06be38081ae86c718cc1688362837701442c7884317861b541c4928502a904960dd81251cb10eee2a9830d117a366c1f2851086871bec57e42d394ca2b5c4e68ba30c6e2eb215ec9d10e02277a13ac2bd1359098657980a91595093e4f287011425091e1c483a4838b1c044c94193880e10a20a6c013032502ae1df80aa827f053409f81b1049e0714139824704ea2ba41bd8c170df6098460c427586aa2bcc5838081043e1bec3a88b090f8a00ac0ae865104022c02139c99d06aa278a123c14d027e06c41238ae918220dec1b24247838a04fc1aa8097048e061458442478df62c1a0e2c1b103aa1004128824f029a07140d881a1027e30145748c1906f617ac1b28c1104e60cbc37b8bcf25862044244824684e7068460c808104e6168c35b42738802068460c85eb0ea21f143a6882906f60d94608858f010218ec2ef806b0d6e03e426b840104a20eec370820108a2304c24f92c30df22f3c33e82d30a1e08ea0e2c03913c505360d88273036207140d0814c838b0d0c09f8707160e0dec13083f8829b093c187834303621004128816d06f60d9413a81ef2586071486b874f0f261c040a68bee84eb0714279830f21ae1224123852684c310041b5424f827e06c4518824f15360d541308a78849f0d543808a78842f085c1e0413f82b205b413a824f027e06c416f81ef03aa100416a801d066a13ec21c8c7b18ce03e433483ca88731bec00e84fb18ca22242ec8bec85bf007419a8ce70eb61d743a7878503aa0b7c2f586fb187d0b7e6208c7b05720b7c34183cb8bb22fba127c13f049e06c2114c2291535093e54d81d504531bec54c413f84ea0cd40d8840105ce068420e832d0462168c2d9813f15062a640ae8a93020e1894246867f0a461d6c3ae847115221eb439484a30936131c23983cb0b0a0de41af839e827f0b9c0d8841d04522d340ae8b5d027e06145ad4229836209d4196801d080206240d88401115a085a0c4c2e708c21074118801d02b203043fb806903121764114418986222abc0c4875b049e1d3c15c8b9884eb06c413a83e393120f54173841d0e2a1d343ac8ac3017a27521eac009141109d613a81b0838b1c0463341b18372071454b81c5037210040d882e707aa11ac63543d5838a0d4c0dc81b108722c1409f818518c507160dc843907aa0f8c20981b10802071417c85f7027e06144ff44398362100421c43e3837206c420083e315e610e61bd836a87c706e40d884011506056417386df08d630e43818029187e23540b641b983720f8c0c543d5933a104c57941c59312104c54141b1890a06e40e284131412262438b83d5007206c20e2c1c5090a06e40f48c79160a2a5c18a82b90e9a1d6421c862503dd10e624281b918f22a5c18a81e905721d343ac81c5160a10049a18ac308722fac0808693047507161aa83d5090a06e40e2835507aa12140dc8478887312140dc843918f21bec63b448586a6062c20686fd188111e62098717141110e62098438816310b407c821f09a602c2082c6fd183103de07b8bf3020a2c4a237c18f0c22415a1d9c1e90072062c2d38992863f2acc644802916410a2e761828b1dad084e3ed85f684171fbc06041e7892a0b5c17a846b05c60ecc0f3835507020d3c0f7811f0966151492983050e5a0c7c2b5820b0426329c001879d232200b2235c30105e511a61cd858708cf16f41a7429b853607a2084c1070211118e1aa816308521bbc5ee44619f1a107404a44538dfa31ea225c2db05b227b2224c9910012289a21fc01d0c8110ee4d4800912f910e637e8a08886b07a401c86fd13250fe61fc8515183110ce19e847a83d707ac16440ed886203b2213c2ff11891096080823a88431c0c60b441f8d7a07a2109c213083e118c232904a883f20fc823441985ae0f861f084b305e5105e1bd801d02d910563c881e8882305ec294848a82170d4c37e810a88132ffc3858bd6880b2d1c03f8a7c813b1014363809c880b3d7c3628f4487ff029c0528b9887cf19844be43e3881a0d4a1eec2ad0f561ec43ac87570c610f561ea818b06a6103460243d587aa07a420289e287ab104c2038c14879f1c0431943c988620eba136c7f70851059e129826c81a7034c0b341d583aa059a114c22902cd088611081668783465c0b341eb83d6059a1ded33f02cd07960f2816685630ac40b3415d82ba059a1adc35b02cd0ee62348166875f4bd40b3407780ee059a0efc1df02cd0c1e183816680cb01940b340018002059a1d1c6dd02cd004e0098166800b00140b34387a332059a1c1c41102cd0e06404816680b7016c0b3425184a2059a11dc23b02cd0dd693c816685f30be40b3436b8866059a1b4c64b02cd0d9e237816686cb) (ReplayFast.packedGroup 6 0x9042818129039e176408d406f821600740d2835504460e54373825100de0c0423e85d926e501be0d2810b003a0b0c1aa818b04460e54373825100de004c2ec869a80df0b240f785a100dd088e085801d0eca004c0d2843f0c860b84111854d242a0adc3e7867b0db60a5c89f42b785be042c0d2843f05c2062c161835500260bfc16a81ef04a201ec15b845905d62bec053928f003d0bae085835506861ab435588f485c319f416fc10b06aa069421f85df05be0d0c0c5833509f61be44198761039a01ea16fc10b06aa004c0d28c5d15f60cd427d86f9017e20b40f7874f151a0b546968c488447042c1aa8013034a0a7c62e8afb066a13ec546822305aa07bc128810709d20e0a111c01318922bec27d833518ba069416f8a8d047603e411142df98ba2a346248afb03f23142161c10b0fbe0d54860410b81fa004c08541af879e06ba0d2c051021601440d283530dfa0b0a0d2c1a5066a062c0288353080231040538dd50ebe1d041b641a580a20692161c35515f90af61a987030dfa3172158c6fd035d0aa634d80b31d250a96152860b0c3a43ca152d0eb0c0e43b2147ca99055631ea139c40d267508be135822e84cb193c53e422f88260204972817084531a4436a41e18672078412441df8a3607cc1e98f58831308bc0ef414f8cfe0622096c14f0259089642991da841b005c37e8414837720e42f085e314b506263438be0827f19e45f3407b80a201ec09f82f903121bec54d418980f6014409f82d505f20a9403d8051027e0be4350849307f20144112813f05aa0be40dd413f80a208341b5837b05ce089403d816d027e12342498188827f0144106836b06f605b4112813f05ce09cc1328988841b089403d81ef041a123417f836506f61bec1398a9a841b07bc147835504190896112805100f60b5c17e836f08d60dec1148f8d03de0a3e14782a58df6319a147c6fb0a462c22114c07b0d424ccc1fc4225844a01ec350816d049e08a4249848d03120b9c17f8c67152210e404b4189803a014423581ef0b3a17dc5498c5f160210742d984c716ba22b40c4424f80a20b5c17e82b108d612cc18292f924d24a0a114c051044a094411482ff05aa115c1d7824f04e705b403d813f0df609cc5848265133909ce09f83e304ca0b7c0f7426580a2107423082311ea9093e03d86a100a228c4549813f020e19fc8299141260a22fc80d422980a2089403d86a1049e28c454882290a460be4549424f80a208940b6813f03760b9c20e84611eaa08c41f181f2837701ec028813f0df60f5463381bb01f20b0a112c05100f61a841bd835506d60fe2106c6a107f101ee0098a99049e09945038225041a1d6c07a874f0572061461f8c7b19be01ec1b0420d849e083460b82250eb61d3c15c82ab187e3e3463d422580a2099416a8c6d044a18945834265841a305c00e822518ca093c86b874d0eb21764583934317d9093e1068c17062a0c4463d8b6305ce1072112c20d06aa305a106c70118f60c845b18329140e099454c818518ca0b6439141f586f60e020eac355023d071e77082e11d9507165d2808114cd06ee6208081153506be10681af0d7a01fc54741af841a1af45ac41ad9ebe1aac7b24019803210a20c8c1c7051905be0b98aec82cb0fc47d4414d87da0fcc7d54141995a211458a411580d6073a05ec6e70b410166533871314ad004e5e18115002602f402c816c822b163c0288013017a05b41bd82fd06ea094496185190321039e7bb8fb1026a3f1205fc33503ea189202cc05104a2163c1bd833f25860bcc02c8fcb0c7e1a4492a91ce80b30c340a240138b1e068402880e7017e01640ea81410b4605bc31d85df029a068415e824b05aa068400989ef14260c9408a40138496004c0c5830104a20c5466f85af0e9a1d3c41487b30f2605644f189ad065e13dc1d582710df20fd44df867d084a08920acc325068d0506073805900a20b540ea81a1029a0af40a080f9049d0506028805908d6131405f81a101ce004c0c582d503aa05340a887510e8e1d340a1858f02b227bc5098a0905a213dc1d5878d067611041af814100d20ea20acc05100b211ac26280bf0342039c009818b05aa07540a681510e9a050c32e870113ca278c27b83ab0f1a110c19d414d838a261205fc0e700a206840a6816506f60d541ba80bf132627bc4ef8a1306520b44391824b091d02fe0a6816501ce1c041bd82fd031601441ba835502b227444c289e5062a435c3a6875710521ecc4138273035a177c2f480bf04e226fa0d6c4f707560cbc02882f3098a094437c83f50cfa0efc5fd879682ab0bfc680414d81ce06840aa814d02cb07540b6414d851e0d540a6820c82ab004c17e842306f605b400e8596829b1c0413a40e78b1e01440dd805901ce0ea40a680ba81cf0164009815500a20c040dd847f0b0602540f2838505aa163c0d08165035a092c00e926b01ce3c5c7af81291e0d06b6028830702a905960dd805100b207940098155060211fc2c1838504761a3c0d08307012a0b54125801d07d24d2493580e702ca06b2073c36301cd06b677d8f2902523c2a0b2c095038606b40738efd1e6e04a478640e78c661af419481ae80b3055402c80e70b76165c20b82fc8193032406b807081cf01440aa80590b7606840ea80e702de02fc4568529242a1c9c326816481cf)) (q (ReplayFast.packedGroup 6 0x12343b98120806f00dc98c808e80bf0c8c0ad404d87ee0802025c3fd172900be0128f831f5a049c7ba4025897604d40978f6a803f05cc58f870702dd002e408802b03dd000e046802505ae013417a8355000601ec00985851f1a0074235835103de1a5c060801f0bb2047a001c0470006009417a804d05320e0425b802f1152161c00581ef00be075434f80bb0f060584368809302120a54205804b04c5017e19b8573062e0a0c63092fb04f100be0128003009a0bd4023802f092a047a017c3a10a92164445f8b1b11f20b340ba802f00d6071c305805e80e31bf4633406d81e207a2026c003004a0bd41d3402f83d217dc08786050c16419200ac06b03d1000e0fa8047002a013437385a100064a14009807b05ea0094017909d003d01364088f8d03dd007e02b801f051a0fbc045848d226500be00a802f01f605b2017c2f50736013200ac04700060bd4012806d073e18fc1b7837100e21b9c942928b0b4205b4061801504f200bc42a817b019215ea00ac2a504d6095c24e85f7138a122400a409f862a30ca038c047004a0bd4036839f06de18fc00186e7250a4a2c0f484150b4202c4061802f013e0314171825503de2ecc5d58071091216c2017c63f073e09e408d82e30dae07bc1dd802e8163011c37385a100061054036802505ea18fc9459285073e0dbc1af80b1018a09ec13c82e303de007c064c37f0d3502c60f4890304aa2eec5d980c9091a02c453140c59f463dec7d080f708ca0dfc408409f9a9203a4488408b8cfe0a32036c39b05ea0b5c1f08b8707360bd423481e702d9013600985850b160602023c3010701000e17a82d708d607d48bb800305ea01341cd8047083217d41a740478736000c137811b008d013600186e70b420bd401282d7073e18fc1b7928b009a01b41378d490bca00bc2fb81ef0b3a0c6c2e58731011615bc16686d5013e103430e813f18da418481f86b520b5027e0598c6b01ee2c4c0538f868117197c6c6406d804a000c37385a105ea0e7c31f928b06e2204401780c51b36042a026c271003a35240178810808f2e1c18240038006022c01a8025009a0bd4945806d0fbe0dc412180550a520434408809f0196011a086c2d708d5027e1218811013e032e2199322813f0ad40da4003811600d4012804d05ea0ce404f928b00da1f7c1b88351068a01540c6847b0902000c0df81b510ae17da04fc339011600d4012804d05ea0b5c373928b00da1f7c1b7837106a20d1402a818d0dd6244423d8481008e17dc2ce80cb07b61cc43e6408b804a0bd41cf804d85ea0e6c045804d013e090c29b856d067a091204fc7390831022e2a2834e809b14a4086404b83820aba017c6e5005e070c0db9071013e41b2017c02f054606a486a8465219900be85490a308ca407a012c04b005e01340458025071e0e040329072811b07d40b6408b8ad60e34182830b075a22a4929404d805e0bd4026838d08310136017804b06e2022c2bc804c81170b5c0bd83ad0ca50136025838f004a41ca025c02f02360c12017c805005e012c046808b05ea013413b83a906e20f6c294863a828b004c214404d805e012c046808b05ea0ea41b883db0c7a14a467c8166805f0234012808b009600bc13e804c805f0bd41c7802f0289012e402808d031e022c01282f505ae0d541d4804b070211ac1ed92f911ce0194196930303560784106418f85ea10fc00e857106a217ea046c08b05ea0b5c1ca838d0119060616b817b0aa21642046c46b0fad022e17a808b011a15ac233408d900a022c17a83a881170e3c012838d05ae0bd4046808b06e20f440c0925520e506061808c75070a1c9c48c4025804a0bd416b856b071a152c0bd83ad22be1cdc1c3411b89660e02012c3d905ea0ea4012837106e616546cd8087021744dc1c040fb80a210fa026c0fb1d3e01340e081c31d7103ee07d8e99009a072c84740fb81f63b1c0df8eb281f706f4172406780d6101c761405f81ee0aa2029c3ff04c10016033811506a6069402f8095000a0ac4029860b0c2e3d9a029cf5b0c023d62002c05f000a045402982790236042c0c58095034a0d54033824b06a608dc03581b103be03ec80c8e9b0302442c0d490d2830304b419a827281f73b6c72b807f00e9017e002810b00a609bc275810b06aa042c029826f022a0d4c0d2805e80cf00140858053022a0d4c0d2851b0bfa09bc1aa805f8362082c21b820d1f7d0016029811506a6042c0d2822306aa019c02f80fb0c2e452488c8135025e001480640fba21244e409a812f20060016002818e80cf0694111811506a6184430e8067221644ec09a812f200a00142374067822a042c029835500bf146c137805e80a7062c07d811506a6042c0d28211072a0d540c086e7103a09ac0489373039e07941f4806700a61fbc1068f7a8447045415e42118216060418c80fb06aa017c19c822680bf04541a981a50182030c106843700bd060604a81150a360d4c0d2811b04ce0ac40c041cf8632084208dc11506a61bf45ac40fb831604541a981a501f601ac08d8eb50c16185c75e85fd1d75046e31186190c1a3b6c2fe8edc81f704541a981a504d601ac07d411582160d540c5810b022a0764060411580de042c0d2811b03de00743fb8013078612340ee85d902820452067c0cf0a05046e00e87f705aa1a940078c850786) (ReplayFast.packedGroup 6 0x207c0134019823e1a6c81a805100324184010861f03d1008608f869b206a0bd400c906100a201ac82e861f06a61b0c0748b1f192202fc31b828880330e74749905d026e411200bc007036100260a787b8800f00240ec8006801301440b6837b06d6001c009816d06820dec1b280190292008400486ef05b610a416c806b186a29fc5a48c1f062608ac86b80f901361d441be8aab0e8e0404201813a8013004c00b8009002e01a40b6837b06ca001c1a081490032014436c82e702ba085c1e093330b6614942f788ad005a02dc83983b1010e10f4261402d80a2495411a805c802f001c00c816d02920d04010801300a2005c0168033115a085c214402d802610a499980950316394c13a87070441005e003801900f6014401680331d86005c3158ecb07e239ac11a9073117a0ea200bc033000e0064009807b00a218ec1e08239046e005c5ee803120e500ce003801902da05241a08021002601ec0288b87007618ec1e0823925a60df49478033006a17941858016807705b41bd83650dce1cc4003801902920d04010801300a23de414e808d06d648ba016c16d001a001c00c81490682008402886410c863acc7bc8b870c0608f40fb402180a209c46ba88ad0dd2171200cc019011a014401087f902da058c0ae8395002601ec00b8174804300641ca800700a205b41a0837d0cda2aac0468021012a09c419840218032001c0b68013072a01441a0837d0cda2aac1bd836b08c500660b6801906f6004c03d805102c60794408802106d602342148017001a1332010c37b00a20dac00980070032058c138805100f610a40f28811011a005c04a81af0c590066003834106fa014400c92b10736106401d800706820df4947802100aa0fa494892b106f601441b5801300f601bc2148017001a217c8708e9b1fe23cec2238083005900ee00c839b00a2001c1a0837d256210641bd836b002618d4317804506ca2aac40880b100a2006c037401986f601441b5800706820df4009807b074200ec00c8271046e0174046836505b602542c484e5002e3c0a00cc37b00a20dac003834106fa0dd42c480130032097a01dc05106f60dac0038341002600ec317823f011a076c04a826c807701441d0837b06d6001c1a0837d002601ec05b853d008a1754046803b007e005c08a84290d7a3c0a022c0510dde0172018cd9b0a3a000a004c06b0851001e004837b00a20dac02586a106ea001c90d851905fa01ec022805f250a17cc2c28aab10e60a7a003c00900b6012c350837b00a20dac214803105fa045403d801700be20749428045067e2aac1be8811251e1234003806721d1011603d805f250a00241bd82fd103a016c028836b00961a8400b84290062045416d8045107602a4040805880cf014419f8aab06fa20442ea848d1f9600d431a801a80bf016c004837b00a20dac02586a105fa10a408a82db00cd012e025805b00be0c840a2405f80b6094c025805b00120dec009836513da2644508832908961c8a025c04b00120dec028836a809700241bd82fd0026002402d803106f601ac025805f103a0d9435280851ced017e025800900b6045402f806b00620dec72883650dce1cc477f8085810a022c07c8701183d022e3808a7e810b2ad407c8c8a8097002402d811500be0dec028827700960d9404286e70e62022c06b8649063a1da40fd82c711d21bba06bc11500b6014418e8d7f228e3f7437782c68117016c13b85c3040a0ed414e4085822a016c02f805100d6012c72b801700f5012e02d827700d62074007820703fa0214025819d26a64dea042c00906f6014447484ad05e5017e040876b115d016e1aa800880a70bfc218873e801300240b6404580a21bbc7d54017832603f2004c053008e005c004805302ba004c03d81910df604f42f48045151a061c51d404589ee0c541ac8004802f0024029815d0026014416a80c100f6005c023805b008a124c5918ab518ba01ac31b4045976e2a8410e8c4a8013014c0ae801300a20b5403d80470876112402f804503162abc004875b0ec2273c509874f0f8620cc26585e9092603e4227821e80bf005c00483e680a70074060807b00a2035c173832103423e34230808500a60884146813d04aa3bb2029c0c10fee01a416d80530cd6123402f81f31de5014e060821300a61234203885e810b035c19685b305ce118418d8f8d03420c8400e80c100f601442fb80db03160434246811b07ce022c0428f551eca0fbc0be85751ea5046e7d18ef3049a213a086c3210342036c17384611f1a00740608221051a27341268eec81af035c00e80130219035e00980c101ae064402d40d781ae07bc03d848d051a046c09e81211476087457d412182b61d7c3958120827b01ac1694121a2de001208dc36f049d035e03d81ef003a03040c8805b091a12245878bb526b61a1c08d405b803a01ec0288fa307863eec06b84071de600145c3824f0736016a08dc5d917e104360f780c10bb21a6c08f81f10c0a0acc7c382db051902ae75680ab1cba055c769410b8d4e1c2c132404f809e1c2c07dc6fd184103c617d885c81db03d41d140eb89ea041c24680f909a61d2c16e804d027a1aa407540e998ee123463540cb9cd639bc09a8e60819303b41ad405d80f6017487e814d2219017602e81652205027e187809e818b01ec60a40b18912))) (q (q (ReplayFast.packedGroup 6 0x49ac00984350b0e006c0d186a5019200f4860806b00120d541c080130b8208343f78021102a392c0978e58801700241c084cf0002024c9358005002610d41aa86a5003607bc08480351c963a34010808109121fbc52e8a9f04ba002a01ac0090702133c009802780d610d200dc00900361a4c36a8027023216342c3872700720bcc25780348073006c34986d50b1a161c393802702320e4416484bd006b0c5c2ec822510b1009e24083910475006e19b835500360b2c0018035000e009a01ac3550036025400787ef0245009e0048355003600d404887ef049600b400580bb26ca00941b58369073a08a2012c1ef000a009c21a8107010200940528a630dfa0712012c0251f05002e267800b03de0014013810709ea10d4040806b1d1a122401c8a63036214e201cc41310921bf42824027800a009c21d402d80720114016800b102a04bc0958e58808b04a40938f4480733c547888137026a392c016800b80164b6a01ac355003600d407a84cf03de146c01081c9076601d41e986250eb61d3c0b88004806b0d5400d84cf004500b67808ef9025e3c12011c1ef0a36008440d83d3020e3c5477c81351e21008600282b1083d006e00483370366008440180130702077400d80bd005a008c3f7818d006a092c1a58039008a0cb42eb859b0c520922022c51b000a00ec0f483b305623cb201dc51b0d7a206c1e985bf025900e60cb8199045a0474393814b058100d6004802300360bc41c081dd0026200c19b87fd197603c403c817f0112130c0cb87868047004c01080bd0186008a00dc0bd00120dac1ba8381002606cc0cf801b00c60a848d3401b80120dac0ee81b3005a0ddc002801b01e604dc055402d866e163436b86d50aa60afc016402383660cdc18b85d905062a5407280230b46155c00484bd095e052c26087e10a421602011c0090ed203941418317152a0ba414285d9066e0e041bb8023005b069c1d240238b0e3c7c0438023115500860d980d30131002e0048375073a05da004c0090602008400581ef042a133c01a866705da406c96a8ae10aea0dfc01683a68013001c180802103de00246358703099e31b2004c301004207bc26780070602129c010859d0b4617dc0f7821506f6006405981d1107a0f7419a800900660b8c3404021800e08541bd80210076011401c809703da0a6a01cc03b004208541bd804512fa00e40f4899d0bc2012c2af8999066e0b2c0014045808a00ee01081e906020dec01d8703134e02fc33e8035021d012e01081e906020dec08f804b00761c0c4d38059017d012e10a830106f6200c176802103d212c4022899d12fa178401c80012116025c24480f920023dd480483ef08ee3ffa022c02103d2133c37e86a1042a00844c980390096016c036403b804207a4381848280430bb4010402781020172010c03b008a0084180821506f6034c339811f004d00ee010837b099e017c01d8057099e1a84032804b00a90196267807080bf0084022837b00be041c053806500ce05d48bb8f8080cf0c0410a837b1006000446c406586020dec153405f842a133c1bd80970912017407c900100024b6c0ba405d94721bf451e4045804206c4022840d00ba073419a875d0e52017c02d8a9f058a0a1c33e803514e1017e01081b109620a0402282150042103402e81cd0eb61d3c19a80a70602041c350837b09ce133c18f81f92642361c07a81830fde03040618bb30bd2039a02ec1b10d420dec51c805b012e0174267831e80bb134c07c8489085a050c2738315055601343a686510f92111436883eb08d9016e2588280808b06c4010803b06f6011426780578dfa2c22022c4e7020e18943ae8729008a015c54882870fe629ac02cc67d0069015e10a81ed00ab1bf454d404589621bf414086a10052133c633403b8d420dec5828a97020e00ec0258c6280770dec5828335042a139c25384b103da31e40af932080430dec010803b008a31dc582852318c61bec0c28c78808b06c4381837b160e2a64312875b0e9e0114632804b83f200a2022c4b1211603d40c2828e8077008401d870315320dec01d8703160e1bf463d803f80520614632403b860203a40258c7680430c0401d803f0cfa1a6c0568021008a1234025c2db220d011610a837b09ce2c7c0538335017e018430a87ef16fd00861bd84b3096206c40228b1f156207340838335017e0b143ad875d07da321c3a7872921160ee401085c6808b085419b8301096e12d42468283057617640c485b100ca069c9c5403f80760854180837b007e0c0401a80b280770c041bd840d0bc200ec0e680a7017e1d7c33e872b06560de402b88030b7100ee180837b007602b489e848910b6061404b403b860208541bd803b007f00d400c403b86f619fc3438ae5006b085419b830106f612dc1ab880105060c5c0d987350aae0d32019c2671125007e003801e8063001c369402d86020dec05e402786661b5c1cd81748043126423a401d82d2113200cc01902821c0c00380f68033006408f869b208a0b6c00e802705ea008482c401da08a0b6c1a4801d04de09fc03090648043047c00c869b208a0b6c00e8021192215f45ff4027812a139478e40218c2e182c30e802720ca1c7c83040198d36047c00c9059206a008406c80d080431a6c08f8019206a416400381e90c42183c30d906120ca) (ReplayFast.packedGroup 6 0x18c062821900b20514075875b01431d3c06d80f680b30004031800509aa0eac27b80c901ee01540a1809f016202e4014874d0ea616942d688290f661e343a087af085604c4961835f01420cbc08d85e7084e013c21783c700b2005405940b1800234b415580ed009d01a600f8001020900ce3808024803f007c0f7803300d2008c0618071062a0d5409f833501e6011c002406980d201be1aa813e80d301bc03586fd066a056c63d40338062007e0198811030a010c056801f008e02c401085a30096021c032830f0051012e01085a30086043c034802902660c3c3d8816b0eae087a021c043009502c600b812709ca02d410f87530e9e1d043c980b10136035c55580bf02b9035e60b8087181a044c5a440bf861e056205acc65012231240898b6c815b058453f401f803e022c02380870046042c3ad874f00ca038c038401f808e005c00f8043066a029c06b875f0e820452034c70b181901865838afb158e044c51d40438e161082019c355065a168c0198023017e01c4045814d008e0192019c35500860b8c0238c6d154e2c545ba83350065010e196802b0a9a168c1aa831b0db20b9c0a380e700c20ce43f7809509ca010431480ad0a5616640f1810d0086430400880b5010a0a44218829303a61f7c092404383c614ac19c824900860b3c03486071ec6342c7a580b5025e03bc78d40699ebe340c7a380b5025e03bc78b406186aa0a34060806100ce01a404a84e51ded039e6368aa7162a0534628406980ce01841aa828d01823f1403481371f6101a61aa80c1051a019c0308d31065a00ac18d86d905a601a47d3834903fe0c2414880e6821f1c2c08741618e1601c20afc0890dfa2e5a051c70b0e02028a090c701024103ee07c80fb013100a606a906b0265004e009802881d3164c0144033806600a2004c00906e9014e0048052800f001c074415d800e10220adc2730051013e003804e813f001c04f4157800e0a220a9c007041900560038014829f001c2028028829b0f74014414b800e06e20a3c00906d50516003819a82831fec014413f800e096a09ec231005101460038050827718dc0144055800e01540144077801201da006c00d0051033e0678028818f031c01441358d7a00a2099c2ad005104c61e28028825b001c1e94129800e103a030c00700c1049e01480070d9d04860038152823f1c34014411d800e13ba08dc00907e904664b58028822f14fc014411586da00a2087c8af00510436004864482174c240144109911e00a2083c84d0051040e43d802881fb001c20a40f7800e042a079d0af005103c63b6802881d707340144041800e0102071d30f0051038690b802881bf0fec01440dda2de00a206dc5eb005103660b8802881af375401440d5857200a2069cca30051034600492c0819b0384014407f80fe00a2053c0a70051032e13480288103020401440c9800e2432061c007193902fe0038c90816f038c01440b381ba00a2058c0df005102b600385d68157001c28d406b80d600a2054c0cd0051029606a80288147001c60040a1800e2f5204cc007183902460038c86811b001c589408b800e2c7a044c0071725021e0038c30810b00242614083800e2d1a03ec00714f901ee0038a6280f3001c5594075800e28e2038c007156101be135802880db1034014406984ba00a2033c00701850196003835280c7001c619405b80120bca02cc029014205e40a380290142028c10d819500fa0f12014c00700521e7c26787ca8053001c0f4800106aa0194033870300b2269c01480630bed00a6000802900b5018e00089a700ba062c17c8401140e083c3f7806280cf001c0f480010e062642032c0070d11018e003805d031607a44c8811301b5017e08c930080bb00241c0405b830a284202cc00703d21bf43818a2680af0024445405583ae042a028c2e7022d012e03d891e805303ac014401980020062022c007094900f617f81028077000434d403985ce196201ac07b18c500be03d8b60805b01ec5d5402780f62a5a012c07b18f1008e03d8c7680430b9c2ac401b800e3f7a009c06b045d002e7398fc502663dda000c00907020024005837500a2004c00d802103aa030c1aa80c103da238400083c90732184c0028435041a06ec0658081006a0962010c00900160dd401083bd072205da010c00b03da07bc004800b06ea014400980c307020d5406081ed0036001421a820d02123e1401784ef037603d40ad924b02e1004e3f7800b03da004c004838106ea014404a80210059004e005801b03aa00041d1400b8012002c36b83810036004c0498455052a49ac1d2845f20e5004e004800b0daa1b5c1c0801b002602ec1aa85dd262a0092009c023099e004c00d835526c24d94106802e804700241c087ef012a0ce4267801306aa15cc12580230009009612380ba804700ec21a400b899e0024005801b004600941aa87e30702004c21a8027041a01ac065403582623b92013c0090702002c00d8023000a004c21a81d5004e0e448bf83550fc623842c3858d06721fbc1818bfd049600ea013c0090702004c005801b004600940d8836b004e0a2a012c35526c1008e004800b0702004c1aa80bb073a0e5440e836b03ca00b401187ef26ca0092005c0090702004c000809324d606c4005839102e9002e004800106aa002c1c084cf0126)) (q (ReplayFast.packedGroup 6 0x23843f1801a8013000c0008009000e0d540068013001e075416a809705b6124c7629107014a3d12007c01d002602ea004c003000e0d540078009012d003e0008003000e0d5400e8021001e481c04a800d11c2004c24980190412008c3de87bf01f2185c03a402185ae016a00ac00d002a001a00cc0010006001c1aa801d0026033c07c870300e9005e0008003000e0d5416d801705ea02540f98f44802f000c000801d091a008417a83c9012a07cc1cb809c801b00140018007001a0614037400d800e0d540018001000e0cdc00e8013012e124c006801701ca489c00c820325f1008e000801d05b63fe200bc5d9000d003600385d90002000c002800d012e124c09f8007003a106c07285550ed20a0c18b8013065a199c10280171ba20aec070851300e6023a00bc005066e497c00b82928043000c00087030119007e16d80c6802b0d5400a401d803a001c1aa80230126487400f8025006d007e002801d003e0bd4003831706aa008c049921d002600541bf88010bb2048c9c78233046a034a00fc00706aa00740118093243a0094002801d00461a9400383550126487400f80210055008e0008003000e0d540c2805d03de123401380290fde04b405580228053000400980c10031009e003800f012a0774012c7ef02460052010c051002a406c400401f8006004c0f9812d01563c6472e812b1e91007600e8185003d00760018001008e1a940038355012e124c00e90c1003500760018001000e0d5404b8493008e1a9407f91d500370004009801985b60382009c0050006004c003801900421b9c0298731000a0084029801d000e006c8ce855501ca2da2011c1f31ec1006e00080030026008402980970926007400d8007062e00e4023881d00060004003809d03e61fbc08e82db22290086003801d0076191c0098021017a0dfa010c00515c100760038013003a00541ab80130179007600e835d07260b5200ec013003a007c17c8393015d007e0018005002604fa00ec00700be0d5c0888007062e0fa43988734803300ac09f40158032000c00080050cfe20f2009c355000d003616d8000800f000400680070e0601f2003c0010e06001c009801d009e0054000401d8026027c00387450e9e435c0274013800e004c0068099003a1d143a780e905c6019200ec001001a001c04c801581f2124c078401380020b9c00382db001a02640a7808309a6124c07c821f06221d4417787c502020074215842d10220d6c023846b0722025404e4007800a0614018400380d6004c00180070276007a006c7070001000e009800300ca001c0a592fd014e13e4035810700f6040c3f781348007000497e80130df601e401586670005001e00380010e06009a003c007002a0002003c05d00024bf4006802105b600ac332832d0db20bfc04a813d00820124003843119de0212003c001000a010434b8007008a06b2003c00500021c0c003402180020034011802100fe1c0c01740218002087c2498020804700043818034804300043a8874701f203c200bc01111c50036193800c802b1c0c00086fb004900360068017002603143f7802d09f6041a009c7030001003600086fb00021c0c1718024800b1a84000c0130002003400286df06aa0054583803f153100560068005065a168c1aa8001002a28ec01082e30fde2bec56b84d70102047a010c001001a0d5400a808b00ba018200ac013014e04643af8741002a0034002832d0b460004038814d003f01740324005800a0034000806e800b000400284530045001600984f502321d7c39580a7003e037c002401f8002055c00f83150bc2030a00fc00102ae004c08c875b0e9e0354002c05d000900560368114801b00040188001028e005400f81850e1600341888b4905c6012a006c01f00020034021401f800202b2006c00d05ea035a006c00105c600840068c0c802b000400a818501210056000808700e20c3c0098169009900362d180288003133c006805d000a000400a83ab002613c407b81430102135c071874d0ea6116c3c687af009e10ac098835f0079003600080f700ba00140008015002e020400f8cdf0e9a1d4c3ac874101d60514006806b016d007e0008033009e01740028015002613c400b80630bc2042408981451696052400f874d10521ecc64080dd17b214cc0af401f89ae036407a867302aa1174215835f003d00ce02e800509ae050c0098001002a03a422d874c803f0eac04081430fb1005600a870b0065005660c86fd0189004e00f84cf003e0004408801500ae01a4036805901ee017400280550756004c21888b9013600a409983150f562f642f08088813710c400284d7075601b400086010b4e2f64044874d01da0542044c00110521ecc08d4013800203dc00280fb0025016602e8001028a042400240578e16005602e801f0002204402c8033002e00140448057002a03dc006814080af026c05381451556015c07b80a30202020426b80e305a21d4c3a8874f0f5e1d1c3c98131017e0d7c054813901ea03e41e4804e802b016400f8001028a005c557875f0e82032c00a408980b2007c000808901ed005600a80cc8113007c00088110242001400b80e302821d3c04d81530f262aac05f80a280b3007c00080c500c613dc02e800500b20224094811701421ed202cc05d000a005c00f80011022) (q (ReplayFast.packedGroup 2 0x4754860836700220f7c03b4001801e007400a83c90012004c0008397003100060078015086200741e4800905e2000400180d1071607aa001c007001e00241e680168003000c000800706aa00740098067023a002c38180fc8033007c000400f8006001c1aa80970002124c0038355001a007400980bb00ba) (ReplayFast.packedGroup 1 0x3801d001a0d54004800f002a0f24001800107ae0e2c47083bc8007001400a800f000e0d5400687e30182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31458 : (runProg 6 (evenMask 217) (s31458,get4 s31458 0) p31458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h90 h92 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31458 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z7265 u108 108),(R u1 Z8 1)⟩,⟨Z1132,(R (R Z4877 u72 72) u103 103),Z1132,Z1132⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨(R u64 Z2842 64),(R Z6576 u108 108),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z262,(R (R Z4159 u78 78) u103 103),Z7506,Z262⟩,⟨(R u29 Z1266 29),(R Z5146 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2239 u108 108),Z5843,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3006 63),Z6760,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z512,Z4519,(R Z7699 u92 92),Z512⟩,⟨(R u93 Z1495 93),(R Z5286 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z6076 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z6906 u92 92),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4754 u72 72) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),Z5504,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2649 u36 36),Z6382,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3543,Z7060,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7315,Z35⟩,⟨Z1167,(R Z4896 u72 72),Z1167,Z1167⟩,⟨(R u100 Z2067 100),Z5736,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2859,(R Z6634 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z304,Z4196,(R Z7532 u108 108),Z304⟩,⟨Z1360,(R Z5176 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3052,Z6802,Z3052,Z3052⟩⟩,⟨⟨(R Z562 u76 76),(R Z4590 u103 103),Z7739,(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z5308,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z6947,Z3320,Z3320⟩⟩,⟨⟨(R Z985 u84 84),(R Z4778 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5555,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2731,Z6432,Z2731,Z2731⟩,⟨Z3644,Z7109,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3994 u72 72),(R Z7348 u92 92),(R u65 Z71 65)⟩,⟨Z1196,(R Z5090 u78 78),Z1196,Z1196⟩,⟨Z2138,(R Z5794 u103 103),Z2138,Z2138⟩,⟨(R Z2891 u128 128),Z6692,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4326,(R Z7578 u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨Z1403,Z5216,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z5998,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3068,(R Z6830 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4639 u103 103),(R Z7801 u108 108),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z6192 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3395,(R Z6982 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4817 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨Z2772,Z6478,Z2772,Z2772⟩,⟨Z3707,Z7150,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4039 u72 72),Z7386,(R u65 Z128 65)⟩,⟨(R u20 Z1213 20),(R Z5110 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2189,(R Z5818 u103 103),Z2189,Z2189⟩,⟨Z2975,Z6731,Z2975,Z2975⟩⟩,⟨⟨(R Z378 u16 16),Z4374,Z7644,(R Z378 u16 16)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z6036,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),(R Z6865 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z750,Z4686,Z750,Z750⟩,⟨Z1729,(R Z5484 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R Z6268 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3465,(R Z7017 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4850 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5677,Z1972,Z1972⟩,⟨(R u63 Z2795 63),(R Z6524 u92 92),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3741,Z7207,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7274 u108 108),(R u65 Z21 65)⟩,⟨Z1137,(R (R Z4881 u72 72) u103 103),Z1137,Z1137⟩,⟨Z2038,Z5719,Z2038,Z2038⟩,⟨Z2846,Z6588,Z2846,Z2846⟩⟩,⟨⟨Z270,(R Z4171 u78 78),(R Z7513 u92 92),Z270⟩,⟨(R u93 Z1292 93),(R Z5160 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2246 12),Z5848,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3023,Z6770,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z522 12),Z4534,(R Z7706 u92 92),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),(R Z5290 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2470 80),Z6084,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6912,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u90 Z927 90),(R (R (R Z4760 u72 72) u78 78) u103 103),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1817 u103 103),Z5533,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3591,Z7082,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7326,(R u1 Z42 1)⟩,⟨Z1172,(R Z5058 u78 78),Z1172,Z1172⟩,⟨(R (R Z2080 u72 72) u103 103),Z5741,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2869,(R Z6644 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z310,Z4219,(R Z7546 u108 108),Z310⟩,⟨Z1370,(R Z5181 u78 78),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z5964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z6810,Z3056,Z3056⟩⟩,⟨⟨(R u12 Z569 12),Z4599,Z7761,(R u12 Z569 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5423 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6144 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R Z6952 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z991 20),(R Z4782 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5561 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2749,Z6444,Z2749,Z2749⟩,⟨Z3651,(R Z7119 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4015 u72 72),(R Z7355 u108 108),(R u1 Z99 1)⟩,⟨Z1200,(R Z5095 u78 78),Z1200,Z1200⟩,⟨Z2157,Z5799,Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6714,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z356,(R Z4338 u103 103),(R Z7582 u92 92),Z356⟩,⟨(R Z1408 u92 92),Z5220,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3072,(R Z6834 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4651,(R Z7818 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1640 80),Z5461,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),Z6210,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3436,(R Z6987 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4821 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨Z2776,(R Z6494 u92 92),Z2776,Z2776⟩,⟨Z3716,Z7159,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4044 u72 72),(R Z7490 u92 92),Z141⟩,⟨(R u20 Z1218 20),(R Z5129 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2203,(R Z5823 u103 103),Z2203,Z2203⟩,⟨Z2983,Z6736,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R Z7660 u108 108),(R u65 Z434 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5260 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2383 45),Z6052,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3205 u128 128),Z6887,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z776,Z4702,Z776,Z776⟩,⟨(R Z1735 u36 36),Z5489,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),Z6276,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7029,Z3506,Z3506⟩⟩,⟨⟨Z1107,(R Z4854 u72 72),Z1107,Z1107⟩,⟨Z1976,(R Z5682 u103 103),Z1976,Z1976⟩,⟨(R u63 Z2807 63),Z6538,(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3760,Z7213,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z7307,(R u65 Z25 65)⟩,⟨Z1144,(R Z4886 u72 72),Z1144,Z1144⟩,⟨Z2045,(R Z5725 u103 103),Z2045,Z2045⟩,⟨(R u64 Z2851 64),Z6608,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4178 u78 78),(R Z7517 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u90 Z1343 90),(R (R Z5165 u78 78) u103 103),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u12 Z2255 12),Z5857,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3034,Z6775,Z3034,Z3034⟩⟩,⟨⟨Z554,Z4539,(R Z7710 u92 92),Z554⟩,⟨(R u29 Z1508 29),Z5296,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2491 49),Z6094,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3276 64),(R Z6921 u92 92),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4765 u72 72) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1850 100),Z5537,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2676 u84 84),Z6410,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3614,Z7086,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7335,(R u65 Z63 65)⟩,⟨Z1178,(R (R Z5065 u78 78) u103 103),Z1178,Z1178⟩,⟨(R u109 Z2110 109),Z5747,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2876,Z6658,Z2876,Z2876⟩⟩,⟨⟨Z323,Z4240,Z7553,Z323⟩,⟨Z1381,(R Z5187 u78 78),Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,Z6816,Z3060,Z3060⟩⟩,⟨⟨(R u12 Z579 12),Z4612,(R Z7778 u108 108),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6154,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z6956,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4805 u72 72) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1920 u103 103),Z5567,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6456,Z2757,Z2757⟩,⟨Z3679,(R Z7124 u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4023 u72 72),Z7364,(R u1 Z104 1)⟩,⟨Z1205,(R Z5099 u78 78),Z1205,Z1205⟩,⟨Z2161,Z5804,Z2161,Z2161⟩,⟨Z2946,Z6719,Z2946,Z2946⟩⟩,⟨⟨Z363,Z4347,Z7606,Z363⟩,⟨(R u12 Z1419 12),Z5229,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6840,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4660,(R Z7825 u108 108),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6220,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,Z7001,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1014 20),(R Z4838 u72 72),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨Z2780,(R (R Z6506 u92 92) u108 108),Z2780,Z2780⟩,⟨Z3724,Z7180,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4132 u78 78),(R Z7494 u108 108),(R u65 Z221 65)⟩,⟨Z1231,(R Z5134 u78 78),Z1231,Z1231⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨(R u90 Z2987 90),Z6742,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4416,(R Z7671 u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),(R Z6060 u92 92),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6893,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4714,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u100 Z1750 100),Z5494,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,(R Z7042 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z1116,(R (R Z4868 u72 72) u103 103),Z1116,Z1116⟩,⟨Z1987,Z5690,Z1987,Z1987⟩,⟨(R (R Z2834 u103 103) u127 127),Z6548,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3764,Z7230,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3855,Z7311,(R u65 Z29 65)⟩,⟨Z1148,(R Z4891 u72 72),Z1148,Z1148⟩,⟨(R Z2052 u36 36),(R Z5730 u103 103),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u64 Z2855 64),Z6620,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4183 u78 78),(R Z7524 u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z5169 u78 78) u103 103),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u45 Z2297 45),Z5864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u127 127),(R Z6795 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z558,Z4546,(R Z7718 u92 92),Z558⟩,⟨(R u93 Z1528 93),Z5303,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3281 64),Z6927,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z980,(R Z4772 u72 72),Z980,Z980⟩,⟨(R u100 Z1857 100),(R Z5551 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2713 113),(R Z6424 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,Z7095,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u72 72),(R Z7344 u92 92),(R u65 Z67 65)⟩,⟨Z1184,(R Z5069 u78 78),Z1184,Z1184⟩,⟨(R u109 Z2122 109),(R Z5790 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2885,Z6674,Z2885,Z2885⟩⟩,⟨⟨Z343,Z4247,Z7570,Z343⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨(R u109 Z2322 109),(R Z5988 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3064 64),Z6823,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4623 u103 103),(R Z7797 u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1581 93),Z5448,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3385,(R Z6971 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z999 20),(R Z4809 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨Z2768,(R Z6468 u108 108),Z2768,Z2768⟩,⟨Z3688,Z7143,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u72 72),Z7375,(R u65 Z118 65)⟩,⟨Z1209,(R Z5106 u78 78),Z1209,Z1209⟩,⟨(R Z2184 u108 108),Z5811,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2969 u26 26),(R Z6724 u108 108),(R Z2969 u26 26),(R Z2969 u26 26)⟩⟩,⟨⟨Z372,Z4360,(R Z7635 u92 92),Z372⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5233,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2339 45),Z6024,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6857,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,Z4668,Z7844,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6250 u92 92),Z2575,Z2575⟩,⟨Z3460,Z7011,Z3460,Z3460⟩⟩,⟨⟨Z1065,(R Z4844 u72 72),Z1065,Z1065⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨Z2784,(R Z6514 u92 92),Z2784,Z2784⟩,⟨Z3735,Z7203,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z244,(R Z4154 u78 78),(R Z7501 u92 92),Z244⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5140 u78 78) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2235,(R Z5833 u103 103),Z2235,Z2235⟩,⟨(R u90 Z2991 90),(R Z6753 u92 92),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u12 Z472 12),Z4498,(R Z7692 u92 92),(R u12 Z472 12)⟩,⟨(R u93 Z1491 93),Z5281,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z6070,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6901,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4723,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6360 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3536,Z7054,Z3536,Z3536⟩⟩,⟨⟨Z1121,(R Z4872 u72 72),Z1121,Z1121⟩,⟨Z2000,Z5698,Z2000,Z2000⟩,⟨(R (R Z2838 u103 103) u127 127),Z6556,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z3793,(R (R Z7241 u92 92) u108 108),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,Z7266,(R u1 Z18 1)⟩,⟨Z1133,(R (R Z4878 u72 72) u103 103),Z1133,Z1133⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨Z2843,Z6580,Z2843,Z2843⟩⟩,⟨⟨Z263,(R Z4163 u78 78),Z7508,Z263⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z5157 u78 78) u103 103),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R Z2240 u108 108),Z5844,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,Z6766,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z513 12),(R Z4522 u103 103),(R Z7701 u92 92),(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),(R Z5287 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6909,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z883,(R (R Z4756 u72 72) u78 78),Z883,Z883⟩,⟨(R u100 Z1799 100),Z5506,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2659,Z6386,Z2659,Z2659⟩,⟨Z3572,(R Z7061 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7318,(R u1 Z36 1)⟩,⟨Z1169,(R Z4898 u72 72),Z1169,Z1169⟩,⟨(R u100 Z2068 100),Z5738,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2860 64),(R Z6636 u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z307,Z4198,Z7533,Z307⟩,⟨Z1362,(R Z5178 u78 78),Z1362,Z1362⟩,⟨(R u45 Z2306 45),Z5958,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3053 64),Z6804,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4591 u103 103),(R Z7741 u108 108),(R Z563 u76 76)⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6132,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z6948 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z986 u84 84),(R Z4779 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1867 100),Z5556,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2734,Z6434,Z2734,Z2734⟩,⟨Z3645,(R Z7111 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4006 u72 72),(R Z7349 u92 92),Z88⟩,⟨Z1197,(R Z5091 u78 78),Z1197,Z1197⟩,⟨Z2144,Z5796,Z2144,Z2144⟩,⟨(R Z2892 u128 128),Z6696,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4334,(R Z7579 u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨Z1404,Z5217,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z6000,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3069 64),(R Z6831 u92 92),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4640 u103 103),Z7805,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,(R Z6984 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4818 u72 72) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1945,Z5578,Z1945,Z1945⟩,⟨Z2773,Z6480,Z2773,Z2773⟩,⟨Z3708,(R Z7152 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u72 72),Z7390,(R u65 Z129 65)⟩,⟨(R u20 Z1214 20),(R Z5111 u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2197,(R Z5819 u103 103),Z2197,Z2197⟩,⟨(R u90 Z2976 90),Z6732,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z379 u16 16),Z4388,Z7652,(R Z379 u16 16)⟩,⟨(R u29 Z1473 29),Z5254,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z6046,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u61 61),Z6876,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 Z755 80),Z4687,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1730,(R Z5485 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2589 49),Z6270,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,(R Z7018 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5678,Z1973,Z1973⟩,⟨(R u63 Z2796 63),(R Z6526 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3756,(R Z7208 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7276 u108 108),(R u65 Z22 65)⟩,⟨Z1140,(R Z4883 u72 72),Z1140,Z1140⟩,⟨Z2039,Z5721,Z2039,Z2039⟩,⟨(R u64 Z2848 64),Z6592,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z283,(R Z4174 u78 78),(R Z7514 u92 92),Z283⟩,⟨(R u93 Z1293 93),(R Z5161 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2249 12),Z5850,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3028,Z6771,Z3028,Z3028⟩⟩,⟨⟨Z531,Z4536,(R Z7707 u92 92),Z531⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u80 Z2476 80),Z6086,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6918,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z4762 u72 72) u78 78),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u100 Z1845 100),(R Z5534 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2666 100),(R Z6405 u92 92),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3594,Z7083,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7330,(R u1 Z44 1)⟩,⟨Z1173,(R Z5059 u78 78),Z1173,Z1173⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2870,(R Z6648 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z320,(R Z4223 u103 103),(R Z7547 u108 108),Z320⟩,⟨Z1374,(R Z5183 u78 78),Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z5966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3057 64),(R Z6811 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4607,(R Z7769 u108 108),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z5424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,Z6953,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z992 20),(R Z4799 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u45 Z1873 45),(R Z5562 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,(R Z6450 u92 92),Z2750,Z2750⟩,⟨Z3671,(R Z7120 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4016 u72 72),Z7360,(R u1 Z100 1)⟩,⟨Z1201,(R Z5096 u78 78),Z1201,Z1201⟩,⟨Z2158,Z5800,Z2158,Z2158⟩,⟨(R u113 Z2933 113),Z6715,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,(R Z4340 u103 103),(R Z7584 u92 92),Z357⟩,⟨(R Z1409 u92 92),Z5226,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3080,(R Z6835 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4652,(R Z7819 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1646 80),Z5462,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,(R Z6988 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4822 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1949,Z5584,Z1949,Z1949⟩,⟨Z2777,(R Z6496 u92 92),Z2777,Z2777⟩,⟨Z3718,Z7165,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4123 u78 78),Z7491,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1220 20),(R (R Z5130 u78 78) u103 103),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2209,(R Z5824 u103 103),Z2209,Z2209⟩,⟨Z2984,(R Z6737 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),Z4410,Z7661,(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z6054,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3206 u128 128),Z6888,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4704,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1736 u36 36),Z5490,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),Z6280,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3508,Z7037,Z3508,Z3508⟩⟩,⟨⟨Z1108,(R Z4855 u72 72),Z1108,Z1108⟩,⟨Z1978,(R Z5683 u103 103),Z1978,Z1978⟩,⟨Z2810,Z6540,Z2810,Z2810⟩,⟨Z3761,(R Z7216 u92 92),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,Z7308,(R u65 Z26 65)⟩,⟨Z1145,(R Z4887 u72 72),Z1145,Z1145⟩,⟨Z2046,(R Z5726 u103 103),Z2046,Z2046⟩,⟨Z2852,Z6610,Z2852,Z2852⟩⟩,⟨⟨(R Z296 u72 72),(R Z4179 u78 78),(R Z7518 u92 92),(R Z296 u72 72)⟩,⟨(R u90 Z1351 90),(R (R Z5166 u78 78) u103 103),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u12 Z2258 12),Z5858,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3035,Z6777,Z3035,Z3035⟩⟩,⟨⟨Z555,Z4540,(R (R Z7712 u92 92) u108 108),Z555⟩,⟨(R u29 Z1509 29),Z5299,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6096,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3277 64),Z6924,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z4766 u72 72) u78 78),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u100 Z1851 100),Z5538,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R Z7088 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7336 u108 108),(R u65 Z64 65)⟩,⟨Z1179,(R Z5066 u78 78),Z1179,Z1179⟩,⟨(R u109 Z2115 109),Z5748,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z6660,Z2878,Z2878⟩⟩,⟨⟨Z324,Z4242,Z7558,Z324⟩,⟨Z1382,(R Z5188 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z5982,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R Z6818 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u12 Z580 12),Z4614,(R Z7780 u108 108),(R u12 Z580 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5428,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),Z6156,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z6957,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z996 20),(R Z4806 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨Z2762,Z6460,Z2762,Z2762⟩,⟨Z3680,(R Z7126 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4027 u72 72),(R Z7370 u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z1206 20),(R Z5100 u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2162,Z5805,Z2162,Z2162⟩,⟨Z2947,(R Z6720 u92 92),Z2947,Z2947⟩⟩,⟨⟨Z365,Z4356,Z7607,Z365⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5230,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2336 45),Z6016,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6843,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4663,(R Z7830 u108 108),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R Z7002 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1015 20),(R Z4840 u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨Z2781,(R (R Z6508 u92 92) u108 108),Z2781,Z2781⟩,⟨Z3726,(R Z7181 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4143 u78 78),Z7495,(R u65 Z226 65)⟩,⟨Z1236,(R Z5135 u78 78),Z1236,Z1236⟩,⟨Z2214,(R Z5829 u103 103),Z2214,Z2214⟩,⟨(R u90 Z2988 90),Z6744,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z455,Z4487,Z7674,Z455⟩,⟨(R u93 Z1488 93),(R Z5277 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6062,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z6894 u108 108),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4715,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1751 100),Z5495,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,Z7045,Z3528,Z3528⟩⟩,⟨⟨Z1117,(R Z4869 u72 72),Z1117,Z1117⟩,⟨Z1996,Z5694,Z1996,Z1996⟩,⟨(R Z2835 u127 127),Z6550,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3765,(R Z7231 u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,Z7312,(R u65 Z30 65)⟩,⟨Z1154,(R Z4892 u72 72),Z1154,Z1154⟩,⟨(R Z2053 u36 36),Z5733,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2856,Z6624,Z2856,Z2856⟩⟩,⟨⟨Z300,(R Z4184 u78 78),Z7525,Z300⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z5170 u78 78) u103 103),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u45 Z2298 45),Z5866,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u127 127),Z6798,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),Z4547,(R Z7725 u92 92),(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),Z5304,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z6928,Z3317,Z3317⟩⟩,⟨⟨Z981,(R Z4775 u72 72),Z981,Z981⟩,⟨(R u100 Z1860 100),Z5552,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2714 113),Z6426,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,(R Z7096 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u72 72),(R Z7345 u92 92),(R u65 Z68 65)⟩,⟨Z1186,(R Z5070 u78 78),Z1186,Z1186⟩,⟨(R u109 Z2128 109),(R Z5791 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2887 u128 128),Z6676,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4314,(R Z7571 u108 108),(R Z347 u72 72)⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z5990,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3065 64),Z6824,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4627 u103 103),(R Z7798 u108 108),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1582 93),Z5449,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6186,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4810 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1936,Z5573,Z1936,Z1936⟩,⟨Z2769,Z6472,Z2769,Z2769⟩,⟨Z3689,(R Z7145 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u72 72),(R Z7377 u108 108),(R u65 Z125 65)⟩,⟨Z1210,(R (R Z5107 u78 78) u103 103),Z1210,Z1210⟩,⟨(R Z2185 u108 108),Z5812,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2970 u26 26),Z6725,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z374 u16 16),Z4362,(R (R Z7636 u92 92) u108 108),(R Z374 u16 16)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5249,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2356 109),Z6030,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6858,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4679,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6252 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,Z7012,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4845 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,⟨Z2785,(R Z6516 u92 92),Z2785,Z2785⟩,⟨Z3737,(R Z7204 u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z247,(R Z4155 u78 78),Z7502,Z247⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5142 u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2236 u108 108),(R Z5835 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2993,Z6756,Z2993,Z2993⟩⟩,⟨⟨(R u90 Z495 90),Z4502,(R Z7695 u92 92),(R u90 Z495 90)⟩,⟨(R u93 Z1492 93),Z5282,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6072,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6903,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u36 36),Z5500,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2626,Z6362,Z2626,Z2626⟩,⟨Z3538,Z7056,Z3538,Z3538⟩⟩,⟨⟨Z1122,(R Z4873 u72 72),Z1122,Z1122⟩,⟨Z2001,Z5699,Z2001,Z2001⟩,⟨(R (R Z2839 u103 103) u127 127),Z6560,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3794,(R Z7243 u92 92),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,Z7267,(R u65 Z19 65)⟩,⟨Z1134,(R (R Z4879 u72 72) u103 103),Z1134,Z1134⟩,⟨Z2033,(R Z5717 u103 103),Z2033,Z2033⟩,⟨Z2844,Z6582,Z2844,Z2844⟩⟩,⟨⟨Z267,(R Z4164 u78 78),Z7510,Z267⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5158 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨(R u63 Z3011 63),Z6767,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4523 u103 103),(R Z7703 u92 92),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),(R Z5288 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2452 64),Z6080,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z6910 u108 108),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4757 u72 72) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u100 Z1800 100),(R Z5524 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2660 100),Z6388,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3575,Z7064,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7320,(R u1 Z39 1)⟩,⟨Z1170,(R Z4899 u72 72),Z1170,Z1170⟩,⟨Z2070,Z5739,Z2070,Z2070⟩,⟨Z2863,(R Z6638 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z308,Z4210,Z7535,Z308⟩,⟨Z1368,(R Z5179 u78 78),Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),Z5960,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3054,Z6806,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z567 12),(R Z4592 u103 103),(R Z7749 u108 108),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),Z5420,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6136,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,Z6949,Z3326,Z3326⟩⟩,⟨⟨Z988,(R Z4780 u72 72),Z988,Z988⟩,⟨(R (R u100 Z1868 100) u108 108),Z5557,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2742,Z6436,Z2742,Z2742⟩,⟨Z3647,Z7112,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4007 u72 72),(R Z7351 u92 92),(R u1 Z89 1)⟩,⟨Z1198,(R Z5093 u78 78),Z1198,Z1198⟩,⟨Z2150,Z5797,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4335,(R Z7580 u92 92),(R Z352 u103 103)⟩,⟨Z1406,Z5218,Z1406,Z1406⟩,⟨Z2329,(R Z6002 u108 108),Z2329,Z2329⟩,⟨(R u64 Z3070 64),(R (R Z6832 u92 92) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4643 u103 103),Z7806,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u64 Z1624 64),Z5459,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2549 113),Z6204,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3433,(R (R Z6985 u92 92) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4819 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1946,Z5579,Z1946,Z1946⟩,⟨Z2774,Z6484,Z2774,Z2774⟩,⟨Z3710,(R Z7154 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u72 72),Z7393,(R u65 Z130 65)⟩,⟨Z1215,(R Z5112 u78 78),Z1215,Z1215⟩,⟨Z2198,(R Z5820 u103 103),Z2198,Z2198⟩,⟨Z2978,Z6734,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4399,(R Z7653 u108 108),Z406⟩,⟨(R u29 Z1474 29),Z5255,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6048,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,Z6884,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z758 80),Z4694,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1733 u36 36),(R Z5486 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),Z6272,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7020 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1091,(R Z4852 u72 72),Z1091,Z1091⟩,⟨Z1974,(R Z5680 u103 103),Z1974,Z1974⟩,⟨Z2797,(R Z6528 u92 92),Z2797,Z2797⟩,⟨Z3758,Z7209,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7278,(R u65 Z23 65)⟩,⟨Z1142,(R Z4884 u72 72),Z1142,Z1142⟩,⟨Z2040,Z5722,Z2040,Z2040⟩,⟨(R u64 Z2849 64),Z6596,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z292,(R Z4175 u78 78),(R (R Z7515 u92 92) u108 108),Z292⟩,⟨(R u90 Z1341 90),(R Z5162 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u12 Z2252 12),Z5853,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3029,(R Z6772 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z550,Z4537,(R Z7708 u92 92),Z550⟩,⟨(R u29 Z1502 29),Z5294,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6088,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6919,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4763 u72 72) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1847 100),Z5535,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2668 100),(R Z6406 u92 92),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3595,(R Z7084 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7332 u92 92),(R u1 Z45 1)⟩,⟨Z1175,(R Z5061 u78 78),Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z5744,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6654,Z2872,Z2872⟩⟩,⟨⟨Z321,Z4227,(R Z7548 u108 108),Z321⟩,⟨Z1375,(R Z5184 u78 78),Z1375,Z1375⟩,⟨(R u109 Z2316 109),Z5974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3058 64),Z6812,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4608,Z7774,(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),Z5425,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6150,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,Z6954,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z993 20),(R Z4802 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1905 109),(R Z5563 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R Z6452 u92 92),Z2751,Z2751⟩,⟨Z3672,(R (R Z7121 u92 92) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4019 u72 72) u103 103),Z7362,(R u1 Z101 1)⟩,⟨(R u20 Z1202 20),(R Z5097 u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2159,Z5802,Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z6717,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,Z4343,Z7599,Z359⟩,⟨(R Z1410 u92 92),(R Z5227 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6010,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6836 u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4656,(R Z7820 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5473 u103 103),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z6214,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R Z6990 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4823 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1950,Z5654,Z1950,Z1950⟩,⟨Z2778,(R Z6500 u92 92),Z2778,Z2778⟩,⟨Z3719,Z7174,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4130 u78 78),Z7492,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1221,(R Z5132 u78 78),Z1221,Z1221⟩,⟨Z2210,(R Z5825 u103 103),Z2210,Z2210⟩,⟨(R u90 Z2985 90),Z6740,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4414,Z7663,(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z5264,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6056,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3207 u128 128),Z6889,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4711,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1737,Z5491,Z1737,Z1737⟩,⟨(R u113 Z2605 113),Z6284,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3512,Z7039,Z3512,Z3512⟩⟩,⟨⟨Z1111,(R Z4856 u72 72),Z1111,Z1111⟩,⟨Z1983,(R Z5684 u103 103),Z1983,Z1983⟩,⟨Z2817,(R Z6544 u108 108),Z2817,Z2817⟩,⟨Z3762,(R Z7220 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R Z7309 u92 92),(R u65 Z27 65)⟩,⟨Z1146,(R Z4889 u72 72),Z1146,Z1146⟩,⟨Z2050,(R Z5728 u103 103),Z2050,Z2050⟩,⟨Z2853,Z6612,Z2853,Z2853⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4180 u78 78),(R Z7520 u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨(R u90 Z1353 90),(R (R Z5167 u78 78) u103 103),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u12 Z2261 12),Z5860,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3045,Z6793,Z3045,Z3045⟩⟩,⟨⟨Z556,Z4542,(R (R Z7714 u92 92) u108 108),Z556⟩,⟨(R u29 Z1510 29),Z5300,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),Z6102,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3278 64),(R Z6925 u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z962,(R Z4769 u72 72),Z962,Z962⟩,⟨(R u100 Z1854 100),Z5539,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2694 49),Z6416,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3979 u72 72) u78 78),Z7341,(R u65 Z65 65)⟩,⟨Z1180,(R Z5067 u78 78),Z1180,Z1180⟩,⟨(R u109 Z2116 109),Z5750,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2879,Z6664,Z2879,Z2879⟩⟩,⟨⟨Z325,Z4243,Z7559,Z325⟩,⟨Z1383,(R Z5190 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z5984,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3062,Z6821,Z3062,Z3062⟩⟩,⟨⟨(R u12 Z581 12),Z4615,Z7785,(R u12 Z581 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5429,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z6164,Z2522,Z2522⟩,⟨Z3382,(R Z6960 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z997 20),(R Z4807 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1925,Z5569,Z1925,Z1925⟩,⟨Z2763,Z6462,Z2763,Z2763⟩,⟨Z3682,Z7137,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u72 72),Z7371,(R u65 Z116 65)⟩,⟨(R u20 Z1207 20),(R Z5103 u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2182,Z5807,Z2182,Z2182⟩,⟨Z2958,Z6721,Z2958,Z2958⟩⟩,⟨⟨Z366,Z4358,(R Z7612 u108 108),Z366⟩,⟨(R u20 Z1422 20),Z5231,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2337 45),Z6020,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z6849 u108 108),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4664,Z7835,(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5477,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6244,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z7009 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1042,(R (R Z4841 u72 72) u103 103),Z1042,Z1042⟩,⟨Z1962,Z5659,Z1962,Z1962⟩,⟨Z2782,(R Z6510 u92 92),Z2782,Z2782⟩,⟨Z3729,Z7183,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4146 u78 78),Z7496,(R u65 Z232 65)⟩,⟨Z1242,(R Z5136 u78 78),Z1242,Z1242⟩,⟨Z2215,(R Z5830 u103 103),Z2215,Z2215⟩,⟨Z2989,Z6748,Z2989,Z2989⟩⟩,⟨⟨Z459,Z4491,Z7680,Z459⟩,⟨(R u93 Z1489 93),Z5278,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6064,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z6895,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1753 100),Z5496,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2615 113),Z6354,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R Z7046 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z1118,(R Z4870 u72 72),Z1118,Z1118⟩,⟨Z1998,Z5695,Z1998,Z1998⟩,⟨(R Z2836 u103 103),Z6552,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3773,(R Z7239 u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7313 u108 108),(R u65 Z31 65)⟩,⟨Z1155,(R Z4894 u72 72),Z1155,Z1155⟩,⟨(R Z2055 u36 36),Z5734,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z2857 64),(R Z6630 u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z302,Z4194,Z7527,Z302⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5173 u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 Z2299 45),Z5869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u127 127),(R Z6799 u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4548,(R Z7728 u92 92),(R Z560 u76 76)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5305,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u113 Z2508 113),Z6124,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z6930,Z3318,Z3318⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4776 u72 72) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1863 100),Z5553,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2719 113),Z6428,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,Z7101,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3991 u72 72),(R (R Z7346 u92 92) u108 108),(R u65 Z69 65)⟩,⟨Z1193,(R Z5071 u78 78),Z1193,Z1193⟩,⟨Z2133,(R Z5792 u103 103),Z2133,Z2133⟩,⟨Z2889,Z6678,Z2889,Z2889⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4316,Z7572,(R (R Z348 u72 72) u103 103)⟩,⟨Z1401,(R Z5214 u103 103),Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z5992,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3066,Z6825,Z3066,Z3066⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4635 u103 103),(R Z7799 u108 108),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5452,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6188,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3393,(R Z6975 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4811 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨Z2770,Z6474,Z2770,Z2770⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u72 72),(R Z7381 u108 108),(R u65 Z126 65)⟩,⟨Z1211,(R Z5108 u78 78),Z1211,Z1211⟩,⟨(R Z2186 u108 108),Z5814,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2972 u26 26),Z6726,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z375 u16 16),Z4363,(R Z7637 u92 92),(R Z375 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5250 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z6032,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6859,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6260,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z7014,Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4846 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1970,Z5675,Z1970,Z1970⟩,⟨Z2786,(R Z6518 u92 92),Z2786,Z2786⟩,⟨Z3738,Z7205,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z260,(R Z4156 u78 78),Z7503,Z260⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5144 u78 78),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2237 u108 108),Z5839,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,(R Z6757 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z505 90),Z4506,(R Z7697 u92 92),(R u90 Z505 90)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6073 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6904,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4751 u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u36 36),Z5501,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2628,(R Z6374 u108 108),Z2628,Z2628⟩,⟨Z3540,(R Z7057 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z1124,(R Z4874 u72 72),Z1124,Z1124⟩,⟨Z2002,Z5700,Z2002,Z2002⟩,⟨Z2840,Z6564,Z2840,Z2840⟩,⟨Z3795,(R Z7244 u92 92),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7272 u108 108),(R u65 Z20 65)⟩,⟨Z1135,(R (R Z4880 u72 72) u103 103),Z1135,Z1135⟩,⟨Z2034,Z5718,Z2034,Z2034⟩,⟨(R u64 Z2845 64),Z6584,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z269,(R Z4167 u78 78),(R Z7512 u92 92),Z269⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5159 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2245,Z5847,Z2245,Z2245⟩,⟨(R u63 Z3018 63),(R Z6768 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z519 12),Z4527,(R (R Z7705 u92 92) u108 108),(R u12 Z519 12)⟩,⟨(R u93 Z1498 93),(R Z5289 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z6082,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6911,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4759 u72 72) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u100 Z1801 100),Z5527,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2662 100),Z6402,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3589,Z7066,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R Z7321 u92 92),(R u1 Z40 1)⟩,⟨Z1171,(R Z4901 u72 72),Z1171,Z1171⟩,⟨(R u100 Z2073 100),Z5740,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2867,(R Z6640 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z309,Z4211,(R Z7539 u108 108),Z309⟩,⟨Z1369,(R Z5180 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z5962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3055,(R Z6807 u92 92),Z3055,Z3055⟩⟩,⟨⟨(R u12 Z568 12),Z4595,(R Z7752 u108 108),(R u12 Z568 12)⟩,⟨(R u29 Z1556 29),Z5422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6138,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z990 20),(R Z4781 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5560 u103 103),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2748,Z6440,Z2748,Z2748⟩,⟨Z3649,Z7114,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4014 u72 72),Z7353,(R u1 Z92 1)⟩,⟨Z1199,(R (R Z5094 u78 78) u103 103),Z1199,Z1199⟩,⟨Z2151,Z5798,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z6713,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,Z4336,(R (R Z7581 u92 92) u108 108),Z354⟩,⟨(R Z1407 u92 92),Z5219,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),(R Z6004 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3071 64),(R Z6833 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4644 u103 103),Z7810,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1627 u16 16),Z5460,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R Z6208 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3434,(R Z6986 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4820 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1947,Z5581,Z1947,Z1947⟩,⟨Z2775,Z6488,Z2775,Z2775⟩,⟨Z3715,(R Z7156 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z139,(R Z4043 u72 72),Z7489,Z139⟩,⟨Z1217,(R Z5113 u78 78),Z1217,Z1217⟩,⟨Z2199,(R Z5821 u103 103),Z2199,Z2199⟩,⟨(R u90 Z2979 90),Z6735,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4402,Z7658,(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6050,Z2382,Z2382⟩,⟨Z3202,Z6885,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z759 80),Z4696,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1734 u36 36),Z5488,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z6274,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7027,Z3498,Z3498⟩⟩,⟨⟨Z1095,(R Z4853 u72 72),Z1095,Z1095⟩,⟨Z1975,(R Z5681 u103 103),Z1975,Z1975⟩,⟨(R u63 Z2804 63),Z6536,(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨Z3759,Z7211,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7285,(R u65 Z24 65)⟩,⟨Z1143,(R Z4885 u72 72),Z1143,Z1143⟩,⟨Z2044,Z5723,Z2044,Z2044⟩,⟨Z2850,(R Z6604 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4176 u78 78),(R Z7516 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨(R u90 Z1342 90),(R Z5163 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2254,Z5855,Z2254,Z2254⟩,⟨Z3033,Z6774,Z3033,Z3033⟩⟩,⟨⟨Z551,Z4538,(R Z7709 u92 92),Z551⟩,⟨(R u29 Z1503 29),Z5295,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6090,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3275 64),Z6920,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z936,(R (R Z4764 u72 72) u78 78),Z936,Z936⟩,⟨(R u100 Z1848 100),Z5536,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2671 100),(R Z6408 u92 92),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3613,Z7085,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7334,(R u65 Z62 65)⟩,⟨Z1177,(R Z5064 u78 78),Z1177,Z1177⟩,⟨(R u45 Z2089 45),Z5745,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2873,Z6656,Z2873,Z2873⟩⟩,⟨⟨Z322,Z4239,(R Z7550 u108 108),Z322⟩,⟨Z1380,(R Z5185 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3059 64),Z6814,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4611,(R Z7776 u108 108),(R u12 Z575 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5426,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z6955,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z994 20),(R Z4804 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1906 109),(R Z5564 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6454,Z2754,Z2754⟩,⟨Z3675,(R Z7122 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4020 u72 72) u103 103),(R Z7363 u108 108),(R u1 Z103 1)⟩,⟨Z1204,(R Z5098 u78 78),Z1204,Z1204⟩,⟨Z2160,Z5803,Z2160,Z2160⟩,⟨Z2942,Z6718,Z2942,Z2942⟩⟩,⟨⟨Z360,Z4344,(R Z7605 u108 108),Z360⟩,⟨(R Z1411 u92 92),Z5228,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),Z6012,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6837 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4659,(R Z7821 u108 108),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6216,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R Z6994 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1010 20),(R Z4824 u72 72),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1956,(R Z5655 u103 103),Z1956,Z1956⟩,⟨Z2779,(R Z6504 u92 92),Z2779,Z2779⟩,⟨Z3722,(R Z7177 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4131 u78 78),Z7493,(R u1 Z195 1)⟩,⟨Z1229,(R Z5133 u78 78),Z1229,Z1229⟩,⟨Z2211,(R Z5826 u103 103),Z2211,Z2211⟩,⟨Z2986,(R Z6741 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4415,(R Z7669 u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5265,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6058 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3208 u128 128),(R Z6890 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4712,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1749 100),Z5492,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2612 113),Z6288,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3525,Z7041,Z3525,Z3525⟩⟩,⟨⟨Z1114,(R Z4857 u72 72),Z1114,Z1114⟩,⟨Z1984,(R Z5685 u103 103),Z1984,Z1984⟩,⟨Z2820,Z6546,Z2820,Z2820⟩,⟨Z3763,(R Z7227 u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z7310,(R u65 Z28 65)⟩,⟨Z1147,(R Z4890 u72 72),Z1147,Z1147⟩,⟨(R Z2051 u36 36),(R Z5729 u103 103),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2854 64),Z6616,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4182 u78 78),Z7522,(R Z298 u78 78)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z5168 u78 78) u103 103),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R Z2263 u36 36),Z5863,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3046 u127 127),Z6794,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z557,Z4544,(R (R Z7716 u92 92) u108 108),Z557⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5301,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3279 64),Z6926,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z979,(R Z4770 u72 72),Z979,Z979⟩,⟨(R u100 Z1856 100),Z5540,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,Z7091,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3980 u72 72) u78 78),(R Z7343 u92 92),(R u65 Z66 65)⟩,⟨Z1181,(R Z5068 u78 78),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z5789 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,Z6668,Z2882,Z2882⟩⟩,⟨⟨Z340,Z4246,(R Z7567 u92 92),Z340⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨(R u109 Z2321 109),(R Z5986 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3063 64),(R Z6822 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4616,Z7789,(R u12 Z585 12)⟩,⟨(R u93 Z1580 93),Z5445,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6178,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3384,(R Z6964 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z998 20),(R Z4808 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨Z2764,Z6464,Z2764,Z2764⟩,⟨Z3684,(R Z7138 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u72 72),Z7372,(R u65 Z117 65)⟩,⟨(R u20 Z1208 20),(R Z5104 u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2183 u108 108),Z5808,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2968 u26 26),Z6723,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z369,Z4359,Z7625,Z369⟩,⟨(R u12 Z1423 12),Z5232,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2338 45),Z6022,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z6856 u108 108),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z696,Z4667,Z7840,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5478,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6248,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z7010,Z3458,Z3458⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4843 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,Z5660,Z1963,Z1963⟩,⟨Z2783,(R Z6512 u92 92),Z2783,Z2783⟩,⟨Z3733,Z7202,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4147 u78 78),Z7497,(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5139 u78 78),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2233,(R Z5832 u103 103),Z2233,Z2233⟩,⟨(R u90 Z2990 90),Z6752,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z466,Z4494,(R Z7689 u92 92),Z466⟩,⟨(R u93 Z1490 93),Z5279,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6068,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6897,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4722,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z6358 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3533,Z7049,Z3533,Z3533⟩⟩,⟨⟨Z1119,(R Z4871 u72 72),Z1119,Z1119⟩,⟨Z1999,Z5696,Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u127 127),Z6554,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3774,(R Z7240 u92 92),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3868,Z7314,(R u65 Z34 65)⟩,⟨Z1158,(R Z4895 u72 72),Z1158,Z1158⟩,⟨(R Z2056 u36 36),Z5735,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u64 Z2858 64),(R Z6632 u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z303,Z4195,Z7529,Z303⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5174 u78 78),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u45 Z2302 45),Z5954,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),Z6800,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4589 u103 103),(R Z7734 u108 108),(R Z561 u76 76)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z5307,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R u113 Z2509 113),(R Z6126 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩,⟨⟨(R Z984 u84 84),(R Z4777 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5554,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2720 113),Z6430,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3642,(R Z7107 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u72 72),(R Z7347 u92 92),(R u65 Z70 65)⟩,⟨Z1195,(R Z5088 u78 78),Z1195,Z1195⟩,⟨Z2136,(R Z5793 u103 103),Z2136,Z2136⟩,⟨(R Z2890 u128 128),Z6680,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4322,Z7576,(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,Z5215,Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z6829 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4636 u103 103),(R Z7800 u108 108),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6190 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3394,Z6977,Z3394,Z3394⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4815 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1940,Z5575,Z1940,Z1940⟩,⟨Z2771,Z6476,Z2771,Z2771⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4038 u72 72),Z7383,(R u65 Z127 65)⟩,⟨(R u20 Z1212 20),(R Z5109 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2188 u108 108),(R Z5817 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2973,Z6727,Z2973,Z2973⟩⟩,⟨⟨(R Z377 u16 16),Z4364,(R Z7641 u92 92),(R Z377 u16 16)⟩,⟨(R u29 Z1469 29),Z5252,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6034,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6861,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),Z4681,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,(R Z5483 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6264,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,(R Z7016 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4847 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z5676,Z1971,Z1971⟩,⟨Z2787,(R Z6520 u92 92),Z2787,Z2787⟩,⟨Z3739,Z7206,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4158 u78 78) u103 103),(R Z7505 u108 108),Z261⟩,⟨Z1254,(R Z5145 u78 78),Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z5840,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3005 63),Z6759,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4518,(R (R Z7698 u92 92) u108 108),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R Z5285 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R Z6074 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6905,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4753 u72 72) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),Z5503,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2646 20),Z6378,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3542,Z7059,Z3542,Z3542⟩⟩,⟨⟨Z1125,(R (R Z4876 u72 72) u103 103),Z1125,Z1125⟩,⟨Z2003,Z5702,Z2003,Z2003⟩,⟨Z2841,Z6572,Z2841,Z2841⟩,⟨Z3799,(R Z7258 u108 108),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31458 ok31458)
