import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 1044936275599687736) (lf 57349)) (node (lf 99517145063557) (lf 7527028270378879615000) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 1130504670667014152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 11007123492) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 16375726094) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225005487863463944) (lf 783713201077731358) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12148170899) (lf 7527172388865490616350) (lf 12148170899) (lf 12148170899)) (node (lf 7584096337) (lf 138001863180336) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 655408) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48932092846089) (lf 963869287243235380) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 123709622509721) (lf 1130538760896692312) (lf 123709622509721) (lf 123709622509721)) (node (lf 3408145) (lf 1098969579549671460) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 972885277557784644) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 7895990173451506008088) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 1130484879725854732) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1107960283043332104) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 864774695835664408) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 7527136358968959959068) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 16846094424) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1098979474080727060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893637) (lf 1080950779504255006) (lf 1677893637) (lf 1677893637)) (node (lf 101716973625493) (lf 6641611585233067819048) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130512370469748792) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 17181376568) (lf 974963) (lf 974963))) (node (node (lf 972878684850667668) (lf 1080969474624847936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 8855337970971087274030) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 630578719991365640) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 1099005863433928740) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 8560262136579375169606) (lf 11074117765)) (node (lf 26940786647049) (lf 8265042148516679974936) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 138005084995596) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 101164465455116) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 6641584558137745408030) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 137999715532836) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 828744798566744086) (lf 7449927727) (lf 7449927727))) (node (node (lf 810733705035423876) (lf 878297596391964716) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16577355943) (lf 8855301938875533361192) (lf 16577355943) (lf 16577355943)) (node (lf 119311441649815) (lf 1130533261996294212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3113068) (lf 135253218738246) (lf 3113068) (lf 3113068))) (node (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 499757) (lf 8855355988668131672116) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 9127460872) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 134152767078448) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1071986461069115472) (lf 9597689991)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1130522263255973902) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 972854491231944716) (lf 7047258185) (lf 7047258185))) (node (node (lf 11745222795) (lf 918841536836894748) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 7379481342685233922078) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 882796796832153638) (lf 16040648847) (lf 16040648847)) (node (lf 62129856716849) (lf 16375906340) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532435) (lf 1080971124496269356) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 8855220876281263800364) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 140754334302278) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 16376463464) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 8855139800492854706200) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 8855355999663247949896) (lf 12953575599) (lf 12953575599)) (node (lf 193520556769360) (lf 6789149491433807593480) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473729) (lf 1108004263508508720) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1107986671322398776) (lf 1204357)) (node (lf 8412490009117514285188) (lf 6420241640352802766872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 85221278613512) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 7969876220142187741192) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 878287699444989976) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 393243) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 828740402130911246) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331209736) (lf 864780749256523806) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 16844980272) (lf 942163) (lf 942163)) (node (lf 16443662547) (lf 15972810800) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560971784) (lf 1080971125033140276) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516123) (lf 7084360467899201519662) (lf 516123) (lf 516123)) (node (lf 123159866687640) (lf 140753058881640) (lf 123159866687640) (lf 123159866687640)) (node (lf 3375385) (lf 1044925280483147812) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 140750642348100) (lf 2483101701)) (node (lf 1384489) (lf 7379508360984463310872) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 738675560435449868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 1153040260990173192) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 918817891968114712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 7527172387765978988572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 16846258284) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1098997066267033620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 7895990182247599030312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 1130534360702631992) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 127556503011396) (lf 16577880279) (lf 16577880279))) (node (node (lf 237595) (lf 918844280247222339) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 8265105211006091182126) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 134151559053350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 140753864540230) (lf 13221798021)) (node (lf 57727112224777) (lf 8855355973274968883224) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 738675560569667598) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 118756651761676) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 878296495806578716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 8264898036627138740254) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1130512369127571492) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 140747555340310) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 878307491996762156) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096216887446) (lf 8855337967672552390696) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653068439) (lf 140754334285892) (lf 135804653068439) (lf 135804653068439)) (node (lf 25502253116) (lf 15838576720) (lf 25502253116) (lf 25502253116))) (node (node (lf 990895282651873420) (lf 1080981565829988419) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 7527172407557188288576) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 16375676936) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 134153572483120) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 1153049062452035672) (lf 10134610055)) (node (lf 128105521160329) (lf 7084306414808068325404) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 138005085011982) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 828739302619283468) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745353871) (lf 1008892084880957468) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446959) (lf 8855220868584682405918) (lf 62126769446959) (lf 62126769446959)) (node (lf 130855441318030) (lf 91269867634726) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129454063665) (lf 101166210285606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642887) (lf 864786790463569966) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 138004279394384) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8855446073854818779212) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 1153012773199069192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178821) (lf 134155988697136) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1099005864776106040) (lf 1204359)) (node (lf 10846892702916925472774) (lf 7527046284777389129752) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1153029265873731592) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 756694357796782104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 8855220867485170778140) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 16845832248) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194667) (lf 9932505108) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 918823944785068062) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 6420241649148895789096) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 138004547862576) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 107764488110136) (lf 16309182643) (lf 16309182643))) (node (node (lf 119307280507017) (lf 918839888039215168) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 7379562416274619760686) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 138005085798510) (lf 778323) (lf 778323)) (node (lf 3522841) (lf 8707691955289546227748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1098997069488259140) (lf 2483200005)) (node (lf 57727112241189) (lf 8855247886883911794712) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878448541828) (lf 1130504670935449612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167620109) (lf 1008889885857439768) (lf 5167620109) (lf 5167620109)) (node (lf 1062952877763625100) (lf 7896125283639350624284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 2056436) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 10066722838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 864783498371137576) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 7379508369780556333096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 891820488761327684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815033) (lf 135253084520516) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302683) (lf 1008916274136809507) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 7527136372163099492404) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 675614714117668872) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 972868784883367974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 134154914824272) (lf 4764803079)) (node (lf 57728185999369) (lf 6198817663272125448220) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 85221681004558) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 7084324430306089467934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990904631520952460) (lf 1130534359360454692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 101166076067876) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 918828892922937388) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287171734) (lf 8855401018067335692328) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061571222) (lf 1130522267014070342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 2097232) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 738665108900970504) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 127550328799280) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 1108019664321953896) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 8264898035527627112476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852041) (lf 882790749048438804) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388457) (lf 8707836057283482812428) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435940877) (lf 1080971123422527516) (lf 5435940877) (lf 5435940877)) (node (lf 4362477613) (lf 7896017198347805163550) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 1130531060959739942) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 127554489745446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301653) (lf 963865983540641827) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 7527136367765052981292) (lf 12953526425) (lf 12953526425)) (node (lf 6510288921) (lf 16846323792) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 16510779510) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 7895918115857467949080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 10402988040) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 74772159791112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 17181868080) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 7969885260326791331908) (lf 1335435)) (node (lf 10847144907794593103878) (lf 6641611576436974796824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1153030365385375752) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294652502148) (lf 878297595049787416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 90673421238059478307651596) (lf 7896017197248293535772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 16845946950) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315693645) (lf 16375775252) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7527046293573482151976) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257321074708) (lf 138005219033136) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 134706416615604) (lf 127555697705016) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007061) (lf 963875879145463872) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 1558297153620230170) (lf 5460866824533992112136) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3473693) (lf 7969885242734605287460) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 972886377069412422) (lf 10000343173)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 7969669056758351577100) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 1080953530968047640) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 8855401011470265925660) (lf 26941189316623) (lf 26941189316623)) (node (lf 12248998395249496195084) (lf 2097403) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 118757322850326) (lf 1957999) (lf 1957999))) (node (node (lf 702645114753925252) (lf 918841537642201128) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819308711) (lf 7379562412976084877352) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 972885282054144068) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105588792) (lf 127556637229126) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 10478020865789331144716) (lf 1080973869248479299) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 7527172400960118521908) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9127198728) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 101160438923312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 1071984262045827152) (lf 2617434119)) (node (lf 92919941079177) (lf 7379409283991684235292) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 1130511268139532302) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1098968478427414540) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239495) (lf 900809546141335580) (lf 3154239495) (lf 3154239495)) (node (lf 1071961176664227982) (lf 8264916051025648255006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097415308) (lf 140754334023716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946257) (lf 118758262374436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893319) (lf 1008900885470511148) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 7379481350381815316524) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 1130534361642156102) (lf 1777753) (lf 1777753)) (node (lf 17248944320) (lf 135254426697816) (lf 17248944320) (lf 17248944320))) (node (node (lf 999886538786652302) (lf 7379400274593406222360) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8855401031261475225664) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 17180524592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 3154485291) (lf 7084324429206577840156) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 138005085061140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461608) (lf 101164599672846) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3288440841) (lf 774708756708950046) (lf 3288440841) (lf 3288440841)) (node (lf 7583703081) (lf 7527136360068471586846) (lf 7583703081) (lf 7583703081)) (node (lf 6510223437) (lf 1130538757541249062) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363561) (lf 17181229094) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48932092846103) (lf 1080959579020197934) (lf 48932092846103) (lf 48932092846103)) (node (lf 101716973658265) (lf 7527172396562072010796) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288969) (lf 1044953871208480856) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 6420223625954293252120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187618913452080) (lf 747682759421771784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876163) (lf 140746615554056) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 8560172056890246201400) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 1062950674377605176) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7895963151853741735960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 882790748243132424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 8707691939896383438856) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 16845668388) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960523) (lf 135249460641806) (lf 7449960523) (lf 7449960523))) (node (node (lf 1225023080049508360) (lf 878297595452440606) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16308936883) (lf 7896107270340352737310) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 108862053597232) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541480) (lf 14496235568) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10330573011789929414664) (lf 1008905283517022260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499739) (lf 8855355984270085161004) (lf 499739) (lf 499739)) (node (lf 119311441666201) (lf 1130533264412213352) (lf 119311441666201) (lf 119311441666201)) (node (lf 3457297) (lf 1153012775078117412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1044942872669454404) (lf 1089541)) (node (lf 11745419399) (lf 8264925054926368129048) (lf 11745419399) (lf 11745419399)) (node (lf 112713432342661) (lf 9395462156) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 140746615816200) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 900803493190197272) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 15570526312) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 972858889278717972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556974613) (lf 1080971123556745246) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025317) (lf 7084333443002902364200) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 138001057972280) (lf 65426915254343) (lf 65426915254343)) (node (lf 974951) (lf 108864805060676) (lf 974951) (lf 974951))) (node (node (lf 7969822186296669536392) (lf 1080969471201927232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 7969624018563054534664) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 140753864261668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 1098997069622476870) (lf 13221601413)) (node (lf 57727649128485) (lf 8855337958876459368472) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 1130538755796418572) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 107761535320076) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957880799342247591950) (lf 7084306415907579953182) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1130504672546062372) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 972859988790083606) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 7527172394363048755240) (lf 12819161239) (lf 12819161239)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 25502253116) (lf 17181491270) (lf 25502253116) (lf 25502253116))) (node (node (lf 846763051944411276) (lf 1080976068271767619) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499741) (lf 8265105214304626065460) (lf 499741) (lf 499741)) (node (lf 794719) (lf 118756383326216) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 891820483057057840) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 140753326932048) (lf 10134560903)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 1044920335231418382) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161865) (lf 1044912086343614476) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911367) (lf 963859940924637212) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688749) (lf 7527055295275178770462) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 1130511269750145062) (lf 16040845455) (lf 16040845455)) (node (lf 62129722695761) (lf 135250937036836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 810743601377476654) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 6510288983) (lf 118757658394704) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 6198817661073102192664) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 8265105225299742343240) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 7969741112153366380552) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 140751984590896) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 8560262128882793775160) (lf 1335429)) (node (lf 8412526037914533249156) (lf 6641602569237720039448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 137997836746760) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 734173610880778264) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055082509) (lf 7527055294175667142684) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1269808) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 82473304375316) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 8855355976573503766558) (lf 31339638579237) (lf 31339638579237)) (node (lf 679955) (lf 138003205521456) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 1998896) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 900825489529700416) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 119311374549144) (lf 140754334580840) (lf 119311374549144) (lf 119311374549144)) (node (lf 3408153) (lf 134151424835620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8560262135479863541828) (lf 4630585349)) (node (lf 26940786663461) (lf 7527082313574408159256) (lf 26940786663461) (lf 26940786663461)) (node (lf 918844288368394372) (lf 1130493675819008012) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 918841536568459288) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 7896107269240841109532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162635) (lf 15973179502) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307497500845) (lf 1099005862360186900) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8264925063722461151272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 138005085356088) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 8855401021365870575662) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 666607514862911496) (lf 1826971) (lf 1826971)) (node (lf 3178789) (lf 140748628820006) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1044953867785797712) (lf 1006706695)) (node (lf 31339370061833) (lf 8265105198911463276568) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 1130493675953225742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707914) (lf 783715955829489692) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384971431) (lf 8855193846986918133790) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1044925283906158628) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 1153049058022850582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777027746147745798) (lf 900814494413422636) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 7896125290236420390952) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 108862053679174) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 15972810832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8117414155484147122316) (lf 1080981571400237142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 7896107289032050409536) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 135249057988616) (lf 778271) (lf 778271)) (node (lf 3457327) (lf 140750642249776) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 1153051261475323992) (lf 11208351879)) (node (lf 828755251310133384) (lf 7379454319987958022172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 140754333843470) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 7969822179145682452492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783713206178758790) (lf 1008913529384468508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703087) (lf 7084360459103108497438) (lf 7583703087) (lf 7583703087)) (node (lf 130856783528078) (lf 137999850012710) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510992464) (lf 107763280150566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 8264952087519248678956) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 138004547862608) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 17181802604) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 828737101985349640) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 140753058463792) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1108019661100728376) (lf 1335431)) (node (lf 10847144907794660253730) (lf 7895981166252251250712) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 891787498379329544) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 878294296514854936) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 90671650296583557193433100) (lf 7084360458003596869660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972888033719779464) (lf 13154607172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194637) (lf 101165002326036) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 918821190502998046) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782372) (lf 6641602578033813061672) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089988771729391762) (lf 130852286480432) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443654372) (lf 108863999754296) (lf 16443654372) (lf 16443654372))) (node (node (lf 119309428007063) (lf 918841539252813888) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 7527136368864564609070) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 1098979475154468900) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1153040265016705092) (lf 4630683653)) (node (lf 31339370061863) (lf 7379562404179991855128) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1130511268005314572) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 5534689831825006821388) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167751181) (lf 1008889885857701912) (lf 5167751181) (lf 5167751181)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 16510050422) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218401956012) (lf 101165136543766) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 99516071190661) (lf 900827139132686376) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7527082322370501181480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 1130512371275055172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 17181474884) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 7896071253637961613364) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 675614716265152520) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 8560262118987189125158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1108004263508508752) (lf 1543626759)) (node (lf 89462576903014139050622984) (lf 6346391615862070296604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259987013) (lf 137998239137806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 17181016076) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497675) (lf 810733699330375708) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664260774) (lf 7379472335485979164702) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062962225558880396) (lf 138005085192228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317913796782) (lf 107763145932836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301511) (lf 918841537910636588) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989973884518550) (lf 8855446054063609479208) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 1044943975603830854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 127557845188696) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 8265060184905422045248) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 6789140484234552836104) (lf 1827031) (lf 1827031)) (node (lf 3359035) (lf 129749620490288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 140753864818792) (lf 13356032135)) (node (lf 1044936279962468488) (lf 8855193845887406506012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 1130511268542185492) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 90169483231246) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288457225) (lf 756694358199435294) (lf 3288457225) (lf 3288457225)) (node (lf 62126769446957) (lf 8264952079822667284510) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1130533259983028262) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 130853024677926) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48929945346069) (lf 1008901980485435427) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416524441) (lf 7896071249239915102252) (lf 12416524441) (lf 12416524441)) (node (lf 729161) (lf 138005219033168) (lf 729161) (lf 729161)) (node (lf 3547567) (lf 2097396) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608610) (lf 8264852997332330070040) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 16845438984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 972852292208689160) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 7305793459875714990136) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 8560181070686570725444) (lf 1597579)) (node (lf 11745435815) (lf 7084333434206809341976) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 140747891343368) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 972852292208951304) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 8264952078723155656732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 1269840) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 135249863294996) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 7895981175048344272936) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922882973716) (lf 17181138992) (lf 186922882973716) (lf 186922882973716)) (node (lf 134706416615604) (lf 129754720993336) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 7527172397661583638574) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 5534653800828964536328) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 8560262117887677497380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 1044943972181082182) (lf 11074084997)) (node (lf 57728185999399) (lf 8855301930079440338968) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 1130533258238197772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 1080947480969371672) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 8855446047466539712540) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124497688531386380) (lf 747687708499165220) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 16375791638) (lf 7584211047) (lf 7584211047))) (node (node (lf 810733705035423890) (lf 1008913530189774888) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416508055) (lf 7527136365566029725736) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881991) (lf 1130522266879852612) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715166064696) (lf 129755660517446) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 1279055281468424212) (lf 1080973874818842696) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094074909) (lf 8265042163909842763828) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 101164197019656) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 972878680487821360) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 134155988697168) (lf 4764917767)) (node (lf 128104447402149) (lf 7526983236581629083676) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 891797947900542990) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 747674507178983436) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 900805692213452828) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 8855211861385427648542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 91269867372582) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 127554355527716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879239) (lf 1008913530458210348) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 138005085470790) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 17181638744) (lf 17248813248) (lf 17248813248))) (node (node (lf 999903581552459926) (lf 7526974227183351070744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 8855446067257749012544) (lf 516143) (lf 516143)) (node (lf 1585320401457315920) (lf 1098968478158979080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 1044953867785797680) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (node (lf 7181017131) (lf 7379472334386467536924) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527527676485877768) (lf 10403102742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 9530114062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435924489) (lf 774706001822973982) (lf 5435924489) (lf 5435924489)) (node (lf 7583834161) (lf 7896071241543333707806) (lf 7583834161) (lf 7583834161)) (node (lf 7583965261) (lf 140754334040102) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347177) (lf 12348489776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 864790095440904244) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 8265042159511796252716) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288921) (lf 1130533263338471512) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 6641584554839210524696) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 1130494775062216712) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 891813886658396216) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1106053) (lf 3375437) (lf 1071957873766563896) (lf 1106053)) (node (lf 125906229502117) (lf 8264898033328603856920) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 1130511267736879112) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 734172511369134104) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 6641611578635998052380) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 11141341222) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 17181032462) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023082331226124) (lf 810737553727979550) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1466515) (lf 8265042151815214858270) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 138001997414448) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 15570108464) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028832560988180) (lf 1008905279020490804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 8265105209906579554348) (lf 516147) (lf 516147)) (node (lf 123709622395033) (lf 1130534363923857512) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522833) (lf 828752495148138532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3440987) (lf 134153572581444) (lf 872488965)) (node (lf 15503581351) (lf 8855220865286147522584) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 10403020812) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 8265006121918684200988) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 16846225512) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 140747421122580) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004465157) (lf 774711497837576227) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 7379481348182792060968) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130522266074546232) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 13153992772) (lf 974935) (lf 974935))) (node (node (lf 972878684850667656) (lf 918844280247222307) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056371) (lf 8265060175009817395246) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 828753594659766310) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 1153040265150922822) (lf 11074183301)) (node (lf 31338833158153) (lf 7896125281440327368728) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 10403037198) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 756694358065217564) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 7379454321087469649950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 882795697320525860) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 828744800177422358) (lf 16175194347) (lf 16175194347))) (node (node (lf 17044108140563) (lf 878300894926897196) (lf 17044108140563) (lf 17044108140563)) (node (lf 16577454247) (lf 7896107275837910876200) (lf 16577454247) (lf 16577454247)) (node (lf 135804116164807) (lf 138005085454404) (lf 135804116164807) (lf 135804116164807)) (node (lf 3113020) (lf 14496235600) (lf 3113020) (lf 3113020))) (node (node (lf 990878240020267148) (lf 1080976073842098252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 8855401024664405458996) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 107757508788272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 17181868112) (lf 11208302727)) (node (lf 128105521160357) (lf 6420223628153316507676) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 1130531059349127182) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161833) (lf 134149814222860) (lf 7584161833) (lf 7584161833))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 3288719401) (lf 7895990176750040891422) (lf 3288719401) (lf 3288719401)) (node (lf 130856783528134) (lf 891803996086911014) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695729) (lf 17181212708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 878300895061114926) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 138003205521488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 17181769832) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 8855401035659521736776) (lf 1564847) (lf 1564847)) (node (lf 141302345474265) (lf 8560036922513145774088) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522881) (lf 1062977062656868400) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1098997068682952760) (lf 1597573)) (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1098986070345285640) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 711652308504789016) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 2056240) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 675621311187435540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 900806791725080606) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 8265105202209998159902) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 127553751547952) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 16509747248) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507029) (lf 900825483422752832) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 7896017207143898185774) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627905540248) (lf 1130534364192292972) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3424537) (lf 140748494602276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 31338833174565) (lf 7896017195049270280216) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1130494775330652172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9076842994153359736840) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489029) (lf 963853888912908312) (lf 5167489029) (lf 5167489029)) (node (lf 1062952877763674252) (lf 8265042150715703230492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 16846274670) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152652) (lf 1153049057888632852) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339626131) (lf 810740302842593320) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 8855220874082240544808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130538758749208632) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 130855037943876) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 221195) (lf 963880277192015939) (lf 221195) (lf 221195)) (node (lf 9224227824150015983770) (lf 8855446057362144362542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 666607517010395144) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 8560118003799113007142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1062968266563715152) (lf 1543577607)) (node (lf 57728186064937) (lf 8855401009271242670104) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 747682759824424974) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 783712101566103580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1130531060825522212) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 91270471270436) (lf 16175194287) (lf 16175194287))) (node (node (lf 87421443301523) (lf 900814488306475052) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974287270038) (lf 8855355982071061905448) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571270) (lf 138001997496390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 1998928) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8265042170506912530496) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 17180983304) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 108857020432432) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 1108019663248212056) (lf 13355835527)) (node (lf 1044936279962468516) (lf 7527028272577902870556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 10403086356) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 7969876222341210996748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739465) (lf 1080953531236483100) (lf 1006739465) (lf 1006739465)) (node (lf 3288703017) (lf 7379508364282998194206) (lf 3288703017) (lf 3288703017)) (node (lf 130856783495310) (lf 1130522264866586662) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992432) (lf 11140726822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 918829992434565166) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 6510288969) (lf 130852286480464) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 135255903092846) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 7379409281792660979736) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 1130480481410842632) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589668568) (lf 882780298319101960) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 140753326932016) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 140753864425528) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8264916047727113371672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 7969885227341442498568) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 774708756306296856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90673421238059478307651620) (lf 7379508363183486566428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 16845930564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194605) (lf 118757188632596) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161436819) (lf 918841536971112478) (lf 14161436819) (lf 14161436819)) (node (lf 11363464596172608782356) (lf 7084324435803647606824) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973254165) (lf 138004682096688) (lf 5973254165) (lf 5973254165)) (node (lf 134706416615604) (lf 12348686392) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 963875879145439267) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 138005220065398) (lf 778267) (lf 778267)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 9076843027138708570180) (lf 4630814725)) (node (lf 26940786663433) (lf 7527136356769936703512) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504451858498) (lf 137998105182220) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 8855355975473992138780) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 16846340214) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 108861718052886) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 918826688060915747) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416606375) (lf 7896017203845363302440) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038389123694614) (lf 107762542051396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 13288210502) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 1080973869248479267) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 90169080578056) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 1153049059096592422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 140751984590928) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 6641539521041959993372) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 1130504671069667342) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 738667307924226060) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239499) (lf 864780749122306076) (lf 3154239499) (lf 3154239499)) (node (lf 1071952929991475342) (lf 7527046288075924013086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 1130538757407031332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 108862657576996) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 963864889196724268) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 6641611587432091074604) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1130531063107223622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419248833) (lf 129756868477016) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 86441664369572064459407374) (lf 6641530511643681980440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 8855355995265201438784) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 7969732104954111623176) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 130849266335792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3539325) (lf 140753999134838) (lf 1122313)) (node (lf 1044936279962452104) (lf 6420241642551826022428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 85222083919892) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 91268994875406) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435940873) (lf 756691603313459230) (lf 5435940873) (lf 5435940873)) (node (lf 7583703085) (lf 8855247890182446678046) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 1130534359494672422) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 16375922726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703145) (lf 8265006130714777223212) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973286937) (lf 17181139024) (lf 5973286937) (lf 5973286937)) (node (lf 3457287) (lf 17181884534) (lf 3457287) (lf 3457287))) (node (node (lf 88255274378863047984037892) (lf 8855148807692109463576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 738675560167014408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1044909887320358920) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 882806687403638840) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1098987173883461700) (lf 1335443)) (node (lf 96218610196615) (lf 7379481339386699038744) (lf 96218610196615) (lf 96218610196615)) (node (lf 5167980613) (lf 140754333794312) (lf 5167980613) (lf 5167980613)) (node (lf 6778560549) (lf 1044909887320621064) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 878300893584719896) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 8855247889082935050268) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328511995280900106) (lf 2056272) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016382146554406048989228) (lf 17181081620) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946361877) (lf 1008893184392585246) (lf 1946361877) (lf 1946361877)) (node (lf 103916265447589) (lf 8264916056523206393896) (lf 103916265447589) (lf 103916265447589)) (node (lf 186922480205844) (lf 17181925424) (lf 186922480205844) (lf 186922480205844)) (node (lf 16443539636) (lf 16376070200) (lf 16443539636) (lf 16443539636))) (node (node (lf 828746454143238280) (lf 1008911876090257472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8707836070477622345764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 134153706799174) (lf 13221568645)) (node (lf 57727112241161) (lf 7527172385566955733016) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 1130534357749841932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 1080971123154092056) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 6346436652957855711262) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124496039062568972) (lf 1130494776941264932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 135249997512726) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 1080956280485314600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 7896071247040891846696) (lf 16577405095) (lf 16577405095)) (node (lf 122610110881943) (lf 1044942876092203076) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056435) (lf 130855172161606) (lf 2056435) (lf 2056435))) (node (node (lf 1279055281468424204) (lf 963882481382768716) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499765) (lf 8855337974269622157364) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 107761266884616) (lf 14832738461) (lf 14832738461)) (node (lf 3375401) (lf 1044936275599491120) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 1108013059601662032) (lf 4765048839)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 85221681266702) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 828739301008605196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 900827138327379996) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365801) (lf 6641611579735509680158) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040681615) (lf 137999849750566) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913489) (lf 129753378816036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 1080958479508570156) (lf 14429659287) (lf 14429659287)) (node (lf 31339638497305) (lf 7895990184446622285868) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 1130538759688732742) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 129757942218856) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459918) (lf 7895909108658213191704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 7896125307828606435400) (lf 516127) (lf 516127)) (node (lf 193520556818520) (lf 1153011673687425032) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408193) (lf 1062968266563715120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1130511268676403222) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110232232) (lf 127552879132686) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219405) (lf 878296495940796446) (lf 5436219405) (lf 5436219405)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 138001057775664) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731837160) (lf 13153894448) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945329673) (lf 864790088998453300) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845361676440) (lf 8855337969871575646252) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973286937) (lf 1130534362850115672) (lf 5973286937) (lf 5973286937)) (node (lf 3457291) (lf 8560036937906308562980) (lf 3457291) (lf 3457291))) (node (node (lf 95119098552453) (lf 7084306412609045069848) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 85221278351368) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 828737103596027912) (lf 1925351) (lf 1925351)) (node (lf 3408201) (lf 7969885253729721565240) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 134152767275064) (lf 1138821)) (node (lf 6641602578041397330052) (lf 8855193843688383250456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922744) (lf 1130512367248523272) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 882780299124572168) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 702645109250031640) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 16845684774) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 828740400520232974) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023082331226120) (lf 810734798842003486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1990835) (lf 8855337962174994251806) (lf 1990835) (lf 1990835)) (node (lf 712787) (lf 10402529328) (lf 712787) (lf 712787)) (node (lf 16577896691) (lf 15838576688) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 1008913530995081268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516139) (lf 8855401020266358947884) (lf 516139) (lf 516139)) (node (lf 123159866687688) (lf 138005085749352) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211543) (lf 972867685371478052) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1107993268392165444) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7084360455804573614104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311429) (lf 16845471756) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 1098997065461727240) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 918823944382414872) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 8855301932278463594524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 15838961772) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 8707836061681529323540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007381) (lf 774711505823563816) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 7527055300772736909352) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130531062167699512) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 118760409858116) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850651272) (lf 918844286085726280) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 8855355985369596788782) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 6789041405042750504968) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 1153049061244076102) (lf 13221666949)) (node (lf 57728185999397) (lf 8265060162915189489688) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 16845488142) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 9395896332) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 774708756574732316) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91277957943850287122137102) (lf 7895963155152276619294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 891802896575283236) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 972859988790345750) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 17044108140551) (lf 864785697394393132) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577257623) (lf 8265042157312772997160) (lf 16577257623) (lf 16577257623)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 25502253116) (lf 15570108496) (lf 25502253116) (lf 25502253116))) (node (node (lf 990895282651873428) (lf 1008923970718318659) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 129751499767816) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 972885277557686320) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1099005866923589720) (lf 13355786375)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 1130533258372415502) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 140746883989516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 8264925058224903012382) (lf 4362477615) (lf 4362477615)) (node (lf 122059348295822) (lf 1130512369261789222) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722499121) (lf 11140464678) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429708439) (lf 864786796906020910) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 7527082324569524437036) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 127553751547984) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 16376496236) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 8855401037858544992332) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942040) (lf 1098969577670623240) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1071984262045827120) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 8707908139066776682552) (lf 1138823)) (node (lf 1368103) (lf 7379472332187444281368) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 9076680864566774104072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 878288798956634136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 12349300792) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 675621313334919188) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 138004279394352) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 2097200) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 8264952088618760306734) (lf 1564861) (lf 1564861)) (node (lf 123159866572952) (lf 138005085782124) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490073) (lf 8560118002699601379364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 137998104920076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 1153049057083326472) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020136461) (lf 963877532842246168) (lf 3020136461) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 8855337961075482624028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1999003) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 140753864130580) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657349) (lf 878300894658461736) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7084360464600666636328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 140754334187576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 16376168516) (lf 7986815065) (lf 7986815065))) (node (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 7379562419573154644020) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 82472499068936) (lf 2056403) (lf 2056403)) (node (lf 3227941) (lf 7969876236634862157862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 1071975465952673872) (lf 2617319431)) (node (lf 57727649128457) (lf 8855446045267516456984) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 1130494775464869902) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 16375709708) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 878297595318222876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131404458745999) (lf 6641602572536254922782) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464516) (lf 1130533259848810532) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 11006246948) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893331) (lf 900827139401121836) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675349635222) (lf 8265105207707556298792) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 972886381565771846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 16509747280) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10551960965571011592206) (lf 6198808653873847435288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 8855337980866691924032) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 6125057697579801018376) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 118753162035248) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 1044928033423917192) (lf 7895963154052764991516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 1130493676355878932) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404841) (lf 972854491232206860) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288457229) (lf 1080949679992627228) (lf 3288457229) (lf 3288457229)) (node (lf 62125695672361) (lf 7527082316872943042590) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770662473870) (lf 1044926383417786406) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510795824) (lf 118758396592166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 918841538044854318) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526441) (lf 7379562415175108132908) (lf 12953526441) (lf 12953526441)) (node (lf 794713) (lf 138004682096720) (lf 794713) (lf 794713)) (node (lf 3482023) (lf 17181818990) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 7526983234382605828120) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568176) (lf 1130484879457419272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652184) (lf 891787497708060680) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 134156391399472) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 891820483728162884) (lf 1204363)) (node (lf 10847144904496058220550) (lf 8855211858086892765208) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 138005084962824) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502150) (lf 878296495538143256) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 90673421184014633310388236) (lf 7527082315773431414812) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044953874296258696) (lf 13288824902) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 129752305074196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 963857187447529502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608667668) (lf 7379472340983537303592) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 186922882973764) (lf 16846323760) (lf 186922882973764) (lf 186922882973764)) (node (lf 16443654324) (lf 118759604551736) (lf 16443654324) (lf 16443654324))) (node (node (lf 119307280490633) (lf 963875884313002048) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 17181925620) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 7969876235535350530084) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1153049061109858372) (lf 9463472261)) (node (lf 57727649128487) (lf 7896071238244798824472) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027664485213765386246) (lf 1130522263121756172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 82472767504396) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 1080947480969109528) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060971) (lf 8265105201110486532124) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124497688531386436) (lf 2097307) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080994217999302828) (lf 10066984982) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6641530511650192507012) (lf 918826693899681832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416606359) (lf 8264952085320225423400) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748167) (lf 138001863278660) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716105719896) (lf 118760544075846) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1286173) (lf 1080973872671359048) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 8855301945472603127860) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 91268592222216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 140753864278054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1062977062656868432) (lf 4764852231)) (node (lf 101716168335525) (lf 7084261378811794538524) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 882790748645785614) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 7969732107153134878732) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497671) (lf 864776894858919964) (lf 2080497671) (lf 2080497671)) (node (lf 1071961176664260750) (lf 7895981169550786134046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 140748495478820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 11006509092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 1008900880973791267) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 7084333445201925619756) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944352) (lf 16376332376) (lf 17248944352) (lf 17248944352))) (node (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 8560027915313891016712) (lf 1826975) (lf 1826975)) (node (lf 3506491) (lf 16375218224) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677795335) (lf 3359103) (lf 1677795335) (lf 1677795335)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 137998642053140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 9529851918) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436219407) (lf 878294296917508126) (lf 5436219407) (lf 5436219407)) (node (lf 4362477609) (lf 7379562407478526738462) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 138005085208614) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 135251071254566) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346057) (lf 1008913530592428078) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 8855301941074556616748) (lf 106115288703129) (lf 106115288703129)) (node (lf 729113) (lf 17181925456) (lf 729113) (lf 729113)) (node (lf 3178761) (lf 747687701318516772) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 6346436649659320827928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047669808) (lf 1130493675550572552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 134149545787400) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 7969876246530466807864) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1153030369411907652) (lf 1597587)) (node (lf 11342766215) (lf 7527055291976643887128) (lf 11342766215) (lf 11342766215)) (node (lf 97926681079912863791333380) (lf 698139315498287116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 134149546049544) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 864780748853870616) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 7379562406379015110684) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 14496784472) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 972858889278455828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29138736029701) (lf 1080953531370700830) (lf 29138736029701) (lf 29138736029701)) (node (lf 103916265447573) (lf 8855211866882985787432) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922882859028) (lf 1130511270958104632) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023543) (lf 135252279214136) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 1008913531800387648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056383) (lf 8265042160611307880494) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 6789032397843495747592) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 140750776565830) (lf 10000375941)) (node (lf 31339370061861) (lf 7896107267041817853976) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430052551) (lf 134150821609484) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 9395634188) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 734173611149213724) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 6420223629252828135454) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531337228) (lf 90170355744804) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449960495) (lf 17181098006) (lf 7449960495) (lf 7449960495))) (node (node (lf 810733704834072708) (lf 783720904101576748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16577405079) (lf 8265006128515753967656) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415303) (lf 1130531062973005892) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 16376184902) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 963882476215304259) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 7896125296833490157620) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 1071957873766367280) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 140753058463824) (lf 79187223900077411688054791)) (node (lf 128105521160359) (lf 8264852999531353325596) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 137998239399950) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 76971183046668) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 918820090991370268) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622125) (lf 7084333437505344225310) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 1130504672680280102) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 130852890460196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 1080958476085649452) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 729175) (lf 140750777180230) (lf 729175) (lf 729175)) (node (lf 141303352131776) (lf 130857453863016) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8191210140077751713934) (lf 8264843990133075312664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 8265060189303468556360) (lf 1581247) (lf 1581247)) (node (lf 193520556818512) (lf 747672308155727880) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440961) (lf 134154914824240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 138005085077526) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 130851414065166) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5436219401) (lf 783715955963707422) (lf 5436219401) (lf 5436219401)) (node (lf 1482931) (lf 8855301933377975222302) (lf 1482931) (lf 1482931)) (node (lf 7583965257) (lf 107762541953072) (lf 7583965257) (lf 7583965257)) (node (lf 132507124990184) (lf 13288128560) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48932092846101) (lf 918841538447507508) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 7896125292435443646508) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 138005085618264) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375377) (lf 8781397866791225835556) (lf 3375377) (lf 3375377))) (node (node (lf 125905692598437) (lf 7379454317788934766616) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 137997836484616) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 7969822176946659196936) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 972878680488017976) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p35521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5e24f84e68d6f1adc74a8f1702e23ae235bc6b71d2605e474546b782fe05cc75946b38e3a17dc38b45f58d6e17d435951f5816645a434d829923e721c43e2c8570f8947c627684e5014e03aa8f7c631041947b604f80c483bb0e541c785d103b947ae06f8020a3d30f941a451e78c1a00828f2c10d02d5478e2f991e18bea1b4a8efc5a909cd426684c82c4a0b718a487b5007a00e416a0fac1e1005a0a440fa5007a0a21cd480351dd821a04f28edc09f01d547662e985b6a3af027c0644fd58e0e1c627e9cfd31faa1b5c7e850c38362430c2db51d5882618a42658430a3a716e48bb51d187c2448a8e6c59b2399473e2e785e9239b167c27245ef882616e421841db8bae076a2f6c5ef0b3617b28e5c5bb22ed4726209862d0861471e15482b104fe031a88dc3e92235471619f854e839306bc0e451c387c21b4a8e0c5d10bd146fe04f80c6a37b06d40d780c6a37707a413f8020a373420c1bd8136a36f0f841ff51b58026183a836c6470873103421c4429882610a2809d0130e6a41b28d9c40d00ba10ea8d8c413007a10c28d7c2ff0759456e0c8915aa35b011c09c51ab83ce195430751a9822614e428951a78b9e139a8d2c06122dd468e335821523431ed4420486581fa393a3f9c7f310ca1dda43bc87710f2203a8cfc47308b2301a8cec27d05a1466e695831118f146660938c78a32f018427351958a2e464e437881390c2204a8c0c413091645e601e842e8e1b183c39e870d0b6d21ae31386f70d5a460426384c109961abc8c9875922f2178c38e871322e60e741d3886aa3271bdc3ab51758c9219e2435c3c722ea438a3b5c86b0ed620bc2ee485f90de1ce43b6c76d10bd107e205841e886b103421a51918f56463e43287f2a31b46348c78ef104563b6a8c7c243046e3b328c6cecf1e0a08c4773518b83c207d28c4c0630121461e030806709cd46161de8742a307192433b5181a3021bdc31386af0d5a1d5c2f185e5230606cc0da839d074e16d426880c10e2617fc305860d0da6008407382d100e6139a8c1c6f70eae17942f1912f0c4e131438991738e7a45ca8c0c6f70c4e1ab43ab85b922f145fe6598c9f0e5e328a8bec40b0c2a119420f517b8c4e1c4a8bcc75722ef173c2f4517586460a9a8b9c7090b6d45c61888617006207da8b7c27d014a03aa8b6d16d01fa03bc73d516d9c6203dc72340cf821a04e2065c0cb000e033a84fc3e7213d458e8b185dca2830f4c8a0516b8e4a1d2a8b4c3c122cf1a6c3a351658bbe458e1fa9161906a20dc3f1515f8362076a8aec56d0bb510263499090828317240d58149039e14cc88487a2827704ec0048140880f079401d862f0646098c105409988120e3c20340978132001404b515b80c6025a3b2c04708551d8e00187650ec545662ef91578ea24556842882c8f1b21843c651538c4610a28a8c61703e9453e07c914d81f63c028a5c53f0895452605282c901d5451e3108678a28b0c1c1d6514385fe0d2a8a0c3b707e944fe023813ca01344fc7ff90010e5e402289fd13f20961ccc82e513f8e6a1cc4829513d882607940248020a27718a42638428a27318a42638430a26f09f415351358a8e16da899c631009210b23f7c82b0fdd1eb643387aca217043c1d647b3821a0114193813c8ed31da43d940a9836a02a23cfd10b0f3d44c6329865b05a544be2dc912d893e1342895c1fd00411dce3d485df0ee620e2892d1250f3d44a635c82d68ee316ec3b8512781d20b5a892c8791059448e13e82d6a243138479a511fa21e177a88ec37b21c5446e2eb81b101d20772883c1af220d44661e48404a20b06bc882484790b2211a88bc7070e2544562dc84d0a227219c3f5481990f22062888c795105d1f0e43687c2a21f4234417510d9032442e43c8868903f20dc40f51098eda2072883c5bd220b0f240e451038fde20ac3d85101878e43523cdc5bd0f3543fe13e90c8a1fb1fac4338842a1f70f5c1ed8b90a1f30ef43a250f78d0e1aba87ac8550ddd43ce13e82d28cff192c33b467d8cfa17cc33f50f19e3a3d5c39a8f60a1df0fe443950ed81561a3c86a485590ee21e4428476f8ede2152875c3bf216d43a68428868a1cf21ec872d08d21c1438e1e383fea1c30eec3a250df86f60ffa86ec3772101436e1a983a105b5436605f81c8a1af07a40f583aca1ab09f415650d3894616da868c39305a5433e33286f0a19b42ac1f950cb8fba1e56436879487e342ac1f850c983f6431e1e582a6a18b038c0ee50c38226076a3e7c86d0f9d430620b84190b6d42fe2af90bd8a0e146a85dd08f0de542e634a8298a16f1a543a350b585fe42c2859c86b10da1e2a858c27d07960eb20ddc1a9037542be1ad83f1215b1d0c855d08d0fb942a61b2835b1451429e1e690a58262071a851c1c9038a0f3409e50a186e6069284fc1b102aa076a84ec62d085d426e3d587b590ca1ed241dc0db1ced1f963b987e48ec31d8441d85f0a1331d4443f87cb90ae1f2a84bc2c510a21f1e43c87c6a12b0434010509383620772848c6ef0e8e423e429908d90da21aa845c7db211321e43cf508791021e9e41b87a6a10b21e443b508386ea42061e283fea0ff0f2c154507d87ea41ee43b88790fb51e6e0d780c30ee30f3c0e443f98ee21e6a0e3c1af038d0fde1fc837f07ed41e60d585c507aa074283bc4a509c9) (ReplayFast.packedGroup 6 0x188c21652cd8d9a13a2965c64b0cf54b267398ed701ee3b3a963c3c9038d4b16275849f2587028c06352c18602045a95fc6f90ced4af613092bb80ca024a862d0c51f1e3de411b8f849dab16f40e24ed39daa113c76947638b4e17a204dc09b0ec54ae6314927ea54700f403392a2a56f019c43552b5807a4ace311842e8947128c0544cc7998e33242db50db87ca436a958c3a106a54abe87e92a6a343468495352ad8b9e163251fc5630af628fa955c4a709d54aa602a82b90c7a0852953c6150cd54a96329844aa547112c2f9842ea54348949175283896245f292ec05724b945468a8906ca4ef16942d684e6a4db496433e525da0da191c15c9150a4b31d5404c51f587ce468e2e89092a2d716ec0e251518ff61eec10a50d98df219f2862d0c51f1208cc7be50c5847609347bb4f99a2ee173c9494f978caa089a7cacf951f32113c7cb4f9588c6115c7ca50b98b9e1c5a851c16b07ce21e62eb909290db196c225486b8c9a112a430d1770b9e4a0a42bc1af214520fe31e91a2907b184c92c4837836249da41ac65124d920ae1e091f490531a1c4354827878242e2412c6db24b9208e0f091509043171c8b541d38356074a10cc5bd21b107ce0f081f283f307840fc41f183c207c20fbc1e103ed06f60d481bc837306a40dc41d5835607520e8c1ab03a1073e0d581ce83c7078c10c421183c6084221dc40d087508560f182148427078c10947e787d2431221ec40d08791ea63f387a88f3b1f9c3ce47918fce1e423c2c7e70f091df641b877c901720dc41a47d9906e202a3c7c8370f1d1dee3ec877a893b20ac24e40039056000a3fcc82b0ff1027642b809c80bf215c02f480990ae2022400c85710011efe42b87be8f07215c3c147ff90c21ffa3e8c8610fa11dd643687748ecf21b43b3480790da201a3eac8790fa917c641f85f0900720f42f84599905216623ebc8250b311f5641085988efb209c2cc47759046166224ec80309390e363eb838c8ecf1f541c6409d8efa027202fc77500bd000e3b38002a53f1814357529d8b764702906c0712419481e0cd9206a45f01749174351882a0d428f7c1e523dd07d630d81f4a35310648d4506d80ba41b28b8c24722e11d962098764a5370f84871513b882644ea89cc4132271454e2099152a29301ac8a44771835e1dc208bc1b3022d0a1e0f48286844f079c11341c3835e070a0e2c1af0389072e0d781ca841b0794106420b83ca082a104c1e5041110ae209842a8863104c218468d8e7e1a32225c4150895144e20c8512840f079410341d9836207620efc1b103bd075e0d881d6a5330f0c3a2442d882610b2276c65709d944ce2099132a52f0e841cd834aa52b008430082268563053401042ab85560e4c15852938b3e13aa948c62d0aa94a3e36686fea51b04640d0528b8d9a1c0a944c0170189468e11b91a2a50f121420a853f06a14a162cd92838b3e139a18fc629063d42d61f290b48f771f643dd5259849a4962935c23b24d54a0619a83aca4ff127c26a527d8ca21cb28d1c1e305761b7c8d1527ba34219aa93cc03d0916484a83bc68720ed45e631d9178a2b3170c8ac527787ce075a93ac5ad0aad49ce2eb9271893e1392937c5410b1520464368810a4c71034931526da4421cb210bc1e3042d49ae0f1863d042d49a63139116a4cf18ec21c526581c20082931c525087548760f1921c903b14bc2cc881d10c22092930c6150c6e1b7c335525f8d0e1ab292cc6e50cd5482e0ca925890b301c490544df89be16da276c41500e2152c22544e989d2169c276484b90b2212a92ec28f0c3212d492052578c8e01740f182bb24ad496e0cb92598072025292bc681042a213e36187bb0fb2213a916c623245949562a1858a8fa721e43e9838ca4a705b42c5514b8c9a452a928c3cb0661493e2e785e6a49b1c1c3964437881a10da925c197249300e4048522980ba48a4917524783160252922c039011d48a691487baa46f0f1c153442f882610ba433c5ad0b4e15323f5c7eb10ce017491b523d8c9e09842469238863f104c021923c86370c7c18d83aca45748ac0405243893e13aa920c6810d39076e0ed91daa417193420a8483241548fe30086030041489691287f8a47b132c21652358992130c2db514b8c4648d2385c4150c96120c8a543458e160eb21a0c341068a0eb291dc64d08fe48e6311867aa46f1fd4836464583c6013c322523588fe19da916c413245948ce90d86aca4631e543d046458c8a085a916c047245948be0f18647042d48b6244842ea4571dec914c7d90ff641b2913d1130fe945e68bc87baa44b20ac3dc52238b4e133a910c6050da514f629e85398a7216da90fd18f1081487615d8214a437181438951798fb21fec21c4555882a12048bc45538aa616942aa52198b1e10fc2c452178c5a460284ec4132139485642280810ef320ac3bc52138322018c04a43518cae019c225434f869e0e641a85211806e475a907c6210cf545c60f09170a41b182c2ff920b8a82112a904c00502d5481e1348333891e025a197c33307220cba902c5d3087e1532901c5cd0bd148062e785eaa3ff0edc1e08b62a3fb00dc047800f019147ee8fd8e9302fa3c5a8fdc17b03023a528fcd1f923f63b6c1228f18a3f709241288ed0a3f337146dd82471b6947de0f28041040d1c761b38363144d)) (q (ReplayFast.packedGroup 6 0x17e4010548187aa0fcaa3fd47f045609045fc547f997608d45fa547d84864c9c41141cf8292073a9bac65b00e64dd2a3dc0b5037951e610d837304e51a7e34f86a50c1d4b3621f80e925991a2e39f868b0b6d51de2c78552a89b0c9ca26547585060b5aa39c413082e133aa38c3e70baa059c8af546f8bfe17cc38c41d98baa055c0ec546d8baa055c8af546b87ce05940eb5469a8b644442ee5467a8b644442ef47858bc204143c28838a8cb0bb403e8108a8c702fc0e554618b5a169c2a8512583a60a6e89285dc852f0a6c1c08296a8bf421484483dd2856074c35c80d109dd51762e9927509dd516e1df80af037951668118e1d08aa40eaa2bc21b05a951562f985fd28a71ad437f5451a6c2139a9cec5070ac2146a8b3d39d22cd513e0368556a89b18bc106421d843a09aaa25c373043e09aa16cc5d3088e13ba16ac2d907360b52a13c3cd284d512636682d6a78f4f1c8b4544784360d3aa22c71f0695510e10d9297a52e0b4aa20c581239550fe312820ca87b1c94299543b903650e68469298a86f16ec853429587821a543a1886f10e21f443e28294a0f741ec3a754358eaa17b2a19c27905c220aa86fc3e121bd50c601c8092a85f13b4436834aa85b5064437542b87ba172c3a85429894e02a2a13c131038550961f090dca44317fc910542381a244a23e6c7a70f990e2e2dd9200852b0bbc0f7829506270e2c18954218ade176aa0fc5770e71507613c82e30531506e24f84ce862b0e1418a45338a0e157c29954199026146aa0bc22323d150560018802a8271a9c350860ea7d3171c9f4541187ae1d3a14fc3df053d503e43a9298a78743d437785932786214aa06c36f07fd502e35e840890ef141c2af87250a3621dc3a753a58b920f7439293a525314a360a1928ca81316e42f4540783f60ca2a02c64f0ced500e35e8750a8030bfc19653ff8eb217b29f7c71f27dd4ff6314842e8efb1df443953fb87e21d129fcc71f02860d3a9d1c73927461d129fbc7d9096d4fd62dd8771038e00fc05b812900414f961de93e4a7e716ec0e353f1a10a1d429f7c15d0aa14fb636682d2a7d708bc7d348178f3a205a9f4c7250e9d4f9e43490f8a7cb0c543e893e390de1d129f0c66505f21bca9efd0bb0e814f763478746a7b704c419653d983f60caa9ebc3c727514f5608c81c6a7a716748bb53d18b0245da9e7c06b00414f3635e90f48383144c0e053cb89f610229e4c5bb27814f1e439880b0bb54f1619286b2a1eb43d43a853c3900e12ea9e0c75524014efe2e8909ea77b158c2f053bb87ba1d3c9dcd08703a54ede08d81baa76b423487c53b387fe0e6c15453b18b2612ea9d7d0e90e894eb639c876d10f94eae4098516a7530f8420253a78b764b1a3ccc799097106e609381b8a74b43a43a753a38eda21ba9d0c57320cd1e664048798903f207c44047d98fb221ca9cfc86f0eda1cea9cec871101212ea9cdc7950f154e6614086aca72f189c38a86050d594e561ef908186d24202103c045040d4e4e0a193918e3e0d329c7c21b05a14e362dd9104a71716ec0e453898f061e923f9c04f08be191c04087f308754cfe30e933ea70f062c8f253858c4a00ec10452b7890e4ada0e0c03f027e06bc0e085b6a12b01a484a451d8faa203c28e53838c7a013c10b53818c7a185c374866aa5fb01ac97e537f808208229bec7db07e94d660229358a6f7175484953798c4a45d29bbc44d0ced4dd6318804926394dce022862f064e082a9b8c4c926df010c215536d88fa10ba9b5c617267d4da6318804908614d9e30b86370dbe4c9c99f53658a8211f443653638c62012421753618a7614dc2db535f8c3a107c8c584a90512475a9aec049263d4d6e023909ca63f096c98f44df89b6137a90ec64324394d6613286250642082a9abc6210ced4d5630e841ea6a70c4459844a189421a329a8c2ff06994d3e31184890cf54d36326934b890619ea9a4c65b044d4d1e37484590cd54d160c89188a6870f7c8415227895210e4913841ea683107c87e866aa67f00b4145918aa67b123c01d826724254cee02c8216a67318bc105533785fe0f941a653358b361542999c3cb21a94cc60a88116a65f053c8dd532d84ce00ec032931ea6571894104532987c2420a993c7ad108619aa992c6230aa94c8e96d87aaa6434b7433552bf8c924afa98fc64f0c4a4c76113820b216a082298dc63104154c661e383ff07360ab298bc63104114c5601e842aa627018c0c7808ea62300ec103530f8ba6490a986c5d30a994c2e2eb915ea61300f42468092a60f0d541a7530582620f342de81c6a34300d430b866b1086444c3d6841f231612a4144921089b318f48d044d389a6167c26c53038c8e017415d9150a6031aa437f52ffa25a127c2cd84e4a5fb0b347cb52af8042057c0755263a55e4a0a344c05b24c50a7e1b883fe81430a7c34480a088030f7c20052fb8bba1dd441752f985fe0ca297bc659044d0a16142860ea5eb045c01052f38b5616d427352f18bfa1ab2050c0a1050d4bbe142827d0d694bb61f18404a5d70f8c43c52e98c92187c37a8678a5cf12bc8be52e58c3e19e2971d285249d4b863148430a4d7016493552df87c2100a8d0d2a90dd2468296ec84125b7463c83652d98b72133a941c02f25054b5e383927ca5ab0ae410a52d3871e0d4a968c03d259f) (q (ReplayFast.packedGroup 6 0x9464b470b8e161054a6f87f1297e317464547f1991601b462e47eb87460e741a440258e1606cc0d787eb004a009c3f88c29183e04fc1938c3e8fe3329c025870b0fd600a4015861f0fe2316c66247f1994e1c2c3f5802b035e06d415187f101991faea5e94c10866322c653804b0c3e16ac34386f50d5a1abc25482a31ac61c5c6b680ff19d21faca5a4d6d836a06c4166806b01d5317607f8c5c9ac703fc76b4d13802a46d2683cc8f194e06bc0da80c7018a12a414482a3197e1874642c41f2206462a385c70b1915300e1598c508e171c2ca4e804b1806193c3858ca70b6a16ac64282cd09cd300e60180ff19d1300e027870b194e012c6478c03293a192464282b318a203fc6a54c518c8e4542601d4c10086300c22a84671a95300e698845b1a691c2e00294c10096300c628870b10b20e8c1ce820f06a5314601f804318a132163438c758dea1b4a638c6ad01821aba601cc850096530401f8043194e300c628c0ff1a6a31d428a8d629807001430f94ab04be4d32025c075194e5304025844d063e300c6514c4d83ca0104010404b8096328a3b4c6290086316a025d4c1194e06bc0da87690096008c0158029296a03341518ed680971da40258d132982012c3b48c4d082a3144a6f80431a6931460258769189a31440d981b518e244f476b8d6d1a0e33a430b8ce498e352fc67f80f318ad31363b4804b189a31460368c70989b1da40258d1318a218543b4804b1a0e52fc0798c4d1ada3396027883e98a31da402594c11a261054a6f8041191e329c0d78c511086444c3d68ce501960a244118ed69a271384638cd0718bb03cc62e4c519ada49846454769809653043b48c7100863142681c12303ed31466478ca7035e03fc07a8cff18a2138468986370dba4a9c42191130f5a525c91380ca98e31da4a608c71194e06bc0da80ff018a489c881949698e346f4a60476980961054a608075194e008c0158029004e537c8ea8cc518e218ac66b82a3041a0c84139404ba982329ca4e8d030096008c01580290ed21fc62658c928ed306bc0da80cd05464b84662404b991e329c0d781b5009603fc06380c519ca0a2415187f10ed23b5a672c4a9296652d262dc4cb0861012e653800518b64644254804b222652cc07f94b498b701040028c8f0512012c3d688231901012e02587f524ce325a025c1b503620144027804b19ca316c16680eaa32306bc0654d03a322340aa4bc4a90996341c8be8cfea44f323c65382890546208c65f519180a2329c0d781b52322008c01580c7099633fa8c8cc8f194e06bc0da9191018e031425484cb1a0e0a241518cff22fa32fc3f887698ed2208a8c8c63b191e06bc0208cbf2322010c67f94970c76489a8c8c0cb0512208c8c88438a96b132c69a54b38c2a107a88fc6870dee1b4a68dd11f0e8d323e65394b5191e08a4a59824f0482346c66554b3991e08a468682491a3632fa8bfc5e90ead323e64782291a37530466bc04122fd323e647822919b6193c66b947f1835335e6478cdb0452346c3278cd728ff187ca634d1b8c9e187c11482411a35336ea3f8cdb197e08bc5fe4bf5a9662fd460754b5991e2fc2a59d4b319de08bc66554b3847a092465d4bf597f208c45fa54ad8c5210a2a41c15d03414cfe0c5808ea2ff18ac1518208991f323c642806522fe08a464594c129065312647d17f191e08cc645517f8452539c0cd933f067a45fc0cd85ab031e16c419e85510b6a4adca59533fa9ce063c0cd82290b5616c4a5a933f0c3e121ca5692b6a96b52d499f54838546520aa73d4e729db00dca6054eb8c3e4d32a68c1b3036a5342a73d4e529cd53a603092f2a9cf08a404754e58b6a16ac8c354e3874e0e540d781b5018e032c02082a88fd71fac9aa54e1806e024aa6fc1b3036a079c0398020a9bb11fc95f5485a90a462aa6dc5b5035e168c0da80cb018a010c26754d9808e04faa6bc5cb03a55356309823d0cd5534e1e18746a99f422c1f9534980e64d2299fcc8b194608dc6424d799af2336c1278cee9af308d411e8d0c8fe705dc29287f29a9f00d430e94cf267d34e669c8d7908a611a46a74d399a6234f422e8d389af335e46a954d18bf217ec0104d7988a235e2a67d103083d4c9e9b58617264d533622c84651a61532e0588b18a993105427254838076520aa63c6fb0cf15316640823f191d4e0696e9380a98706d40d880eaa983326c64580fd184952fe1d3839d036a06c407584e105a552f6219949ca9771bd435654b986f209aaa5bc61f0d0e1bd435751838c3e1bd48c154b5845216d42d594b3a5d21392a58c64f0cf152be15385f4a777172c9dd54ada5961542a55c39d07461c2c42c834ca95321641a954a786121acaa52c5b50b5613ba84dd09b2439521684d8214985300a40128c28a89b0114a264c0985a21b4a601cc0308da5212601cc0908ca300aa51c2cd1975528697e833b04e9527e30286b4a93b16d42d584e4a6d7090c9b5549b80a210eaa4cc6872355525e30a861719fe012465f549584060a9a8f3c1b3036a182c8f3549384720604040523f836606d491f4d1b9a3619e2a48c5fd0d6917c63b485f0887b48bc3dc87f90879523e0d9839d074606c40b581930695346e37d8d1aa91b066c04b548b90921fbc20f54898b8a4492a43c64f044d52162398d34a90706cc0da820903ca) (ReplayFast.packedGroup 6 0x2e92aa0c203237d54fe8ed800523ad54f6389832aaa7750e43d05539825a04d401055378e260cbaa9ad0cb07e954ce0aa81deaa63422c1fa54ed8cea53b2a97c62f0e2554b684581d2aa570d8c1b28a04aa531a1c154552786ca288a5d6c2e705f62eb2a92c3a107260caaa91c0dd0041256e02282088f1f25644ad860e8d1b1e3c3f144a5894a1a32a90c3010041547ea2d940f8f3a503a6b1c0651ac554761e0945b21de1d1aa8dc49f18b954662de81caaa2f1e54a2d551585ee0bc458e55138b5a1392a6dc5a30b6a536c26a551180861262a87c1c72a120722142d0d7050a0eb2a86c2e705e22d7aa85c04123d9542601f80c8aa0f07240e3803f23ad537e178945b21960fda431c2f129bd1e463c88862a2db45b471f8f0101e239daa82d16f23b64322a81c303075954062098415092153fe06d81d2a97f52fc19854fd908e1ebaa64c417299153ee0478494a9f30bdc1738b2aa9ef1c4c7b954f58fba53ce8468cbea9e332dc85a431986320eb2a77c3cb05ce0bec5a98bad03f652725a9c2f705f62d4a8a0c2e7228153b610d808d04e5128614084a0a9d31f941f954e78f2a318aa72c3cf01860ab2a6fc3b722d220ac43a83870fca0fd2a6ec3e7075953560fd8cc7065142ee34984fb217653363498746a98b4c5c104803b093143ae87590ef28b552fe1d082aea97b1b14364860ea96b0f340e354ab83f609d2a52c5d309d5528e1e58205293b09f415446c78d8e1b2c307477788a61ddaa4bc63d29a9524e0279492a68f18ec9a3526388ca498a26cc46509b1500e1ed9402a2a3127c8a8544b8c4653729edc0832895073e2e481ce852b0d7c14a53d9879a4f6a9dbc3bb276d4d9e1e593d8a5ab090c9b34a3f8af228fa0d6c05525a902760d6809c893b103c24e547b877e51ea913c5cb244d523e2e792429a73173c69c53f5878606f29e7c5b924fd4d5601a9354a23f194488f538780c64e1a9b2c07126c94aa611b92a8a71f0f8c8d150af876e42ba809c6db0c820af434086c2a01b404c398872f201908660d782188fcf06c43f341df8bae077a62bc62b18ad30fe3168c3ea7131054a6f531780924c5a9c2c26727094b4624692d090db01cc43651ef809247ba964c3dd2112421496452e187c651b2964c5cb244e074438f81430aa10c4e27b85de85270c4c14952b9877615ec2ee9111276d49ee10f806104dd48ce2e5886910ea422484287e503a650ac15e9140a44f0f743a751e7823a47561e181baa37b086c8f451b58b8e0f5c392907b1a7946461d982f107dd077e1f480e903bd151632b85450895460e2e185dca2a34ae42684d6d879e4fd26b1c06105a9354e41685dc9a9717042ee4d3d86ca0fda69cc5b90bcd34d61cd8d31871e0aa2686c1d32712041a683c5c90292074267fc5d10eaa17aa677c5dd19d345543a74ce187ca4e3a665c15507ce0d22663c3a1072207ec1544cc585a60b5c04f93ce997f0edc3a24c5d98ba13aa65dc06d23b5329e02393fc993f16f40e44c858ee6074a631c0b1037931768ed806d09c9316e347870098af0104151820c898f130426385b6989b189ca4c4777805618ec2bb80810eee463c2af949a98930f9c8af4c3f808e10c2614c1b3036a313260fc62724650e7603884ed0a82523a10ad27b04290096012839d17e11c2e1bd826a8747324c64f8451192d0e76a768c8f194e06cc0d781b5073a11341d194c1237a031466384a909960a2462d8c1f03ce008420a8c630e15307ea7681b5035e0e8ca6080c50512329c8de84cb0952331c1ce844d191e06c460f91db297e0acc64285ab1975307ea6094ed194e331c1ce844d237a132c62d81b5035e031414484a9191e1c2e61f85ab18510e8e1ce844d29da329c033806500c253048de8cc709961c2c964439da98253b41ce8ca7198e0c7c1d1923f00ce019403092c90e1634e432494a48e1706d40d780c5051246f42548ca7198e323c62d85ab18ad0e8e65394ed036a06bc06291bd0d560c7c66383a329ca479c04980910e161054a6f826d06f21c54657470ba37a329c0da81af018a0a242548cc7073a323c69c8c5b197e332c69e85ab8c3a31721d1d4ed237a329c0da81af018a1aac385439d983e16ac0338485082a53b4a6f923f0896150494383a3073a0d4a601c0910126066c136470b8e1619da2d5c02517e2300c2d58ca729da53a4a60831f19163124a608c8f194e331c65f4c49a99a352c2298d349807312465145ab9892323c2da85ab089a307c24594ed198a34346a98c0319de139c631c5b50b5635b42724c0399c206d40d8805d24ba318c60180ea99c301940308cef24ba318a662cce11989331e0d781b5198d338665381af036a5304663c2a301893316a60844d191e16d42d58c5b232e32fa62bcd3119c2497462b4cbf835e06d406384a9018a0a242da85ab0b4616c40d88cbf0c2a31746638ed70c764d1c4208c2923b64b6ca5184e4997f16d42d581b11a6234d4662863b0dd2185c3358841187e4b6c8ed8ce1059a139265dcd3118a23382642c5b50b56168c2d88cc71976314602e8c5098bb00d46424c5b997e33fc01a8d0698930094624848f17e131266539183293930fe69a80f718ad30a676b80f71891307e0128bf08fe300d430e918a8e1706bc0da80c500971aa40634025994e012c012844d23061c2ca4e40258e16)))) (q (q (ReplayFast.packedGroup 6 0x1bd473f4bd3972e0f4459f82e51df63b9c11c823b07ce36e47828afd01b6568c2e582b11a1a39dc5ed87a500c21e0c623930902021aa45e98efcaa0b0f7c10254958d521c02252d413094a183a66cc49f188908860309504840b0814ad78b532b9e266c4cf822104fa0db41b582231472525459f875b2b3656b2102d5af16a6573c4cd899f04420bfc1118225043656b4aea8b3f040a528c6c5875d19b156be5a995cf04425764ad78220abb3549c57e558187ba172cac0942aabaf0c840e155cf86d2573aa4ac3cb2ab25252aead5ad0e7a1cfc30755d388a6384aae8c6cd0ead549e1ee9526a92b525404755cfa5360882ae6c2ff0691572e17290a4ab8f1e340c3422196a6571c5cb822105ca572c787422196a6571c59f836b0441572eae3875aab9313ec25d55c786d20882ae2c5d72b81012e02582a6ab83457c0349092ab330f2c09a80bd038555b604795590072070aab1cee71cee0afc784514d9b72453471f5559806e023a997ce7d180209346084d8b8796362a73ecbff19fa09446874c47a2de476c1564c45887e174c272422196a60f2c1ff899f13362e5cacc932f03f60bfc10f822126ce0ca473e82750c42556457e950501b636946228e77188e03e4ab183ad1c62183c01f8707237604341a6555985fe4d9c0fd82750c420f2c1948b5307fe266c4cf81b128e25564ab18bd70b1228e4307856b0e0e1c947ac4e7d96a64cbc1e59599043e0ffc5cb82612ada2bf4a8280db1cfa39e439893baaadb07ec1e582ff06522d4c1ff899f28e22f5caac8a390b1215ac3ad8f5aaab306c417f812b213e16a4aac546b81fe39ea997d59907960ffc5cb899f167e0b946468c8b05fe0eb4997834d0cb2089c035946b1cee036c57e532f9df60bfc03782270c9e3c1412382511d9e36e4101932f2ad956661e583ff172e266c4cf95c103f609ac13682ff06960d249b383290c96566403187070c4200e4010860f036a558aae1c037012157061e583ff133e2cfc1728c8d1df6322c773823905fe0d246dc80632ada053caac4bd389622f4aa89c5d32a25362e1028621065533666978d8b048e3362adfc0612b76023aadec061012656ee00380eaab7313fc33186f0ab6f56dc12282391d9956de6db822d1b6956d61ed93e8ab3701e460e554980ea040405594272a9155b61e580632b36023a3a4c3c30d1e1aa43a4956d17a5566e101959aab670f2c10181350651568e1ec95a2ab6300dc15355af84fa03a416847538e3e1d4aad6d0b5216206d401294c100421a3c06094e2aab30f2c1d69559026646eaa93c27d05a243cc06886b92a4e535aad5c22505a556a61f183feab4f02dc01055a5801e031a5a9c3eb16a5568e35e82b12a4f421ca154b53aa4e2d4c0d795972169568613e9126a9471a9ca51512787d2449aabac0bd054d4e4e9c98186aa4f0f5c1db8cc7197e21d43f291412a4e0fcaab8c07b0afa0622aa2c20f0e3e050c1a9552b89661d1aa77c0c30b7a49fa5d6d2770a9d2d4e85282fb2a562eb45a994ef157609f4864868f076e55d2a95d0a505ee331caa2959f14e20edc1eb95710fba54ac1f9559f87ca09f41e581fb06d6086c15490f30dea09b2aa2c2ff05ce0f2ca7c8a8f03f60dac1db954506515676a388a4aab3700e419455998602043419455978eb632e2acacad905622d7a893c6cd224d564e8f59092a7b31ae49ec559185e24292ac7c71f0d721d4aac6c1fb0555519627a9464aa27544c2a7558b887e124aa9ad53518c556261008328aaff0fbc8c883b51501550e1da8c62998f0db466353d981a2490a852c75b1e1d331e9ec8cc72afe06bc1e6813107ae0bfc1f283292a860804a139305214a03242d082830759550e1db95152a85561ea748882ab0b10fc274557fa7b2331c1db83d705fe0f94abf83f505e2545410d91bd0696332c0a1871f15b2172cac1d2272b03421c0e8557f87ca1f6c3ee9089210a1e54a9995570b9655f6913939303a155de2eb86cd2aed55ee3ca82f12af31f741fa557781d2490aab5c1eb2a414f661e58cc727b21d7465b956b026255dc5a981fb25f155de68e90b4aad74f64663827d076e55dcab553d98796331cab582f72af206bc09882ff07ca42d49ec83290e7a1cfc31781e503f624ec30786c7044a43caabcc3d707960edc17f957903f6086c8de8329031609aaabcc3e504fa29c4ab8887b0f4254cc5649423a856508ca6b556b998e3234ab553dda11a4f72abbc2fb16a653bc55d90c90d1e55d605595738e8e43bc9fa5571a11a1e549fa8747015655be3479332aadb21cc1fc8c62aad7322c85a4cc7998e2eb4ab4c75d1e1d331e663950d2acd331e17f83cb198e04c419481fb29f2559e1db956587ae550a663c3b72ac22a3c1eb955107ea53e4663954582325512ab1c73f05020eb2ab0c3d32abf0b9caa954ffa11a1d12158c5cb29fd054e0a982b0aaa70edcaa1d4f507e9331e0fd83cb2aa60ca44398cc707f21aa4aa1555d80c2024aaa9c3cb03f6554aa8cc0c32a31556e52f80db151d55661e583ad0652080c8dd555795b2516c52f555596be516c54751eb81ca47aaaa9c32927ba331aaa8d4390fb9553e17e87d2aa9b0f640e9554ba11a1d1aaa4d439154949960739264a16306cc18090b0aa8f0f0caa2d40f0375548e0719522a74715dc9d15463826a518aaa1ca8f18c6) (ReplayFast.packedGroup 6 0x7940f3826cacd700dc06356698d264f0ab33c5f30da559961f19663878e1012b1bd6370fb559861eb9644acbf1f6cb2ed08527d10b6e844908529ae50ac06882daa7d701d40f693ea85b71ae416d565b90f64fa2b2cc3e12819595e35c82d2acab14940e856538c9a183ab28d0852805593e10d90daa52f0f9410d836f2c9e1e9c440922728561c7c35c9296ac9f0dbc1ee85cb29ae074406881432c935924670564da1c221cc1fc81baac970b4c1b99649874246f2b19c3e52c65591e1eb90e5a1ca1f74b22c35b07e5590e18291bcac830f541fa56358c5658d2b1fc22305a158f613e90d5055258ee02096398c4a082ab1bd08929ad58d601d820aac674224842957d0742508a163c27d21da21ec3d0942285870b1c1c382c2ac631e7443a90f8ac5f43a49f4562d8c4219e42ff8714ac571e7c87c5625ac4a4382b14c6cd0e0106ee1dd8127037543b61e18795211a43b2a11c3dd284543be3a490ef299943b69fa90ed0e8d4c6e024931aac4f188438a562590e60fe49db5623801200440475573878655cab10c2ad05524ce60209338ac3f006400580c6ac3b010401f8328ac3703d46dc5619800a04e2b09c32d008a0caaaf1c03904d5564600780050191559600d800d0189555e2e583dd03a1535e1ee94d68f9b19b4220849480df1f3488d806ea6ff0f349bf550d887e51722d3d5f300760ca2037c06f272a169c1b596132149331e22693548b4f331c9ca806f0b4e543456c959115f954363e683e52c35169e9ca87cd07ca0bfc03796132aae169c56c8afd16eb0f04ab245a78f9a0bfc1f2806f2c262dd41e083cd00de584c3e683e505fe169cabe82230fb655b42f8950d1b71555eb0c8ad915fa555c1e095e2ac332dd4abe83c10f261f6ca2d85f115492dd65ba83b707aa0fd4abe87da998f4e546638afd198e1f341f282ff00de586455283cd26fe586e10d85a6ac33331c0378b750f9a0f9417f945b2afa1e4a9bfc13126fe509a3ecc5770ae6290225fc4bf0fb245a28dbc3c5236d585e366924289470a0c05c84a2ac2b10fc5d6c5d317590d0e0748342ac27545459fcb3f16e9584635c80d105a92cfe1768b3eac1f561c3a8560d850650a2b05c1e903ce0b4ab02d2652c091bb63b786ec904f0f0417a8695104e47ce8f98742a77350ac1ee85cb277157ce19495f304111b3e36786d10c1d17f62fe86aeac131ae4a15560782ca057c010560585aa51d41118020aa071cf4a814b1d807e010419747cd80de1f3458e83692149580e6e28db7046236d2b00c4a72a1d543651c8079167d2c7658e83752a19518e2de83cd28c557fe33a8702903f207c29755fd8a1e16daac4c3cd026a5622ac9c5d72182564aafdc3b307e957e63ed8d3ca6ff57cc9bf8328abd74e543ad47cdabd61f343ad55f781a21ae498747cd87be1f341e683feaafb172c1ee957cabeb21a43a2557da1124214abe55f3865218bc19655f18e3e155aaf5c06f0132543478754dd85fe53721c6c38d05615436a8695eb172d0e363d3838cabdf0f043a255ed81b64eeaaf5c2e705c22dd2af4c8810f4e341aaf3c20f069557961da85f10fba1e54a8255e38f2a1f742f8c3d707e907ce2f881f2abc30d9c03c8188abbb0184047557f808647b23e6c06f0f9a57745528a8f198e54341e989df06ca15dcabf8f170fb6162484483d3056251c452f55dfa3b600148f655dd8f9a01bca8f8b7516be0ed4a8683d32bb755441fa55d9895e4d52aeac3db0d7a0b12ae7c3e32125572e3cb878d030556a608e9546ab2b175c921555b8bae427a3e6c3c52b521f32aaac3f911011f36037955507b6556c1ef959505c209e4a8f83db14be169c158820f0f9956560378a812a765652aaac06f2aa9571e1f190dc9f4f091c7d35555951e503caaa555baab6036ca0795568f9b1f3416055b19bc2373c1238de4ab5f1e4c1ed908905612c76ad782e105ca2c72ad7cb2b05da2d7aad3c2fb07ed569640488130976165c28d50cba1960fcaacdc03f238d4f0e27d82eb07b61af49e153eb8cbe09c29cdd39b03113e268ed8005237d3ddeaac80372b4937466e88f8927d637d26e8cdd1047a09247bb5583a2362bf2aa4c3b52a0b04740dd541782b2505aa7cd4f9167e0b945cb4f5f8d7a3d7a6efc6651fd537466e882311bbd4e7608e939c96a70f2c10195748ebb0f2c10195b088070f8c20145a78b960f7417f834b2b9a081638f81432b0501be10283e500dd02a62d380b701511d261e18c6286871b3416a4221ab8e1e8a037c20504420ce45a99505172e01bc5ed875d05d63c3a037d549079608141cc834303f60ca41cd90c9007e0aa41108b532a0a266c4cf8749154a04b405b802100d601baaa4c3cb040a0e641a181fb06520e6c864803f055208845a99505172e266c4cf8afd2b46087c5ed8749154a04b4ad343438442083c5a99505172e08141e88b3f26920b941f38afd01b60ac41a187a52a921f2c51c82c700f21ae4274806b01d647c400385d3011e2f5c0a48dae80df01bc41b554984422d4ca828b97040a0f4457e80db05620d0c3d087a50f2a1e0cacd9549033956b639293baab37046409891d5154955265a9954897a71104274422196a654145cb82212b960dac59f4221840a0f9c1e58b53040a54145e981fb04da0e6c154826b172e2bf411080db2b4639dc73a8bdb0576)) (q (ReplayFast.packedGroup 6 0x5e3e1d380250d1e0e54156535f806a4d7a662d60b19890a4e1dc8292a8a3174ca28545f8b96517a43bc5c710ed4c1e0a19306a55f01a4957542f80e250baab5c3cd2a7255ac19850cb876a432abc6c3db120548ce1e99232a2af170c8ab85dcaf171504bb757898bf2181c35a573d882a079cb9e57879c12119471257858af62792bc1c32b26b60ca2bc0c3bf03795dfe8b48a78aefb15b42ad89aea52b079c94a50cba19606f2998c12b26615dee2e285dd105a4214a1556e181b65b82bbcc74710e6202c8c14cef8b8a0f74677554d81b65532bbbd70b0cf55dd62d485b309d55dce37c84e8aee3174c2a75525987e5492b6bc5a52dad5dbe038844aaedb003c00280c4aed7196c30757698b8a1e4c3ca9089105e074c07b85deae23010c216546ba94a112a7cdc3df07fd36967cd971128d63692a5fd4bf08551296307828109495d9e2f9844aadf35be44404ce999d2177abb2c5c328215d8e1cc838f0655459e0599166aec3170c1eb83b322c95d7e2e183d722c95d768b083f6aeb7005c00480c8aeb312d47235757822204e2ba2c1e52e8955061e582a92a820ab2baac495082610843074dd19ba20c646878bff047a3372997c3d722b139f69978e7caea716a42d984e4aea311cc96a574f9b723c1411e8ee6ae9b11b481054dd83625372ba5d1cd28e54cbe997824b049e349aba4d539038d5d1e3b994d6ae8b07a415456ff87ae0fcab71d6e305ee5bfa2f8c3b70be15d0e31586b4963b2c748eb57418d1e0092998c50f26615cfe1738b5aa8f751ec3ce887522d15cf632d869eae770574ae656db89fa5b6ab9cd13308521d94316832eae6f52b437f521b8c4e486c35a57358c4218941955733a11657eab98c5710ab628dab97d10f0e895cb6a1c882ea97f0124a5f572bae02311a6cfcd9f1bd603f46fe5729924e0bc449857058b8633ba8a6d7052299527e2fb949eae4f17643ad5725879a55ac196832b03ca54e2b91c5bd099d5c862ec95eaae3f0f74a44570b83ca5c2ab8ec0b114a55c6e4b382e1128d5c6617882e7127d5c5e568947b14ad5c567828ee704763beab89c5fb0c121ad2998c301266152462f99490ae233e6c07980f71b81001e003800501d55c3e27c8bc8ae1b56dc6dd8ed104823beab85c1e704d5586e81c904b08c2386a718c35507e503b6718961b01da391a97ac195031e4bd2076c0ed1b81586e07880f51b3956c60338fb38076024a718ce7b1c6203ec6d24f9b9cee586c780429b8b8a0a6c0e84f8f816602bc52d4f7d87aa54b218ec03b2ab90c6618e83189ef73dec7c78f7d04620924ad84f8f9ef6094411d95b09efb374c11e8f789ef73dec7be822d048a56c27becfad045e38027bdcf8f1efa08e46eb4de3826604ac8f54dd59f36375411882491bc537566ea823d1ef53e6e7cd8e25045e3ecab84c57b0af227fab83c62d0e2552fe1e58043008e52fab7ac6370cd53e1e7c396f4ae0b5c1472380f91b815c1607e80ff1b395c0e22585ff0a25055e0ab85830a9d5c06034806b2b995bfe1788abcadfb08b476756f385c22e52b69d6d32de554861e681af21ae54841d656fb857a0ae477956f99016177ab7bd0ab07ed5bd656882e115bd5bceb7982e505c22c52b79cb5705da2c8ab78c5ff0be61c4ab75c1e503d65baab77c6a929dd52e60fd94b8addb5bb417382f7157d5bb656f82e515855bae30685fb2a795ba665f83b721995b9e84691689f0f0bc41738acc9cc339841488f86adcb17141ea8c84adc72b0c1768ad0adc30f64a4456df922a45a447e56dda8662b42b6dc4f916855b6627c8bd0a24b17141ea9124adaf16b42774ec385ce0bdc4fc4e9f9d8637cc0b78e9eadab202c2f056d385e20b9c17b8b10abaf0f34aeb56d185ce0bc450456cf87822d5a8b3c69b0782459aa11d085211209f41f29422ad9b0044002813ead97182c2fc87188f831f04a0e46ed8dda21fab28c3df08091f06b2887c0a3c345d432491e0ad270f0c3ca908d27ea1d1c0559692ad9347dc10381c2ad8f0eb419a82d0ad8b052411056c38c5e1c52b5cd6972d72183aaddc0612b760242abac1fd2ae95b0605e812f03855afe0c7915ead7b00ec04756bb802e004407556b99a26006c07556b789c21242b5ac26d04d6023433b56b3828607520dcc3bb03715ab60d481ab14bd590e2de812f2d59053e0a79642aa330f3ca8c56b187c64c2a158c3db05615abe1d894f52cc15ab605f81c4ad57059c0ef4fd989ea3f62b54c04323ad5a9e28685b6ad4b5644ae1470d8cae1c32394c7290aad5a8e03795e98d663dcaa72c6a929c9579e1ee95e927d108161f2821b07ba172c8de8205069543de87b86872ccd1d9e3d087a50ece1f2c17e95e705814bb61e492ecad43175c0d790d70b7a086424f90c32b255a7e10d8373199543961dd90e4ad3b044c2db569b854e1a1cb4cc62b0d595a5e00c801301d55a563598f0aad271a3c15550ef878643bab48c0c1054d0b1e1f083c7058d5a3e10d83e52a4d4a4e2cd9292ad1b086cb45c3e521e5583e1eb960ead13390478a80fd1df55a1e17d93caad0b005c00480c6ad07005c0634477883a11dab40d089210a508ab3fc12327c959f635c874aacf70ec4b30567987be5032b3bc43f092d59d61739535876a54d2b39c573083a147ab23c3b52c8d59c61de94ccacdf0d6486593b6acdb) (q (ReplayFast.packedGroup 6 0x31fc3988d950a865f12028c46100a2485436a97c91b2d1ece39e952e8ef71cf4b6144399a8a10e40b6817b02ea31cc3d98c7c8873351468084610c76014411484390ff61fe43bd88450102453c41e80271866350463997d9864e315abe2c73d2f8934be36a8d2eaf8b1964396549bafb633da912c73d22f110ee21d8c869ab35f6c60b443b8422356421d8c16a2f3195c29f872c88775f6c21d4d59a44a5f646ac8461009e45e26acd7d90f6a21043db9113244a10ec114873d1ab25f14a4d863108261cfc2d983ab0b5216840f28d5b1afe1c343978d94af8b5f6cbe24d59afb21ed442092250c7a10ec11497db2fbe34b46ac86131a2e356c6c780f908fa0c7c6204d599ae211cc33586e91ab15f7e21d97db2fb21ed442087b72226489411497c5af8a5f7c239846d1a6d5f7e31e866b2fbe34043748d36afbf18f4335804f005652cc27d8d091a9a20fc07997df1add5f8e68492a9243a5f866b78d4d2fbf138462f57db8e7a526abecd22504524e0aa4dc3232d854a863298d54a44b10ec1328ca4a367343c07f8d688c8b03e4687443bafb232941cf83a52fba079431296532fb63244be582110e7e1cf4696860f087619126a8c4671a99191668280ff1a9910ee1cf83a5069610ec22a82290e7a0e5c1cf872d0a42150c0ae864519da06044528675223e33ea322d2a1236510ee114873d19c6191c21d8d470e5a14842a18d51245e4894a4d443b99c6191c11486450f721fe402887250876116c69b57dbafb208440f28c110c4a5f7c69697db18095f7e1cf83a52fbb192c1a557dbaca6301c5fd82292452301c2278c0aaca71cfc39e84152ca55f66108865f04e55f5e39f85b3075616a42d08d471a66105438657d58c625f4e39e8712afa35bc46954d2faf9234babe7c4b5083d5f362269362af970e941cf8348af930e5c1cf911f87fe1d626a8d11f181a354422a8d3aa23f447c602845f1a65447e228846b180d08461cf83a504b2098c10883489b23364469d84651ac93646234846f1a6d348e31885549a4335cc3988d22842f351c3988d1e84230844226826304b20e7c1d282171a3313b41a542178422085c226936319f333e422c84651a6533e66a684531a6d085e1338ca48423099c10b8cf90422355267cc21704ce348412c92db19e1084610b8267045234843da825919e2343c67c8c65057201541084cf984ce096410b8d0f045234843da8cf109c23614673c6430576084a10bc26304b20e7c1d2834904b2085c31a863d223e364210bc2291a421ed468c82171a320964690918f19f210e46734cf984b2098c66f97c919f1447e12c84150e7e1cf40f2911f0c1d5f2620a873f0b660eac2d485a103ca1c3488fc62f19ed3466114826704b2098c6908d190f6a1cfc2d983ab0b5216840f2911f2f92105432b928709da1c34696862f19ee4aa410982bb18d25adc65657c984b2326402e8c86af8f33ac02e8d4ca23f0e941cf825904c60d2a68cc7b519ba33f43988d190e6a342c943922f1a09348613182671a42343c67e8d170c5e1cc488b8d189ab31b7468286531a293486420826304b2099c1148d21194934b639f873d03ca104c318860e9a4b1c341a54d218e7e16cc1d585a90b42079469084151a5218c43868d249a5334a466f8d1f0c7a4a9c3748d229a53105439f85b30e7a0eac2d485a103ca34a4386860f0ca634b43988d469a5b49843988d929a5318ac3178d290c7a33da694c83d1b1d34866948d2d1b2234841598d5919ce338c30a934719d535666288d33254e1ba46a64d219b2235646908d1f0c2a4d1c6914d918c7618f46734d598e7e20f46ac86510da61b549538d41223e35226acc7311a8e357430a93471ae534b639f873d03ca104c318860f0ca2349267cc73119f1349669287350e5e34b2692cd591a4a485c6954d599ab21cc46c04d59a42e1cc46ca4d299a5234846ac92610e6a34cc6ad92171aa134a6be38d291b225f246a192170e6a35f2be4c615268e35babe3d2612f8e4c0c67157c7a606337c67b8735242e33b2be2c6151a895f0e032825d01255f0611b805d04295efe146918aaf7b015411b82b90429395e1468e56af77019401d825901255ee619d8c48af6f0f240e157b5889e12bc30c84390002107a10ac63d04293b36b018249047a3b32bd9c56f23050b161fa838105895ec635e9158af5f0f542e291649a370f0434a8d1aaf5b171468d57ab8ba20f8c8af57a986fa0d3299cc3232671485601582510c764854953524780c600e492357a5af4a40fc80f846320895e96bd29033089e4152bd2c43308ae5e92bd3c7b5245d522e0308090a367191c8d94825896a00bca458824af4b40a4228903e83f300d40fc46bb8fd21aec3b0507b87ae171c83d85f0af475be4a0857a1871e0e44276886d06915e7e2d285e6ad9b5b34a1854e1aeda5382bceca4f0ada290a674c5c319d158660089618af3715ec2f05231a3aa48c40e85637ac6e0fdaa79d18329e620baa10c85f197d12b62b785070b825084416882f1022423428b87450e820e0c25687d4af330f1c14f57978cde1bfa8aad42b22aa1782bcac3dd27d159161d89644af2717042b185dca85b50b487c579180d6521aa35d46b09d137561ed97049267375449954ed86e653b23bbc0510eed136611b84d8829f0dcc0a744038792100ab06c0e12c19) (ReplayFast.packedGroup 6 0x3074422869103ca0824312843b1a661c346108d57095e5d4c39f873d0c92183c4e286f91ac13086348843b108a354437d8d608e1b1a44104843b1a0a307442286d50dce35446ab42098d22082464c44398b6616a48cb4209983a211402881e5041210e43868c13180a335c3158d5118862fb41088bff0daa18dc6108bfa9887105460e884500a21cfc39e81e519ae18ac6a882110c1e1b5431a8653187a345467a8c21846e498a424c4150e7e1cf40f28d411a8618ac329860e8e1b1c3420a88450e7a07943d98d7f0e5e363c6ca8d5117de195ca09470d807601441cf83a50d3910e61048c1d00a2360c66b8c3901fa343a104c209194a10e464a469d80ce121494380952426066c1a644398872307425786e30d1e105442280510e7e1cf40f2869d0ca6183c317870c8fdf066c04a470d89c2345c07b8c688d3b33d468a86ff046e2d32104cc1d0412301425786d90d721a3c42280510dfe2d346ac8e7c8413307436c86b90d1e1054422821700a20e5c2d081e50076019c63b86130d3a1bfc38684af104a21243f782090c5e3102424cb4d0d720ea41cf82d726922e9c15e8c4e8e1b184c03386d90d7210541d48397073e168438687ef05ae31649a497bd19c51fbe04f91bf011e008409481c68e1b1a3c1d48397055a30cc259828f17051a7634e862f1a2d1a7660e86d90d721a3c20a8845042e1cfc39e81e50c1e340437f84af08822f82104c69103ca1dec01d805104120a242d4841503ca168439f85b307561c343098067183a12bc34e88490fde4a0c9738c4300661cbc6398c21090a496a63bcc1d0db21a3c69f84af1a1e1ae442282170dfe2f842428c770c5e361a63bc217108a2f8435c8051073e079410894c519e243cc15d8ba698d7018c99f4c538d223262618c237190d1dee3bd97d6983b35c43488d4d087635a420a873f0b660eac2d485a103ca18bc38697db1a412fbe39f97428d233274348884500a21cfc39e81e518f22fbc31286491a26183c006932b0416314c8ba800d07520e5c2d086f9055a347407b8c6b25fa30c460e9559214e46fa629c73f29752fbe63c8691086601446298d0f01ee319497e8cf1046a08cc6088d2700c25af45f7831c98a731e462984330b6616a427386910866014497e8fb3008233f466e824f049a2fec63b8cde99fb0104348843300a208f411b823b17fe33f463bc06118ee5af27d9cc2f046e30b2629cc790d2203f407880511a1e314c97e8cdd047a08ec5ff8cfd080e345a627cc6518a608dc6274d518e7e5a6269dc5b323bd31de0498bef83361242348c691192924d602b92668fdb1924ba947618df25d4a348c845081a085c028873f0e7a07945f7803318ee18643f686251a7612bc5a18939126a107c30787e90c6a1924325866d169a1b643488d930e421d8269dc7ed0c4a34ea3f6cc7717de00cc10b87ed0c5e361c6b88c7fa5ce43f463f47ed98ee18645f78033108a085c028873f0e7a1fb46a88d69095e24e420f8b4d0fd21b643da8d85235648bc6784d518fda31dc42280511a7612bc3718b4c9a771cf469d47ed98ee18645f78033042e1cf436a87ed0c7619ac421911325ce34ea3f6c6d518ee18645f78033108a10cc10b80510e7a07946b484af168624e420f84950fda00ec423820905124904a5e8d8498ef1cf463b8d6b0c5634ee3898d7098ef1ecc63b8d3a9a8f014439f873d03ca335c3158c390c1e19b43564d3b80a2363c63c92e91b0d31de3d9863b18ee498c3748d1698ef1ecc63b4d2fa3565d4a63fc63b0dc64a9a63bc0511b1e335c6204bef97de3272017c02f2f9d2fbe5f78c7f18ed347e07f8d1098ff12c4257805126e63104028937319ae363a63bcbef108a10cc10b8051168631dc9ac8c7f092931de5f78051108a085c9b9873f18ee361c31d8d1f1b1e335c31586ad18821b549314d1f8c2a18ec371866b10862104889918f2f6931e6219975298ef014449c873f0e7a0e7c1d281e50c4a183c32797dc97df2fbcbed8c7897df347c39e871318ee01441cb83a5065a082c01d804117de03ec6104d1f8c5e31e263fc03b0642065463ed623027931cebe98d7e986333ec11a8d1c8cb30aec5924217889a19646189133042e315662a845b08aa34da62acc0b089e301210bc659089a30c48998217180e35446994c31889a4d8c422c0510b6616842688cd7099d1eee8cf8c0b08c2353232cc65900c216a410b85b309cd1dde6aa8d3f089e35a232cc44d00a23eca10bc44d0cb21eec3bb884500a200ec0338095186236440cd9287042d30c63dd8d230eed2cb615d8b2c908b10ec6918d3e907b10ec8d947bb8f7610ec32c97cd1a7d1eee32c844d08ea4d8c39e8d3b0ef645e46a3477b8e62347cbed8d448d3b1a0436b869c8eef1964be68c048cb31964232846d089a302c02895b083c71eec0f14659994a10ee0f286252ca50146028843b08730794108862f196101460288c9884b700ac97342118e7e1cf420a976a80a30144108873d04b61c4c60b425b842201443178c1680a3014421d825b1949014621d80511a5a196421c87312faa36522a1c6e90dba345221cc43b00a234b412b97d080a3118431d843b04ae08a40288cfd1a3e34ac3bd820103f610e469792a6887300ac4219113296612a407c80f31862475c62a40518876095c11484390eee1ecc6bf805102ea))))) (q (q (q (ReplayFast.packedGroup 6 0x105c20c88dd131e16ec94e83d70b6e243c2df85cd285626bc61c88810e4a1e9c7ac96551e8131fe35c870d8b9e5322104c3a3082a105c20985a90412325465c8c991906327427280350df21bdc652870d18fe32a2649c5cf0b6d213e2fc860b0e2632ba1d1c4150826213c6808c930746325c2278d0a9a03105464c8453089e0eac6524c939926213c20b84190d02178c2f285b68d03105434083ab0a4d324e42784151e8634b42288d0b1eb5213e6808415082632547998f231926115c67e8f268f67104c3208f250f6619041d5884f114b114c7a3484f8c82105479a43ab882a3cd47a88d0108aa113430085f90cf619dc95f82290df63d2c6e08f011e9209a413382610c323c5476b8eed006a017484d83aa8c831ecc22686010bf234fc320867a8d03118c2278f368c831ecc69f8d2d082a104c69786d50df21bec3208467114a113c79d8dbf1dfe3cf430c826904ce3c4c7698035051a34a41d54641845234fc20a84131e463bf47968f2b08b619043408dbd04c23bac02e82bb109e487269fc415082634fc79184591e5134fe22784651e7134be69287b29a5b10542098f33089e3d0a692c44d0c0217e433b4c1d983a10542098d249a5353f49204d2788da574a692cd251c0a115c7034d2588c611447094c1d88d63072690c2ff0796501a68fc36d2e751e663cc87489a3b4fdca694d138ede1baa3d9c7b30bf2182c3898f4c9a17326c64e8cfd1ea134162c985de8f3302c43cc4d0188263c9261cc6010c161cb23d9c7b3187133f62f285e3218130e62fc860b0e26104c7974c21984250e44178c3899cb0f142024c398ab2460a3d9c8a50f6650e44178c39184215648c18ce4987330842c28c392b5222aa610c60b0bf21c4c1e184130e8a21cc1fc93f501fa3f246108fde99cb593463c4c398b7230e263cc06f130d31de2598f2a98e7170c62cd72d18a715bc2ee49c18ac613e44e04c4f87861e54846952b27e9310e27c8914914b12c425795728f6722942fc860b08261c4caa387b31ead26ce08c9546914b229429086010bf2182c389872d0e4a3dc2452c559188626bc45289b32e5a1772621c5c7135e310c452c5812b522292621c5c3136530e620b841328e6134434780ab2ae5308628a9546983b1054209847108be405a60cd2732d71300601b951086730ce49404bef94ce04744fd4b2d80ca482a593c6170cd52126b858930908b0f249d4483d878242da3bdc4b11a9d00be30c802e8a4f1dec7a98f4508b23cda291c5231d6a149c7a045238a4a148c75e47ed9d321ece28a8f2e8ef71dec7a3845d1e691dee23784571e711c36652824319191a4630b8243268d10ee34396670d590eae146823f23150c8e024805127124dd211ec48926c5014602887b31ae1085e1e190cd29a5014610b82090c62104c39f873d0aaa34bc1048631042e1554ba9820926d218c410b91810aaa08f421d8d2d00a24c5c2d485af0ca215341918d7b1a1633b46c086a90dd208dc3928b508647082469686510b52082431882170aaa46042d7854d26d208f421d8051262e1cf43898d5b1b1e345c6ca8cf70d521ba4291823716a108f610b8209047a123465242178d220144104931b0646085c104863108261cfc2d983ab0b520e7c2d083a503ca1a4460382111a49085e219873f0412104c39e86311a5e085a322c5d90ead085e1048d2d042e1a4421987ed1821085e10b86450d222ffc5fd8c15046e4c0a348c43b00a203fc07d8d1119ae30ba322c64501fe3232322c2091a5a1944028931b18321cc460083238646305a21dc2091a5a18d4318821700a216cc2d481e50d1e191421d869118222ffc37186130e1a301c272865517f608dc990470d97fe30441d4839f0422194c5fd86ff182a0b4c11b8b2c8d23014410493170d1e0ea41cb82ad0e1a1a441048d2d00a24c6c02484130b6616a41d285af03ca139c3688061013e03ac047913d1bc6054c08b470daea61a460288209090256c221dc2091a5a10ec3f646458c8a01d41048d2d0d2220f43f6849704791a4611e865f0c8a01d41048d2d0882125a322c2091a5a191432a823d08fa122431a80512636085c38686e30c261a443358841231e03fc682906d19b91c361048d2d0c8a195411e847d0912085c6aa8d0f19e208d4914469180ea0ea41d5839f1cfa093c6e84645841208f423e9752847b4d8c104c1e518a608f4108862f0412307407f8d1684b715eca79423d847a314c21d8209183a085c32286e30c26096c6808ce32f7a013c62c883f09c2350a12dcc1d047a085c1048c5308761914371825b2226210ca4b8cdd049e526c694464581fe343a11ec23d0412347c60e423d847a314c21d841504123074422821700a21cf40f28cd70c5635445f794130422194c32284b1187230f46178c2d0c2a3392322c1e518a618ac21d86910ef634fa11ecc53108a01441d4839f03ca19146a088490c561ae41088d01047a0b4c67182bb164d19163868c530876105410488451842360c3228d46984308240158c53183a211410b861522fa1fa488987b5108608f46108d5118861b54b7a4c21847a0824610938319e5308662981e5042218bc6c7470d908a085c0288b43047b1c34629843b041207946878d11047a18ac1088cdc8e1b314c21d84150412211439e81e5049e08d46c18cf11aa22fbc32d94128413) (ReplayFast.packedGroup 6 0x406420a800d082623841e483e322be3ecc20286f9092a4c4c87c837512fd238627c86410f66238280cc4f909fa26aa693c2cf082a104c69386f9205240fc22a8e2292d70b3c35c882d210a25aa200c3c5080122be20a8419115e17540b38556a02f170c3a54d519aa24eda320c5c30c821ae48ac85df202b0dfcb974949851a16aa47ec615006a090c9a04641882e104c3209723119f0b3c35c87b30ade1b346a788ce8c83190416786a90d1e252444087a710f642341678747078223f415886cd128125262e182cf0d7250ac3a883db0d9a240a320c2cf0d1e1aa432090150dee4bb480b89490e8d405e167868f0d52190480a86f725da21a484282cf0d72170c4b5c75107ae0f6c366896a92930edc1e08948a02b0b3c35c88c90b860f043668747119e21a41ed93f09fbf1e54bc04c21896212bc72649bba02a41d43989072931f181c2fc86ae9237254c831490f87a60fd23fdc6010bf2105400a800d08263f7a3e1cf252eb23d22167c6b90c0e180420a84170da60acc48d87fb0f860b3c4dd828918420e142e785b9131e139c34782cd121e00948604c2192460f748ac42cf859e26ee3fd86070bf2105c20989bb12290b3e30086070da6246c3e189230ff6308416782cd2a4d308679d88f1082a105c27385cf18420e123e1c7fb0c02181c369891b0bf2105420b87c30b9e263c27382cf059a1abc79d9527133d243e0288415082633acbe38d371a9a342476b8647045600d430e94848f871fec30086070da6246c48785590d720e1428085c32032455420984170b7a134405597230d1e3cec80b88fd10a60bd43e190f5070e0dfc14c50198bc220b4842942b133d405e20b84132e463cec34788fd05ea1bba7f8c0d129ad1fee10487fa9397248c45e95e71395271602882a88ff71d5c1c289c51ea1078e0f187fa9fbf19e4a7d4fc9905a20bc842908d28565b7a7dbc05107520e5c1544fb1882a104c7d84f3b882e104c2de80c309a1246e20a84170bae03a4273490f8d72181c30086d31e76243c88d8209070a3edc2e1891b1102202c4e285de923708241c284190b861d2ca15871f240a208448d4fb78c0e17e420b84130f3626ee3579722921f446c1048385075626ec48785c3285621ec440908d10160c4c4d5879b107a253a79dc209070a1d5c7a885011e75245630385f90826559435784d29187170c8ac85df06fe0f7441788c329ce24524e2c50109f227127d9c3c907fd3ec624986010bf210542098491011a19e27d7c3b7299934fe1db9162914b34fc20a84131e4a229479a48898f6622227d1c3b52f5d3e561db97ae9e771ecc4784f2b8f66233a693c4150826349ca2c845308c2381a693c4150826405c693903a9dd7541408e939a9c130d6c38f94209bb745841f94c798b123d6a4cfc7b31185259646793b712c9261eb6a887292ef3e8c7f8822b1f6d24ee0d785bd218123ae2bd8563115d22d6028931c8f1f06ec40b851a870b0e1463c44d7882e104c35484d6870b1e3c4cf83b71c120d6c87c93e510ea0e14a74478f8c0e18042fc860b1e563cec4c3878f1f2a376c49d87b311d60f240d78015001a22d404780791b722fcc11582e51b6e3bac4bb4f958bf200349ca8f3b041617e4305871b1dc1261e79d893b272a261c2fc800d0512083479ec1ef05da3b3a79dc36f1e571ecc4758eff87923e6a775c27d0671382670488b5024631e2769d0ab290138161eb8e0488030da42004d5b878a356a75ac4551b89382670483731bb631e4184899f0bf2182c49d82f70e331c647854e0998f2376c4cf835b061217e430587151e3938161d8965f2cc1378e3af96a29bb70a7c1e487b311d5374639290e7244d36567c58f81046a376a1bbc377013136061e4829e9aff0edc9fd43f1877a0fc487c41578baa055a6adc2ff06d20cb26acc2ff06d20f7c1a44d51a22217826a7c3db22ad154e0a1871f0aa5135e2de80c309ad34b69da882e9a5313e42ef4d2584ce082a685c0b31c9934060288ccf1b06363461d92d51a21254e4a989c50d3625824a9c6930d2a254a60ec5cd0a9d26be1f1937a8d030f848ce43ab935e340422b868107563072680c4130d0210547914c7f8c365efa60ec4150826307480d846f202d307622e8457204526be4d78415082634041148d2d18fe09846948d0b1f5e3494bd286d518fe1be437d8c1d24ae40b26a3c2690131342e2098d2d18fe113430085f90cee34b42278d0b209a104c63f84150df65e92685cd2d135e34042098c7f04c2113c7d882671a1634a41148d472f4e1eaa6a3c28d0fe1325e1488c969a5f166c0e34d259a5e34947a94d2f9a5a114c2098f269a5b105479b4d01882a340479b4d299f9e113c7e34d01889a18042fc867b1a01342e20a84131f2a3b5a680c41318fd33f61458e70992f12d44a94c7f98fe4084229904a98ff1164227902a983b413c227902e935f30744d74c39882a106498649af882a104c4d78e091c2a113c70d49af882a104c4d7845b08ce40624d7c4150826408422a9038909f17e4305871287471d5c104c7b30c0e17e410483a30b7216ec35688e111e21c3634984fb1e910e8e42783a30bf2182c8bb8cfd0e2632c21d1c5f90c1653da104c5f90c1653dc10487b3109e1d543868c7f07451c36427820919fa105420984910df21c324c7c5b928e50e8e67e83a3082a)) (q (ReplayFast.packedGroup 6 0x3415682a9013e44aa455c00d07ca09f417f90b5216206d4bc7961d00425c04b1f489987420e4c194489783de0a5a449ceb31b7605bc749488f911e27f41ad89fa911f0d841b28b2e9113048c5f7462b801a18aca4c484f801a30a4a60461b80124822305c60b0c3639bc2578e6c8c3712cc25a90208c17413473884b12059181eba786071b8a08d47784607849e08dc6db4601945a5e4c51745f98262501a2dfc36d266d154e1aa96328a930d8c17b83f683c3078430e803528290b1617895fa801b003416244ef8fb65202006c84f001a17643ad8f7289af0f5c2e18d3e8833460c8b08208882f0d9417d8415aeba5e6a143c3b1050d0e16844908520f2154ca08428786b20fca104c3b52dfd033668a82411829007e0688548802b0bac1ed93cc801b186c0068419041203341f18892801b003420c80cd04120e1414385bf23a203442e1801f105a20cc8448783002a223c49185012d1a23dc17c8079020d007e0668209070a3cec26b4015850e03347f891d0801b08241c2861b001a0054444899f0af633ba00ac209070a003430d8287082a105c2eb84ef01d22224795857b1ba900363008607112e182c2fc800d2d721c7c30d8419050e105400f8015082e226445584ef0ba605ac209c3df0825226645e888f2b462262006c61b115e186c44b800d0e3e0f8c455801b86d2450a006c3e3019a0f1c00f8015001a006ca069294915708241c288ab0a025e6c416882f210a1e544b285c3280522be38f8725115d23262bd8d50915708241c28419117a23c44c4889d8b864ae244bc0cd07c2082420c8893878e1d5c20247fb8a021ece1ed97b08b7f1804303860b0bf25ae42df478587c243ca20cc4190c375e6406645bf850e10542744549adf6558a26bc287082e17742ef88eb188a406220cc0cd078e0f7c1ff836f04120e1420c88731016135c30d889289af08241c2841910e6202c00a800d019a0f1c1ef83ff06de023c9ca96cb0a92135c2df807911561ac62e18d288c37170c1674419802a003406683c707be0ffc1b7808f272a10642df807921f222722dfd3952d9637222a4c88900f2372220cd0f9125d104e1b4935088070f7468343abaa2e20ba1d1d0c5074608fc121822b1f590e8e201822d1f4d0e360d583dd071903361d583a3019a0a1c30386010bf2105430584130a9224542de83c9038e3ec40cb84950cf2437c20c4549850e104c06684150a92559497f454987460eac1048385019a105c20985bd07925c8c8538549038d161e1ee88768a9317e4305871b082a104c2b78f731eae1bec0cb849487570e8c066896b04120e141d588970a9224544b0893b0a0216fc3fd979b105a42141e494032cb225022a4c0cd07560e8c1048385082e104c2e187b3119216f4b9184d10d1e15242ac85dd105e42343a043ab819a0a1c20a841307564bfa2a4c415002a104c24884930cea55621d5c287082a473420980cd28361a3c274927307460eac1048385002a003400d80c501d60f241f08549127215641e097788a930a1c20a80cd082e49cc1d18c4513950eae06686d5075602ac1d18209070a140417a8287082a105c62284e911d603443c24419983213a21d5c413131e134a1d1c0cd050e1054ba580cd08321a3c10483a3004a0eac066896b099a43042e9858688330a1c20a841325fd0e8e1048385019a25ac20b8413129e170c1e087b311ba5c8c49d868f0e8e21cc4058415083217742ac977d18721524bb842cf8af61772066c209070a033480c82cf2f123d22167c2cf1326254a167c0cd04120e1430085f90cf624a41d58559059e170c2ed882f211a43e49a18944859f08241c280cd12520eac2ac85f90c0219ec34d85c30bb620bc84690f9268625fa066c0cd0746181c2fc80cd0d6225bc48d40cd801a006c4d580cd04120e144b7844d1382264c33a848f270a3b5c4e286070bf21ad4167861a938b00540068371011d186e1438413200639a47dc90051fea186c41242cf8c0e17e435a8413138a0b3c11f8e5f192e3f124e2c56f209927064d5800d003603348a649ab80360f241438415239a543a4c9c2870c0e17e4a29496f882a08241c28287082e139462284e90bae034462189c12e3d25ae14384152ea524e6a8086fb080924ce0288cd2925326ac34d894e9207014476b828d1a1123861d489c4919f50ac461d0e922d122962838123285921fe0cb81c68c83090411582431bc916367bc8f85046a374a201cfa504623ef2167c9390d3624a2143c287058b08241c24287858a238416786cd050e556c43f42878c820b3c006801b114a0f8c4b788cf050e0324b318fb30df25c841b782c50bb217e420a801f002a0034209801b011e4a541058d27092a51c451f858d12650a1e467860712de22941f181b1003e003400d97b7220a168409e97212cc6100c143831a914b0b142e18641059e1b5435c84150826230c7a88c9b1e4a3cd464e83c90df225ac4528f471e02456430a83d107ba0f6c1ff89032f8209f419c8eec92df1b34167496b9f92177a470c5c312d6177a43fc2c50b861ae4b7c942b2f1a1d423e5c37125350b162e18641059e1ae420a841709f21b344b783db0ea221fc44088830f961e9c3f282b11886175c27380d111c2264c17382c491c313e432082cf0d9a25bc35c85c307b61d4444087a70562310c2eb887b211a) (q (ReplayFast.packedGroup 6 0x150e01e83970b5216842a18095033617a414f875a8a8718642d783a9073e09742a18d691b0633c414686e70c26138437f8d8505a624a2309cd6901ee31922a1c25d0a8633ac2378ced242e33da2a1c61904ba00f42d783a9073e150c16897750ca6184c31982b918be11bc630921718d118ce006873f0e7a24fc307862d18d203dc6b84613851a32a22a1c3a9073e138437f82d303ee184c2a186e51ad507de2d4839f03ed184e2d985a109aa19645c18b61057636346b784b3187918460d685af019a32e402886130c6618e430886b59dae03fc5fb461180a218443dd8243162e09bc35a884310821eb48c78823000200a49338c068d6b090c35a8d6b1a9a1b9431d8b268d6b090c3748691164e1c8c19e8d5c8c7316bc39f86290d5e1bdcba9463380a218cc18f86391dae2fdc07d8c2a8c730a2c31c8c348c671d8407f88248c2706b40668cb900a218cc35a88250c2633341468d82904b01445fb828d1825184e65c80cd035a18cc35a8ca90ec211cc12786e900a2184c146882504de32f45a497bd0dfe1384625482580a2079c108862d19a51d864818d6a8d6b10cc02886110ec23b5c605824300521ad4411476181fe2fca32cc0510ec219646674761851a0a2c61d46b58f561ed435a8ceb03ce08443168d708d6b013cbf146338b5e014439f873d0c520c7c35786b50dee5cf413786110c66302c07c8c348c670ea41cf82d30ec208dc319476180a22fec65e8cf52ea230b2319c0510c661d845fb80f918551d86145863981fe2fb2319cb17162211cc15d8c148c2335a407f8c108b5f01441d48397054e0c7c47043318dee43da0d6c0cd194a06b4198873d22f635c2198c1ad197201441d485b3072e16843748c9508ca184431986f7136e0cc426894ae866310e41d485a9073e0e942d78037066218e469d82d110da097419e833b0d3a154231cc00d006e0e942d7809f25ea024221cc067087118ce65686190c6e1194374873f04861dec47e8b270952210c3d687f105121ad43138c4123425dd2308c00d197203340d68c9508ca1ba439e861101fe18cc60a8c4d182d18ce0288bf704861cfc31b926111fa210c25487ad0fe20a2435a8627182d18660288c828c2301441378c8708ca1ba41d4839f046e2d2437b82d3164a0aec07f8c14866300dc39f85a9073e1b4c21d86530e2e01840fbc0912d7e476a0d6cc950b4216cc26780cd00a207dc0d68633066235c4308805108ca097c6694611801a01441d4839705521cfc39e8ccd1ad20a3425786e716f22e0c4a8844f0dfe4a843074331801a16842d984cf00a20ea41cb82a90e7e1cf431a860f066233346b4828d095e2542198c1e70c7218f43088ceb095e269a0d6c0cd03ee16842d984cf00a20ea41cb82a9066206b431c863d0c2218642578b79051a335419e8cbc8c3335cc19e8cea8c23119467c8d91244a35ca198c05107520e5c15480cd06aa16a41cf8ccd1ad20a3425786e716f22e0c22784630dfe1cec6aa86b909c2216c849908528562b520d6c6190b4216cc267805107520e5c15486e50662114c2328cf91b2211b476b8903181600d4121882300ce066c3d587af0f6a211c30884b5186a484401b8c5f012a06b412e8cea8c23240c58c924104ba5f840d68cea86631b9430c805104be3b5c2578b7905da01449a08033278a31ba12fc6e50c3200d4146947c83ef01446b58ccf1b061ba401a861d048611946c7825f254e210c3d694a703ed097e31c863d1ed20cf467940cd801a32e4028873f075216cc39e83970b4203340f3864f04be183ca3f920f0c460aa426786111a2e0cc464a8ca900a2320c1468b1716f2090425784b51816484461a433180d616842d984cf0ec234dc6a0894524220cc42598c328ec316842d984cf1ae2119c23187611af65234609476180d612bc5f9833180a20e5c2d0920b2422072c198828d0cb30a3c615433180a20e941cb833114fa46645b346119972033412f867d0df25dd2066ccb90e7e0ea41cf8761019a193427086f918110336326894f125e51fc9078d1707520e7c169864d0cf618440288397055216842d9923b099e10cc066806728d603449088659104a3b5cbf0894119d52096028882519a233d46c689391a8608ac2578b18904b20944a08932904b33cc6718c2d08c620924a0c22b057615cc59246599aca03f461b40cd87520e7c1698051072e0aa44a280cd0cb225046b28467181925062358463181519664a58933051a250432c8cf292972c5c4a08932819b01441d48397055233440668c151afa35bc49c8471162d24be4a7805107520e5c2d4839f0b4209a449782d3055225844b28c151afa35bc6c6893908e21b9c4a5895316f925964b580511dae33ac6b5828d05761b6c4b2496b80a21b8407f8bfb17ee304c15d828d12cb2d8449f895292c31cf41b596271a2d254e3389652929f48941d2839f2951251669b80ff18091d8665c876112752506115824117f51d863b082690452326439f85b30b52139495f86490c461b4c62a82b318a2321a49dc7610cf924e60288cd1051a3632497c6fb22fd10f6323805d087924a615d8b60924717cc396491b873e0e94a2249158d6632c247bc11121860e3c0e34539836216ec94e853922bd23c61ea83b5037a1e54bb4957891d71354653912c91bb450484582b0917b0bec2809164915f) (ReplayFast.packedGroup 6 0x30f461c80af03ce07ac66588bf03ca050c0ae88e30b920e34194818b2e150e3605783c511aa0f54178973303a10c2e61e871b187202bc1aa81e703d6332c0f288d118ce023446c830b031605740c888e30ace3b641888e9486170ee445f835503ce07ac0f291e92d2e232c06d82791ce60c2c1c64c67987a1c6c61c83552e15317e1c783488e3702aca1385fb0c1a1c6c0f28ee105163c2a61ecc3d18bd31961ef83c921ad312e1768c4a98bf317c1768c4d188531860aa872d06a5317e6218c55989631360f38ee703ca3b3c0f3918d0452002c009822f1b72481c04793091e06065477e85151d21312e0f381e905ee0b9417c8947127e25741f093ec9887079c0f28ed11dd208ac77d4c3d83ce30ec07e82331dd930ee0f381e52dfa3b9a61cc927015e231261bc0190026002c0f48929018a079c0f28e411c7638f41b5836d011e3674117892729be2312315c3e504fa0b5c0d783cf075a0c14183862b016e02f40104c358436450a619d527117d30beb40882c985b09b41d189269857003c00280c69853533c0e84c1985fe0db41964c178162432a60acf1f1e2e1cbc78c4c1387aa0b9ca98954c981b0fa48d14c0b87aa0ed443d888111061e543d387e5037a535c07783f498130af4a154c078292159414d4c0587aa1a6c51f498987d226225fdcbad09d2050c35c958097ef0f5cb2e4bf38c42445a5f7c93b10d12fb62c78f5a97835b9c4174b458ba610fc38b4b2f879216ec9c581c72f5625bc9c74b118b8a553251fc3b7215a0fd24fdc3b5015e55ecbc049cb8b8627163b590f8938310fcbb8462b84fa0b4486a862b054d26de13e80b701c250a24d5c82d134f4214bca468d83121a341f947e78ba21f9a4cfc2f10be1264e1eb898f876259ba470c051191a23846418777048632924c4c5d1234600348af478f824e1e3a4bfc235243925be04f803f001925ae849838f03912596030924a92c309f469890f280ab015490e495380621eb4681402982de00a24a7c6870ca6133a4a5cf4f1d0603d46e5493b8b9624ea4a2c79310d22502268c423017e13424a0d3f529a602ac34793ce92770f74844908529ae1d4406886b9291d0036006909492730034ba44933801a5c92497c00d2ad5129600684a492530034a90491b801a54e248ac00d2c0d054e006815292070034b0246cf801a1b3a412c00d29791eee00692648ec300348f546d7801a548a142c00d05091b1e0068cc48d6b0034a4c469f801a35b231cc00d282518ce00686c68c27003434f460f801a4aba2d4c00d2375133e006860e8043003401042158c7a2c9a0d6c7572d45033601d8d24809b033431c8761009a08541cf83a5035a3464be541ad80a20e943dd865f035a0e7c1369279069108ee2e19705202a177210ac04d0c72197c066805104da08540668639009a08ec2d4839f074a424c2678ac511020f742e587a703a2050c1a444cf819a18e4026823b042a16a41cf90931236489c5624215819a18e4026823b0ec2156432f8051099e09c43098b470b8617744169085190e2fcc641804f0c2e246cb828dd50e960dfc10a86d72ef1184e0668639009a08ec32f8051099e09c406887610b520e7c48d93bb196a2b149df925522bd133e0668639009a08ec3b0865f00a20ea42d9873d072e16841d2806104da496c1948b310c66485c38a862705522c5c30984cf2421013606686390ec2013435a87bb0d6a18e432f80cd00a209d473e8cb90ec20e5c1cf83ff0eb62ce441289ff06ca3242412c3d70b022d14b178cbe8d6b03343b08051072e0e94032924b06522452026c3a510da14fc1cf865b2f160d32014c029009a020211dc05104761ad4661423b80a2091c11d8cbc8ec318e40668ca10e6a324235ac2470462337a32cc65916ce1a4c5b646598d361a545e04639994a18e465c80cd072e0e7c32c86b50ce2447a35ac73d0ec2589c32c86230c3e345c02886b5104a305c6a284671ae1209602883a9072e0aa46c7828d162e08fc6954659801a014439f873d0cb11d8600680510e7e1cf41cb83a52e6a196632c96530c1e193c3b0826b0cf91d86337893a8cb3180cbbb463999720334652839f072e0ffc2d985a90c7219643ac88590df2139231cccb9019a0e7c1cb83ff0ec218e23bbc73f0c3e1ab23b0ccb9019a0e7c1cb83ff0eb216cc37c85a909ca03341cf83a5250e0d3232cc39f072e0ffc31cc5a90b4217a43ad463380a2466c66946198c3e149a309c0510cb2330461782911a2118461e08ad48b5f0194130925a8a4f1bec35741cb812200e40e5443980a2090c1278bf683ef09743f740cd819a32320d6ccf90eed03360d68611007a4ff40d68611007a10e40fb97c3019907de01e85a9073e5afc04840cd8a4e03340d686190b5e0ea41cf81f705660b4c16886b901a213843198761051a360c6ab8cf30c2e1ba4be041f7819a06b430886190872149c01e85af0e7e18e40fb97750c261ae432986170da61b54412828d18ce5ef467948258c2e2b4ca1588810f4e535cbde8c8683ef16cc2d084e103ee1bfc26a86591a022df43498b788c73149c21c81ad0c2200f42d785b30b52139427386b901a207dc32c8633a7722b4a21cc4390c21150e121822b19e1149e30885b30b52461c65c80cd035a18442a1863304ba149c01e80511805149e2a185268c6700f404a819b0a4d)))) (q (q (ReplayFast.packedGroup 6 0x7940de83a30132589c38586f905a624b44b182dd07e124b60f781e506be3e4a385c1e503ce0e8c11486030bf619e20dec30b0bf618340f283af078a0f2461c88c5125a1c5487081bd0e1530e6306966d2c4e30de00581e5003203143854c27a88a1d3a269c48d018a134a385c70b05220a3c7c5470b9cb20a347324527861607a40f5870b075a1c2c1ff81e503ce336c0d785fb001600743068c8119160a3449390830a4e46e438a811b82363a620dec0ab10e60fe40de4c25846e375a488cd9512223ea41178df692ab079c0f289551f1526f6232934092ab3e8411b8f80928337ac1178fa48617009486b830b0e170f240058019018a4532293c1e703ca1c2a185c52712820f241e28c4b001600640628c390615250629383c90016006406289412cda0ff472980fd1ea125061e2860904d2026430c860d2c4e3d9a293cf070a4e0ff478745278792002c00c80c50a4e38fc1f88c38926f002c00c81af018a5302494c1e903d60f1cba2974107592446120822b1bcd23e647c889a91ff16e490048f9824e2212157c6090bf607a40f2961f0d5a0aba025c3c7001607a40f2801900965d1246ccecd2c063bc41178eda914f0fdca4082fb123d225630485fb0f360f3c356974490771e5484689408e37036c4bc44ef87ae43e48558286861f047409188d0842b0a3471f42138c06079c306872d069d07c67738e7501ee3bb20dfc1bf0bf6183438941bf842607c400581e9002607ac0f280191c9e32bc78e8cb11dc2031444889331e1608541d681bf1d320c444a182f112f508560f38ef507ce0f94b4b82151d01084e10985fb0c1a0dac1b78715061e3c2c88d97192e350c3e10985fb0c1a0dac38a836f03ce07a418783e505a61b343ac8f72861f079c77a96971d023c2c10ad7190572259a08dc943112a046c463421383e2084c4938c55124e0c3c621800b00320314064892703ce004c0f295b71dfe55644a3930506ae250a109c1f103d207ac2778213184e309410a893107be0eb41e2830a842b07c410a821389de084c0058019018a1c6c41d4891835e319241dcefb05e23bfc498471b8016006406281af09de084c30185fb03d2004c30681eb03ca3bfc49882f1191a3b3c38d883b0e320f941428929037e24b41888e909077002c0f4801300320f9c0aa892911220d64496471b83ce07ac1a491e907ce1c664959697107623ca277c21305da0fc661d8c42861f079c0f28e3b1c7a08b47204213861e084a10ac2f11c7d084e109892b07ca07c410a8c2706aa0fc41b48c3712610fc60f88215061717ec30687151c9d08562fd800b0c1a0064062821506160f34187893105e21c62185c00b00320314185830f85da3132185c215035e084c30185fb0c1a07ac498892b05e20f946468284842b06bc2fd81e90c1a07ac10a421383e217ec00581e90c1a07ac00c82e11c7e03140d78213042b0f7c1e48369075a1c546584213801600640f882e11c7e03140d7827906aa07a40f58c4d1912323449883b307a646443ed90890fa6084c1d683e7056223ca109c1e51d9e06fc1e68e91061e24b20f8c1e5187a07c40598215042630e438d892b07920f341708931125a319c1e990ae8427085410981cd2d2e02ac8b642db85c220ea109c1f1015e02cc0558213071e0f9c45f8c9f1221084e10a81f1015e02cc18580ab03ca0fc4a3885d7213e084c1b78ed105163bea109c1f1015e02cc055821311aa23644c8421383e202bc0598c3d01560bc427788d903ce07ac471821305b60d2a1f8c8ff117e244417085bd220e0f6c0e483f112110b6e38f907a842b07c405780b3061630f405583e522360b6c4538215117e244448485bd05e20f5c0e483f1879a0fc448248a783ca0dbc2938c68842b229c4c88215133d229e45388d503d608141b988d8914f0ecc17883d507de08563ed83e504290b6e05980ab03ce07a461c893711e6441c1ee893123220b6c3ed44ef914e26f48da8990842730e4471836f06d6235470288d083eb3df41fb41f1861630f449381f106d60dbc4a18947076207d4109911b11f213bc10ac1e703d20b6a109c30b187a249c0f8836f128e0dac4a183b1127e5c641e983ef0fb6422410994711c0a2552109c93f056223e20fac3e707ca23e449f971901b658da0f8c30b03ea24fc0f883e711f25a5c06d8e7883e307d449f81e706163ba40f28ed1187a249c2fd81eb06960d240f887ab0f5a1ed4421922f1e2613b4109895d05d63bea109c44d0daa19d410a8f1883e300b40f883091faa3c720fac1e506163b440f38ee9187a249c30485fb03d60acc1f291bd0696084c3db87ad03ea3c6c63786ae842748bc1098f130c7a453c2768f19090e36ea637c1e703d259b437a82d28a4f18242fd966d0a4e0262185c30b06aa079c0f58c6f199623e4648834b07be0f944a3893f2d2e5c6441d4c9186160d5463786030c1a1cb438f81e703d6332c47c815d23d257b449f4c8382f2370a637c30b112a0d542fd860d03d60794637836112860f14a9e4c6f912a0d944a3430b86160794634cc671dba0a2c7834c6785220a3c76748d980160074633430b86162362633c5bd10ad2366055914d0c1217ec00580130122023c357835507191c6e0558c39193e24da1c6c6752cd90c2e057835503ce07ac665871b117e0c2c1c691e9069e232c38f95ec871b) (q (ReplayFast.packedGroup 6 0x6dc16f889f05c61e7443a94d30d1e41fcb12897a85c707a40f293f5276e02ac863897a85bf0acc0f3800b03d207943c28c37078e1a047db804d054e46fc22682338952132c270890503ce07941198c51197a16ac6714233999216ac69941bd837e079c0f481e5037a0f843c28c37078e1a047db82a70c1217ec0f386cd01d21ab40618c32837b05540df86090bf607a40f2889f11aa0f3cba282a70186264435681bd046624c4125826925161bdcb46424b83ce079413786750df6262c03d84f51c4508ce30181e70016004c1148079011e08cc115864128fe37a2119c1e703ca37746e786fb184906f6119800b002606f4114808f187508ce0f3800b002607941aa81bd045208cc11f824b011e373a0dec00b00262124498838d012105560df86090bf6079c0f481e502aa06f41f682e3110a0f3cba282a70d1e030c356874310d2422484283650a4e0b7c44542e3837a0d544a18976837b06f4171838f07a25d14347821685c706f40db83eb03ce07a40f282d30d9a0b8c34794d310e60fe49fa80ab054e0f2c18593b705f622e2171c1e5055602aca0793f4837b182430185fb03ce07a430681eb03ca22140d783cf2e8a0a9c06186ad07ca0b4c14286f7197105560df82f703d6079435781bd02aa0ed4b4987dd05c60d5417d88a72d3e24f2171c2fb0c0617ec0f381e52d6a24f20dec1e703ca0b8c35481bc85c707940f4961f054e0e3c171471b86f25baa357c1e903ca0f3c15380c32e8a18242fd86ad07ca0b8a16fc1e9224d084e1099480855f3024a6b423184623dbc0f282311dbe079c779838f03d21d641f183e102363c241538289112a5d141159697055e132c73f84a91e5a3d2c38d84ff0b5508c616f875904610b7e3048603238508c61188f6503ca3b940f38ef9071e182430185fb03d23c3c11582df05120a9cba286ad099612a479993770b550b7e787811b07ca0b7a118c1e51dca0e3c30485fb1e1e08c43578f6b051a1b944ae423183ca3b940f38ef9046218242fd81e905120a9cba286ad099612a47998f5108ca16aa61ac6631315007e00f8c34988316142f64c3d987a3eac1188fea987b08ac1218fb49877079c0f2858d045609046f049299252046a61cc3b507aa17147d183f501e254b261bc3e1125130d673a8e7f057639da618c3b11179247e17d82eb12cd1c6e38d891e985b0eec6314c2783ce079472a8e5b045a39724d9d72905ee0bb44a349838afe45da4c0d1a90b6d25de1b2835b11350afe73d8eed057e3d2a0fac0db03e9256646586bd11d91bb6376942a86170c2c4bd4137ae8a51fc09b48fd928623f41e28946920b0f1c11481e70f0a0f84ba2892925d204da185c2f30616260c2a1c56f29e50c2eb23888485e70c2c2a182f3003b17ec005801d0c1a079409c953685e70c2c179888491c70f2cb754543910a0f5c1aa89768617238c185888506da0d541da85432c9a0f441ea946d12090c2e4ac830b11c616042fd860d0e2a180c2fd81e703ca5ad433c90f0861725644718885253221cc1fc93f50156593418581e903ca0a9c1c7946d05c6258c919890492ef0ed42a1495991c6079cb75838f2e7525460f481eb195632b41d64943879623f249fc83b0fb90bce1799546926f141c3c7492d86d630d247ec1eb03ca23e64d9832891c70f5c30686030e5a079c0f588e306aa0d6c1a7834b02860e3c1f396eb120a26049f490872aad238e1eb96e891a316e48e0488587ae055444288bf86ca5ba2109c7db2112421429341bd8d9a25820aac15511c6057410988bf07aa06f4468835b11f20dcc46282f71afd23e610988bf02aa238c0ae83b703ce0d3c38f93af244d06f60f3836d037a5732473c3b706b63b4c87c421382aa51c4471415583ce07ac10988bf19964efc0aa83e706da239c1a988d10ac63822109c21306aa0f54b74470ba21e5e4a109c5210426050c2e483d5076e1c2c468835b18511c2e2fd860d03ca1c4c2838cbf0abe0cbc4378119283118666348e4d042b319c10a8e3a8a8755441f94527a9ae5844a1544d385223e32187c5c5059d0c2e0dd945b12850bce18788f885c7079c0f493ec85bf0b7c49f896705e625e216fc2df128e0ba44ae42df85be0b8c4d0411b87be046a0dec38f2dd5046e2fd860d02360e5c9ca8715037a0c2c20287570daa0134226860903ce07946698cf71a2e0a2c1468c411b1e5c4c30c84a90996361c6a2863d11f90c2e08d8397080a06f49ca85fb023618243aa86af061617ec30687151b1d0c2e2fd860d0e2a0794669828d1a2d06f69ca85fb0c1a046c38a86091a2e365c0de87550d5e25746c786e71ae106f60f293950bf6183408d871519a6345c0f38cf70456249c6cb804d0eae19d41b7966c826f079c0f281371a1e33041188cdc826f079c0f28c310a86333208dc13707920f1408d830b0bf6183438a8c36826f046c18581e903d60eb40f28c81051a322a08dd395037a149c0f481eb023624dc1d6411b8bf618341e483fd0e2a04dc269892706f6046a09bc00b003a065409b44d383ce07944bb41bd8a4e0c2c34786030bf6002c00c83ff079206f4496870b12ba1a4c4a884d30ced231e3a886d90bbd1c2e1e289430792231c385892d83ce0794616470b83ce07a40f5809924b21be44ac90e105a621a42e1893f210a0f6c61341bd87fe0f140f381e90c1a) (ReplayFast.packedGroup 6 0x16477146179d0603d47a744cb927a3c32262c0f91ca10c7e49a802680af17cc2164027804e3c32014c229049a1eda013c0291dc618c44a19181004e250c0148ee300ae07b62038f7080af190c7b140319eea20a47b8402980ae3a0c0138f631d3600c418f80291ed207b442187ad26d61da472841ed9ec61fdc6e58f630486132c27084c48053372c0168ef71ec6090c01881ed0dca31fc3d887ad0ef2210c2658b27005218dc75e94a11ed9132e2398f4e863f3d8c30b831f0f5e1eb4423884309963da4372828d0fde1fde7a087f38d223d3a3f7cf69007a13842408f6d248212a421544cb8486185c3148f4f268e15547a0431f84864dac4118c7f1ca20a247b484cb2421015e0138f6300ae3b8c30b8243063e03cc6e584811e823d3c304921f268d13167b686370dbe2c9a18fc0571dc6009c7b18e9b00620c7c26247ab8dd23d3a18fc0ef1ca20c7c7a08655a5223dc218fc243063e3da463f87ab231e1fba02bc6310092009c7b18cb301e6372c3f9825900ca0c8c45a8f410caa015c7b697bb089a499c07787f71ca2212c66b90131ed11fce0798dcb004e3d8c77b92a90f721fe46918f410fdf18247a74643920a3d62262c0f31b95009e7a780271d0608f607b8f0c804f3a6c262806900c201b40358ebd1b963d0477b80591dc63c3401382350fe608f2262c4c51dc6190c11ec23d1eb11ede3f78f1e8c87131477187b71e82190c78647b788fe4d8a321c4c51dc6190c6e58cb310923bdc11a8e9b02fa009c027845f2455190e2469362898b3d3c02c8ef71e1a48f4481422b807a024a02ccf0d005b08ac798893d1b9600b47a089511d0613847b68f4f264a3d8c01e848100ce07b41078c0300b211bc7ac422b92a23a0c30e8035127a372c0168f41045632cc65a8f4f01fa394401b895d18fe1fc47b4828905ea475c25484cd098a258c7b686430f6e26f42318f631eb24d8495b496392a23a0c01684e11e8125764a88e83005a3d043d587b512ba25862708f6c92bb08ac673495181ee3d3a49cc4671e9d00b601689391b96116c7a74939805a24e4798844f1e9d24e6016844d256a24e2016c93d005a372a49cc9391287372c49ec0ff1e9d24e649c802d805a3d3a49ccf6308b23d3a016c22b005a4e047b147e9a5ba4d1a016c22b24ba3a0c0168e51006e4b6c3d587e926be3cc4246831f1ed231fc0188e9b126b4d6c7b8402d84564c0c7b6877b1e621234991802d0c9231fc7b48f710dea4d5a465c6e911951ede11593031e8203fc6e580670dc2190c07b80fd1d06394401b80591e6246847b18487012224d475e933b0f6e444c3d6935e926b21640c5892b9eb2247e28a8e9a80b3019c0f6820f264a12047b180930122185c41f826d031e016475e4055845209641518f0d1dee484402a8e82920b1cd478f490381fe372a476c1270a3512fe34d84be9197090c99348b9876a458a453c0f70be122461ad81bc861b0f9418644d18b7a1342445c127217d2126028935c8e87014498f46eb809e25fa357c03918d51ab61e392de80370f7c00d45af891e16ba320c25d1659182622c893483f318740fc45ab8c423f52271c0512659033631280cc8423079c10844a18d461282252c05119990fb60288cc0871b0f94b6343198362564a186d60b12050c2e107930685c752b4a5f42df879a24e215cc82509490ade1dc90b6856b02cca3242a580a20c62125c9ab277908ce1ea82c483e309f4a7241bd9bb617720aac1bf02aa06f41e397450d1e07a40f282a70c1217ec0f880c30d5a4e5444885a10466258c4b683bd0e8e21cc40593c10d6225d2119c3df0c1217ec12586ac83e307a40f283c7054e02acba2868f2ae607c446542178eaa3dca0f8c04b05d623b20dec1bf03d207940de9745055641fc1e780ab0616085c0f888d4842f0c2c055888503e358c49fa41bd82aa06fc0de81f1071e0f4434782e7076e1d1c43a87e507e60d541ad96eb12c507c634782a50d5207c412583cf042d07c60f581e9004a25b40f88233075a0f3c46542a585ce247c4bc421787a622141da81a90d1e079c0f294d3042e21a4439835507f2250c8ea830b061a0c443e982b5056e3e0c37b8f7e846702c4ab941f1809a0f5c17383b705ee1d1c49588750cea1f94718966c837b1a3c0aa81bf0c1217ec4b381bd01560a94119957305be23544c886ad03e2092e347802521ae079c6438cb905761bdc4a841f18016004c44f896705ca24c4125809103ce00641e881f101d60ae44cd84f91dda0aec8ac42b98b7647040e3857f023221dc4cb41f183ce07c415c82bb1d0a1bdc73f4233854a259c34786090bf60b7c4c886ad05ca24c41b989310bf61834424966d2dd6023437d8715131613d483241bd837e07a40f282a7037e0f3c46a83cb2c9a25ea0aac1bf02aa06f411981e7001607a40f282e312c25d14155838f079e02ac16891bf11aa4fd43c980e9093e138c270945f12110b8e0f381e90d1e0b8c3a0886921124214293912712110b8e34786090bf6079c0f481e50d5a268417c893105be0a9c1c783cf05a6235435c969329a6214c43983f927ea03f4375865f04de023461a42df8156030cab988d484670acc0df86090bf6079c0f481e50f0a30dc1e386811f6e0134153844d05be08cc35642df986e3edc0f3878500961bdc42241bd82aa06fc0f481e5037a))) (q (ReplayFast.packedGroup 6 0xde447e82152a390a2e2fd860d03ca1c547858ee11c9e0a2c0aa428d864e06fc14688d5133624242e283731336079c0f2826b011a262c27e857928ce17844a39693105d0a3628a90a4847f07943ad8f0f1dca0554145828d2ae506fe2718931037e23141eb84cc837f138c4988515191a13641e8823f037d136627184d91261148e14481be899b138c49881e5099a249c4d995fb1d9e28fc3ee82911fbd138e08d84e307c624a4144815519191456178815489c723cc271893102360a240aa8c8d186e1c62271c3d509b306fc266c3b703ca0a240aa8a3f07ea1a3c3ee97452d260f3c46244cb878e5942262c3d5117d12c60f481e5246e046a21bc57b22c5101e09895f2864f180c0f3860d03d60f9ca368c60863f09e4aea430b9842390a151c88511a9098e3e18c2118ed097e61e8ee484bb0d7c38e424d8b8607da11fc1af079e435a11ed089128900762fd800b0026183400c87131266007211cc5c5182500be84290890b9600bc0e841f78a02346a0f6c3631afd0206392800080b732fc5fb886880b34ebcbca4055828657c2027c69307ae28fa01ac58522ed00ce1e6871a806342248429557005f4fe4913402d83ce07942c68c3b128100ae0ff949c804f05e40ba8dc2800300ac7b180271e6200042328f4e8003000478640299a5e457a000c9431e9e00047b48f0d00523bdc0168ee3007607940158f630c7a00bc0138f310dd2498c02784d91ca23d04741809f18ae0a8c033921123da133416f400180563d8c0148ef70c7a3c3401780271e621854372866b2f7a210c4208e8322264b6c7a08f4f25ce000441f896080533c34017802900563d8c0138f311966019401986350c763d042428f4f1eb201540188f69095e25247718259116a18bc7b8403180563d8c019863700623db2019cf0d00563d8c3d58033005e00a40138f3100563d8c30a866b26822104254918f1e9e12bc9318f691ca200d42428f410c123a0c8d0921105463b8a01ac0271e6200bc0158f63006618543358f4f24c6394442191131e1a3d647b8831f047a3b8a019c0271e6200cc01a8e9b1dc60964040402f80563d8c786824f048609346e58ee303da3c7a014c23f004e3cc40158f630c2a016c7a080291e1a00bc42193471e9d00be0138f3100b200bc77b806503ee496c74d802900563d8c30a87ad1ee208e478f819b080e27fc4a98ee2847301940158f63196645c4771803b0c5e5bc445a41f7805e3bdc02d8f4100523c340158f630c76009c79882591dc6097c7b48f7103ee210c3f941f7a2261eb49aa87f109520a2490d402980563d8c0148ee304863c32014c02f1dee01940158f63004e00ec786824d00523c7c7ac84070c821fb202dc02f1dee01940158f631e1a016402d8243005200ec771405b805e3bdc02d97bb1dc5016e02c802f1dee019411c925b1d364d2443685411e1a016c728803703ee3c7c99b935284733c340178ef704b23b8c02d8e511e9e09747b684e1047109760158f630dd2009c7988637047b468411cc0f71d05016e0138f310ef63d3a02ccf5900b200bc77b825d1e3e00ac39a8f6280b33d6402a802f25763bda02ac0271e6200e448f402f80563d8c01782371e1900be786802f1e823d3c027c02b1ec6009c79886150fd100be02c8ee31e1a013c741802f2b61013e0138f3100563d8c26c8f4e805f0164771802f1ed23c340158f630c7a009c798861509c23db441f86df24c2000442093410f6a12a402a8e5124c63d3a017c0591dc600ec0f2802b1ec618f40138f310c2a013c33588431082444c3da802f1ca2016c7a095b104c63c3478f92a924d63a0c75e896f268a24aa02dc0271e6200ac7b1863d0c2a4c84027c02b1ec61b94786402b80b63bdc321802b1b9607b40158dcb009e3d6499e805b069d013e11c804f1d3508e601385151e61013e0278081a6e63dc2027c02b1b96016c1938ef68057016c77b864300563c7c1328f0d1ee24ce4262402b80b63bdc02780271e6200ac11c843706161ee43bc87f9292602047ac81751d7a216411e4437804e24e4798431f804e3cc420f8515095e12c474d8f692fb23942185c61706163d0402d8ef709c23db43758f0c8617016c77b8239245d08f68368f4080b7016c130823e80b708fc02d8e511e1a03f47a7405b806e08f40138f3100ca016c74d85151eb2123c0fb809500b6193c0d0848f241e3dc211ec0271e62019402d8e9b0616064411e430b806e009c7988095091e08f628a8f5880b7016c29084cb1b9616bc95b8f590d5e148a02dc05b2f22521c032894a80b73d3c0138f31047a4d64771833b1d7a193c2658dcb0c82065422684871e82016c21b87f5222657647b48f7128fe0c941be8845027508f611e823f8996372a11ec6af00ca521c1f28cb309c63b8c01c8f1f03ce009c798834d060a0084185844d1e9e08f4741809f1e1a394411f877a861700e495e40278996372c18f8f63004e48f477b40279e1a009c18f8f630996372c2468655248e3af40168ee326b20c2c78f4655863e3d8c2658dcb064f099c321431f864e3b8c2658dcb063e3d3c2458f59089a19547a0863b004e1a44420918f0d12182475e8e8300b23bdc0f3896f1e1a232c7284691864e3b8c7a786551e821a447864327863e132c6e580271ee230fca26832726e61e6c046813a8cab132c32a8dca8c87) (q (ReplayFast.packedGroup 6 0x2f41f846cf8e321b3a3dac07b1b863c9c3bd8f368e331c640ab93bf0f691c6638c86ce8f6b15cc2bb88a28e33055c38c857312191ec603d8e1a8f5f102c206807b08f11eb62158429000a5d9a3d5cf271ea6452c79b477b807a019c048477982461a3236bc40b081e1b5a279c40b081e243448988c109e61b5a3b0c57f27fd18de208840d0ec1055e0ab86368ec31c949f485c7103d055e0ab85590d9d1c6e205840f09f61a4c9fb94cc8c6f1c6c31b87610ef21dec94e93bf110d1dee460944111191de60ab86370ef64a743bc89188ef723943bcc55f0d9d1d8638d81570c6e1d843bd8779277e22b23bdc3d713f623ecb2696e9120e554c1b182fb05ce23d4490959f12011de60ab83eb0bda1d640b38425887e5dc4a898bad0a1a143c37c96b703d610940f2476187ae06a4208840f0b8e1dd4b2d471b82ae0f5c45f81568db316744e045958816104436c45358f2a1d220abc1570a6a06a41e185950ba21d842f694090eaa1c6c2e3877b0ef251c44df477b93921954970857711751d862ac86548db31b648f34655881610448ca92988b2b18dc2058411253221bc40985170ab2474c2f689130eaa1de449045358caa0e242ca83830e8a21a484288190ef60c9cbd581430a6a1eb232ac6370caa23042dd89830ec2246232ac3272f561eac32a85c70f5b059c47247ab8abe15dc47292e1110d1df63aa96628ef718dc46085bb13064fa448c47798816103c27d86d68ec3171c3b047698ba216ec2f547618abe19520abc1571332171c31b890b0822103c3b088d703521f5443492988ec31c942e38411081a4a742ac911b0a5e25a4884887d2b69055e21f89830c6e242c2bf929d11ae16740ab95a9114114d6208840d0e4a14d2378c36504111a7e34f80d103a64eec3d3871f11025824335c43f10ce311231bc5cb0de218dc0d5851c8c6f19ac0d595570c6e1e82335c66b081610340b9816f1e4e3cdc2408dc28e6b0bec3498a3e8de31bac33581ab0e321bc42f687550b961044207855f0faa26644348983253216ec46b46f18e3219ac8e986f08a3b102c208840f0a391bc62e785cb0cd606ac208840f0bd216ec3ea87750e6a21a443d86f10e360ef41e188d311de221ca12940311991bc64d186f111ad1cd646f83c30e37104420787d52be91c560d58411081e1c5238cc1ab0822103c65f85cb0ef91c563ea871390d232fa378c69329a51bae0d585cb0ca91b669d587968daf1a4c68e46cf881610448ca8cbe8d3f10fc5fd46918816104428b468992761f6a335c5cb0ab206ac32ac40b0822103c9d587d68c87104420681490a610a9614e82a48c830b44b69463d84fa0e4418282a921aa010400c463b87ca086c169821307420d54102463993b62a5c2778aa0855f422484282ae8c6f103c20887748c6b10cc85c463387ca510a317c57121f250b4439859110160b3a315c6f110aa50aa30bc06d10d50c2e5b3964d14f9098e131830a8c2b00f424692b28c2700fcb4181388c1f1744118915e8c1b0c24304c6b31e39180e1f2836f288517ee1ef91bd288e086c1d0871f2cfa0b4a2d7c3d7076e53cc1f98733275e5d922c6c5d7093e16f40f28523073e0e5c8af800d038d148e0d788f70b6d14560378bba89c70f3c0e444d98fc6202c3ed908507ae170c4638a3e899f344c43841e38b9e49c202ec05d03c641b2266c50128cd12c62588123024e2762258ca95023a28a2005c00b12dd101e005894e87e3002c4c443a3801618aa193c00b165d0c6600588aa85e7002c457400d80160032177c00b2ca50b7e00582de85bb002c49742b980160ae2151c00b2ea90a36005891a8463002c48a41538016054a116c00b0d9d07ae005882483d3002c18c41e780161eea0f2c00b0ec1055600586d6826f002c31c411b801618ca025c00b0c2500b6005869e8043002c307401d8016133a00cc0210017007400582311899004e36c86e31fcd002e0f3801d03ca0e8c1468603045217ec33c86fb003207a4005836306be0d9c44d804b113d002e00c800b00260074114808f0059012e83f811a8033006428a813707e2007200cc1e7003a079409b83a30452183400c804b02aa0f3c1e68947136608b20aac019026e0074114800b03d6055420381e7003a079409b83a30032012c0aa8947045226cc306822d92f6589c0f78f8a82ab079c00e81e5026e0e8c15197448097079c00e81e5026e0e8c146811b078e225437d9744803304dc00c81e7003a07941d182290c0617ec0aa804b0cf1055609b801911c604dc00c828902aa079c00e81e5074618344bd962706be08b47c942a3851a007411486030bf6531a00cc01d0016006408d8947018a235417680af184d04de1b6801d026e0a8c28a815505de268416e896705e625ec0f785fb0c1a1c544aa801c85e70a3437c83e52c1504de146801d0452180c08d83c7026e0a341fd89288547313400e428d84623c3a116c01d03ce3ea41168fc0851705cc0be8db0847f15e4a7942158bb242920dfc3db213100cea38858a803b06fc10a823f00660dac00e423f8bf6183438a8f0b0463148c0aa4215837e079c0f28215023612c41e3828901565d143478155191a3c3c4948c3707f609b437d82312ae6256210ac2a3042a08fc179889f2b52235210ac28d05e623540df83c3042a02ac9fa879d10ea1d1210ac1e50516) (ReplayFast.packedGroup 6 0x4cbc35c968c90ab263cacf8af090870f5c1db89f10b862b5c420c2f1086d207e17b937c8473170c40f823910821e6c4218b9510970edc38c484396222374844884317a121064208b95151a21264788c39108f03bc07e96e490830f7406d88dd108d207e2e18afb13e22b941db83d705ce10da11cc5c3103e21041e08849146e08e4510484987ba21141e08849086e2e52424c3dd0782304c06d8847ae625222422c2f12de521065ae88dd16e5207e2e18afb13e23e1c1db87ef87ae10da029c0530fde0f84586806f178615745c28b0d00de2f0ca8f8ab707924a5c5a787f5ad923cf23f7c81f1751014e02987ef07c21fd442089dd101e284c13e879b2d022914421c82d0d6121062e282c7142620662b794688feb0f843fa827d185e0c3a3fac7f50ade206241fc57b28d120a687c8a98904b43b441748198b123c0a3ebc7571e1d014e02987ef0fae28841589089105a1ac4522879b101e284a3ebc8190fdd014e3f7805313ba2884a9d82b080a71fbc9ca87d70562555ca6b8971151a014c5c647ef8b8627c49ca87ee9047036c1ec807905ca343240fc06f17862c3440ed62b0561206e51095a314991f5e84487d690330c3c416882f2112421484682b12aae489c87c81430e3e104c5c6481596ba568c5c3476787ba06ac15880db04f24eec38f8766901f170c3f9480586d21fdeb19882c8feb1fd42e192970fee0da4b1987fd905a314a3fbc7fd05da1fdc59a47fd96d21fde696830e8feb170c56b87f387821c623f8d0f917191fbe57887e98af627123ebc82d061d1eee3dd8b5d05da2ca23ddc2e105ca2c6a3dbcad705c22b923dac577273e4a62307c5bb2716071c01f860e826b0f349c585bb296a04d4307c3e70c1e027c8d147af826e18f23d5c3df06de3eca3ccc3cb03f60bfc47c42e987ae0ba483e94028f0f16e467f441586ca105239cc0b902a51c663a2910f18a516be3ee85ae8e2b45842d7470ba8721472375c35b04251b5e17f836b04091b3e13e83e5216a549ca818fb7044a04da35ac21b0a4d1a46844955700a6535a335d6c91d9d17563aa88448abb09f426cd68127cd0c0e3aa8f0e829702ac14b412589b217c2085c369236d026e1e781fb293a09f45a990c902620de4197832907320c0418186272a4e1ad4363405382ae014cb1290e12a8e21cc085812507f2052c9fa809b0f0d14763d0887b244e555c38f814308251046399800082af15740ab438387a659d20abc38302ae59340378984881f028c00c438382ae1574207891d0706157ca3889c6881f15740ab85cb082222cc2078715133910462bb8382881f15740ab88e907061564208840f0abe271c970891d0356172c28e8775023221ec96392270b3a166c9f744f387c6175427989ae8c87171cb074637810e053c04180188b2b5184a52458d817202fc00c455d8ade0e0a298c74f0ea21c7c35c866a8a3309e40df438981be16321c1c3890b860e0a1c4c38902ae271c0ab94710dd62472279c00b22bd05862878161025a4b020ebc3e902aa075a25cc3e72615123638590f8881b1c94348440b881611f4240847f1c49102e2058e150912385a205c48b091a41021c1c5dd0f3220ba0d4c1230a3d055e0d4838302ae102c4d685730f761bac279440b8abe0e2625c83890c6d06a636781a91142102c9df890a88171b3c1ee859483531b3c1c18999081a235c0d4811d0816055c4c6855d082214644078411081e171c3ea440d87061b3c4cc8157131a157420584110dae103440d88110a3110361c186cf1332171c0ab898d0aba104420686430a62242c0a185d118911b5e2dd86cf0232048ca5a897c8d230d8439c4595870626640ab8719131913ce4728327123112e6208840d081e171c392881c87070e0c2c0855909e61ed42ca84b90f5622a225cc3830ab212e440a8690897316543da86d7070616042ac840b081e200440487af097202ac058938d110d16563da84f30dae0e0c2c0855902ae102c20789a91146165434888db102a1f5c9c647b589e6055c3da87b7135213ec4dc47b789ea13fc4e147b582ae0e0c36b85810ab21ed445185952792236a3dac38309e61b5c2c0855909ea22a42ca93c911bd1c6e49d89448cab025c33e8dc489e70e0c2ac865509e60e0c2c0855902ae221c46d871b0f571ebc3fe879990221a4238dc15709e6236c1c185b90dae156427f88ef19fe1bac46044f38dae16e496381190f360c9c1c185810ab2102c2088519102a204c400886f0e361e6437584f28f33055caf7894c8e371b5c2e681570bd61d54af7895f09fe253236bc3830d9e1564a3886eb12150e0e1c185cd0bd21b3c0ab898d0b761eec46b4383870616ec90144f3911a15f43d743838816055c3d584a90f6e1fbc3aa87e90f321b5c3d587e90952102c0ab87b70fde1d543cc8411081e1a4c38d87b5096e0e0c443880525c21f542e584f28f3323bc205840f0f311fbe7ad8f3322a610ac7b2803d08ea37323dbc7e90f56055c46d86d70f6d1fa63d5815709f613d43dbd43513711eae2f687550f561eda3dac40b081a05b42be87b48f57474c3aa81571352198c3d581570ae626a23d5c40b081a1eaa3ebc809015612e23ddc5730ca91ee63ac88fe8a8f127c2dc81b10b9e077c074948f0e2e1b44bb78547009a16da3dbd1d313851c662b3863687e30f3c3b880b7038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e40f184a1088211f4a0d912f0d56028400e8d15068a3fba204cab915621a4c1c08a5d08122ac453f85f50196342a204d5a3151a0f8434984fb04fa5a044288869299a0ef454c91b706ea4f845374381a71e034445783438d7a09ee34984fb05d61024377838106fe425a11ec23d056107ce08e9230828f017cad48aa280bf014c1a1805f2792014c0a3827b03e61e6c9d3811923a624ec2ac878910d25784af792971635105e2c591d284f71e6c9d38119271a02ac5878ad7082e055c34a82f50782245c25491d30ab21d14413886910de21c41c3827b210a204c3e2851b0a3e0a5c2c885090c3a4d5435d8750882f1a5417a83c109fe198c37994ff10a507ce9c680ab0f3607cc40a8077878201da0f9cb0f15ca2b5c1e0869523e650720a3c053028e07cc9d381190b7645dc2ac841717ce4a5c5a895e10f121e2c8449085211a535ca15916901a21ae48e88b86882f156408c86c1252e2d2c1b386652bc21e4439d41f380a64e9c08c938d015616ec5878b0909f61a4c8bb85590e8221bcad2887083c309a404b4147a71a02ac09093a7023216ec8bb8559028e07845d582b10f461e34af087ab16a10786ad184fb1745051e9c680ab02424e9c0a380db17562e8c34984d6828f00fc73d93bb2d76002c38f8413027904865878b092cd22b9202fc053082e017c1a1809dadde2dcc1e08afb00ef24ecafa405f882e0d0c029805f02ae2bec2e58bd10356173c366807716e645a434d80b310d221c484490850f8a2024aab94d72856489c0a18145028e0344069863f0e3e593c2758b3d09360bb425e87d5052e20ac382827b03c101de57d81af079e09f4443886921f21b3c5d9405f86862f440ab8b9515f6036c0d589950b960ac49dd87a10f4a1e9c39087231022423444090f928561afc0f984f50e8a1d041c08699095612bc25988030eea02743fc843500be055c2bb851f0a160484001405f8f06036c03b814700be0aec08041f382ae2ecca198b73132a208c59e81fb1dae1d0434c81f2882f014c1a184170e2a2f6457d87b917de1dfa3dcc68f0d2a53bc5b9477f8b9e43e43a38bb30782518c5b980c32a3253bc4db912f051a4ff407384430e2d1c565ec8bd10d831a4c27d84d79e92307c7a644b5980203248eb92aa89474dbc3b2916a882f2f6457d95a31729105606d81050efe1e048448807276255321a1d11b00a60c9c5ca83270ba2077c5b9943317a2502415ec49f0b1613441c491f484731acc7a641df879e183a06ac7b917a102b689f912e80a722a411c8053015a28dc0928a4d2ac22884abb95a11426218c52240ad89ae014c05680d503be13e415e95772b4221045bf42bd908213e4ab382e716ba5bbc5d141df882e077cad0841505ee0d0c10d8b1a83bf0edc0ef82bd16b9077eb77841505ce2e8c38a86b081ab02b426b805301aa140427c84fd17ce2f9424f84d1096a2e1c2d78bab01d2077c25182308b5f0bc428bc3d32aa512d61db94ef0d1e15c4bbc40d5815a035420bc2f108290356056805301aa0fa40748417024a2e1a20bc27d22524cba15ec2e72ebd049617d812481ab105c5d591410fc6202cbcd40ad89ae08e402980ad01aa041eabb95a117a22dcc27c91690d3602cc43888731012202c68284ba81ab2f6406a8103849a2dca06acbd90b86140406a85df105e423406cc6930e8103563cd8bd0815b08e42d78239172a135c2e187f316e65bbc5e886b1105e4234446815707b6170c5b996ef17a21ac441690850e9e13e48ac86c10d7e1ae44198783105e4234408899502060af4083810901aa036405697310e821a6425a85170e0a142ca0a42bd80f222ac59e41038d720b9415e8b3d1156040c055958d0d1e1d02455c07b2bd657fc5e547fb82aa128a3f7c2f12ec116be5ca87fb17b1135e11c805309ae28dc4ee88ad2236288226bc23900a622ac26b911b116616bc1e185c30fdd16be17382f71652264c5c681fb2d2616ba459c5c323ce1e5441797310bb9135e55188af05ce15c426b48afa2362a32455c8ab223620fc5b98b5d115b55448a048ab954629fc420c3b70b860f5c4204239847222a652585890aee01bc451c6b31ead228603c82f91bf120fe2e1883e8ed7261c94c423980a608e42b789cb272a28b211cc76b0b86228427c93950ade177411c882f0f36423487c8bbe84730f241f18589101e328411c48a18ade1efe2c48f448ed7170c3df876b113f479c3ca882f18a51dae414857b0ed522162e187f314fd1efeb90840084a71e6c5094239ad422dfa029c0530472292c5868bd700de2f0c1ac83b707aa172c46e960f18520a1c5d486b902861f6c3f083e5211242143df94d7244e034438f945721b62d3c10782f700f2094c0f78b8504fa5a0221bc5c50e3108e602982390b8610dc44283d5076e22f444f88951499227e4428053047210dc45086cd1146284c45484f9113e2912454c8a314263e54453c2f72d1e280a451c3d505e2554a450c053047210dc44285c31129227e3ad9494912b226c44a830e91371c542ef4895905a20e484487e5114e535a442c053047210dc2e18884911b43e45d94885946e22145b9827d110e20b4167488787ca5a02442ca3710cf210c18748558bbe210e417908d2bdd10de2e18afb13e20edc1eb88bd161e210c42a8ac705ee10da42ac3d710aa29743cd8b0909f2) (ReplayFast.packedGroup 6 0x5634984fb002a4f7c3318b9c847b0d0ca1a8ab881ab0c9c558825507022ae2027d567020a013c06a823d1546446c38d8afa847b035400d8105009e590c0d785b90b9e127c8e988ff0b0a1d6402686cd2c2e16dc0f180e703ce15144368129022a044c96981c681ab013c5e880d51546446c57d87490f2651eca118b7281ab006c08285bb22ee50dc5e885850d662f2c20e84f509464092027d567172a041400d804f15464efc04ecafb047a0ac45e885350f41013e0278105003650dc2dd85cf0bd216143598bcb1e9a13d45e887230139013e06a8773020a17c43ee804f17562ae41c1883b17cd013e06a85f10fba1dcc082801b009e20ec3bf404f87ae1cd40278ba311ba4efc20440d58ee604145ca8bd915461af41e193cb01a91dfeab08a8c8ee7041400d94372d290416ab381048e9b0f3cb6041078b1a441a082c1050e2a041a35fc0cb0d7e399a38ac01b284a5a52189c5c518b1041e0828bd701361c545b983c1020e0c4a38ac10517ae026c0818bd103e22a8c1e19577062710dc57d410389f2040c5b987390b8a446c57d410389f2568457d85c50bbe20bc3ca908d0e9243e45518bb3035e0f3c367409b97ae2f6404d810317ae2f64280879b0e29026e5eb8bd90a02006c5e8911b21de1a4c57d8aa30b8a5eb418981f7077a20cc5b98bb30ede4f8404d8b3c8e732f042ef4105803604143eb87392ab61d341b8806f17860ef4aad8b0d17521dcc5c283df0ecd1dce0378bc30f362adc870879f05611d3600d837100361d343b947778b8a1fca3b9cc731b0222123a6c79b0b861d345728a8d0e161fc4434887321120fe440594d727ea03c42ef474d8b861e6c3548c590e991daea9d8b108e9b0f1c52e83d901b62c449dd94890f421ccc84683df1d0e5cac414473997ae2e5439c8afb0e8f171458890890ff91ce6082801b0e722dcc391951f15451ce63cd8aa307861b045eb47238bae590c2de8389106e1ce44b5471595461c162b7876a820b006c082801b0e0a5e6406586bf1c7d1c166c0801a8d83170c38c46bf8d7e02cc0588a7e8d7f2dfc0578ab0820b2f5c5ca8bd109f2041426b8afa820b2f5c5ca810505862a8a082d43316e613e42b785e1105e20cc846878321f22ecca139599015602dc082815301a220da26bc5c50ee62c42161c7490f2a20bc35841578d9a1c0426b870280370b0c029801b0d7e29140ab8a21223627c449d87db0be20bdc501968f133e284a0abc6bf148a23748a089f10fba20ec0ab89dc8d7f1afc4f8886314261b0451088a70ddf0f54aa946c18d7e23744f846bf90c6284c35f8a21037e277487795a114991afe4318a130706077c4ee46bb85e22dd22c8c2f72aa5105617d82f716a10fc639e9144863f07ec83f42c38036094e1eb88be841f0bec17b8b0f2d1e2d420dfc5bb07e1013e558804f1571055e24f85d1253a105c26883890e2e12146d241478eb24802051c1571005000e0ab800281431e543ee86f080bf2e8c46e8b088037014c02f8a370036028405187550d5a0c7a051ca4d014627740a390eb1425051e52680a313ba446c16389f081470c9c9c693a713e21e6c05580b914260f742e5869505ea57bc4348871210a1f149138751052e1c7c35c860303c6523c501806d03de0a3451640a18036017c51b8053148a02842ea89dd223627c4163947b1425028602f8a45149a028487789dc8143017c5268053146e006c52284fb0d2616ec19383c9271a27c42e780a11426543ca8383c105ea028c84886b909d502862e583dd079206bc5268a4509f61a4c13e929b014242143a886b90f564e543c28a03067219943598fb70eee361a050c85110d24f8487c8a0306ea28b200dc05f146e014c51080a113ba006c0a38787047a27c20a3ca2101422774522814713e20f8c3be94331425051ead787488037017c0298a37144229340a3801b103627c200dc2eb014227742e8938f01a21af41ed94090ab24a64434886f210a1f1c40994030e9a0b0c2c8871f041e23b400d8a2c828f288452280a113ba0bac34984fb028e27c49c780d10685051e058841481430c9c4f880db0b9602849e48a4c81430bac35e827b037e291413c825280bf017c05081468d5b1b3469c81e309061c0a350d28902d50c7e2e7831e8d3303040f3450b95ca2c3c58182eb0d7a56e2284d3cf27fa44ba26bc68f004a187c1e386ad04fa1e14350864f003a1cf419c44bd8d265722131c2630f8512ae15895a30f4214d45f340a1ab52028221acbab21de2e8a204cb0f21de2c2218fc6cd2c2e1c0c30b81e28143014c050831f0f0e1d542e78d3908121b34b0b870303c6120c30b440994ba172c1ee849f0b9e16e454682b10f4e22043a886b92486078c62e8007225e45449b64345809a137a18fc05301422ac412a8a5d0eaa0c7c54683e10d9a1c0c380861f080220a443492ef2d010c7e12a8a5d0b960f743aa82b10f421e9c84688810ea21ae4380868f0e8e0ef42008a9884ab1d541f1966314fe50cc45740a19572014c20480a114ba24ec4348255107a29fa12ad5a3151a0f8449d87bd2a4e083cad18a8d252e29bc03c82f906ce199412a40a180a62ae49c780d122362a3417580a114fe0f0434a831f2a961f22050cab922362a3435e91d3093e5eac1f185d1036216e41e3858b014248848d485b70d161b4cb788d168143)) (q (ReplayFast.packedGroup 6 0x18ae90c85948be3137c2ab4545879e55d20adc27d2192056c5a985f0843b05742df415b86f207ec041821c82a3056c0a8450b81a2102696485ad2949006e05b801a8687142c31584090a8a56641ee85c50bb215bc89285dd2e0a455c14d80d1105a1c7c35c814328ba48641a145458ba60f742e285d909c615bc2ee9705053620b438f8143259248642ab44098c56142c1ee85d9081215bcb8291570536522438f86b902860344a2e92192e421512204c3dd0f3617642b784e308125c148ab829b291220b438f86b9028603442e9945d24324b22315c50b0b8a17643a685f9214e4cc4a13875b0b36167c05b8019088e1514a2f85591aa517e62ec83858eb657a21a1c5d30b8a4b241c2859d0a1e111c1a145f1816e00622a2c56f1eb5138e1e7859d0a1e138c0e380bd027914d687c8bb08a1751c42a1879b15f213e4255c5d909431d6c7a84435a1f22baa20ac39b2b8216a2204c5c30d6217742b88a34870313c48ae415182a200621a5d1f102b6544a1a1c019016e138a189c2a70556187c9cc430d879e17e216ac3e11f6500460088005027908f601c8c7c842715bc2bb8a4a841f55fca0d41f58022112a081c74305a903be2b78c788137128400e405fa2c2460a016c2e703e9006e05e8018802b005400d809b005a017c11e801b002a026c016805f01de0f84186837b21be3ecc1c88393029e086c670834b05a6194493e81e70bee021c8a6950b2d6903be3dd820f06f6496202fc05f020603bc18993bf06e6086c1a183b705e22b5c36b821306b62da21a1cb7315462beca2d96330f250c4ea1b810301de017c9df821b06260edc1788b690dd62b5a189c21b06e62dcc57d83c107ba00bcafa410385ee0bb45b940ef96360bc459e405f908a0e02016c01b2f32026c00a802d00be03bc1a182f7020610241818ac706261c6c5a5440994de5a3c52e434381de00b413e8aa302062bec443879310d24fd487094d3015655bc5d94103a23600b2077c02d0136017c0e0801a813b302c913405f805a005402f911b013a0becb478b0e813b446c02f968f15f5017e20a8b3d05f22f62016c01502060d0c01680ef013602741738ae506261c6c02f4313aa861e7443a8cbe813b02745ca402d8136005400d9437005a1acc0418dc904ab03fc7a6410382062cf41738b2882070bdc1728b9481df2a8c1738a8c8137005400d809b020609541f080ef170a0bb45a7837b1f66547c55b40ef8036005404d810304aa360488d85c301de0bb440c8a5d252e29ba077ca7f01de2b5a186c30d16360bd45a8430d85f20bb45c3425584aa2e141708ba884ab360412a955b01de1eda12aca7f05c22a32107c20f17560bd45ae420f85d60b845c3410381365e6400d40ef8b8a0f74bb493f501fa03bcba3409b802a0d0c04d810304aa0bc453f8ad7041e2e1212acb73108a09541864103802a0d0c04d810306260bec17b843508122faa21ac2f7086a1b341eb84ab2ed2211c9fa968d14dd12ae366968d158d10d617d8ab9041e2c3a189c34301362f5c551831315f5040e08182e7151a2ea4572820f908e23c2081cbd7172a2a8c57d85c516221e848448795105a4fd407e85de81370d0c00a809b041e040c3668255076e0bc417b8ad70c762c6a12acbd716e62bec2e183c105da21541ee8b3d09fa03dc5e581d30cea1e849ee928e8207083c04d801502060bdc12a840986062d3a12ac0150206083c04d834303e209f417b825506071b34b464255958e2d2c35888871059040e107809b03e22f5c0818bd0841f0054422838101360d0c00a820f05ce2ea457285c52dde2e8c27c889a841f0d0c5eb8b9515f62c44844882d17ae2bec2e2879b2db2177a04dc343002a09541868303041e005404d825487032d741738b7281530fa413e83cf0e9a00a40eb815502a602a48494029829a04a40144343aab6006a186c2f105ea2f62181cb7305f62e1a12ac255172a0bec5d5425585ce0bac5ec41c1805a1d3400881218d9a0c32082c56f1ead013e2fb929e802b013c38a801481734e5cb104015820a013c05c85b9278202e400a8105003604842dc80350e364a64847850a8243041405c85b90036013c0d885d107c65eacae0814d0242013424f85b70a265c0c91081e282431614a0440b9820a013c18180150382048405c84fb174612ac58441c1820a4efc00d4121975612ac58740b9878602e4ad1843481732b94a058b08802b041400d804f002a446c09080b914ba070455c823d86e249620e0c5b9006a2aac27f86630c564f7c35c869503c629fc4368784817306bca1b83c9271a4e9c2ea96430f36437c05c91f70252006408c85b90b9e127c8e9803503ce1c5c2ac8199032e013433e80730b6e3dec282942d1669048600d8105009e005488d83e10ee62974558812115721d54b3186be82431a4c27d83dd0b9643d435c9425153220a41de886921764214332874f14de1c7c30140d58e22144a00ac1050036013c00a93bf01aa2a3452e85b911fe00d43aa8aab04aa2ae206ac01b274e04a49c694370b72173c9e4849f006a3174026922103810056082801b009e035400a8a8d1562297406d823d0686161455c8aab0eaa3f6200ac1050036013ca1b86b3274e04bc9c680ab0b764f240908035085600545f38be509ea107481240158b9600545d18bdd04ab1af433184ff0c55) (q (ReplayFast.packedGroup 6 0x1d540ab430d86f20c320d4c57703510176323805c9137158445240358b7600d2444c06d00291f5e24092a28ef712043bd47b380c255623d7c27d19c11d4e1f2892c8a73173429c465182da222218cc3cb0631165610a83d70b8653cc389855909ef4214298410389f2040a10ac1030ca2040ca388595042a170c2b785dd105a20bc842908d0aae170c2ec875b15be0f6c4628750842b085427b8b9315f215ec3d7455787ba155a345d5a914ad155e21f85d3211242140e981d101a2050cac292770d721d4c2ab4595943627ac1ed82af8ade52248ab80d111550a6e2bd9156842b2bfc5cc83d90af60a6ca44814301a21a2a081c215055e51c408183d52dca03442e285df105a42240e881430bb21f5c38f932f0d721652081cae30b861ce40818acc855f08542e18b930e72040c5ab42159136170c2ef882d0f660abc10a47b3a8e2170c2ef882f211a17641ed87b322b22bfc35c875b118116562ca95850b1d226e2e1889a918f19944fe48c58d72230662d8740917f5dcc37e48bd946a50cc50d48bb91762e6417a8b5691770bac1708b7691670bec17382f116c1101e8f18406915f3694ae1916c860f09f418346c5804a1b14bc748ab8d725612446c03b111922a68069066911b00e444c875c910b174c9a4833d0676155a43fc13b1d311ebe35e977a8e570f1cb3c46d384fa08943518338887310e45ff46c79c463b240b78ea48d0f5bc44dd42818d0e192463a406d80da132c08142658c92099436982812a51135e1ef83f0860f088c183884f07590e8e3408223074501b6081806d07c209f41e385d92536135c39591011f6e030436383ad060a079c1c646c78e564404060827d07c206ccae886c68e571aa43ab44d780da040c2ec87290eae1b3426b80e123a11ca601294c10d8b1a3ca7144d787c209f41e386cd23a21e1425580e7075a0c1e18382250f5d0d2e1118680868705d476342a38b36488a036c06d0e56040c1e38343111a1914151806106965564ab696bd05561bdc35486fb231a22bc44284f92b5229b2151c1030c8a1cac1a1888d00da10fc2ec95eb229a51c400396bb23b601a41518f8909ae181c37c91cd115604f496344d790fe135a151c43f0ba6336436286f90d920a8c2868728911b174ca3888b2868701b421f872b020622a493b916d1b4a223496386af068622d69ca823c8d1710fc979868a90ff13e443f434b8ba60f1c970834b0dee311a455c5d325c20d2a43fcb330ed70ef436045aba4ea311211ad3692a4901b62e981030e5621fc45583c70bb21d5caf58235229a51c48ed800700d601b403485ab0ed6181c37c9639116a544c8e6970d03324b1a3b5c4fd2db65bbc3b545ab90fe040c39585d9115657aca38914d23b601a4036806b000e08d427e94770e3e22ec30396390b56244245dd7091baa2c9245ac6fb0df258e4155951b238d1dae5928ac50ed629aa44ec4fd09f22aa451e889d177108d62ec81030e5621fc45595eb229a3704780947109ae476c11a806b1dd922ce9a492fd00d647c243fc72b02060f1c6d280970ba645b401b8093001e018c0338717250a2eb443f966a89af170c2ef882f211a43e459084d7158122be4e782c3140122b67448fb901e637f2455d5bd25c2025a443c73100011cae08183c7110e3e6a345c5d3115213a493b85570e561a2a454c43f2509229e88b832e8fab09cc3ea826a910b3c0477688851e9522362e98b4509ce129cb35488786de040a442c44d087e4c0c79a46a38e7a1a8c7db48538922125c01e91c882ff47ec6d48dbb02fe370a423c5f325e121167e986db20ae1b7c83046db8db61b9482c48378366442a414c0792c05209e172807d1be110e621c8c1090473a8c70d816f1d8d1a2e34586d28e2b5aec003813c895716cc622804c8687160c4e041d988ea11a4703410383b25c9c2a185f9068612ac3669495196e3c3c081868f1ea213e407e9573154112aeb938543068612aca388f5109fa170c2b785dd105a421438a8cd90d7250ac8ab83db15bd1c565c88a9f0ed62bda255c54328e212ac27c8b930e8e2be20ecc1d92e4e17e42ec8705ab2e53c20ecd7270a860d0c2b78f5b03b21c142808823154e160cad48a3a8e0b17844169089104e2c443828a8683b35c9c2a187150ade3d6c1a185f90bb207642c7882919b2140435c8d4f17311c56b9385430e2a3d42414c5e1105e1e5441487b3150e479c50d4829954e479c51d48278e0a295a411c50109fa2f3a37ec491007a125a081c27d07964ccc15495410dfa30ac101810290371e7c0f34807879607ec1b5958d2b36201a0ecd331079651b40ec839b03ca080cb484819968a0344892481583d61114938480787965352171c4290c5a0b8a401c75b2c511ff617d975e8fe317643f847f985ce2a423f8c58f1e891f8e173890e83772bac0dd8a568faf170cbd147d58c4a19da1a5c58306951f2684490850f87535c9ec942a8f7b15c44f647bb8f761ef42298eb48f7b3ce42368dbe8f773c8c79484611b791ee69b182aa8f6f03f4787479f836657f23c8c3d52c891dce3b99518855b0ab415580450b511e261e781c68eff171464247738b7a030c24f88ea869710fc1a5474382d2058c00c47158a0213e45ea47118b3a4cd2375c2ff06a51a8e35586a3003918be091862e8d7f16b4622465189fa5c3a2a2c27d0a89) (ReplayFast.packedGroup 6 0x4fa2379d5872821155e2e590850aae4fa400a46918afe562a21dd023209611ac70e438d93ae049c513432589321934249426594360d8c4fc425d84ba223a06cc26501b21d5a163c35f1f810996b5180d98d2203642fa82651492284434a86f284cb1a4406c85f504ca285c452869b28f621a44f09089210a0c9c4fa9557244e050c38f84130d663d9a132c0d90bea1c3206cc0d914920b1c4f783e3064a287c17586bd078e0ffc784843b1e0e3c043718f0504ca4782192c2c7223627ba163ca492b46287c1f0827d058e5a0436289db10d24e9c4db832501ce0a343de4325a53609f41e387ab071a238450040d981b21fa42dd938d064e02dc4fa8325144a036c15893bb0f421e9c38f908d110243e4ada8a31149a0b7c0b48412864b0c9c4fa93a7035e0f8413e9681253621a487c8a31064a32c418d47e993c209eea07874881b31a4c3f480d904f64e3419380ab2786279a13dc0d90fd21fc435e90ef04f62734068938e8fe343bc4e940d98fd21a4c3f8938d015613ec9e180d910e21dbc9f087ab13f11fc687795a313a51fa634986c50fd243bc3f881bf274e13ec40389e92ce221c43b793e10f56278a403d29b04fa0f841e39329063623844f147f1a23627323f4c27d07c21a4cb4088690e811bce17a8f068d231bcc34887e90fe228e2402c01b0ee11fc651a87f113d60f9c30791a3079e283407488bc8fe3568c50d83e50fe2283417a9169105621a413b96808fe31a4c27d95a314365a3c4fe82f9118e4f7a3f4c7bf0de71a445248a3b149e218c50b83cf0c1e27d446e8a250dde5a3c17b8a068d231bcc3df869114691efe17d95668de7292451d89e107ae51ec50b9543070654d460b8793144a0bdc1aa8a072c661ebc07489f48d2343bc4eb463d823a048c54b45658a8615942bc810304764e545e84565820615e411d85c30fd22efa11dc5650e4a08ea308c5c3113d038e1f383cf036209f407145fb86d657322f0c36b28010e861b492f881df1764077432d85061afa183c68f100d0b461d0839306590a5e059869705ea1bcc14b93eb0211038e07183f10d4e04dc08d95aa81c709f41f383cf035e43541548fb7016e0c1c1d682d101c618f22bcc10309f200542b285d90f7d096e1ee8c0682c71c946ea410382c6040c15785431469040e12d810322360abc0b18af900da219c5b844bb87660ed453e42af855e058c25d8a490b8601b40fb8a10897f20142ee44bb897e058c08182af097627bc96684fd147912ee0b182af0b8612fc27e8a3d0aae20b4bd94419a1c21a4443442af8206446c2e182af0af610642ee42af82065aac25f810302c601b425d9395113a1fc41ee82ae89772b5425d830e87570eac2f044bfa8e2058c03685c30af221545084419905a058c0368103083212fa2bcc16300da040c2e1979b10aa12ea25fc6110d8112ee417908d105a2b5487c963306d22d9a0b1c1032236058a250c36f0bf5058e0b184a1097627ac03689e509f21fba25dc1030942058c2e1806d13ca13e4a3389cd079212ec4fa84a102c601b44f2869705ea13e42e19467139a02cc9e3883d078212fc41590bb0ab221a4848838708d2421435c874f13da1c7c21f92052dae1674a8344bb89f202cc34d93c722d221c43668809097615e424d8c44894313e42e285d91166177a11fc2ed112d058e358806d105e423425081631072170c27c88850fde23220b1c4f9047e040c25088310eda1e34417908d105a421403688390b860f84465836905fe22542fd821b0ea656240b181690e3e006480b82832cad225617f889500f20d9c9c9941e9197170c9e390f9159d225639c8abc894313e425046bf87ca46ba250c5d9094208fc1e4810307c220b4844908500da1764aab92272d02050c38f828300aa4864388950e8833421484494d701a2149c1e49297044655b46d2423f8d6201b44178795211a08fc20c84f90d7d08fe2e28895047e20bc846806d05865dfa11fc06d02060f844169681210a422429382c9047d2326bc294f2918b20dc09e48c184364ac467048bb80a20c1a459c82d0c574214913871f28561ae484495570286535c068862b00a91066b8b8365083120e68b49784883315ec2e185dd105e20e43ca87e52e2e0f5c1f9841911570ecc5294885a78e2b4238ec88f06ba1c7241fc5d3087e3114ac291cd0b5a0344b5985f08207170c081806d107e2d6c50f88438af6210c2ee483f820601b441f880f142120fe081880f0b8601b42bd85dd105a4224aa6947115a91fc641f8a5a8f7b43e4515410389f2040a15dc62f15e9040e15d806d0206170c2ef882d105e423439c90f907be2d541b482ff2afa51c456646bfa72a1fc22d5c0b32e3913de21f805485771ef415d85590b860f6c2ef84f710590aee08187bd0b861784416908507b61d4435c83df0b561eac7d982bb0d7e22122d5d4710b861784416908507b61d4435c8ce90e3e20bc84688ab0b5622ec1ef9395116516ae2e9843f0b5522ae2e285df0aae20b23f8d16911551ef62b787f08af315e43de48bb86760aea459d16921c622ae5298acf1192279215dcf011e960aec77648a5a2d2285a2cac5d90ae25e7202ad0852112174ca2f9557244e16b402a423f819645b210ac3db13cd040e2ca82150206096c11f8a3c820712a408146db916622ea203d221080d191e37386da82af)))) (q (q (ReplayFast.packedGroup 6 0x2b4225fc5c5097d191636b8a6280bb0174081939510791016067940080bb1764202875f0ade3d6c2c7844d0612093407782b30c8a486466c8f43059a017477c46458bb21d7c2b78f5b0b1e2d140774405861209341f083c50c8a101240dc5d3093e206a463c45b208122661788b1e8657096419542018402578c44c46fd8dfa5772461c30922360932460c28d038522f602d89ea849b093444b8160907b176441e48b98cea125a455c49f0ba649c462e8445114b012c93f424da72a093244eca530b8613f41e0972f22b9221640789e490335d04a6d424d802a05843a3854300a6093457c816100da5b72126c015049a174c2e28c530f9220b2345c09f0031093612680530ade53cc3458c7314ad1a2e98289eb0d16170c38c83c12dde2b42360d163117222aa308c56513e115e628085de895b5bc49ab424d8bb20054036824c82c312b42bc979902c112b6256805315ba17144258b888af312b45aa80530eee2b72279c9ab2f2512b69ca85430ade014c0b086110b8a1774417908d0af204c42799519111212b45c946118a862b7a2ebc9ab1a950a6e280824a82c3058450c805315ba0a6caf38b8c8537058450c805315ba1594187882d21120f7414d95f729ad05869ca81608af34a6454344f395be1714279416180a6058403685d90eb603ba0b0c56f02c217643ad80ef1eb63c3c2c78f870b8a2064279d6cf0e3105860b0856513ce282450f96d11809093636d956880a7556c029423b9522093453a4161943615e45c9405382c222740298a190aca170c2eb889f1509014e02981030aca287c2568a2080a717642798053047622142eb89d32e5a352a11dc5d909e608ec02944f3878a13cc0368611070e1b02308c06d0c22203c53a489d82c2150c418c831143608ec00a483180da203c5ab4817aa1645321dfc0b1015e2d9a0b0d55b02c20abe44b888882c30584157881714160efc4ea48178af6170c2ee882f211a205a157c16110620f24157889c906347fc3604817abde4a6453b45d78bae0f2410c83892b9d176eaf78a0c82c3556c0b0416380da20c20b0cc730a8622940b089d70b860f6c0b180150ac656d4440880b10ee176c08c84f9296a16f451a416380da205c5064161914a058c2ec875b01de05841ed85650ade22f240bc2e1102d22f6a3191570d720794aca48b3823221da0b1c57b02c651c455148a5a8e20f8c00a83db0b864fa443e91090bae457c0a1943c855f13cc15744ad89f212b2279c5bd258e13cc0e4489d802a225e2b18162877f0efc360489589fa519a442c5710ab62882433c563002920f63af80ee907300dc8f64831802a209ebc9965d1059205e081946302c217643ad81030bb207945a2858f0ade3f8a3f4d54f2af909460ec87e8848f4d24113806b09d1045e1c88116848b094440b8245048e38aa40bce030492403a128cf911f3e09446ec41d9902e076421d481788c611bc2388e0a900f3d546e3817d1d2d1fd674a8e8b02ee36a23f8ce1d2c36117470947e9af0e386a3e1c047085901c6038816a8e272b643898af285173a7c1458e8d02ee36aa109c16d04250ae615c81eb2f2d1ef61c88c5e84ff0f74844908529ae555c068814328ae563c13f478fa11242142e987c28d9f15ac36742138ad6084a389c1ef159109fe1f288c082574f6c13f812a8d9f1c949d695b48d6b0db435a41b98372205c44546b585fe4dfa095c12b02660062315c5070abe1e3a2c8c5c70e4a14cc8868744842b0f7410a4557877a01621f7c5c70e4a50ec2994393887e47344c1438787860f044e8432987ba0c1e46193e8856b15fc24840d98c2e13aa05ac7552cc900be01780b5042e036213dc36f24b109de3928a12842f1d5420086b3042d0996380870329d64732017c0d904ee00bc13286c504f656844f5427b84fa0f9426c8a2707961b3a132c6cd2b4209941eb968d0b22278a132c27d07ca5a04389402f805e287cab08a34805f02d413b802f04ca09ec4f581df13ad099650d83d901b6172c15893bb0f421e9c39287951022423444080150e9243e44eb8a2704ca28cc27a82b513fa025c41342b585fe0f3c0fd836b06520464b3942658afe14c2017c0b504ee0f5c01782b52ac209944f38c1703be274a15ac8dd13f20bdc377402f87ae00bcab089e703be274c05890e52ae60c1c50c4299a8e20052017c3d711ba239c50c83cb03f60bfc1b583290232551c65f89d310d204b4844802f2afa535c10f839b01a2006ca14828c84ef02d406c83ef04ee284435d8a3484ef18ac50680b307821a6ca3d916913ae21a443885bb211242143c187c504ee0a6417689fd0d6a0a0e1c982832a1d09de842908904ee0e1c9f480150d6a27f415a8a330aae4b344f546b5a24e1ad44f5462b90c6559c17b89f70c56446c4f2462b91ce1b5c50545af84ee1afa1f7c3ef0b5e286c4318a088b5f558445e8a0c87df28d450885af143d02d606c80b50c5656841f7462b94460fbc0378a2f07b643e4434908527d256721f7c3ef0f7a27cc1de805921f2292c3158868816b0fbc3de83ef148e285434d87e913be02d4ab947e9942a0c241e487ab0fea28123ded395145d0fbe51c8a4701b201bc51783ef11ce43e443189f310e628541fc80e3185a277a1f7ca3900de28bc1d88a2307a60d6c17383ef0fb6422415889f3210a56d4ace470daaaa) (q (ReplayFast.packedGroup 6 0x222400a82c9059e03bc41642c9976e10d45b141bd893e47620a9c015029b06bc0a640ef8ba602a42b2849f0b7a13dc02a804d088e1e7c08340e38c5e02a605481bd0ed6038c2a18a2681c702a40de876b00a603bc0718a2b03e2203c50540e381de014c1f080a9037a1dac2e184f90d621ce44168a0b04fa5a0407189e8829b1b340a9412585da19aa077c54301dd040e0de8125146103be02982c9020602a42e182c9059603bc2de8053029a140427e8a171486127c88d84d113ea4a5c50381ef05da123400a8b4507da206a0a6c5c302990b2e51d81f714190b263cd80ee8207446c30840ef820602a42ec875701dd0aee88d8052855f0dbcb2440a9855e02a2126c1af057502a6054816387ae058a054c053020a0934054827d079e06bc6c08aeb057704c41b682c925f10abe279816085370f3c0d782ae823709f41f283f102360a6a157c9b70d9a0a6e13e83e507e243cc11288bb026e0aa20a9c5d3261e039c0a9423b86c255c20b0c8890209054e93885bd093e12ac3cf84450b6e163428688a480a7054c3b5805282a7054c11d8161053618bc4f3429b82a60584126c6670209054e11d81530536093415785c3113e59344f442af939a18bc52a415384760a6c1578897002a15bc2de815307b606bc8ab86b903910abe1ed82ca85370abc082423b84761d1c0b0856311120414317964d13a508ee0a986c30536058425486d50476005487c878f10d10a6e0a983dd0d8616f40d785c516221e9c44087510d72176c00a81c9893e174c25596a71155054e0e4815315d20f6c14d816382c6041214dc24d057627d20a9c5c30af220b44179085211a500c0a941c98a620724361829b11120414512862f02c10a6e254823b87ba17140d5855b0a0e5c14a44915725f61c9c069849c839314c4361829b1112005408285010b8a177c41787950b2a08ec2e2816107ba30c441883c90b7a14042ef882d22b21ae43bf80d1093e174c27b82d9009a1e7c0e44595820a05849db84cd1411158e24681608a635b842ac8b110f4e2204ad19089105a0f642e285630b2a5e4c16785311499158e082856311111b0e08184f300291a0e1e7801b21a90e2617882fb15b502fe05f83888207040c03681048ccf12344444611820a017c5058a31086a27a20e4c58d039117c6bb695c2840f018c0b541c5a3ee081c0e245c1823a0e322d2d5e715d50c661b68318865b04c419641d98ab207622c9c56f0fb115b60b08b8e80bb05b402e424d861209322b2c16d0ac914a62e58854897f174c2f844358b8a07da1c0c66906be4e7a0a6cd2d0bbd04160828381086a36040a644358b8a017c21a85c518b229da21bd0892aae10cc296805500290eae280856d0a510e060a68d812ab612fc082c3810756160c02f86b302090eae00a85c10fe50e060a68d810ade556c02f83ab078210dc1c043ab89fa0eac3bb955b11390e061c08aec8a5301f4333847a851f14a4730828f1cad14a67ce8cfd1fb90e06b268a58829b053402f838116c6556c56885c5086b0ef438c43818ade0e02149c35f03de0bb414943b98df659da1c0c14d2ab6017c1dc86b31eae14a42c183810b8a10d21c0c38115ed14a60a683b92ab614a421acbc10bb90ee60a684352ab6017c57c8bb10b8a0ee438c4381a2d221c4404887310161a6c1c045298b82171457d414d8c221aecaad856f00be053456744f18486090470e44b782ba42821c0c4f1083a0e042c984b6886b017caad85430b86169462986d50b8612a4416882f2112421421a81ab2a9a535caab92272856034406986b90c7e12743ba85290ebd127634186c3093a213221ac82f211a10d23afd30f002916962ec875f00be57a21f4c12516d908ce11989a70fb5075e87c91930a3d054e87c8160829b0ec42e183d7112104a654a945b16c9045e28083b50ff900a6b218029029a1fec0a9402987d2075c8af81290052169408b475b86e6511a382c85f2bdd017e184805f04991b0617087668bb70f64413432d879a0de419685a780a24be202fc54300bd0cb61bc83cd05fe053c19694172b12006202fc6c10dae017a25fcc7314a5017e2b781bd0bb6017c09883cd05fe0db42d3405f8e0a17142ee882f211a017c25f95ef253229e2382c05f0d83170c0de911b284a1fcc568405f8ade017c308c5c51095017e0de861102620f341f585db22365b8c02f835505fe169a308c56f0c2217141ea88490d7e34fa308c5c30c211afe17b82f114c518461f5911b2dc60f5c36045ab8b563e3c56a405f80be0fda2edc1bd06da06f42ed81a50bb218447ad815d10cd18468db875a8bb746dc2ed432d836a0cb22edc559223617643ad8f0f2dc617143fb85dc837b06f42bdc309049a1764085875b02161c12187c0011d6e14b479a405d8aca06f41e58309049a09f42ec805d0d523edc085875b196e1afa164c0510d7d06f60de85651186040c2b782c88597040c4138610837b15bc18788c3037a0b2644285c30bba20bc1ee908d2e0a57bc13b41bd861e230c184824d110a17142ee882f211a0b242ed85c50bba20b41ee83b70aa606f2164c30f11862214184824d0b8a1774416908521120f84b40852705960b24987430f8af620f4187882d21120f74b82871f22ae4e542ec875b0bb232dcacb86b90b8a2fb441f80ee907b4e542e185dd105e423446194f32bde) (ReplayFast.packedGroup 6 0x56e0ad824304922ffa0adcc110482343a015c02b2d1a0c0c19683c70eb23d443db8e5280571ebc04f81fd035e0f3c0ad82f30056046a0adc3e503fa0f3c13e81af07e215140ad87af013e5a3410d822903fe1eac3ac826f046201a40b5830509c208b41d6802b0c5235dc6b08d4919f6113c914426f84360f942fd805303fa1eac0ff801502b600bcb4686b9025206fc13782a107620d6432142a1ad1a1ae4b478aff15f259c4874882084df16941eb968f15ea1cd457741ff80a6086c0fe87af079e056cb2c82a103fe09bc93d95c30ec2378a0ffc1fd07ca0f3c13e81af07e25a340ff822c854307f41e783e504fa06bc1f8968d061a00ac11641fd8f5e5a340fe83c707960a8410d83ab04de09ac18183d906e60d54055834b00a61ae41d783e909de00ba1f4ca972d0e2a721ecc65f0d720f645538aa115261a4c27d84cf21f10f668df803f06e61d642e086b31d5d0eae04f966a86970f5c86541fd8f5e027c13e81fd05e60aa402080c685e71a3c3538025023507f6b4687af043609f404f8c2b2d0a46fcb3582f303fa497c30f826e865b09f4b4d90d4865316ec8538104862b1b543ac42958afe0a5215ed29d0e460af2188c52328a20e3c10c81e4861b187c92f43019e4a10ac9b7803d1b410b6639e873f00390b3e1678a63016629b2167c0af29950b2e3ea867c825707ec1e590c902564be2164c067089505468ed8da4826304bc0148379061a04c400a8301284e1d3405b801b02a2020c0ce415b825e0c34180815a8587136c9b042bb8b7652d215bc0532c9a2ab214ac5cd2811096e2088c1484a322a480690110e6641c2125cf5704963d82126cdc91e1603e4727424b8e5e0002122c0532a29076612881d9048a10ec233902a848b11ccba642339bd63ee407d8e5c83ef014c38941c180a62cfa0ddc8ad01ee03fc6d341ad879e16a400d82a682ab3d346e480ff1e1504be6c08105870a01b62dd805980524f4400a402980520164036832d0d69016601483cd00da09f4126402980da0554014805907c24e9c8e981991f650166036815500520f249d3812f271a437c2ea8327020a16ec02c81c52b2217d432c81ad006a19f40498371048906b65608b1306522cca02cc06d02aa00a49d3929b0332472a014c05b035a1e6c0368029020a2bac8ff8058835b04140aa85bb00da06b414181bb03820f5c88d8acf060e2bba0e0c72520f64eec17b82f101a2338458941bb835a01b40828bb116c6446c18383dd15d506b60368155038205540b0c759071504166c08e0500da05549df85bb02c21c941de810515a202a42af859102321c140a181c706aa0d7c1c891bd15850586036815502c25e5443d908d230a1a3c43e876d0e4a16ec8bb85590e6e197c94741638e1e1b2c39641618eb257a20aac05302aa36045da805302aa01b488d8af302c208cc5b5416180da0a6c07141559b02381403680530aae560a08bc21b2c9503be1eb86f280db045c036943702aa058419393a701de2b720b0c11700da50dc0aa805b17110556036815502c24efc036416180da045c02d85bb286e2bac1ec93e910f642340b095ef16c505861e788b3038d054e2af9193217901b608b806d00df052c2b6406daab63604029811700de01b20a5c05300dd01b60298bb500a60edc0368af2822f556c08b412980a6378a08bce05029604a49e481168297155c56f83db27d24ed443d41299b02014c2ab8afc822f038c094811702a62b7a08bc0e3022e03bc9d341178252038c5cc81170db62d5c14a8b2306e60adc43887c50d2a0c2405486b302323f048b58311029504a6071812902ab4e9c08c83db10ed054e08193a68253038c18486b3022e1b6c78541178b7604161e781c70207046405440ef8232161a071c053035902a6283855f285901b62e48c1280bf1c24289405d881a216c42e90850f9e0c543a7405380a615ec02f405380ba170c44f805d0586170c05480ef00da1dac02985d9141628aca2d88950f2a28a441786cd19b2180202ec0a900da014c077876b00ba275453b8565020614a407141038ed601740818a9901de27542b2806d00a613f43668cd91529040e3b5805d00da03bc4ea856500a6096c071d57714a902a62fc88890152156c07140a980ba1dac2fc806d00a6222407789d50aca096c3548a551f6e02a2077c1052f32041403680ef02061aa402985d91005040e161876b00a62ec442495a115dd03be082979900ba1dac0b18a9280db170c036811700da170c3b580ef01c60414a34889f141503be03685c30ed6227c0778103144d045e3b585710ab605844448a31099a282a077c76b00da170c2ee8161105e1e5402e80532a66175c57a8117037501b63b5805d153a03bc0a9805d0ed6014c03696ab14a901b602e876b0a0201b453b87ef1526170c2ef8833100220bc3ca882d00a613dc02a812908664a5c1d58a6682a71dac02e89d50b862a7428085df105a422454c840305762952077c05300ba1dac54e850102c254cc1258a5481c7014c44483c7104a352a054c1b107ca09f41e39101075a030405d830502aa0d2c00c405d8576014c054856501de07c4071805d02a62b3c2e1884282a703bc054856500a6579c0a940ef81c602a402e856501de1e6c42083e881df03bc054805d01c6170c2b28af503ee1e6c56740ef8b86038c054805d04b6))) (q (ReplayFast.packedGroup 6 0xec41dd843a8a071f243ed430389f20b842d2424586960b842c341c1848a0702094c303029608c4094856306b61832181c14b046204a41ef8fb32c9a0c0a094c12906e21bcc281431784920c5a379c6f304621d5c20046f38eae0f7c88c9625060510561f394dd22be057c20a46e1a9621e12365c6cb0de61b843828e148ec709d4a02826a8ebf17dc4914751a8de4932142c2d905091d36359824a87030e043a2474782761acc0918e988e7f16e424f8c928e7302cc05784108e6f1cdc0be81731b351cde71981771b311cbe32694548e4f454cb9b45c18b82048c5494723a39a48021edc3d707b60cb238cc4fd04de0d642b247138d4a20540254711816202cc01a46798eca10ac01e81a28ae70dac69043d387a615ca192c679064a19f2387cecb1c5e05bc75647099d8a37f40bb8ffe8e0b1bcc22c8e248de71b2c370846f08ae385a370c47308e2231a365c7f12c3611d422f903a8d870df438e88928d63122433e41fd827607f234cc4470886162a30ecee10c3a3cba322d3612e0515ce1ea8abe8aa7060475c45338fea14cc0b7817d1d7114ce6e181731b5d12362cf876288ef1c449e8430d891a2f541ef908108ee00bc2a9848d17aa0c341188533156a4e9c08c83610ae62f84ab893b50f1515ce23b802f091a2f5418681432f562c2c0a48be707ba07fa2a9c553161608c41de955729fe1e822a9c231091a2f5400d8ab50a6711dc287d625005d123623b8253005d0286050954888ef12341868477046250dc55a93bf0e162c2a246c48d17ce2f541868477046250dc55a83b507ae171c9f48725110603bc3f28363058a1f8c5a68b8300562e9a246c30d17aa12349df8b0a891b0c3423b8231286e2ad41da85cb1826057417f836d174e4cdc8de871f169a0d8c07744778612123423b8bd504620d541af8b4d077a0f7c186911d17064efc58592970d822e9a246c47717aa0dc4358447784620c341f583292c8e2ad210bc123046104f6287813c8353010c9674161a95a1ee2054c6d502c100d601a8a5328e206a410b89d1024629fc05481a8842f00d452993bf091906a60d48a79006a294c02d947114fd06a6246803514a629dc0d48a7f0b8e5eac0a1872508021d545418477006a294ca01821688ef21f48848532842f446c53a41a9806a51c45294035891a11dc53c81a913a2085c54195a314ea0dc494b8a6305f246dc01a4477842e2a0cad18a7505f60f740d489d1091a154cb1b83f701a21f6c3f090852c6624ec400942b244e4fa41b98a7d0d721a6453f8a6309f629ec33284768aa7085c54195a314ea0d6c1b18572842f0f7410b8a79197e2374b7488690aa629d22b9c64514ed11de02a84330ae611da0d4c1a907ba1234af38a7f03ff15fc0ff41a98352579c53f41a9891a131453c8217150629ec3618663009a06a453e86cb0d1e2fbc3a041a98d2610743a0886f272a204c0d48a768d9705b424685b9093e4f3ca0d879f235a010c84e842f1ab6188c53b81231d551b0e2e7848c8d6b172c1ee82218442074210bc21709191ac63068230806b00d434fc6651e3a58b478c403586be08c49df8665159e00d453b83c321761c6c5b34035805200d435980150cfa2d942c093a08d331c7c392801502ba5432335c0010ccf1c9400a4647aa3e0f62203c49f0b9e101a321d3610a25101e85c840709d5083e2dc820f279d17f62f985fc8c5f16e4a0d45898d2a29f21d3ca830d362ad21cacc6d17e205bc63d432783660c9c36286992f1d0c9e0d7828d2eda5302146d4c1109e0e9c1ca80250d1e0a3211bccdb2c7235e46078bf9046e2ff2146d4e30552536a00dd471003505969cf874081bf00e401b97b680370f8c98580150052057c0b290a3002a00a40af8165020e00bc19380df2f6e006c908858902fe0da410940df82ca0054014815f020e00bc19380df051a084e2c482131145184613e83e5289118060a585448bf3052c1c245dfade2483a298c647108a1b84374906e856f0adc137422f9b723b9c303822f1d9e58ecb1c800701d908c62fc8bc50a6208c457a85df153a0c9c02d8bb68bf308c4a388af48bbf07ccad48a3083e714c411893bf15e9014e2e4814903e500be029802e8a2b014c28a45dd80a65ab22edc05329f1176602989f28baf014c4ab45c580a628522e1c05316bd16960298ae68b2b014c511458d80a625ca2c3c053170915ee0298be28af3014c55b457180a62c122b7c05314bd15960298bcc8ac7014c5ed455b80a62daa2a2c053145d150e0298bb48a63014c5e3452980a622c2291c0531495140e0298a4e8a03014c4ef44fd80a6290227cc05315b113ce0298b80899f014c59b44cd80a62caa24ec053159112360298a808877014c552443580a62ab2208c053156510360298a9a8807014c53843f180a62d1a1f6c0530a050fa60298ba487b3014c547434b80a62ea2196c053172d0c360298be88607014c55d42f380a626c2150c05317bd09be0298bba8487014c5cf424180a62dea118c231178a09049d28a9c846309041188a9c8483014c5e385bb2402090451882432bce2f12121c75900a609045e385bb271a4e9c01f805314622f1c4c180110d662ef4048807b1b9109061208029178909060299441178d08c60298bc70b9a56a494c8a3110d21604964859d27a107fe2e5869e83fb0df444786511d25) (q (ReplayFast.packedGroup 6 0x7bc12040dd89fa0fc404b82f900f20d746f540b38d724ee2054c0310aca01ac3b98b6f062201dc57b406b80d602a401880dd21f60ca40178bc90166005418395e716de077c57b40b3806201ac5e480dd01522e44018943316de0f3c02685bb035e1dc48bb81c7017a02dc2ac811903be1d0c57b82b101b61e849dd8811211a1c7c28d851f0e82141425784bf1cf502a688d806b015200c45e78bc900622bdc2e5829b16de02cc0d7869b22d20134434887104fe1f1459c823f05da2ebc41583cd0b5d01ae06e93c9003603741e485bb01522f84583806b0512543ca8382db17420f84a3a86b9119d01ae00d80a9160e03749d381af16fa01ac5d083e104fa4a6c026831b09b22ef2035c3c92cf2006c0548b0701ba0ac43d2878301b60acc9c680ab16920b9473b810123b6018403c806b148650dc11740dd8062159406e824307c2006c2b882a10a2a047c2ae8240823f45a44349089210a0a4a06ec0310aca006c2b8881d0a2902a605480310aca4e54054826f01520a8427d80dd04860bac78040dd81520a84349918510e21dbc27d93e107e21f143c182a109f600c42b2802b04360dbc14b8240815302a49c680ab00360f2406e811f035a1d0427d938d0156006c1e485bb0daa06bc4348871211a20243b784bd27c2126c842804d2cb22b1433e85cf244e5e54a2f851d0e3e00549b0874c835b037405483c900364e34055811f009a16ec58083dd0b96173c3a08869211242140e9942b01a21ae427583a32c01047e08f8b012b462e6a08fc4fb27861d04438876f27c259e459240dd8d1e013406e83cf023e006c9d386931602568c5cd83e104fa20dca9382230d05047e018869317910376349869516f100c601881ad023e045c0f686bb01ba2b4a0f6c6bb00620f5caaf8b58823f00c41eb828713f607b45ac91410706047a0f6c1ad00620f5c4fd911b15a506b60d688dd00620f5c1438b5910c60b143448b9a835b06b437780310f7e2df436683b705ee18ec58b41ad850e172c1eb886305e20b143ed893b04fe07b45a140dd80620a1c1f585bb0652283c3f38c0d01ba0b7c2778b648063082408b879b050e082408b83cf03e200c40d68b3105ee183c3778aec835b0a1c1f58209022e0ca410240318412045c0d7804d07ae0a1c114843503f604d485a82ff06d615ccad9812d197e554c43482e7035a2b8410f8030886b082408b81f105120a1c0ef843511ba2bb2104c3b7041213dcaa8804d0a921f8c37889ff06322c9227bc209076e07c41eb8b3105ee576a104c4cf076e07c4143955104121f8c8548b8b277e5a3c57644cf86d61e620f8c3d7050e0fac0f88329099d07c61d884f72c8e045c27787bf148600bc4f681f10b96304c50e44f7850e59340ef8116899f439408b44cd876e03be07780148623013418844b185fe07eca558d8b0ec511ee190918c86c723fc01742878a2a0a1c7028362850f14541f5814b08f6041427e83d7050e1f6c84290890e3215c4158955729ae50ac91382430286034435c871f2c9e0fc404b807906fa36ea23dc1172c8e14521b1d4710af508161eb96e907d60d542fc836506c604d44ff82ff13da081446e8a1c8527172caa68243016614548b4886f10e2149c3e887c504360a4c1f84311a53a173c2dd81af08f6127c18882bc88f7127c29c82bc886b2e2c598802b16c910062b0811d2b9654121fcc71b022d0fa62ce979e87b71c4454b43818e6e38d218bc533005d0ba62678937080508ee11d8501024e151211dc123023a103208bc117153e0ba411d8aab062e226c4ec4317886a0c5c9df8a58862f08ec55583dd2f2a579c43d908513b2423418b434b8a4a3cfa18bc23b15561c94000875f10ee4f9c3a2911702322a541d78c188477045c54f8435062e2aa42dc823b0e8a1d0487c83af0d1e2a5417f836928360cb69b19782862f10d408b8a9f04761d0487c8693152a2abc3aa8400847751c421a823b0b02276452c8559022e2a7c437908d065a1e343e8876d0a3a0d541b78a9509621cec53583bd062e0622196c117153e51c421a823b0b02276452c83df10d24234abe851d05fa2a541b0967e847751c452c823b10d2045c54f90f905d34e5454a423b886a17349e992c8822f08ec52c81172ac25aac544423b91ba2a2437782f714d60bc4b478a7a822f0edc55583d70b8e08ec08b8a5918262a241f2827d2d1e5a0440f8a6a822f045c557823b1556568454482e70289045e55585c707ae0edc21a82e9022e1cd45448a590a8e2aa211dcaab006a0bc40a2c72520f503be2e3872506ca03ba08fc93f16f1045e1ea83b705f61cd41fa86891551035e0db84b123a9034e8f389ec80df0f9408b400380060f64870887307f201bc9db859480df01bc00183d921c221a484283df10de204c1b8829f0722034c2d28dd1244e161c1a540d3a5c21b82037c00307b20cb41ed90e480070c241c2801b00de1694001859501475e642e18d810c8d000e1de85cb07ba06ac2c695e706960f7c2e990f910d221bc844908509ee01543e4878d0ffe535c0e8942b244e090c21983e901ae034c0a2863f0e4201ec2be84f5047611ec1c0811f0cc21334001836f01461a143f446e191160d2a306c3c72c7a4ba430f86e08833374420c458782ba4e421d0c3c50741158e4c1804c8a871d5462043bb8776150c1da840c8777) (ReplayFast.packedGroup 6 0x58c8de40a5a3b6029425785fb26a209643af88a6895f1acc24c40a581d6129c05291db071e12bc36d82a704b2173c1a7883506a21392257c5cf095e1394230d28708c112be00a86c90102493424cc8651e99125e55382eb150d000e001856c892b125417b82f905da2dda24ac49505ea0bec58a449591322d0223cc2f9158511de23b83f108aa3f1223bcded048237c21f4c3e918391186436834e87eb3ca42308f528447094c01794f507d613cc19484bb07ae59ec1fa854916ce088c58c93bf0dae2b521d8c3b10ef111d616287b488e7050cbd54471a1ee49fa0bbcdbb1e2e05dc759446f9406278c9d289ce88db186cbb686a088d74c5c96c8cd7222911a62c986b30b1e3d5a233c57f087e4b8a232c6b31b91118e354941a856b10fc15a445b8afe025c6dc444d8ca65dba0a9c1530e890d2e1e183c10069063e0c78463032a066c1a5418f833606540c7834b86da1acc232418f833611340c7848108b600541b686b3069511963f68f568163295c0588af886973d5c1a58eba88c711340cd91d326290e361c68f391ea60c6c794445188c60fe42288f4488c73c9c16d8f2488c309047a3438d88c20e342288f2288c33cdc1918f2688bf1b648bb445d89f61a4c9f0445b8b9a12049e9854e88b3116422d90250636414222dc343062e40c222cd043203a090481e44578ebe4b2a226c37106da0e1220fc44d083d0fb622683ec806311e4018445588d600c2229c46d00611146234803080fb01f4018444f89ea00c221ac4ff00611076233803087f3119401843f188e200c21edc56900610efe2b3803087471184018439788be00c21c6c45d00610e0e22d803086ef1164018434388ae00c2192c45500610c8e2298030863711440184317889e00c2188c47500610bce239803085b711bc01842c58cd200c215bc6630061009e2af80268543160423b4237845208da12dc55904b504ae1bc812a850709f41414297838a0e32149c48922a50a1e2e9871282c34dbc0b0427f879a2302137c16d0e39095e1cb85a683b7530c0ed40398b7645ac01c88568487188c3e1424188c600c2119d36301a506ee2ba8030830301a4a2741798c4a256a098c27d078e0f841d6411f8ff22a9a04dc16d0062025c27a85750f6101ee03d8030809300bc08f802f0b76260c00a91d30ab24e9c08c802790ee42f41bf881327c5002e3188555229a002c19180492712196c039863100a2009c04f8019026213240bc950b09be1444270809a82f30124191800b004e04c42648073013e030c16f91ee826300bc8eb8131237d009e31885551b49002e9b1847d0646095c31885550466009c0bc800b03763bea0bcc02726c611f419182570c621554384824301fe3eec0bb8ec08017002c0bf402784664d8c23e86310aaa09040bc8da5004e002c0c0817b1d45090631885551b4a4d8c23e802701fe06047814027804e08ce31885552299049611981251b3d009e9b1847d0646095c318855502fe009c12042438646095c31885551b7509060058dae84771934161844a845f0efc1ed422385e25cfa10cc21916320bc459d421985da0bdc5b84209834e05fc0174205833e0c5a0fbd0b50e3905f619281d882f305e40c0834282e7208c0fb817302fa36ca0fbcea31d1e05dc6d641d983b21264018405f89be0b0c02f41ed9e3207dc0f68fb883ef1ba436f900483e7579c56141f184ce19f20f7c263061a07bc7838f490dd23d720f7c1f103dd004e298884500263c1a0f8c6e30dca3c020f7cf291e0a3d1c37384af061907b636e8fbe82f3386c0bc8db283a718a48c041c582da17020d6cad12bce283209ec5930b1e1acc09d823b1d51049607f80f91cd101fe03f803081bb125c06e4117ac1e10ea06ec6cb0061035e2068e050875034e24a87bb006102a620e803080d74e543d5849d09f20f240fb812480bb0f3497c403386c215ac39285c700b900c60358117006600c40698bcb01522bdc2b2929910de4efc409939d1465034e0198031015251c457b40a9806600c42b2806b022e02a45e585cd009a56a494c964d2a3e28cc4348baf16de160484492c9056216c485a8b90815301ac9d28116806704f4035811723ce037406985d1015200bc019940881a7034c09e80a900d6035c08b40d381a601ac385811681a704f4054806b01a6045a09ec79d10ea01ac94c8116825f1acc74c40dd80d6045c05495a909f902a605483772bd202a605480dd0eaa4efc09e812f035a5e6456941ad80d6045c38590ef136a10640f9413d80d6045c4d28b0108321c2c5dc412f80d651ec08b40dd815201ac08b82a12f3251ec12040a981520374a38857105e601ac08b870b083209ba06ec0a90af602a406e85712b8e01ac15b40dd80d6045c3858dd104dd02a62dc93d1277e1d541b883df00d6045c00a872500021d7c33f80a9160e43ac569911d158a199494d8b0715c220d47af40a987f201ae03585bd01ba016405480dd00d6047e02691d30b1617341ef83c904324e9c2de81af093e1cfc3cf9451027a041c1b4970081bb06b4054812f0252006c28a8571023e568c121929701b9047e0d680a906de047a0d6cd81015104be054812f00d6006c28a83bd0ae206b412183df06de1b04b778240835b02a4097801b252e15c2097c14b025e047e03583f109fa01e404b814b0a2a16f43cd81c51b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x20841e382150d721284085948f0f0a18344f189e9064e1b4c1af81ec8043038c024802f0b72173c8bb802100ba446c23693cf225e454402785fd20b646a416c9243064e131a02ec021005e16e447f91770092050c08a801500ba4e3c107868f009e0cc42fe872d03c65dbc04f847d225e02ac2e3838701760fbc4e940bb8f821af413b8d9280bb16e423693cf08e2101c0f196bb00e10086017805d0b7245dc010858b013f16e48bb80f300d2530c39f8113038207940b54021805e01742dc9177009a03cc017805107520f1c15380c1013e008202ec02f07c209f405d805d0d4502ee01785b922ee06b402483df272a077c30d8417229a11b41e380bb2cf20ffc237833b046e035401080f283bf0f7c2dc91770362057c0f4873f0b1607062dc84230a2644bca0d85f70c0a31c20d6c02f0b72018c0d6828d0e7e044c0b583df238207a42458037225d06b603180912b8600f489741ab83665a7208ac1ab0eb204520d5c1ab149a04a402489e107864e942c8847313e906ae0d5947113e906ae094804913c222dc20c870b046104561b1812881ef09f41f290b511890356098873f022a0352079c5cf0b721c5c203847d283501de2e785b902ae585c3668755249e1ab40738327041e1c0c93886a505de08ea02ec6d12262078a02ac5a505ca1272029c0532d5e27aa029c5cf00a601dc50640538a061e42020ca270d76282a018c0f92dc601740e08031013a283419480350082014c24a96d30d9a03cc3c9874900a903ce2e690890a16535a02ec1c100a61734018809d01f25b8c24a96d305da27f4020832914d2516c3c9908929ae0344366840880a700c404e80f92dc6070400a805305da27f41ee832914d21c34a2d4053802a00c404e80f92dc607045068329006a014c02ac71b0431014e1ee870d0e9100c604e80f92dc606ac24a81c12da600c4176807907ba172c02a80f3002a052468385610a0e014c3d187a90d6a166401a878d06aa0d7424d818316c611ac08c805c81e756a40a6803480ab00c4176809d01f25b8c0e083dd00f205b424a96d304321b3402a81ad03fe005202ac097089e02a43938e068063070407c96e3013a579c00a85cd0b960f7458a83c12da60f9424a85770e8a21a44379089210a5a043ff94d70a4e1d3c8a480f301ee585c02a843f086e2cec0548030813b03e4b7182f105ee027426289f6813b0bc40e082f701f25b8c1ea96d306521afc04e871f1816249420c93e91626087400a40f9a236028607c82f70bb65b4c17381df14ca556c050823281f30a642ed96d303be0954aad8233048a03e49fa879710264e72122c5db2da6077c12a83c30ba20f9c8af955b0466050c20042339d8627f41728a1a843f2cec23a8aa0841b02a4550419383260bec17b8aca83df5dcc971419388f22bfa0a8cdbf063636f2095d6f104a100060008c150e661cc47a940a383260b842fc815102564a5c0c982e1014617e20c9c5f907be4374aad8d812f32175c27c81ef006904ae2fc812b1b020544bcc81932a3e052c2eb81ef8832156a0c9c03505da100a0a8c5f92f32556c27c85a505da0f8424e837b1f66547c2b7412b8bf25e64aad82b306060b8415887a10256360401a412b85c217e48469799029643842ad4041808216142fc80410b0600a42c2979902a209140a5819305c204aa0c9c14b000505460c980410b0600a42c2814b2f320544095c12b0069064e02085830029054617680410b0600a42c2814b2f3205442ac94ed05d10546094801505ea00d40a5812b8c56156a020c12b02960104bcc955b1b02054417082ed0006547c20192970add05462ad964d006904ae0208581025649640a881930ebe445c33f967904665e848c084ae832700042c0866682a3160400a8081008204ac93692590b0200a43af829f078e5e840a8918129c244bc2fa81ee82a345346d2957f01a504ae1b88040805300a400a40a59e8e114c79240418bf216040c980a506e608cc0c982cb0bf20ca4052955b025601040a885f9014a064c165812b2ab60104194914d1b4a001c7c492b30b72118a020c67106e616040b1821b029e056413593630082083400c87af014e00ac0c6c09f22290106020914c825719bc1b985810652556c095815102c61d4c10d818d249a09ac168881719c105468a695df1b4904ae338866f05b252e418c812b043e0542165c193014a0c741bc82cb09621b6a18ec0a5032617e41948581002a0c74165c373043651e4165864b0c9218ca18ec4bb05f60c7225dc2310c56047a18ec2eb171218ac24b423384e609d44368232858b052c082425594d20b945434193814a064c6e4819304a9065e1628dc48327064c0a586b2832716040528193092a5b4c35982ff06da505cb78920f0896173c36680d324e21c9a0c9c6b3014a556c1e581932de2483c17f836d065a45346d28cbb01a5064eb7881970326063412b8318832f160418c85bf0e7a1cb2052c1970322066c05285f90b020ca425d831d2de212f444680932aba019c8b690b9185512f6b69924d0b7d0c7619782d1063a5eeca00838f0796190225dc0a50d6612ec740955d006e126225dc0f71e9912be7978f3f06463d82052c5f9014a16041948087010645b412cc5cf04b24a9496242598b9e1c5c96191a6814b1604041819b0322065caad80a501c218da0b1c06f0eb6) (ReplayFast.packedGroup 6 0x4d4ad4806e8007052c05181350296084c2fc87ab0006052c02c85d30d665a5423284690932037caac806100c606ccb0a400382961acc02a85f90296038c14d800301b61eac02c801b1d0256fc6e440558296038c2fc801b00d61eac14d80552d2904d60a685d9026a17e20a6c5f9004214a40a58545083201bc01785bd035e172c0e680e3029a5bbc2ca81c90b8a0b8406d86b90a3106ce8fe95dd090a1c5a0c6cdaf190605da0aac79b005503fe75880ff1d6d016602c814b0d6601d40aa404584d609cc022943e80b316ec0c680590091063603d8079271a4e9c01f83c900360f7c8e5857f002a0ffc0b6811906de0da435991dd0066052475d403395820ef4019417580ea05dc0ba8552814f029c0c6414f8c5246c209fc42901a503d618882db1be103ce6fa8fd107e23f6a075c1b30031021e13c8581029e474c079872b03d2021c1b99483010651c4a209177019603d409f801701d5053e079827903d2021c2c091d306e6520c0419471065245dc07a813f002e5a14075c14f01d645b2079c27901e602749e840f384f216040ae80f3034a520c03696cc81e709e42c091d302ba063c0cf8765054207645f980f304c20912079c1d90cbe1acc12280f3083a389a147c28f0c16088a13cc14b014509de916819c84c719f4094867e84c30fc41208e0c83975864925416f82de38e2051c0a32d2901ae00d806a826b51c40104053ab86072a020c585005e15fc010855904c61e6c09a82bd0082014c0174135826a0982131c57f0b0a156400a82610ba20f9c8af814307de0772130c021002a141c45e83dd0b8e00bc39293e92b5a21f406891090c6a14ba0eec5210042016c4eb4105a1b204a495f40bf878a0dd484181fb2ec6307c9d940ad815a052c056801b070902b6130801b015a4c1408240ad8c1e09840ee80bf0ba20e3c8af83cd04c23b5408680ac84c3006c130832904c2006c162426184c2052c09a8261805e006c1be826f0c11087e1be821e847710d411d4245848a4092094c62102523d3211bc2371e4908fe11f8fc482a3054422a83971e45095678b8dbb08aa3c42125c53b2559091670f845520a108fe6f883251f9908de6e083251e6904a63388673046e04a411dc44f061908ce6de83831e4504a63118671046e08cc094422384462dc211bc673086908ce30f862e814b06b40528dbd07f23712052c2f30149087e119821f083a0fe470042339fea37f42299000843f37ec1798ff8843b0e5416140a59e5210740524219a11257e203fc36700fe061a10acac300b62b1a100c201062e0e0c70842019c32107480f41ed87ca21b4a1791e883d3160425b41e583b21eb406e41df821a53620eac3a31b810706055826283730e9c01a86970b1106b60528dc0827b04740918a54826741a4179905481af113c31e40bb817640cc82a841d1c5102ee05d902907e2384205dc24108aa388a04ec14b0b7203d404e85e50176035c98a811681af025c1b5853f0a82019c924809126a200ec1c792f88177054c099409d829616e407a802f013a454c0d6409da8e2052c07a813d07d6042c04e809704c202ec2f686f927fd02ee04b836b1f3256eca4583e504020b4a04ec14b01ae16e407a802f013a06e4299409d829604f42f680d70b7203d4085810328e2167c0b481c106d602ec33e90d90c9a1beca35809d22de550204ec3eb01390706017817f0373184c8a6413d829616e407a802f01ae06e49ca813d0bca070489d876526de4c54b9c880706aa0dac0dd821f1e8a12cc72441c183763c9a09ec1b9027a052a0dcd395029616e407a802f01ae56a410641ad88521d9498a97390c5a14cc19f824a82a73d4420e8dcc827b16e4099cf331ea2454c98a8f6505e6373208bcf331ea20c5c7a141139e663d941fc8f50820711dc7e38fcf083a37ca07ac14b0b0205742ce859b0aa216e41b686790a9e4cc40d2948300ce04cca1880f50206042e22883f482070db495e8bf3270a5d8c68f40f585fe168c2d083cb03f64d9c2d4834117e609b205dc59b0b3a02ea02ec05d01ea3ca418b8f3881eb0fe41bb8f2281e740c42ef902a81af16ec0a540d5a40a0cfc4e040bba38a1532037c06f029602ec2b7947101ae15e205dc5cb00de052c1dd840d017600d421d8c1307b25a3c1f2840305ee0d5cb1b811701a21ae489140bb8176052c20640bb80de10ec1ad806f08760f5c1d983f3276a1f7204fc2290d3d01be04f806f01c5027eaad850128e215e49ca889b081901be0a5840d00de5e643a3850080df00d42b7806f07b20b8406d80d480df15bc0a5840d006a02ec24f86cd013e15e4622813d0d66028c1b8815d058e01bc20140bb88221ce48b4869b017621a443886cd210a1f14913823f0e3e180c20140d5806a0f6413c856f07ba172c2ee83df06961d144349089210a1f1c3e981d5244e0b0417e9544817750cc1ec409f8ade052c2ab840c80bb3cd479283231e8d0086010805d0a46052c2a2802f0c561404081951880bb008429185c500ba17141e4802f0b7a0f049ea815280bb00842918501015e06e43004021805e23fc00a87550042045401780490b721c9402e893b2776489c42880d110f642e4a4784330d7220ecad189d3055e273c17c90cf0cca10d407a86ed0d1e506c2af840a80bb171cbd58755022a00bc02489cd128a43ac84289e527d2)) (q (ReplayFast.packedGroup 6 0xa9c15e8411250e0b2495b868688230a9c18183f5022d101e181810503c50e9e1d38028872f0e5c1c182f31e7101b60df806d098e4ff42038009000a1912206c4f11be209247e843c387863baa204cf3503aa3d1a1a2c44d06890f2670882f3206d036624f82af01b2078a008c01124950e8e08e8a54873b570c16341b3823206ca1a4d1e303c507e6a45833080a7071c17e83c90022014a0acc1e3066201f497e83488173331c88181f880fb01f405c927902b215041d1407d80fa05640b382bd02860e7403d86b902b2150415e81e3005d0e7603d958113c505662c580b924f24534026815901724dc49b782af0086130c21794d10bee26021a2d365241a1eb41ce82f7235206fc1a24407898252b205cd15b01a6150400a84ed0e4a02e2201c37d08050e8e6e083979b8a0ddc6df431787460e5c18b83831c5d0e8e82f903f0746388a18bc377072d08fe203823e846708cc18b8408881709ac1814409883a36fa203c407062e10746f744079bda0e0c7e1440384ba36ea121c2cb02950826121820888030fbc24f81bf26c201b20fac537073d01b6036839f008610bc2fb85f303ea144a1fcc02f057a1eb21fac48b2629068615381a082a300dc8df815124210fce32682ef093e51fc91d83b2872f411c1798e1886db1bac1be434386da0e5c70c83431c450e5e1f88397207d0db682a8e2907064112150c64d0251087e3248128835b01d436382f30e1d067612e821e821f06b437d810f295a0172012c2a1004a162a087c2a1021e49bc012c68f004a1bec08782a103d201340c894ad01a648348d484df1b49043e15081ad0df652b418d802f033a043c0cd846100b906760d6831b005e043ca5683f5033a0fcc1b686b287eb00a48a68c2b007e46fc12c43f38df63cbc7a683f91ec10c6e0b694ad035a1bec150831b0b160174223816d115d0c6e02682a103d206b437d868f004a52b402e82c324a60a820d6d4ad035a211c094805c835b211c2fa87590e5606b4164815d012d06b611d8129295a06b2150d4ad0542042a176c61b23110a8637d884702510a3e37d826084e74acc30a8047034d043608683f2836b19240f14093807a019c2408092832b0aac14740eb858a065407581bc82bb021c21f815c833f124c071415d857a05741c99770832b06fc0da90d28317559c550414f84e6002c13a410f857a098417681bf031610040a7810f0635062e176814f021e0af40ec819503160a8493482bd21e1053e17681bf057a09840cf8401029e0af40cf818f24d200020a7c19f031e0af40d082ed037e053c130840107ea124422c44018df6211c972808d02510fd62a58250833f0af40ae819e86371bec30f88472b1619da087c0472271029e053831b0686043a18dcff506363fea1f9cf271e6e0c5c7a2412b8cae04aa053cffd1ffe0c5c7fb4003814e000a1f7c62f00050ad615a80028083010400143e988be000a1ecc3e900050f0622d8002877b150c001407780ee000a12cc25900050eee233800283df07bc001436386c6000a14ac295000501260248002807300e400143b3a5b2000a1d4d1cf00050e9ea208002874b469c001439f8e7e000a1cac7230005083e107800285430a8400141ff83fe000a1c9d3d300050e3e24680028717101c00142bb8576000a1c3c8d100050ca61948002828f051c00143858726000a13dc27b00050dee348800286f3128c00140b5816a000a0abc15700050d7e38d800286b71e1c00143578efa000a1a9c50900050d063b48002867f50d400143398ec2000a0f1c1e300050cc685c8002864b502400143239306000a18ed3c900050c661c58002860b24ec001430391fe000a17ed3a700050bdea47800285df34e400142eda7a2000a174d25900050b9e9c6800285cb493c00142e19f32000a169d16b00050b464308002859717bc00142c7a25e000a162c5cd00050b062f18002857b160400142b38afe000a157c5cf00050a9e2c2800284f31744001426b8eaa000a130c5ed000509162f58002848317a400142138bce000a0f4c5e50005071e2dd8002837f16e4001410f84823fca086c10d1e6a0c6c792410d8686090479140f7a3a6000a061c00323a600ba05cc0b9018638841fc8e2c8187114c20e905c817340d470782f3204d01b69e78002801b000c2dd83cf038e000c00680f7079e09f41f288371009003600181e900da00341be81bf018603dc8f280b9074a0e7cbe2834c81ef000c036801102a1030e00183cf0b76071c001806d0022000c402800303d202e4006806d079e06bc0049623021e04341f280f700a25ea419e82130afe030c89b4213809a03da0f4c21b0171052e8bb80028187000c03680c3029600ba0d9d3f30005063657c869315fd05d6900800282ab472c001415180060f3c9f9414d8da2197205cc003079e16ec05c81c6829705d40c641358ee2000a05cc155000602e405e87708173000c03691dd00060034036837d035e0f941e78349074a03da006c003079e09f40d793a7271a0f8405b80bd09ae02e4b458681001a137409a927d06a60c140f340b9800617541e7879b04fa1eac05c929b035e32c419c4135800601b42dd81af0b9a138c2b185b6825319f4094867681c705446e18f37064a3c9a051c0651f2d01be4358005259d01ae9a4979109d101568d287b3054d000e0a580a30006) (q (ReplayFast.packedGroup 6 0x256114800b23f206fc0578073018e44b401b80f101ee121404a40c7890208aa05cc0f10129002e057800b023902be19892fd03c5027e134837c80ff06ec03f4055abce005201dc13b0027194474c400580260014b268b32800b00ec002830d07be0d5a002c029005e0d9c0028f208077004c014802f04d60c3401d8b3300f20be400283670cca00a46f58fbd1eee033407e403b8052143a009ca6d005200bc00993d7151600ecb328a5a807729b454b835d00f20ac43d1878d04c2156431e8188802700a40178a9706ba09ac186809f000b0be403c8db9015e08a436a800502da47f417385f522da0184b5e83690c320c2a002c229015e1b5405c83fb00264e541e3822902da001402a87b32d6203f419d918c800b05b4114916d2ab2003c00280c7047a0bf2009c16d0daa5af401d806100ca1a040a080cd2c6a082c8f1801282831ca4152916c8173132c057c2f9045205b436a837d06120c544508097015e0a246ef92d1091e121c7e580b905ca47349bc8ece815f0c5445082f9045205b436a85f5044602bc8fe8fed270a134c73340af84461b542fa822902da0df403c82f9028247f43328e631fca02bc14881b92bae3b3a0a0c6651be903f61e3831280b70a2c0b980fd00b504aeb0c924881eb03d46f982f31f9d04761f78cd7058d04364368331059a078a082c40d1dad03c601480250eb201b6181802504c20a9c11d8f5080530dc40148098808b0f14196402986e200a4153815d05820134078810500da01140c881d4808b00940ae8029054e0dc4160804d01e204140368045021a0d248c0410d82ba00a4153837105820134078810500da09dc119406d868a21b43f5806c820b03c401482c1008a0a9c0ae8025020a0644b58810d0592127c163865318b9043601482a7033603c60ae801500520dc4153802502da08ec078810503220434187826300b9043678a92b706a2221c7a3410582c60a8405240f185260fd41fc8232808b00a402282fd03320b52022c29f00520a9c0ae80f1020a0dc402283e1072207b40ac410586e203c4014947921be086c0c887bc81e30f8401482a7004a04a433e821f0c9e434486f40458f96009401482a70476032c7238711061a0adc7a684ad1e8d00a607b8029008902c68048751200d00a60ae80292f32032a022c045031e0264058810f26320574022818f002a00a41a58027251a1642058c15d008a063c00a80292f320d2c01385910232050c0d04045808a0dc49ca8d81034e077c0d2404583b20114078815d004a098c3af83710926069c0238242808b057401280b108fe03c41b8875f034e06941a3817d2f324e5402240f182ba19aa071c0cb229902c632680250251029e05383e90ac20052053c0f702ee4c540bb816d014e019c92486b6810714342c5400d85be0032020c48505661564012825d002a08f4b1182070082390478a8f1305a63a4c75980f10a5a020a046c025005e01041924089a922527c39640838a0e0474091814114a9016e39b838102de368a01fcac301b62c8a012d55b004a0ef4082832900b6020c0718a5715f2171c392803f189e21ec9f495b50e960f4456f86b9004a0ef4aad8af90652295c05893f52ae651ec3ce868f15a221d413e912321c25504575403f804a0a9c0828725007e157c829403f8106043402d80e3004a0ef419496851856032caad815d011a00fc56f96ed1f124bdc15f92d71fad00fe01282a70d9a0484b458089007e0cf41a381a2821b00941de955b00b6038c153810501060ca4058855f1cdd038e08293a5004a0ef4194805b01062a841ee81050e4a00941de8329060e4eec01a80d101b61844543408d804a0a9c046867501c60dcc0a781d880b7016c082c15d0029038e01282a7011a22e2012c02501c6063c8a6405784c2185c08282e0804b0ba40ae812b004a04344368083226601bc138803d00ae0b22041c08301ed043604180e3021a06fc93f81e30dee0bba086c0250106043406e803d02ba08da086c1db004b04ac0ae808301c6043416381b503b20b242ff85f30ca61cbc15c80250e0506d695b861701d904ae04181b501c605741048015077e083c0ec812b0591083e16392b70c9a02ec33d810f0c4a0652104c10d036b083c0da808302ba0964968820884b3037401e8237885a18b43af8250836b083c0da803d2aba0cc20dac083041e03740da9238841f020c07b815d0f590436041810c83b7020c13941a984d61c0a071c08303b6038c1c680f726dd038e0718037256606a40df828f054609020d4c0e3006e05740148c2b07560962071c15d03b6038c06e820f04c1038e07181a901b9076e0ae802901ee30ac225886b0be65c440ec83ab006e0962041c083057a00a4153816d03b6058c0ea915304670e5c20441d5880e0cc40f183971e8e075489041db809a0abc0ed83f900da0c0c64d8bf105e6328ca2580d883b70294435861703b60c0c107c10501b1076e61580ec82c708cc11b4083857a00a4153804d082207a404181db0592019c3eb8163225a00dc91f41db810610440f48191057a00a415382f703a64d8c198927f03c6083c03086cd1a6a076a17bc083054e066e203805c82c7019c95287d7080244b417b86a91071020e1fa8411054e105c943805d057a556c94382a70582066c0c8810508ae058c04191f0882f0af433544118336) (ReplayFast.packedGroup 6 0xdc03182610df200fc0ec8161006e018c01282610df203749a4802f2cee0054303806a806f0094031803700d20e140a583a905c2071c00396bb027201c2034c0f3006e009401782b3002a01a4035c1f307ae01acaf396ec80d702cc10c8d0680d3018c0348073048e181a034c03f006e120c2748007024a46fc1e782af23e201a4039806b056603cc09080ff2dda02ca07fc0150ab20094017814901fe04c2090c025005e00dc0798559056600542418073007e04942748007237e0f3c15791f100d201ac03180791b725bb40a4813081e700dc13581a9067e120c1ca4037806e03cc039803f055e098433d810f0c4a0aac1c78c5c806f03cc01f80630046048442c85370a7e013401b81e90d8a12fc6d2412180e603cc91c806302c503ce01f806301e6029403e81a9004a00bc3b282e30d8503ce03181d90856001c170407380c617cc36480f300e604fc222802303c903ce36485f300c62f4c3e68007086101ce157864b0c9a139427491f10b5a001c0c092cf01e500fe031803f0d920364b69807329221cbc37f84e90cda001c967823e80e700fc06c96d30d9217fc03182af037e49c4455864d0882008c03940d98d9217fc13581a90e0219b4a48828701b100fe01f840b02410496031914c8243018c01f831d01c500fe031803f229a54fc6d2411d84de049208bc155019500feb698819001602cc01f800b01660edcb2083050fb502ce56183d32aa500fe24f81bf00c60abc01f84d5049a45cc025403f801600fc24f82af0166317200ec2af293e187c00e934b20ed028e359826f1f81018e01295bf012e018c08b8127002a047424284e901461b241d284a7055e1c5c0178075024259ac8fe813302925bb40a0814f236a07ca0a7c025012e123cb8a4141804a025cadf82af023a121438b812700c6045c00a802f00ea123c27483a5094e1b2405181212cd647f40998149004a0df415d847b042904ce1e7855902625bb47584131802a009401783dd0b9204c400a85c903a21e8c3c68183030e046412e9401249a0d3a098c02f06aa0882090c0250241049e01295bf012e047424282af250a09ac122411d804a047404b84432ab20486adf916c823b0094adf82d080c70094b11809700c6081c047843f07760acc45f411785665852038c0710409010e2d985b50b5a48d4bad8043081d044e021868a810b022c042801882230d941fb87df0eda15dc15b873a821b0f740ff4105a72a1aca05dc73d0a220e7a041c61b02d60b2c0d5406f801600ba036c859007b03c41b18037007a3afc13081170226019c903924b1e4205c474e403d80da00dc04b877b00de09a405d8037007a1dec3168083085902ee824907306ee4192037c037007a0244032809700de1854136408383f200da037c037226600f4036877b03f100de01b806f0cbe0c5c6e680f10cbe013422982f3205235d404180f10175020e0fa858a80df01bc717808322a6054c708408380de38bc01b8c1b1c46013408282010c46020a082c037037e03c4082406f9ea201bc086841d1e6504361c18037009a188c8a9810d1abe020e07881e3073e087c04181ea821b03c48a981bf020b092c122406f883a03c41e4806f017700bc3b281ac80df00dc078858b1b120c5c02681f4806f0d0c05d803700de041482f83f11c5d041618882db1c4501be1a180bb006e04cc7144037806e0b1410981bf22a500de177806e804300a40104009801200dc01c40fd8682006c3ac40f5ad8a073a023c03d008e186c29940c780460e32030c015004a03d401780c7012e10cc1ed80fd0b160e3413381ef00c2570c0a591cd0df21bd46a3819481fb031c98a80f5818e10cc01282af0e2e0184066d48b007a0e72063c433018e101c21980cd01e7008c0cf40cda2a6031e219802301b903160918127139902e63928591004e05c49d140af82320aea04ac22900f2100a049c7750f01013e1f2836c804703c42c5400b84520abc011804f247606fc005847d0481002e078804d0046013c005849f055e06fc12082290126162c9b18bf526c101ce07a80f2809f008c15781bf045244b40278067006e02e42428240809f013c0058229023a2362027c229037e0fbc01182af0c9a187c9a58240804708a40f180f1009e0fbc9748022809f08a418181e301ee013c37c86b0809f03dc198822901e2013c0058606809f06fc3d981d324fd008e19881bf225a1ecc069400b845202bc039828d0015005e16c84210099002e0df82af048208a40578073002e031c32d80cd00164d2424f81bf08fa03f49b0810c802f08a4057865b012a0cd49a483e5055e06fc1f7868f191e090400b8211048a008c135813107fa013c1424023837e0abc1228229015e196c1f7802300961d62011c229037e0abc05780950cb6033412080f107de1a3c647801704220e7c1be9349216a002c24f936110da121408284a90a2245cc30e804f0daa04841f68023101a444c20f8efd1b7a093c794401787de1aac31385f70d1e323c0df912d045202bc32d8095019a4d24039833500160f940788141002e002434e80fd073e044406282fd05ba0df20a0c22901e20fbc3478c8f037e44b4057865b019a002c039849f2ab203f4321839e81fb056c21c8ecf049e1292066c3f3269a4d3c30f83ee812b08a40578095247608a404a80af0cb60fbc30f934b01ed)))) (q (q (ReplayFast.packedGroup 6 0x734078802f05fe1b5c1b595891726036c15893b927761e8435c871f211a00e401e831b069a0e6c18f95ef16e100e615781c7035e05a43a191f1094e44d201bc3dd007207fc01b403981e201540174037861a568c5c980f1005e01ec15b86d70ca900c607895a9005d007601180f6803303dc00bc2b303a9003615981e301a6192424f83b301a60a1c094400b818a0e8a000c017001a000418e8076800300340278819002e0abcb0b80e701c2127c3669271037e000400e802300161344241844100324a3c05d804a803b12ac161400b802e0034abb800b004a011c237400d802e1b3400e800d07ca448a006c017003a09f40ab8025005e000407080e700620ccc00680370df6550404a4037802e000436682af04ca0912006c017038e0032018c01701ce038400e86c502ae5684012802f00021b34381928f03d21a9c018800d002e009408d83cb012900c600b827d004a00bcb119245011e1d740a8803906fa010200ec025005e00042ac80170d9a0abc00e81a9006e034407480310196010c1aa805b00ea025cb11803f0566081c2728015093603d42d596e31846391471b81010a0e14ac049405b802e0004366801d03520094021837d006e03a4018802f00b6017c00a8607067a020202fc2b3014a01f40268233013a1d9410e405b8196009402d802e808700c406580432299016e16780471c96391c6ce82b305e5011e00a95e70429010e0008025005e005c366801d035200dc07480310196010407396bd248a0cbc90d86fe8083009404a8041012d00c600b803701ce0384366801d03520094021803104fe0b4c9228025023a00ba018c043038e06bc00b803701c203a4366801d0352009401780010f66475cb54950901a600c4bad825700be2c72021c1c7002e00dc07380e10d9a00740d4802505be0df201bc0170d9a000401284e9006e00fe2428096806f005c000911b004a1b342748699055e13ac253801d035200bc07695090196032402182bb0063067401b86c2803b009400080170d9a0ccc00e929307ca0b5c14180cb01d9007600080170d9a0384073801d007e00c40368394806300c40128333005e07a48a680a305be032a01fc01d002e039c070802500020ccc366837d007e07a416f80e2807f0abc12283950906027430b40378566186a00ec26b002e1b34380800101b20072000c017223609841358037002e1b34012803f04fa011c6b196bd011e55643ae82ab06fa1bec09b90f10e0e0002023c03f009e0984023805b0772043a02dc047002e00fc366928f075209841358017009e1b1436684ab004a00bc0fb8037247610fc33d825529460df2027c0170d9a0abc98086a900b5011e01f8261002e1b3415780470df6013c02dc3ef247649c2027c261007e011c37d8015004a00bc2b5804f007e0a6c00b404f84c209ac00b803f0d8a3edc012802f03ee09f436682e11e2e55041be4047802e1b3401293010dfe0764017814b008e44e201fc0f7009e016c0ec80170d9a0abc012802f00c600fc25a936e80c706ec2b59677002900fe00b960d004a00bc02d804f007e09841358063087e111c034827f00d501a6012837d04de402c6ff82f31ffd018e00b960d004a00bc027805b04c209ac03180e700d609fc137806880d7076498b8dc31c923d4c76c8249059d01a6012837d016237fc07d8e6a80c7005c36682e080b7009404b804f007e12040339559058e00bc130826b087e005400b928f011200c42b587251fc100fe00b86cd004a00fa027c0170d9a0ea4012804f090e025a027c261247609ac02780310205013e01282610df648ec1f7802f04d610fc00a856b022e00940178195265605e430d805a806f098400b86cd006e19341d44037802e1b3401280370cae00fe06e84e90dfa025a01bc017006e08940a6403784d600dc2f985ff055e005c36680250cb611042228449012e01340ec82e109b6020cb83804f04a100de88d8017802e02b413c8025006e02d41ad826b01320f8c065802f2f720984672947102761acc011914d091e4c44757825f0ca100de012803f006e00bc1c38016807f56a400b803f014246d414c403f802e02b45438a6906ce00dc05086cf002a059c005818b013610fc21283d8806f005c056803f006e00944eb8a6900f20d9c54380a10d9e0f0400a403f806e009401f95a913f900fe01295a900dd00de01b80170142579400b80a1004a00fc28b89f8807f00940374037802e02b40128037005e002c4e74037802e028401b80150566009403d83c0806f00dc00b80ad004a077201bc017014246d200bc03701ee00dc01f86a9037e506c157849f24fe317403486c9002e0304031806b004608cc223853701d501ae01b82af0606002c135808d056601ac00a40698d921be491c848905dd00de01b826b099600fa01bc03f004a018c017806900e202541e5803700e602cc05b82270179025604a81fc817b01c40348025005e00fc031860700d607f400a82b305c6029205bc2af0df20a041228c47250a01b6241806c816730ac8a6407180d200dc012803f00c60abc0d781c7026a1e2418c80bd016e1be437b8fb700e20df416f812d0d32034c1198431056617dc28985b709ba3692038c03706321bdc37c803f026a02dc0e38789079e01a4012806300e20b7c34c80d326d208d4154407180c6009438a8da480d3) (q (ReplayFast.packedGroup 6 0x4ec309851f21fe106c1068099056a197c9ef4001802a007cad483e7097221e4ae2815f00021accb788095079600c401292f90ae60cec02f82ab075620a4016ca6900b6010c5364025803e05b430982ac800312e40a183e72b8a15ac00f816d004a0f2c17f802d06d60cec018800124a100c61e580510406029a000c00106aa56a40b681190c264914190818505561e3404e80610fbe23641fb8a68805b0bfcb098404804b007c0b6813b2b5218e474c80a509f608e200fc1c700d1006615982b506f6018c7ff401185ea2b42000c00901f20002004c01f00120044af381c7003100760e3832280330c8c00a4011803e012404083a706c5002600f83a7001200bc0e38019003900260168435003e0e9c0e6807b001214840a48dc105da3ada004c02d037602cc05d864f004a02f40f1804b045201ec21a801f006210f400880088063009479a4011874e0bf41738db700223bba00fc03700aa043401b802d0062073403d80390166012c01280bd0176078c327801f009e373200fc07b086a05b403e80a3016e01043c280c102762a1400f95bb1b5100e60598039086a454c038803d05f62a8201ec435022201c45504037805a00dc0ae802f021a00e606680b2806f00c40168021002a03c44eb82fb028900b6018802d016a0e9c01b80150072022406d95ac807300a401b8015074e0234bca8e051106023c3f286d70a92016a01bc10d010d00b6018816d006e00b402a810d00f600f494b808907be01ec0dd80db27761c7c0238143082600e4047404785621e8c3c6807b03761ad403f818306aa0d8402d8119011e15cc01a834b0d8100b602a808d06ca0f540b68067037601ec023808f0b9600b404486d7007b034402d4037806e071c004832300a9002603d80770012020401e40778102373201bc2fd0232071c03b805907be4e547d9808f06aa00da068c0970096065a059c2b7086a3d1a018c35f006102b621182c6813302b4059404f809e0262066c025080d02fe066877b017d033619880e5019902b617d80ac81831a4c31e40bf804e0b1a012c025054102f6012821e8177009409440b9804a063205bc025017d02d601281148167009424b40b1804a07c2056c025023d029e1578414814b009410b40a3804a06e2050c0250959027e0128388813b0094423409b804a196204ac025183d024e01285f48123009457f408f804a08c2046c025154d02260128a90810700945304081804a1d62004c3a70012462203ec10f1e9100460128097002202fcb524019864601340d7849f01ee4d84a28806b05fa259400c40778ab2052a039c41b056a02a2038c0a91e4901be01280fc80d706fc0344017ad6206c414a804d037e127c29e80f6800f0abc14a849f01ee01ac003948b06a63174270801680d70abc012849f037e139c1c594510a6e1a6493f94db018201aa006c2af00de127c0df879f01e2079c193839f26c214340f1822d22a2109c06085f1001901be157849f037e1e7c0d7810701ce5142036cd6726c101ae0df80ea80d300940a34067804a0ce2031c0f1013d0006000819280c30004972405f8002451a02ec2b31381016e0008a7280af03c4199404f81e20782025c0010cf901260148048808f0d641d8403986c2048c01bd0f921660622013c0672b85009602f8057004a005405c805b004d00960128057038e0c8ca38805f009e00e402582af038e0914087837915f207040234025855e015c0e38323048a00940308379006e03446d280090122019cbb9805c806f013c01c94d70f424234031844f006e14d2031c05f00f6015c0128dc11cf60024a45406180ae071c025405f855e015c0e38241004a00bc046804b0b15015e0128039009e017c4eb800100ae133ca8f8a0c80bf00e40278001004a56a402b857700be0dfc1a585732b3e0464b0c8a87004e0a3400a947114ae172caa680db0f424ee440881ff0d72147c04e81c90419017e05c8745002a21a4a38908914ae172c36b954d150d015e09d8297025d013e13d800080730abc0128039005e02340df83250096008a01cc2af004a133401c86b3009e0904191807b00ae00446e44057899a013c191807b00721acc02f878905a60c8c01280571b91017e266804f064600e43598f4d1d32113c025863c809f013c01c86b3099a0fac012859d038e06fc1b286391e9a3c747b9844f03d2035202bd6a500970abc1918057048100e6000836b099a0d94790804b037e07a404e8f170072096c05390f10a96214a025c2af00be00041b58365099a0094120832300f636ec0e5857300965a2202fc2af06ca0edc26681c70576090419181190ab201ec1eb868c80b70ebc0d9404f855e0ed4027808d00b60acc077405b855e013c04683b501de0abc027808d06ca15dc1c980d51e2d013e15781b7004a013c02d8241064a0274017813b03763a5406b8f4480b70ed4012805b005e0d942ac807b1dd5016e0278057a8e2015c157802503aa0cc493886cd2b75015e0df804d004a14dc0de86990519013e00a83bf00460abc03083251e6e015c3d6810a809701ec0268025019617c40df8bf1037a14dc0ea404780f602a42278300808703e42548faf10ea1f9469e955b005d010609183090d6600a443f403f856602a201cc675000100de1ee80f1005e00dc0ff8054806f03c40178055009a00dc00080311542) (ReplayFast.packedGroup 5 0x1c74940118012000400382fd0279003e000939500120d84000800705fa0092003c001272a0004003805900061192005d3950001001e0b6813a8007001c001801d0022002c0038003011605b4067975700b9002e00380030566002a001c00f002a3a6400480010006003c008801500321eac09e4019878a178200ac001000600443d5800f02da4e1c00c813b078a005200cc011000205b41ba87ab0275005617f832b1ab10046000800f00220bf400c800b00ae005433282f91fd1005600480010006004417e80270036005432880328017003c0008d5b0012000417e80030aee003c0b6800a804f0024000801105fa000c2bb800f000e05b4159801b0017002c754401b800200440078d5a802305b445a8000801f0414000400782da025c001800100220bf417380df00a6013484193292492009c1ba8399001e0194022801b04da031c0fd80070191006e05880a12ec500460048003003200440b6812b00360d5405980bb01625bc41978025ab52295200dc00900060064008816d012e000400d8a5506ea02cc0508f1c803706ec03a83c28033002400195a901050046004816d0256000c04b800106120d8406286b306de3a82001c0030002006c020800080070004975816d0022000c04b95dd0f6602b2001c01100025ac4975815f003203dc042848b000500660b680be8023004400083e32106004400092eb00360eac39580010036024c012401180024bac00d83ab07c65714b58816d0d5e5af400880930032009604d822f1c990066000816d2d621abc1f195c52d7a0e82008c00107420016000801b011e001487784fb0d26299c9f0908f0e8100061298009003201ac000857715f2024405c84fb0e8221bc43888130ede1174561802506aa0bfc00890bf0a36147c00a859722ce2b449b38095010200fc835401180120004012809100d62be405c874110e21dbc22e8ac30f0613ec00c95a914ae0f3408c817b038615cc055801102110096004800100d602e400c95a914ae15dc0b2865f015e002405c874110de204c57c90bf0a3e01cc00a4019801201ac0008577004a2bac57c809106c2048c0eb889b09f6106c05480190029009601284ef011d00961b294f52b4d0046004809f0021007e1f794b703c5000603795a9000200d400f95a9006a0bd40408f0e803f56a4046836505e25bdcaf7400180d656a400f800106ca32fc43a87e50a920fdc016802b0131000600095a9003e05b40468aa10aee1a4c3a088710ede11745348025006215cc0e24031811a2a84349874110de204c28f820d05663aa404a8ea6804b023455086930e8221c43b7845d14d221bc40984fb0232))) (q (ReplayFast.packedGroup 3 0xcc424f80cd009a01b2001c0010052030a000c00107be001c17e8003001e4bacb58947102be57140058005002605fc011914d2a16044c0658609002209d4241801e80270014000800f00161accb58800705fa000c0b6836f0676004c00191f7229900160058001001e0f7cb5881b1000e0bf41e3872b07fe0cec19b801500a24c6c1d6829d058e001200ac6b30002001c17e800302da004e488803a80230d9c3598001000e0bf4009400580820012007c001272a003c0008011002a0dbc00c80090002001c17e80030106294403c82f91b55006600480110aee001c0018e951b5201ec03c82b3158218ac56340158022) (q (ReplayFast.packedGroup 1 0xa4010802f002e0004004802100060acc01480b5009a001415b8435005e003406689e705d63f42002c001005202d4010800305660adc21a802f037e) (ReplayFast.packedGroup 0 0x1e2000c000802e800706fc0ba80810002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35521 : (runProg 6 (evenMask 217) (s35521,get4 s35521 0) p35521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7706 u104 104),(R u1 Z3 1)⟩,⟨Z923,Z4943,Z923,Z923⟩,⟨(R Z1654 u88 88),Z5988,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6833,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3885,Z165,Z165⟩,⟨(R u93 Z1077 93),Z5097,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z6294 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R (R Z7079 u16 16) u58 58) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4199,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1286 93),Z5268,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2050 8),(R Z6456 u88 88),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z585,Z4446,Z585,Z585⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2275,Z6648,Z2275,Z2275⟩,⟨Z3393,(R Z7498 u58 58),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7741 u104 104),(R u65 Z34 65)⟩,⟨(R u91 Z971 91),Z4973,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1750,Z6036,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z6861 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4079,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z5139,Z1138,Z1138⟩,⟨(R u109 Z1905 109),(R (R Z6324 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z7245 u58 58),Z2764,Z2764⟩⟩,⟨⟨(R u42 Z474 42),Z4239,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1347,Z5327,Z1347,Z1347⟩,⟨Z2189,Z6500,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4538,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),Z5547,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z6723 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R Z7554 u58 58),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z7776,(R u65 Z67 65)⟩,⟨Z1001,Z5016,Z1001,Z1001⟩,⟨(R u103 Z1797 103),(R Z6092 u58 58),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨Z1169,Z5195,Z1169,Z1169⟩,⟨Z1956,(R Z6356 u88 88),Z1956,Z1956⟩,⟨(R u63 Z2805 63),(R Z7332 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4316,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u91 Z1401 91),Z5369,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5621,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,(R (R Z7640 u58 58) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7808 u104 104),(R u65 Z115 65)⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨Z1828,Z6144,Z1828,Z1828⟩,⟨(R u60 Z2642 60),(R Z6975 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4156,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u8 Z1204 8),Z5225,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2022 103),Z6410,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2850,(R (R (R Z7408 u16 16) u58 58) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z551,Z4356,Z551,Z551⟩,⟨(R u60 Z1429 60),Z5427,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2246 42),(R Z6600 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3318,(R (R (R Z7476 u16 16) u58 58) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4917,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5757,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6807,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3617,(R Z7671 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7710 u104 104),(R u65 Z21 65)⟩,⟨Z932,Z4952,Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5998 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6841,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z4052,Z182,Z182⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨Z1858,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z7120 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4210,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z6464 u88 88) u104 104),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u113 Z2927 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4456,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1475 29),Z5510,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6670 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3432,(R Z7506 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R (R Z7747 u64 64) u104 104),(R u1 Z38 1)⟩,⟨Z989,Z4981,Z989,Z989⟩,⟨(R Z1759 u106 106),Z6046,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2554 113),(R Z6868 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4087,Z244,Z244⟩,⟨(R Z1143 u88 88),Z5148,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,(R (R Z6332 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2776,(R Z7275 u58 58),Z2776,Z2776⟩⟩,⟨⟨Z486,Z4256,Z486,Z486⟩,⟨Z1354,Z5334,Z1354,Z1354⟩,⟨Z2205,Z6520,Z2205,Z2205⟩,⟨(R u91 Z3041 91),(R (R Z7447 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4555,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5572,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,(R (R Z7575 u58 58) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R (R Z7795 u58 58) u64 64),(R u65 Z71 65)⟩,⟨Z1005,Z5025,Z1005,Z1005⟩,⟨(R u103 Z1810 103),Z6114,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4132,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1186,Z5203,Z1186,Z1186⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,⟨(R u103 Z2819 103),(R (R Z7376 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z519,Z4328,Z519,Z519⟩,⟨(R u91 Z1407 91),Z5378,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2234,(R Z6568 u64 64),Z2234,Z2234⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4679,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5708,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,(R (R Z7649 u58 58) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R Z7822 u64 64),(R u65 Z125 65)⟩,⟨Z1035,Z5077,Z1035,Z1035⟩,⟨Z1832,(R Z6160 u58 58),Z1832,Z1832⟩,⟨(R u60 Z2648 60),(R Z6984 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 Z346 103),Z4171,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1210,Z5231,Z1210,Z1210⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6418 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2859,(R (R Z7412 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z558 91),Z4379,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1440 91),Z5437,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2251,(R Z6608 u104 104),Z2251,Z2251⟩,⟨Z3328,(R (R Z7481 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5807,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6817 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3632,(R (R Z7675 u58 58) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7720 u58 58),(R u65 Z25 65)⟩,⟨(R Z957 u27 27),Z4957,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6847 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z4058,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨(R Z1865 u104 104),(R (R Z6308 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2736 62),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4218,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5313,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z6476 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z600,Z4518,Z600,Z600⟩,⟨(R u93 Z1485 93),Z5532,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R Z6692 u58 58),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3439,Z7517,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7751 u58 58),(R u1 Z43 1)⟩,⟨Z993,Z4987,Z993,Z993⟩,⟨(R Z1763 u106 106),Z6060,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2558 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4101,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1147 u88 88),Z5159,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R (R (R Z6340 u16 16) u58 58) u80 80),Z1937,Z1937⟩,⟨Z2783,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z497,Z4270,Z497,Z497⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨Z2211,Z6534,Z2211,Z2211⟩,⟨(R u60 Z3061 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4569,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5599,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R Z6767 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R Z7605 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R (R Z7800 u58 58) u104 104),(R u1 Z92 1)⟩,⟨Z1009,Z5057,Z1009,Z1009⟩,⟨Z1820,(R Z6122 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨(R Z1195 u88 88),Z5211,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1972 u104 104),Z6388,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z542,Z4334,Z542,Z542⟩,⟨(R u91 Z1411 91),Z5404,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z6794 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,(R (R Z7661 u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R Z7840 u58 58),(R u65 Z129 65)⟩,⟨Z1039,Z5083,Z1039,Z1039⟩,⟨Z1836,Z6194,Z1836,Z1836⟩,⟨Z2667,Z7017,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z357 8),Z4176,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u8 Z1215 8),Z5241,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,⟨(R Z2865 u64 64),(R (R Z7417 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z568,Z4397,Z568,Z568⟩,⟨(R u91 Z1445 91),Z5455,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u42 Z2255 42),(R (R Z6620 u58 58) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3337,(R (R (R Z7486 u16 16) u58 58) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z904,Z4931,Z904,Z904⟩,⟨(R Z1628 u64 64),(R (R Z5970 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3641,(R (R (R Z7686 u58 58) u64 64) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7734,(R u65 Z29 65)⟩,⟨(R Z962 u27 27),Z4966,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6855 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u72 72),Z4068,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1119,Z5121,Z1119,Z1119⟩,⟨(R Z1870 u104 104),(R (R Z6316 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2751 62),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1335,Z5318,Z1335,Z1335⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6488 u88 88),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7438 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z607,Z4531,Z607,Z607⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6714,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3455,Z7532,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7769 u104 104),(R u65 Z63 65)⟩,⟨Z997,Z5007,Z997,Z997⟩,⟨(R Z1788 u39 39),Z6080,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),Z6925,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z4106,Z282,Z282⟩,⟨Z1154,Z5179,Z1154,Z1154⟩,⟨(R Z1946 u46 46),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2787,(R (R Z7300 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u106 106),Z4280,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u91 Z1391 91),Z5363,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2219,Z6542,Z2219,Z2219⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4575,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5608,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,(R (R Z7635 u88 88) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7804 u104 104),(R u1 Z102 1)⟩,⟨Z1018,Z5063,Z1018,Z1018⟩,⟨Z1824,Z6132,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6956 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4150,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1199 u88 88),Z5217,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6400 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2843,(R (R Z7404 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z546 91),Z4350,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1425,Z5421,Z1425,Z1425⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7472 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4911,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z5739,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨Z3613,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3881,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u29 Z1044 29),Z5091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,(R Z6224 u58 58),Z1840,Z1840⟩,⟨(R Z2676 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z365 8),Z4194,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1220 8),Z5259,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2045 8),Z6444,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2871,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z575,Z4406,Z575,Z575⟩,⟨Z1453,Z5464,Z1453,Z1453⟩,⟨(R u60 Z2259 60),Z6630,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨Z908,Z4938,Z908,Z908⟩,⟨(R (R Z1632 u16 16) u64 64),Z5978,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,Z7691,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7707 u104 104),(R u1 Z18 1)⟩,⟨Z926,Z4946,Z926,Z926⟩,⟨(R Z1655 u80 80),Z5990,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6834,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z6296 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u49 Z2693 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4200,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1287 93),Z5271,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),(R Z6458 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z587 u16 16),Z4450,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1471 29),Z5477,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2277,Z6656,Z2277,Z2277⟩,⟨Z3395,(R Z7500 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7742 u104 104),Z35⟩,⟨(R u91 Z979 91),Z4974,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1751,(R (R Z6041 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5142,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z6326 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z7265 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u42 Z475 42),Z4240,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1348,Z5329,Z1348,Z1348⟩,⟨Z2197,(R Z6504 u104 104),Z2197,Z2197⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7444 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z615,Z4539,Z615,Z615⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R (R Z7565 u58 58) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7779 u58 58),(R u65 Z68 65)⟩,⟨Z1002,Z5017,Z1002,Z1002⟩,⟨(R u103 Z1798 103),Z6096,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2588 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,⟨Z1171,Z5197,Z1171,Z1171⟩,⟨Z1957,Z6360,Z1957,Z1957⟩,⟨(R Z2810 u39 39),(R Z7336 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R u91 Z1403 91),Z5373,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2225,Z6556,Z2225,Z2225⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4607,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5638,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6786 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3528,(R Z7643 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R (R Z7811 u64 64) u104 104),(R u65 Z116 65)⟩,⟨Z1029,Z5073,Z1029,Z1029⟩,⟨Z1829,Z6146,Z1829,Z1829⟩,⟨(R u60 Z2645 60),(R Z6976 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z343,Z4166,Z343,Z343⟩,⟨Z1205,Z5226,Z1205,Z1205⟩,⟨(R u103 Z2023 103),Z6412,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2852,(R (R Z7409 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z554 91),Z4370,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u60 Z1431 60),Z5432,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2248 60),(R Z6602 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3319,(R (R Z7477 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4921,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5774,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z6811,Z2467,Z2467⟩,⟨Z3618,(R (R Z7672 u64 64) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7712,(R u65 Z22 65)⟩,⟨Z933,Z4953,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z4054,Z183,Z183⟩,⟨Z1107,Z5106,Z1107,Z1107⟩,⟨Z1859,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,Z5281,Z1309,Z1309⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z6468 u88 88),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7431 u16 16) u58 58) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4514,Z593,Z593⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6672 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3433,(R (R Z7509 u58 58) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7748,(R u1 Z39 1)⟩,⟨Z990,Z4982,Z990,Z990⟩,⟨(R Z1760 u106 106),Z6048,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R Z1144 u88 88),Z5151,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1927,(R (R Z6334 u16 16) u80 80),Z1927,Z1927⟩,⟨Z2779,(R Z7280 u58 58),Z2779,Z2779⟩⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨Z1355,Z5335,Z1355,Z1355⟩,⟨Z2207,(R Z6524 u58 58),Z2207,Z2207⟩,⟨(R u91 Z3045 91),(R (R Z7448 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5573,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z6752 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3488,(R (R Z7577 u64 64) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R Z7797 u104 104),(R u1 Z89 1)⟩,⟨Z1006,Z5042,Z1006,Z1006⟩,⟨Z1815,Z6116,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4134,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1187,Z5204,Z1187,Z1187⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2820,(R Z7387 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z536 u27 27),Z4330,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1408 91),Z5384,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2235,(R Z6570 u104 104),Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z722,Z4680,Z722,Z722⟩,⟨(R u93 Z1531 93),Z5711,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3540,(R (R Z7651 u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R Z7826 u64 64),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z5078,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,(R Z6168 u64 64),Z1833,Z1833⟩,⟨Z2651,Z6985,Z2651,Z2651⟩⟩,⟨⟨(R Z347 u72 72),Z4172,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1211 8),Z5236,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6420 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2861 u64 64),(R (R Z7413 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨(R u91 Z1441 91),Z5438,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u60 Z2252 60),(R Z6612 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3331,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4926,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6818 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3633,(R (R Z7677 u64 64) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7730 u58 58),(R u65 Z26 65)⟩,⟨(R Z958 u27 27),Z4960,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6848 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4060,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1116,Z5116,Z1116,Z1116⟩,⟨(R Z1866 u104 104),(R (R Z6310 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2748 62),(R (R Z7191 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u58 58),Z5314,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R Z2133 u106 106),(R Z6478 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7435 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4520,Z601,Z601⟩,⟨(R u93 Z1486 93),Z5533,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,(R Z7519 u58 58),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7753 u64 64),(R u1 Z44 1)⟩,⟨Z994,Z5002,Z994,Z994⟩,⟨Z1765,Z6064,Z1765,Z1765⟩,⟨Z2574,Z6901,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z263 8),Z4103,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1940,(R (R Z6342 u16 16) u80 80),Z1940,Z1940⟩,⟨(R Z2784 u126 126),(R (R Z7296 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z499,Z4276,Z499,Z499⟩,⟨Z1359,Z5343,Z1359,Z1359⟩,⟨Z2212,Z6536,Z2212,Z2212⟩,⟨(R u60 Z3062 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5602,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z6771 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,Z7612,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R Z7801 u104 104),(R u1 Z99 1)⟩,⟨Z1010,Z5058,Z1010,Z1010⟩,⟨Z1821,(R Z6124 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4139,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1196 u88 88),Z5212,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6392 u58 58),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z7401 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z543,Z4336,Z543,Z543⟩,⟨(R u91 Z1412 91),Z5408,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7468 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z5720,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6795,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3589,(R (R Z7662 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R (R Z7841 u58 58) u64 64),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),Z5084,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨Z2670,(R (R Z7068 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z359 8),Z4190,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1216,Z5242,Z1216,Z1216⟩,⟨Z2042,Z6432,Z2042,Z2042⟩,⟨(R Z2866 u64 64),(R (R Z7419 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z569,Z4401,Z569,Z569⟩,⟨(R u91 Z1447 91),Z5458,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6624 u104 104),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3339,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z905,Z4932,Z905,Z905⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5972 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6822 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,Z7735,(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4968,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z6856 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z5122,Z1121,Z1121⟩,⟨Z1871,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1871,Z1871⟩,⟨(R u62 Z2754 62),(R (R Z7200 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1336,Z5321,Z1336,Z1336⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6490 u64 64) u88 88),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7439 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨(R u93 Z1490 93),Z5542,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7546,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z7770 u104 104),(R u65 Z64 65)⟩,⟨Z998,Z5008,Z998,Z998⟩,⟨Z1789,Z6084,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z4107,Z283,Z283⟩,⟨Z1155,Z5183,Z1155,Z1155⟩,⟨(R Z1948 u46 46),Z6350,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 Z2792 63),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4296,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u91 Z1394 91),Z5364,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2220,Z6544,Z2220,Z2220⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4576,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1506 29),Z5612,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,(R Z7636 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R (R Z7805 u58 58) u104 104),(R u1 Z103 1)⟩,⟨Z1019,Z5064,Z1019,Z1019⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6959 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4151,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1200,Z5218,Z1200,Z1200⟩,⟨(R u103 Z2016 103),(R Z6402 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,(R (R Z7405 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z547,Z4352,Z547,Z547⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u42 Z2243 42),(R Z6592 u58 58),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4912,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5743,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6803 u58 58),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3614,(R Z7667 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3882,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 Z1051 29),Z5092,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1843,(R (R Z6234 u16 16) u80 80),Z1843,Z1843⟩,⟨(R Z2678 u124 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4195,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1221 8),Z5262,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2046 8),(R Z6448 u64 64),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2877,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z579,Z4426,Z579,Z579⟩,⟨Z1456,Z5468,Z1456,Z1456⟩,⟨(R u60 Z2261 60),Z6636,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨Z920,Z4939,Z920,Z920⟩,⟨Z1639,Z5980,Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z6829,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,(R Z7697 u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7708 u104 104),(R u65 Z19 65)⟩,⟨Z927,Z4947,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z5992,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z4050,Z177,Z177⟩,⟨(R u93 Z1083 93),Z5102,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z6298 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4202,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5272,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2083,(R Z6460 u88 88),Z2083,Z2083⟩,⟨(R u49 Z2907 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4451,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),Z5494,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2286,Z6660,Z2286,Z2286⟩,⟨Z3399,(R Z7501 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R Z7745 u58 58) u104 104),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z4975,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1754,(R (R Z6042 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z5143,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6328 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R (R Z7271 u64 64) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z476,Z4253,Z476,Z476⟩,⟨Z1349,Z5330,Z1349,Z1349⟩,⟨Z2198,Z6508,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4553,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),Z5554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,(R Z7567 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7781 u64 64),(R u65 Z69 65)⟩,⟨Z1003,Z5023,Z1003,Z1003⟩,⟨(R u103 Z1808 103),(R (R Z6110 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4126,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1172,Z5198,Z1172,Z1172⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨(R u103 Z2816 103),(R Z7345 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z513,Z4320,Z513,Z513⟩,⟨(R u91 Z1404 91),Z5376,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2229,(R Z6560 u58 58),Z2229,Z2229⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4608,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z5639,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R (R Z7644 u88 88) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R (R Z7816 u58 58) u64 64) u104 104),(R u65 Z117 65)⟩,⟨Z1030,Z5074,Z1030,Z1030⟩,⟨Z1830,Z6148,Z1830,Z1830⟩,⟨(R u60 Z2646 60),(R (R Z6979 u58 58) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u8 Z1207 8),Z5229,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6414,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2853,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z555 91),Z4372,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u60 Z1432 60),Z5433,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2249,(R Z6604 u104 104),Z2249,Z2249⟩,⟨Z3320,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5775,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2473,Z6812,Z2473,Z2473⟩,⟨Z3619,(R Z7673 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7715 u58 58),(R u65 Z23 65)⟩,⟨Z934,Z4955,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6845 u58 58),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z4055,Z187,Z187⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨Z1860,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1860,Z1860⟩,⟨Z2731,(R Z7176 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4215,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5298,Z1310,Z1310⟩,⟨(R u109 Z2121 109),(R Z6470 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z595,Z4515,Z595,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),Z5515,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2293 u124 124),Z6676,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3434,(R (R Z7511 u64 64) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z7749,(R u1 Z41 1)⟩,⟨Z991,Z4985,Z991,Z991⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6872,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z260 8),Z4099,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1145 u88 88),Z5152,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,(R (R Z6336 u16 16) u80 80),Z1930,Z1930⟩,⟨(R Z2781 u126 126),(R Z7282 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z491,Z4262,Z491,Z491⟩,⟨Z1356,Z5336,Z1356,Z1356⟩,⟨Z2209,Z6528,Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7449 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4567,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),Z5577,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z6756 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R Z7798 u104 104),(R u1 Z90 1)⟩,⟨Z1007,Z5043,Z1007,Z1007⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z4135,Z298,Z298⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z1970,Z6380,Z1970,Z1970⟩,⟨(R u103 Z2823 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z539,Z4331,Z539,Z539⟩,⟨(R u91 Z1409 91),Z5386,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2236,(R Z6572 u104 104),Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨(R u93 Z1532 93),Z5712,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,(R (R Z7652 u88 88) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7830 u58 58),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z5079,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,(R (R Z6174 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2660,Z6994,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z354 8),Z4174,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1213 8),Z5237,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6424,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2862 u64 64),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z565,Z4386,Z565,Z565⟩,⟨(R u91 Z1442 91),Z5439,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u42 Z2253 42),(R Z6614 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3333,(R (R Z7484 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z883,Z4927,Z883,Z883⟩,⟨Z1617,Z5956,Z1617,Z1617⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6819 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3635,(R (R Z7681 u64 64) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R Z7731 u58 58) u64 64),(R u65 Z27 65)⟩,⟨Z959,Z4961,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6849,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,Z4062,Z191,Z191⟩,⟨Z1117,Z5117,Z1117,Z1117⟩,⟨(R Z1867 u104 104),(R (R Z6312 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2749 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4220,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1330 u58 58),Z5316,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u42 Z2151 42),(R Z6480 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z605,Z4529,Z605,Z605⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R Z6704 u58 58),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3452,Z7522,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7757,(R u1 Z45 1)⟩,⟨Z995,Z5003,Z995,Z995⟩,⟨(R Z1786 u39 39),(R Z6072 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,Z6910,Z2575,Z2575⟩⟩,⟨⟨Z267,Z4104,Z267,Z267⟩,⟨Z1149,Z5161,Z1149,Z1149⟩,⟨Z1943,(R (R Z6344 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (R Z7298 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z502,Z4277,Z502,Z502⟩,⟨(R u91 Z1388 91),Z5346,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2215,(R Z6538 u104 104),Z2215,Z2215⟩,⟨(R u60 Z3072 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4573,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7622 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R (R Z7802 u64 64) u104 104),(R u1 Z100 1)⟩,⟨Z1014,Z5060,Z1014,Z1014⟩,⟨Z1822,Z6128,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6947 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4146,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1197 u88 88),Z5213,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),Z6396,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2840,(R (R Z7402 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),Z4346,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1413,Z5418,Z1413,Z1413⟩,⟨Z2240,Z6580,Z2240,Z2240⟩,⟨Z3310,(R (R Z7469 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z750,Z4908,Z750,Z750⟩,⟨(R u29 Z1556 29),Z5721,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6799,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3591,(R (R Z7663 u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R Z7852 u58 58) u64 64),Z141⟩,⟨(R Z1041 u88 88),Z5088,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,(R Z6202 u104 104),Z1838,Z1838⟩,⟨Z2673,(R (R Z7069 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z360 8),Z4191,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1217 8),Z5243,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2043 8),Z6436,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2867,(R (R (R Z7420 u16 16) u58 58) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z573,Z4402,Z573,Z573⟩,⟨Z1450,Z5459,Z1450,Z1450⟩,⟨(R u42 Z2257 42),(R (R Z6626 u64 64) u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3345,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3345,Z3345⟩⟩,⟨⟨Z906,Z4933,Z906,Z906⟩,⟨(R (R Z1630 u16 16) u64 64),Z5974,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6823 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,(R Z7689 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7738 u58 58),(R u65 Z31 65)⟩,⟨Z968,Z4969,Z968,Z968⟩,⟨(R u42 Z1723 42),(R Z6028 u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2532 49),(R Z6857 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,Z4072,Z218,Z218⟩,⟨Z1127,Z5123,Z1127,Z1127⟩,⟨(R Z1894 u39 39),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2757,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u42 Z472 42),Z4235,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1344,Z5322,Z1344,Z1344⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z6492 u64 64) u88 88),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7441 u16 16) u58 58) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4535,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7547,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7773 u58 58) u104 104),(R u65 Z65 65)⟩,⟨Z999,Z5012,Z999,Z999⟩,⟨(R Z1791 u39 39),Z6088,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z4108,Z290,Z290⟩,⟨Z1158,Z5193,Z1158,Z1158⟩,⟨(R Z1949 u46 46),Z6352,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 Z2796 63),(R (R Z7305 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4298,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1395 91),Z5367,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2222,Z6546,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7457 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4598,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5613,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2364 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3508,(R Z7637 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R Z7806 u104 104),(R u1 Z104 1)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z1826,(R Z6138 u104 104),Z1826,Z1826⟩,⟨Z2626,(R Z6971 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z340,Z4152,Z340,Z340⟩,⟨Z1202,Z5222,Z1202,Z1202⟩,⟨(R u103 Z2019 103),(R Z6404 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2846,(R (R Z7406 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u91 Z548 91),Z4354,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨(R u42 Z2244 42),Z6596,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4915,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5755,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6805 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3615,(R Z7668 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3883,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6256,Z1846,Z1846⟩,⟨(R Z2679 u124 124),(R (R Z7076 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z369 8),Z4196,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u8 Z2048 8),(R Z6452 u88 88),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2888 u88 88),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z580,Z4427,Z580,Z580⟩,⟨(R Z1465 u124 124),Z5469,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2262 60),Z6640,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3366,Z7495,Z3366,Z3366⟩⟩,⟨⟨Z921,Z4941,Z921,Z921⟩,⟨Z1645,(R Z5982 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2511 113),(R Z6831 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3653,Z7698,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R (R Z7709 u58 58) u104 104),(R u65 Z20 65)⟩,⟨Z930,Z4948,Z930,Z930⟩,⟨(R (R Z1657 u80 80) u88 88),Z5996,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6840 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z4051,Z181,Z181⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1854,(R (R Z6300 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z7107 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4203,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5273,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6462 u88 88) u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2921 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4452,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1474 29),Z5495,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6664 u58 58),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3424,(R Z7505 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7746 u104 104),(R u1 Z37 1)⟩,⟨Z985,Z4980,Z985,Z985⟩,⟨Z1757,(R (R Z6044 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u113 Z2553 113),(R Z6866 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5144,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z7273,Z2773,Z2773⟩⟩,⟨⟨(R u42 Z478 42),Z4254,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1353,Z5331,Z1353,Z1353⟩,⟨Z2199,Z6512,Z2199,Z2199⟩,⟨(R u63 Z3016 63),(R (R Z7446 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4554,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z5555,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,(R Z7572 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R Z7786 u64 64),(R u65 Z70 65)⟩,⟨Z1004,Z5024,Z1004,Z1004⟩,⟨(R u103 Z1809 103),(R (R Z6112 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4130,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1173,Z5202,Z1173,Z1173⟩,⟨Z1967,Z6366,Z1967,Z1967⟩,⟨Z2817,(R Z7370 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z517,Z4326,Z517,Z517⟩,⟨(R u91 Z1406 91),Z5377,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4675,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),Z5643,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3536,(R Z7645 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7820 u58 58),(R u65 Z118 65)⟩,⟨Z1031,Z5075,Z1031,Z1031⟩,⟨Z1831,Z6152,Z1831,Z1831⟩,⟨Z2647,(R (R Z6981 u64 64) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z345 103),Z4170,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u8 Z1209 8),Z5230,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6416,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2856,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z4378,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u60 Z1433 60),Z5434,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2250 60),(R Z6606 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3325,(R (R (R Z7480 u16 16) u58 58) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5803,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2482 u104 104),(R Z6815 u58 58),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3620,(R Z7674 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7718,(R u65 Z24 65)⟩,⟨Z936,Z4956,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6846,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4056,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,Z5110,Z1111,Z1111⟩,⟨Z1864,(R (R Z6306 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2734,(R Z7180 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5299,Z1315,Z1315⟩,⟨(R u109 Z2122 109),(R Z6472 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5516,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6680 u58 58),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3437,Z7516,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7750,(R u1 Z42 1)⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨(R Z1762 u106 106),(R Z6056 u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2557 113),(R Z6873 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4100,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1146,Z5153,Z1146,Z1146⟩,⟨Z1936,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1936,Z1936⟩,⟨(R Z2782 u126 126),(R (R Z7291 u58 58) u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z496,Z4264,Z496,Z496⟩,⟨Z1357,Z5341,Z1357,Z1357⟩,⟨Z2210,(R Z6532 u64 64),Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5598,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3491,Z7590,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R Z7799 u104 104),(R u1 Z91 1)⟩,⟨Z1008,Z5047,Z1008,Z1008⟩,⟨Z1819,Z6120,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4136,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1194,Z5209,Z1194,Z1194⟩,⟨(R Z1971 u104 104),Z6384,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2829 103),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u91 Z541 91),Z4332,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1410 91),Z5403,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2237,Z6574,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4905,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),Z5713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6793,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3564,(R (R Z7660 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7833,(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z5082,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1835,Z6180,Z1835,Z1835⟩,⟨Z2661,(R Z7009 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z356 8),Z4175,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1214,Z5238,Z1214,Z1214⟩,⟨(R u103 Z2029 103),Z6426,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2864 u64 64),(R (R Z7416 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z567,Z4388,Z567,Z567⟩,⟨(R u91 Z1444 91),Z5454,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6616 u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3335,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z894,Z4928,Z894,Z894⟩,⟨(R Z1627 u16 16),Z5964,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6820 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,(R (R Z7682 u58 58) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7733 u104 104),(R u65 Z28 65)⟩,⟨(R Z960 u27 27),Z4962,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6020 u58 58),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z192 u72 72),Z4064,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1118,Z5118,Z1118,Z1118⟩,⟨(R Z1869 u104 104),(R (R Z6314 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,(R (R Z7197 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z455,Z4229,Z455,Z455⟩,⟨(R Z1333 u58 58),Z5317,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6484 u58 58) u88 88),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7437 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z606,Z4530,Z606,Z606⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R (R Z6708 u58 58) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,Z7524,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7758 u64 64),(R u65 Z62 65)⟩,⟨Z996,Z5006,Z996,Z996⟩,⟨(R Z1787 u39 39),Z6076,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z4105,Z281,Z281⟩,⟨Z1152,Z5178,Z1152,Z1152⟩,⟨(R Z1945 u46 46),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2786 u126 126),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z506,Z4278,Z506,Z506⟩,⟨(R u91 Z1389 91),Z5347,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2217,(R Z6540 u104 104),Z2217,Z2217⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z671,Z4574,Z671,Z671⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5604,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,(R (R Z7631 u58 58) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7803 u104 104),(R u1 Z101 1)⟩,⟨Z1017,Z5062,Z1017,Z1017⟩,⟨Z1823,Z6130,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6952,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4147,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1198 u88 88),Z5216,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R Z6398 u64 64),Z1975,Z1975⟩,⟨Z2841,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z545,Z4349,Z545,Z545⟩,⟨Z1424,Z5420,Z1424,Z1424⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z7471 u16 16) u58 58) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5738,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6800,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3595,(R (R (R Z7664 u58 58) u88 88) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3880,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1042,Z5089,Z1042,Z1042⟩,⟨Z1839,(R Z6204 u104 104),Z1839,Z1839⟩,⟨(R Z2675 u124 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z363 8),Z4192,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1218 8),Z5258,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2044,(R Z6440 u58 58),Z2044,Z2044⟩,⟨Z2868,(R (R Z7421 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z574,Z4404,Z574,Z574⟩,⟨Z1451,Z5460,Z1451,Z1451⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6628 u64 64) u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3351,(R Z7489 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z907,Z4937,Z907,Z907⟩,⟨(R (R Z1631 u16 16) u64 64),Z5976,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6826 u58 58) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3645,Z7690,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7740 u64 64),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4970,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1735,Z6034,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R (R Z6860 u58 58) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z5138,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,(R Z7231 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z473,Z4238,Z473,Z473⟩,⟨Z1345,Z5323,Z1345,Z1345⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6496,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z2999,(R (R Z7442 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),Z4536,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),Z5546,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,Z7552,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R (R Z7775 u64 64) u104 104),(R u65 Z66 65)⟩,⟨Z1000,Z5015,Z1000,Z1000⟩,⟨(R u103 Z1796 103),(R Z6090 u58 58),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨Z1167,Z5194,Z1167,Z1167⟩,⟨(R Z1950 u46 46),(R Z6354 u88 88),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 Z2802 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4314,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u91 Z1396 91),Z5368,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2223,Z6548,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,Z4599,Z714,Z714⟩,⟨(R u29 Z1508 29),Z5619,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z6784 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3512,(R Z7639 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z113,Z3860,(R (R Z7807 u64 64) u104 104),Z113⟩,⟨Z1024,Z5068,Z1024,Z1024⟩,⟨Z1827,(R Z6140 u104 104),Z1827,Z1827⟩,⟨Z2628,(R (R Z6974 u88 88) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z4155,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1203,Z5224,Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6408,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,(R (R Z7407 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),Z4355,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u60 Z1428 60),Z5426,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6598 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7475 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4916,Z776,Z776⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5756,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6806 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3616,(R (R Z7670 u58 58) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z6284 u58 58),Z1847,Z1847⟩,⟨(R Z2680 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4198,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5264,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u8 Z2049 8),(R Z6454 u88 88),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z581,Z4436,Z581,Z581⟩,⟨(R u29 Z1468 29),Z5475,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R Z6644 u58 58),Z2273,Z2273⟩,⟨Z3392,Z7497,Z3392,Z3392⟩⟩,⟨⟨Z922,Z4942,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5984 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6832,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3654,(R Z7705 u104 104),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35521 ok35521)
