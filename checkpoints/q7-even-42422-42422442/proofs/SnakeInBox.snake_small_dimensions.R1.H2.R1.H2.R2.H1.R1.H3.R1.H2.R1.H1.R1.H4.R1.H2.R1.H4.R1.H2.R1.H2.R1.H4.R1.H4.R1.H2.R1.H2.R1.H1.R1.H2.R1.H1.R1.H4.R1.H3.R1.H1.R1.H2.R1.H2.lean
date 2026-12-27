import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s22988 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864776894858919964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 9127026696) (lf 11745452171) (lf 11745452171)) (node (lf 936859236700815496) (lf 114361557975096) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577896691)) (node (node (lf 900812293645844612) (lf 109961363914776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 13153894427) (lf 99517816152213) (lf 99517816152213)) (lf 64327135043605) (lf 141304157438144)) (node (node (lf 7822230220957885309074) (lf 116561118134336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107875993) (lf 8707745983091911983112) (lf 101717107875993) (lf 101717107875993)) (lf 15101304989) (lf 3162439)) (node (node (lf 35736342732825) (lf 7822338313941447966760) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047702584) (lf 135249997512726) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577798375) (lf 3506559))) (node (node (node (lf 872488965) (lf 963864889196724268) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 1130531059214909452) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 130855037943876) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461493)) (node (node (lf 95118293049483) (lf 123155772080156) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 16846028880) (lf 1499191) (lf 1499191)) (lf 1098999269653250196) (lf 3244301)) (node (node (lf 118207768879239) (lf 123159664394326) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 8781713103371979554824) (lf 417835) (lf 417835)) (lf 193520556703776) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 7822338316140471222316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1044942872669356064) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 12080930868))) (node (node (node (lf 11074183301) (lf 864791194952532022) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 16845537300) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432455) (lf 17181491270) (lf 5436432455) (lf 5436432455)) (lf 135805928128694)) (node (node (lf 95667109314694) (lf 109962706092076) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 1130537662458789992) (lf 135801968320663) (lf 135801968320663)) (lf 1108007568553853078) (lf 3309863)) (node (node (lf 31337759285257) (lf 6715371533333206204444) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 8560172032700990390284) (lf 4362575901) (lf 4362575901)) (lf 1892515) (lf 3539297)) (node (node (lf 8486285992611741450374) (lf 8265042163909842763828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 91270471270436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906480301) (lf 14227767363))) (node (node (node (lf 13355901063) (lf 954875284275494988) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1130512369261789222) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 134156257230956) (lf 14027432137) (lf 14027432137)) (lf 1711436585126035516)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655849) (lf 9127067656) (lf 3825655849) (lf 3825655849)) (lf 2056395) (lf 3424567)) (node (node (lf 18143888187405) (lf 9298059818845317169180) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 9932374036) (lf 16980091037) (lf 16980091037)) (lf 15638241445) (lf 3449251)) (node (node (lf 12416524453) (lf 9298113881832055013440) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 9076626837863919976486) (lf 44535120453701) (lf 44535120453701)) (lf 17248936145) (lf 819738699561877528)))) (node (node (node (node (lf 1335429) (lf 954852741669879836) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 1130534357481406472) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 134152767569976) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157)) (node (node (lf 1006739467) (lf 123155503644696) (lf 1006739467) (lf 1006739467)) (node (lf 134702859493557) (lf 1130534361507938372) (lf 134702859493557) (lf 134702859493557)) (lf 12544308434414017740820) (lf 3293443)) (node (node (lf 1237015) (lf 112163608428616) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 8707754990291166740488) (lf 106115288604825) (lf 106115288604825)) (lf 16980353229) (lf 3457357)) (node (node (lf 303139) (lf 6715425585324827770924) (lf 303139) (lf 303139)) (node (lf 1441187618913452064) (lf 11006148640) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 16040911047) (lf 13087473688))) (node (node (node (lf 2483134469) (lf 1008901980485607470) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1130494775464869902) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 8707908145663846449220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1135041812513849524)) (node (node (lf 112710479093893) (lf 100066832859176) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 1130537660848177232) (lf 65424633159703) (lf 65424633159703)) (lf 1540278906820018198) (lf 3424537)) (node (node (lf 118209782145171) (lf 6420169582758764707864) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 140746883858444) (lf 1548459) (lf 1548459)) (lf 1153045214564942032) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 7822320302841473335342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 140750776483872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 13087719478))) (node (node (node (lf 1543577607) (lf 963877534855512118) (lf 1543577607) (lf 1543577607)) (node (lf 12953444521) (lf 16845553686) (lf 12953444521) (lf 12953444521)) (node (lf 7449698375) (lf 134154378182736) (lf 7449698375) (lf 7449698375)) (lf 7986913337)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1130537662727225452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761883) (lf 3506477)) (node (node (lf 101715094462613) (lf 6641602571436743295004) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 8560226075896518934540) (lf 8389107765) (lf 8389107765)) (lf 1990819) (lf 3342691)) (node (node (lf 31338833174565) (lf 8265096207105371308084) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839052807) (lf 8560118002699601379364) (lf 5839052807) (lf 5839052807)) (lf 9298226494919463764140) (lf 14362001475))) (node (node (node (lf 40133852209157) (lf 1008922871206674499) (lf 40133852209157) (lf 40133852209157)) (node (lf 1482805) (lf 1130537658029604902) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 17181868148) (lf 1728595) (lf 1728595)) (lf 9445872513900345000124)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 6789140484234552836104) (lf 4362543157) (lf 4362543157)) (lf 6510321741) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 6641602578033813061672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 101165002326036) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 3375485)) (node (node (lf 128105521160357) (lf 9298167929425630068808) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 127554489745446) (lf 44535120453641) (lf 44535120453641)) (lf 15906709713) (lf 918817891968114712)))) (node (node (node (node (lf 1335431) (lf 1134992876326379548) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 1130484879725854732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758980235) (lf 7674737355146901635140) (lf 13758980235) (lf 13758980235)) (lf 8389566565)) (node (node (lf 13624254603) (lf 95667980976156) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 13288128539) (lf 103915996881045) (lf 103915996881045)) (lf 134705007206597) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 138551887888456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495894168) (lf 1153035862943596552) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843423) (lf 3408207)) (node (node (lf 1368227) (lf 7822230229749414133804) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 11140382752) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15503777959) (lf 11275624488))) (node (node (node (lf 4630814725) (lf 918833285130903604) (lf 4630814725) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 1130517865209397262) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 114362497499206) (lf 114912724033677) (lf 114912724033677)) (lf 7986896983)) (node (node (lf 918820095354028164) (lf 116559507521576) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 16846258284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 118211661586583) (lf 3440925)) (node (node (lf 7896026202252887867526) (lf 7527055291976643887128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383)) (lf 1892581) (lf 3473755)) (node (node (lf 88859811120682653817520134) (lf 7822239241346715402292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 15838576672) (lf 125908377215173) (lf 125908377215173)) (lf 13429720636300764741676) (lf 13087801408))) (node (node (node (lf 4765048839) (lf 918839882200670272) (lf 4765048839) (lf 4765048839)) (node (lf 1417385) (lf 17181925408) (lf 1417385) (lf 1417385)) (node (lf 1504262754050588686) (lf 1153049061915164752) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 206716105818168)) (node (node (lf 15944596496403) (lf 105564793733166) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 1108019656671526939) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 3522863)) (node (node (lf 84122707067016) (lf 7527055294175667142684) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 134149814779916) (lf 12953559221) (lf 12953559221)) (lf 7047258149) (lf 3244397)) (node (node (lf 57728185999399) (lf 8265006136212335362102) (lf 57728185999399) (lf 57728185999399)) (node (lf 127007083520135) (lf 127554355527716) (lf 127007083520135) (lf 127007083520135)) (lf 909359) (lf 15033983072))) (node (node (node (lf 79791760605869319544422404) (lf 1135030259721961539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 1130517868027969592) (lf 64325255864357) (lf 64325255864357)) (lf 102158438002440724053245970) (lf 210014640652350)) (node (node (lf 99516071190661) (lf 109963377180726) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 91268592222216) (lf 4362543145) (lf 4362543145)) (lf 8389369941) (lf 3506497)) (node (node (lf 120958896808084) (lf 7379508369780556333096) (lf 120958896808084) (lf 120958896808084)) (node (lf 516143) (lf 108861583835156) (lf 516143) (lf 516143)) (lf 7449944167) (lf 3473789)) (node (node (lf 15637749897) (lf 1130480481410842632) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 9076870032243798425638) (lf 57729259970569) (lf 57729259970569)) (lf 1941713) (lf 963853888912908312)))) (node (node (node (node (lf 1597579) (lf 954870334661230632) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1130511268005314572) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 8707800059272789360708) (lf 44535388921925) (lf 44535388921925)) (lf 68727329169461)) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1130534361642156102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 990909030104334484) (lf 3211529)) (node (node (lf 10268893319) (lf 138552156323916) (lf 10268893319) (lf 10268893319)) (node (lf 499755) (lf 135249057988616) (lf 499755) (lf 499755)) (lf 193520556802128) (lf 3375445)) (node (node (lf 55528357437477) (lf 7527136367765052981292) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 12348489760) (lf 680003) (lf 680003)) (lf 13282128667113555558440) (lf 13087637548))) (node (node (node (lf 13221568645) (lf 963877534721294388) (lf 13221568645) (lf 13221568645)) (node (lf 11745419407) (lf 1130494775867523092) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 127556637229126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575)) (node (node (lf 1171471) (lf 95669054717996) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 2097179) (lf 101717107859607) (lf 101717107859607)) (lf 1108007568553951430) (lf 3195173)) (node (node (lf 31337759301653) (lf 7084369463003828371480) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004373065187498) (lf 101164465455116) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1876131) (lf 3408225)) (node (node (lf 100617059360903) (lf 7822284277342989189172) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 2097184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16980484325) (lf 13691543628))) (node (node (node (lf 10134610055) (lf 1135017065582231619) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1130537657895387172) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 134155988795496) (lf 6510223437) (lf 6510223437)) (lf 2056427)) (node (node (lf 46732801155093) (lf 117659421818926) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558569) (lf 8707502788712033533960) (lf 35737953558569) (lf 35737953558569)) (lf 1827019) (lf 3473717)) (node (node (lf 101165338624136) (lf 7527091322972686172188) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058205) (lf 9529720846) (lf 12685058205) (lf 12685058205)) (lf 6778560549) (lf 3252619)) (node (node (lf 57727112224777) (lf 8265042170506912530496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 17181212708) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040960233) (lf 16913031292))) (node (node (node (lf 110511187370117) (lf 95667712540696) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337380) (lf 1130537659237564472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16309215443) (lf 17249050849)) (node (node (lf 117108525670533) (lf 123157516910646) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107974313) (lf 101164197019656) (lf 101717107974313) (lf 101717107974313)) (lf 8389369885) (lf 3195205)) (node (node (lf 14899396750) (lf 8265006128515753967656) (lf 14899396750) (lf 14899396750)) (node (lf 1564855) (lf 9076843000750429503508) (lf 1564855) (lf 1564855)) (lf 7449927719) (lf 3383707)) (node (node (lf 7181017131) (lf 1130504670667014152) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 8560172056890246201400) (lf 128106595147913) (lf 128106595147913)) (lf 2105553) (lf 1135014318682636312))))) (node (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 16845438984) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 8707800052675719594040) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662547)) (node (node (lf 7379454317793297612932) (lf 112160387203096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702322573461) (lf 16845930564) (lf 134702322573461) (lf 134702322573461)) (lf 12544308438262509879364) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 117660629778496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703145) (lf 1153029265873731592) (lf 106115288703145) (lf 106115288703145)) (lf 14832804045) (lf 3375437)) (node (node (lf 53328528777241) (lf 7896125290236420390952) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208975238779568160) (lf 1153055655092715542) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15638257863) (lf 3539327))) (node (node (node (lf 1409359877) (lf 1135014320024813612) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1130533258238197772) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 134153572876356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664330421)) (node (node (lf 112710479093899) (lf 138548935098396) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 1130531063778312272) (lf 31339772796967) (lf 31339772796967)) (lf 1761367) (lf 3211535)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 1153051256106614792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1153045214564942032) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 7084369475098456277038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 140750642249760) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 12080144436))) (node (node (node (lf 13221666949) (lf 864791188510081078) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1130533258775068692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 8707908146763358076998) (lf 7449747527) (lf 7449747527)) (lf 135805122822326)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1130538761970434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798001593970114710) (lf 3391789)) (node (node (lf 31338296188937) (lf 7527028272577902870556) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389140541) (lf 108861046964236) (lf 8389140541) (lf 8389140541)) (lf 1990891) (lf 3162467)) (node (node (lf 8486322021408760414342) (lf 7822338320538517733428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 8560036937906308562980) (lf 1630279) (lf 1630279)) (lf 139104127590605) (lf 14228676692))) (node (node (node (lf 13356032135) (lf 963882481382768716) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 1130517866820010022) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 135255768875116) (lf 15101206733) (lf 15101206733)) (lf 14020088509751603462204)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 1044909887320227848) (lf 3825655833) (lf 3825655833)) (lf 1126021967398977738) (lf 3359035)) (node (node (lf 85837127537679366701088780) (lf 7822338307344378200092) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9298023808193998979228) (lf 90169885884436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443613413) (lf 3506553)) (node (node (lf 11342749833) (lf 7822338331533634011208) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 107763280150566) (lf 57729259987013) (lf 57729259987013)) (lf 2105583) (lf 864780748853870616)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1130537656016338952) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 135252279214136) (lf 1663051) (lf 1663051)) (lf 8389566579)) (node (node (lf 80396297311661228071944203) (lf 138548666662936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973625493) (lf 1130537660042870852) (lf 101716973625493) (lf 101716973625493)) (lf 12544308438262509764628) (lf 3416479)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (node (lf 864792845495992488) (lf 114358336749576) (lf 864792845495992488) (lf 864792845495992488)) (lf 14832738461) (lf 3490125)) (node (node (lf 319523) (lf 7084360466799689891884) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 1044925280483049504) (lf 12953575609) (lf 12953575609)) (lf 16040911015) (lf 10940022812))) (node (node (node (lf 4630618117) (lf 819754099167117364) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1130504671069667342) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 9076843027138708570180) (lf 114912724082885) (lf 114912724082885)) (lf 1103514964915290292)) (node (node (lf 112711552835717) (lf 105564391079976) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 1130538760359821392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1540295949585891350) (lf 3522841)) (node (node (lf 12282159239) (lf 7526974227183351070744) (lf 12282159239) (lf 12282159239)) (node (lf 2056381) (lf 6789140486433576091660) (lf 2056381) (lf 2056381)) (lf 140752589668560) (lf 3539287)) (node (node (lf 1368103) (lf 8265042160611307880494) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 13959299104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792478765) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 2617319431) (lf 2617319431)) (node (lf 1433769) (lf 138001997414432) (lf 1433769) (lf 1433769)) (node (lf 7449665551) (lf 135253889826896) (lf 7449665551) (lf 7449665551)) (lf 7986815033)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 140754334613612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 680011) (lf 3522861)) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 1153035863212032012) (lf 4094009373) (lf 4094009373)) (lf 8929278100447367282850) (lf 3178857)) (node (node (lf 22542605918217) (lf 9298167918430513791028) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9002839860469435924516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999) (lf 14362894422))) (node (node (node (lf 40134926082057) (lf 1135023665269669972) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579237) (lf 140754334040102) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 17181884534) (lf 5839167571) (lf 5839167571)) (lf 9445872513899808129212)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639465) (lf 90169080578056) (lf 3825639465) (lf 3825639465)) (lf 8389402717) (lf 3375425)) (node (node (lf 103914386137229) (lf 7379472340983537303592) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 9002839851673342902292) (lf 532543) (lf 532543)) (lf 16443547813) (lf 3391869)) (node (node (lf 128104447385737) (lf 9298113888429124780108) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 129753513033766) (lf 57729259986953) (lf 57729259986953)) (lf 1941737) (lf 954852741401444376)))) (node (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 1130493675819008012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772246155) (lf 108864805060676) (lf 15772246155) (lf 15772246155)) (lf 8389566549)) (node (node (lf 11476787339) (lf 98966515908636) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 16845946950) (lf 134702322458773) (lf 134702322458773)) (lf 121510330671253) (lf 3547567)) (node (node (lf 10268893331) (lf 116561923440716) (lf 10268893331) (lf 10268893331)) (node (lf 864792845361676440) (lf 127552476479496) (lf 864792845361676440) (lf 864792845361676440)) (lf 1827031) (lf 3457359)) (node (node (lf 1400995) (lf 9297969755648862617644) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1044926379994693664) (lf 565315) (lf 565315)) (lf 9076870068535266164902) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 954862087988478004) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 1130531059349127182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 8560226107782356140102) (lf 130305886822541) (lf 130305886822541)) (lf 974935)) (node (node (lf 918828891447050372) (lf 117659019165736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 16846274670) (lf 101717107957927) (lf 101717107957927)) (lf 135804116164759) (lf 3490077)) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 7674593209172499939340) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 8264961099116549947444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 15972810784) (lf 117111478853765) (lf 117111478853765)) (lf 16980484331) (lf 13423108168))) (node (node (node (lf 9597689991) (lf 954868679756505152) (lf 9597689991) (lf 9597689991)) (node (lf 1581229) (lf 1130494776941264932) (lf 1581229) (lf 1581229)) (node (lf 1504262754050555918) (lf 1153051260938453072) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 206716105719864)) (node (node (lf 29139004465171) (lf 109962840309806) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 1130538762775740532) (lf 31339772813353) (lf 31339772813353)) (lf 1810635) (lf 3326259)) (node (node (lf 101165338640532) (lf 9297942725255005323292) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559197) (lf 135249326424076) (lf 12953559197) (lf 12953559197)) (lf 7315693637) (lf 3309933)) (node (node (lf 57727112241161) (lf 9298023804341949300790) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023044231) (lf 129753378816036) (lf 127008023044231) (lf 127008023044231)) (lf 16040943791) (lf 16912449571))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (node (lf 64325255864341) (lf 16845832248) (lf 64325255864341) (lf 64325255864341)) (lf 14430150867) (lf 25636552766)) (node (node (lf 117108257235077) (lf 112162400469046) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 8560036922513145774088) (lf 4362543129) (lf 4362543129)) (lf 6241820701) (lf 3522881)) (node (node (lf 120958896808076) (lf 7527082322370501181480) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953575607) (lf 129752305074196) (lf 12953575607) (lf 12953575607)) (lf 7047274567) (lf 3506557)) (node (node (lf 128105521160329) (lf 1130481580922486792) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 1153055656166457382) (lf 57729796874249) (lf 57729796874249)) (lf 17248886993) (lf 1008889885857701912)))) (node (node (node (node (lf 1335443) (lf 963862690173468712) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 1130512367516958732) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 1153035866970128452) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576213)) (node (node (lf 42334217674763) (lf 112160655638556) (lf 42334217674763) (lf 42334217674763)) (node (lf 9002839869819446395028) (lf 1130537660177088582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1098999269653364884) (lf 3293449)) (node (node (lf 12282175639) (lf 117661971955796) (lf 12282175639) (lf 12282175639)) (node (lf 516147) (lf 17180983304) (lf 516147) (lf 516147)) (lf 1585320401323032608) (lf 3391829)) (node (node (lf 88255274414891845003001860) (lf 7822284272944942678060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 891820483057057824) (lf 1614019) (lf 1614019)) (lf 15638257865) (lf 11677319203))) (node (node (node (lf 10000375941) (lf 1008905279020490804) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1130504671472320532) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 129755660517446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805995245751)) (node (node (lf 1215997189164187654) (lf 98967589650476) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 2097403) (lf 135802102669479) (lf 135802102669479)) (lf 999917328870719638) (lf 3162407)) (node (node (lf 18143619768329) (lf 7527091320773662916632) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548349) (lf 8707691942095406694412) (lf 1548349) (lf 1548349)) (lf 1925351) (lf 3440993)) (node (node (lf 127005875364007) (lf 8265006135112823734324) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 140753863868448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676941) (lf 13690830915))) (node (node (node (lf 11208351879) (lf 1135017070347386952) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 140754334023716) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 135255500439656) (lf 6510223433) (lf 6510223433)) (lf 2072701)) (node (node (lf 29139004465157) (lf 123156980039726) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558553) (lf 81372987424776) (lf 35737953558553) (lf 35737953558553)) (lf 2056415) (lf 3522869)) (node (node (lf 237595) (lf 9297978754052024352796) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 107761669537806) (lf 16980091061) (lf 16980091061)) (lf 15906709733) (lf 3375481)) (node (node (lf 57728185999369) (lf 7822338327135587500096) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 1153056755543883812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958125) (lf 734172511369134104))) (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 140754334187576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430134419) (lf 17249050817)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 8560117987306438590472) (lf 101717107974297) (lf 101717107974297)) (lf 15101305045) (lf 3227973)) (node (node (lf 14899724438) (lf 7527172394363048755240) (lf 14899724438) (lf 14899724438)) (node (lf 1564847) (lf 114359276273686) (lf 1564847) (lf 1564847)) (lf 7986798631) (lf 3408255)) (node (node (lf 11745468587) (lf 1130511267736879112) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 8707746009480191049784) (lf 114912455598217) (lf 114912455598217)) (lf 1153052362330144976) (lf 878296495806578716))))) (node (node (node (node (node (lf 1138821) (lf 918820090991370268) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 1130531058946473992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 127555697705016) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515)) (node (node (lf 900812294652502150) (lf 116558433779736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103916265447589) (lf 1130531062973005892) (lf 103916265447589) (lf 103916265447589)) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 123158187999296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 7674737322161552801800) (lf 106115288703129) (lf 106115288703129)) (lf 16980353237) (lf 3391821)) (node (node (lf 53330676293661) (lf 8265060171711282511912) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047702560) (lf 747687700647411744) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15638257831) (lf 10939990040))) (node (node (node (lf 2483101701) (lf 900827139535339566) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1130537656284774412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 135253084520516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135041812513980628)) (node (node (lf 112711552835723) (lf 94569274638376) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 1130533262801600592) (lf 31339772698647) (lf 31339772698647)) (lf 65426780905495) (lf 3244303)) (node (node (lf 12282159251) (lf 138553498501216) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 6124985642184786214924) (lf 1564861) (lf 1564861)) (lf 123709958095056) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 7527136368864564609070) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 13288128544) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 13087703092))) (node (node (node (lf 13221798021) (lf 954863182198366262) (lf 13221798021) (lf 13221798021)) (node (lf 12953444525) (lf 1130534358286712852) (lf 12953444525) (lf 12953444525)) (node (lf 5436399631) (lf 127557308317776) (lf 5436399631) (lf 5436399631)) (lf 1112522164304265398)) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 140754334580840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761939) (lf 3440941)) (node (node (lf 10330428900450345598996) (lf 7822176177757792567324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094074925) (lf 1153030365653811212) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3195235)) (node (node (lf 8486322024707295297670) (lf 7896125296833490157620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1153012775078117412) (lf 5839069255) (lf 5839069255)) (lf 139104127590573) (lf 14362001443))) (node (node (node (lf 1122313) (lf 1135019264605519939) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 16845684774) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 135255903092846) (lf 15101206729) (lf 15101206729)) (lf 141304224719037)) (node (node (lf 99516339626131) (lf 112162266251316) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 140746615422984) (lf 35737953542185) (lf 35737953542185)) (lf 1810525) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 7896125283639350624284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 91269397528596) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3187075)) (node (node (lf 15637749925) (lf 8265096218100487585864) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 8560172046994641551398) (lf 40136939708425) (lf 40136939708425)) (lf 1958097) (lf 864774695835664408)))) (node (node (node (node (lf 1138823) (lf 963856087936163868) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 140754333794312) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 630859) (lf 9076870042139403075640) (lf 630859) (lf 630859)) (lf 7852679253)) (node (node (lf 9597722763) (lf 92369446043676) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1130538759554515012) (lf 134702591025317) (lf 134702591025317)) (lf 134704470319301) (lf 3449251)) (node (node (lf 47830433718279) (lf 117661166649416) (lf 47830433718279) (lf 47830433718279)) (node (lf 864792845495992472) (lf 8560226073697495678984) (lf 864792845495992472) (lf 864792845495992472)) (lf 16980353181) (lf 3539277)) (node (node (lf 417827) (lf 7379508371979579588652) (lf 417827) (lf 417827)) (node (lf 12953559225) (lf 1098968476816801824) (lf 12953559225) (lf 12953559225)) (lf 16577781959) (lf 10469531676))) (node (node (node (lf 2483200005) (lf 864790095440904244) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 1130511268139532302) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082829) (lf 1153049061109858372) (lf 114912724082829) (lf 114912724082829)) (lf 1135041811574325428)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 140754334384208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1540295949585793046) (lf 3375389)) (node (node (lf 14429642887) (lf 6420241640352802766872) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 90169349013516) (lf 1564851) (lf 1564851)) (lf 140752589652176) (lf 3359067)) (node (node (lf 30239724216359) (lf 7896125293534955274286) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 140751447654432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792233005) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 1135014320695902262) (lf 4764803079) (lf 4764803079)) (node (lf 1581231) (lf 262171) (lf 1581231) (lf 1581231)) (node (lf 1504262754050588742) (lf 17181573200) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 7852597305)) (node (node (lf 945853788350218387) (lf 98967723868206) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 1130537662861443182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558296054108602394) (lf 3359023)) (node (node (lf 101715094446217) (lf 9297933718055750565916) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 127552744914956) (lf 8389107757) (lf 8389107757)) (lf 7315726437) (lf 3211625)) (node (node (lf 57727112241189) (lf 7527136373262611120182) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 108862657576996) (lf 127008023060679) (lf 127008023060679)) (lf 909419) (lf 15033720928))) (node (node (node (lf 9740061028098481635332) (lf 1135023667417153620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 64324987412501) (lf 1130511270958104632) (lf 64324987412501) (lf 64324987412501)) (lf 7718232147) (lf 9335178535360133824700)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8560027915313891016712) (lf 3825639449) (lf 3825639449)) (lf 6510321693) (lf 3408193)) (node (node (lf 103364630315148) (lf 8264916056523206393896) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228309039) (lf 107762072190996) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3416479)) (node (node (lf 12416524425) (lf 9298122895628379537484) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874309) (lf 134151559610406) (lf 57729796874309) (lf 57729796874309)) (lf 17248919761) (lf 954846689523949592)))) (node (node (node (node (lf 1204363) (lf 900827139132686376) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856010252) (lf 1130494775330652172) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1053954476615417994) (lf 114362363281476) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8389566517)) (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 1130531063107223622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 134704470204565) (lf 3383707)) (node (node (lf 100615582834835) (lf 117661435084876) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 129751499767816) (lf 516157) (lf 516157)) (lf 1843297) (lf 3539279)) (node (node (lf 1466531) (lf 7084369473998944649260) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 140748628738080) (lf 581699) (lf 581699)) (lf 1908841) (lf 11544059948))) (node (node (node (lf 10000343173) (lf 954870335466537012) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 140754333843470) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132676) (lf 8707800060372300988486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974903)) (node (node (lf 918828892453707914) (lf 123156577386536) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957911) (lf 16846323828) (lf 101717107957911) (lf 101717107957911)) (lf 135804653068487) (lf 3522845)) (node (node (lf 18143619768341) (lf 7084360455804573614104) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056371) (lf 7231952416195958210572) (lf 2056371) (lf 2056371)) (lf 1990885) (lf 3318163)) (node (node (lf 100617059377319) (lf 9297978767246163886132) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 16375513120) (lf 125908377247941) (lf 125908377247941)) (lf 139104127639757) (lf 13422362691))) (node (node (node (lf 10134560903) (lf 1008911876090257472) (lf 10134560903) (lf 10134560903)) (node (lf 1581225) (lf 1130504672546062372) (lf 1581225) (lf 1581225)) (node (lf 1712209) (lf 1153056758496673872) (lf 1712209) (lf 1712209)) (lf 2072827)) (node (node (lf 29139004497941) (lf 112161863598126) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 140753998102555) (lf 31339772813337) (lf 31339772813337)) (lf 2056413) (lf 3391797)) (node (node (lf 828746454143238280) (lf 7527082315773431414812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 1153055654421626892) (lf 16980123837) (lf 16980123837)) (lf 7852564549) (lf 3285391)) (node (node (lf 31338833158153) (lf 7896107283534492270646) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 134151425392676) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040911023) (lf 16912769148))) (node (node (node (lf 110511187370119) (lf 92369177608216) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987297813) (lf 1130531062167699512) (lf 64324987297813) (lf 64324987297813)) (lf 16309199059) (lf 25636487230)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 7231952413996934955016) (lf 3825541145) (lf 3825541145)) (lf 8389369933) (lf 3547567)) (node (node (lf 990895282651824268) (lf 8264952085320225423400) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581247) (lf 134150351650836) (lf 1581247) (lf 1581247)) (lf 7047274535) (lf 3539325)) (node (node (lf 8560118005452542083208) (lf 1130484879457419272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 7305793459875714990136) (lf 110514274869385) (lf 110514274869385)) (lf 2105577) (lf 1134996726496591896)))) (node (node (node (node (lf 1597587) (lf 900827139401121836) (lf 1597587) (lf 1597587)) (node (lf 15906218149) (lf 1130517865075179532) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 127556503011396) (lf 44535388872717) (lf 44535388872717)) (lf 139104664576181)) (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 1130538759688732742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1098995421161226388) (lf 3326217)) (node (node (lf 14429659287) (lf 123159530176596) (lf 14429659287) (lf 14429659287)) (node (lf 516139) (lf 8707908112678497615880) (lf 516139) (lf 516139)) (lf 193520556802080) (lf 3424597)) (node (node (lf 99517145063557) (lf 9298023798844391161900) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 936856480001851424) (lf 1630403) (lf 1630403)) (lf 15638012073) (lf 11678277678))) (node (node (node (lf 11074117765) (lf 1135006073083625524) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 1130512368053829652) (lf 16040452239) (lf 16040452239)) (node (lf 8707854107422429315212) (lf 134153707094086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805928259798)) (node (node (lf 11745222795) (lf 100067101294636) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1130533264412213352) (lf 100617327796375) (lf 100617327796375)) (lf 1108007568553951382) (lf 3227943)) (node (node (lf 18143619751945) (lf 7822338305145354944536) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 9076626823570268815372) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3490145)) (node (node (lf 6715398561535624495238) (lf 9298023803242437673012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 140753998102560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980484301) (lf 13691805772))) (node (node (node (lf 13355835527) (lf 954875276826345507) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 1130504672680280102) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 17181769832) (lf 53331750395977) (lf 53331750395977)) (lf 1711436585663037532)) (node (node (lf 46732801187861) (lf 138550143057966) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 738665108095631368) (lf 4362543159) (lf 4362543159)) (lf 1728715) (lf 3359031)) (node (node (lf 221195) (lf 7527136358968959959068) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 129751902421006) (lf 12684992669) (lf 12684992669)) (lf 16443580645) (lf 3408249)) (node (node (lf 11342766245) (lf 7896125303430559924288) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 101166210285606) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248936169) (lf 810737553325326360))) (node (node (node (lf 756688309476966532) (lf 100065759117336) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568025198314593222676) (lf 1130512371275055172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1744981) (lf 141304224555201)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719529) (lf 7674728314962298044424) (lf 106115288719529) (lf 106115288719529)) (lf 15101305037) (lf 3293509)) (node (node (lf 14899724430) (lf 7822320299542938452008) (lf 14899724430) (lf 14899724430)) (node (lf 1581121) (lf 127553416003606) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3441023)) (node (node (lf 11611234443) (lf 1130512367248523272) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 108863999754296) (lf 128106595131529) (lf 128106595131529)) (lf 7986913395) (lf 810737553593761820))))) (node (node (node (node (node (lf 1204357) (lf 918841536836894748) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1130533257969762312) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 130854232637496) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880275)) (node (node (lf 900812294652502148) (lf 117657945423896) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103916265447573) (lf 1130533261996294212) (lf 103916265447573) (lf 103916265447573)) (lf 12544308438262509879316) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 138551351017536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973658265) (lf 108860778528776) (lf 101716973658265) (lf 101716973658265)) (lf 14832803997) (lf 3440973)) (node (node (lf 53330676293657) (lf 9298077839840896450600) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047669792) (lf 828752495148040224) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16577847527) (lf 10201096216))) (node (node (node (lf 4630585349) (lf 954858784151855150) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1130538755796418572) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 17181474884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041812513980596)) (node (node (lf 95118293049477) (lf 95668786282536) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1130534362313244752) (lf 65424767508519) (lf 65424767508519)) (lf 1540295949585891398) (lf 3277079)) (node (node (lf 14429642899) (lf 6346382606463792283672) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 7231790286609372577804) (lf 1548467) (lf 1548467)) (lf 140752589668572) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 7822284274044454305838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 1044943972181000224) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9224444023324234301610) (lf 12215148598))) (node (node (node (lf 1006706695) (lf 963870386754863158) (lf 1006706695) (lf 1006706695)) (node (lf 1433773) (lf 1130537656821645332) (lf 1433773) (lf 1433773)) (node (lf 7449747471) (lf 129756331606096) (lf 7449747471) (lf 7449747471)) (lf 7986913385)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130534364192292972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761931) (lf 3457325)) (node (node (lf 84122774184073) (lf 6420241642551826022428) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 114358605185036) (lf 4094074909) (lf 4094074909)) (lf 1990851) (lf 3309923)) (node (node (lf 1384489) (lf 9298077846437966217268) (lf 1384489) (lf 1384489)) (node (lf 6912925767) (lf 101166076067876) (lf 6912925767) (lf 6912925767)) (lf 139104127393965) (lf 14362632278))) (node (node (node (lf 40133852209159) (lf 963886879429279828) (lf 40133852209159) (lf 40133852209159)) (node (lf 8929043885775664726162) (lf 1130531060959739942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 135256305746036) (lf 123159329734856) (lf 123159329734856)) (lf 9445872513900345131196)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 6125057697579801018376) (lf 35737953542169) (lf 35737953542169)) (lf 6510321749) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 9298077833243826683932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362592311) (lf 8560036929110215540756) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3219847)) (node (node (lf 101716168319113) (lf 8265105225299742343240) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1153035864956862502) (lf 57729796874311) (lf 57729796874311)) (lf 17248919785) (lf 918823944382414872)))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 1130481581190922252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772262603) (lf 1153055657374416952) (lf 15772262603) (lf 15772262603)) (lf 7852679221)) (node (node (lf 11476770955) (lf 94568469331996) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 140754334285892) (lf 134702591025301) (lf 134702591025301)) (lf 117112149942421) (lf 3482023)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (node (lf 833265998702641304) (lf 8707800026287440527368) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101321431) (lf 3359055)) (node (node (lf 1351843) (lf 7527082324569524437036) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 140748494503968) (lf 17248559289) (lf 17248559289)) (lf 16577781927) (lf 13087506460))) (node (node (node (lf 4630683653) (lf 864790088998453300) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 1130512367651176462) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 1153051260133146692) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 774704907278172292) (lf 112161460944936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104703966975552176150) (lf 16846225512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804116164807) (lf 3391773)) (node (node (lf 14429905047) (lf 6715389545532692463640) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 1153011673955860492) (lf 1564843) (lf 1564843)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 7084369478396991160372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 15570108448) (lf 117111747322053) (lf 117111747322053)) (lf 13429788191944845590604) (lf 12885450816))) (node (node (node (lf 2617434119) (lf 918839888039215168) (lf 2617434119) (lf 2617434119)) (node (lf 12953428137) (lf 2056224) (lf 12953428137) (lf 12953428137)) (node (lf 1504246260973486094) (lf 8707908152260916215888) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 206716105818216)) (node (node (lf 1220629) (lf 100067235512366) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 140754334629998) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3457327)) (node (node (lf 828746454143238280) (lf 6715398554930970476572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107741) (lf 129751768203276) (lf 8389107741) (lf 8389107741)) (lf 7047258181) (lf 3309929)) (node (node (lf 31338833174537) (lf 7822284278442500816950) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 114360215797796) (lf 118210990497927) (lf 118210990497927)) (lf 909415) (lf 15033172035))) (node (node (node (lf 9740205152082650513412) (lf 1135024764781297750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 1130512370469748792) (lf 31339638464533) (lf 31339638464533)) (lf 5839151123) (lf 25636552814)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953443865) (lf 6789149491433807593480) (lf 35737953443865) (lf 35737953443865)) (lf 6241820749) (lf 3440961)) (node (node (lf 120956816359564) (lf 6715425583125804515368) (lf 120956816359564) (lf 120956816359564)) (node (lf 516151) (lf 8560172037099036901396) (lf 516151) (lf 516151)) (lf 1892455) (lf 3441021)) (node (node (lf 15637881001) (lf 9298167936022699835476) (lf 15637881001) (lf 15637881001)) (node (lf 44535120437257) (lf 135251071254566) (lf 44535120437257) (lf 44535120437257)) (lf 2105581) (lf 963859940656201752)))) (node (node (node (node (lf 1335435) (lf 918841537642201128) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 1130504670935449612) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 8560226106682844512324) (lf 1679437) (lf 1679437)) (lf 7852433461)) (node (node (lf 909820592747806859) (lf 105563585773596) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857885867424759972) (lf 1130533262130511942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1098999269653364932) (lf 3178761)) (node (node (lf 118207768879251) (lf 123158993305676) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 134149546344456) (lf 499763) (lf 499763)) (lf 53332555735073) (lf 3293523)) (node (node (lf 29140078370853) (lf 7527091331768779194412) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 936849882931986464) (lf 614467) (lf 614467)) (lf 7047028777) (lf 11543273516))) (node (node (node (lf 11074084997) (lf 963869287243235380) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 1130493676355878932) (lf 11745452175) (lf 11745452175)) (node (lf 8117504253868195217548) (lf 1153035867104346182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986667575)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091751) (lf 16846340214) (lf 105015777091751) (lf 105015777091751)) (lf 135804116066455) (lf 3178789)) (node (node (lf 13745439023113) (lf 7379508360984463310872) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 7674674273965792755724) (lf 2056363) (lf 2056363)) (lf 1876163) (lf 3375457)) (node (node (lf 100616656707719) (lf 7527136372163099492404) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 16509747232) (lf 117111747289221) (lf 117111747289221)) (lf 130307900154029) (lf 13423370312))) (node (node (node (lf 13355786375) (lf 918844288233209928) (lf 13355786375) (lf 13355786375)) (node (lf 105564794618024) (lf 16845668388) (lf 105564794618024) (lf 105564794618024)) (node (lf 5436448841) (lf 129757942218856) (lf 5436448841) (lf 5436448841)) (lf 2056435)) (node (node (lf 46731190542357) (lf 116559910174766) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 140754334695542) (lf 3825655861) (lf 3825655861)) (lf 1827027) (lf 3424565)) (node (node (lf 101165338640520) (lf 7084369465202851627036) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 1153056753933271052) (lf 12685058221) (lf 12685058221)) (lf 7852564517) (lf 3482023)) (node (node (lf 57728185999397) (lf 8265042165009354391606) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 135250937036836) (lf 963880284776317062) (lf 963880284776317062)) (lf 131407344877742) (lf 16912449603))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (node (lf 93089501971846011145191444) (lf 1130533261190987832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14295916691) (lf 210014640652350)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 7305739390291907379208) (lf 106115288719541) (lf 106115288719541)) (lf 6241755165) (lf 3178821)) (node (node (lf 12751913102) (lf 7527091329569755938856) (lf 12751913102) (lf 12751913102)) (node (lf 12819292335) (lf 135249863294996) (lf 12819292335) (lf 12819292335)) (lf 7449927751) (lf 3359103)) (node (node (lf 3154485291) (lf 1130494775062216712) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 7674728341350577111096) (lf 114912455614601) (lf 114912455614601)) (lf 1908945) (lf 1134990677303123992)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841537910636588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992653) (lf 16845471756) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162573) (lf 129755526299716) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461525)) (node (node (lf 9887797121270128132100) (lf 117658213859356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 140754334302278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003002017000365523092) (lf 3358987)) (node (node (lf 100615582834823) (lf 138552693194836) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 1153049057083326472) (lf 516123) (lf 516123)) (lf 1585320401323032608) (lf 3539285)) (node (node (lf 99517413499013) (lf 8265042159511796252716) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 13153894432) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 11677491246))) (node (node (node (lf 13221601413) (lf 1135014320561684532) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 1130517865612050452) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 135253218738246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805928259766)) (node (node (lf 11745222791) (lf 105564659515436) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 1130534363923857512) (lf 105015642742935) (lf 105015642742935)) (lf 1108003719927611542) (lf 3260711)) (node (node (lf 31338296188949) (lf 9298077831044803428376) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 107761535320076) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 3514795)) (node (node (lf 8486322024707362447522) (lf 7527172400960118521908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 6789149506826970382372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484269) (lf 14228414548))) (node (node (node (lf 11208417415) (lf 954875276826345539) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 1130511269750145062) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 130857722298476) (lf 123709085556937) (lf 123709085556937)) (lf 1711436585662906428)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772715033) (lf 747672307484590088) (lf 31339772715033) (lf 31339772715033)) (lf 2056403) (lf 3408183)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 135249460641806) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3424633)) (node (node (lf 101716168335525) (lf 9298077853035035983936) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 8560118003799113007142) (lf 1646665) (lf 1646665)) (lf 1958121) (lf 819744752580083736))) (node (node (node (lf 900803497552822404) (lf 105563317338136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740197) (lf 1130517868833275972) (lf 101716973740197) (lf 101716973740197)) (lf 64327135158293) (lf 17248821441)) (node (node (lf 7822122132367603810436) (lf 112163071557696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 107761266884616) (lf 106115288719513) (lf 106115288719513)) (lf 16980386013) (lf 3342661)) (node (node (lf 122058542596238) (lf 9298059825442386935848) (lf 122058542596238) (lf 122058542596238)) (node (lf 11806208975238779568160) (lf 129752439291926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040927463) (lf 3473791)) (node (node (lf 15772000427) (lf 1130517864806744072) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 8560181064089500958776) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7852679251) (lf 878300893853155356))))))
set_option maxRecDepth 524288 in
private def p22988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19543364c8b869e322a1dec39b07790ee61cd83b89aef16346bb41c580c60712678c39b19e132a62848ca89b2310c41de4d8f8c6a22526c6c01f0a7e07026c5c47309713626089801e83db07b403e4d8780ae0f723a2c5650e8936161bb8c989ad307446b44d8389a212e2159c2b3067136061ad86809afb014c6be421f8542087a68fcd1f0b3135fe0988015018135f603e8005018135ee26e84c2991b142c6464d798e721c6e3b6871a8927328c1bf448f8926123a1d5c393075506c60c581b09ad3062c2ba8d6899af064415c8cd6896b024427144af896a12ba6bbc39d00c212dc1ed4d758b060f661ce805707b11b8e3bc86e3064535ce2c0859f0a6a18fa6b8c6010c7d35be1ce858307f20f626b6c19119ad128601a807c893b127426884a0877f0e6c1df4d6b8a0e05ba6b4c2a503611d161cd803f0e89359e11b83389acb16842d84111849a0302061c0c3022134b615a83388ecf089c060474588660ef2257c4af09c51be63b387450a5d070e0c881c28af7062c025857b1a591a6634c86f89ac7062c2bd82a903613586300863c9abf062c2be81b09abb07b4042421f8946190210bc21f042e0ce2593c4d9086913061ce83f5164d12fe25f84d7098132160318c84990f11cc25e47598c0215a42a547558736321a34dc7350d350b2e2c6805707b50b26164832d05951af60198d368d4b02ec35e87590d490f561ce83d48d4f1d54353429f80ba0f6214dc29f064e0a6a6adc4fb1ab3143c2924cd780c6335a6abc11d0a2612f24c9c0ef0a0e126a4c5c993137a0d344c5499386860cf419f89929aab00cc03e800d0165354e5cc8b6182822d826a8c18f007a0682316c4fb0a4918a631685350c51323600a80a31919353e33c85288d8f1d5c36349e18c2a185c4f046cb8dea1b2a6a6c1f70465352e2b681a8891f123c2714d49811a02ba6a3c6010c4d351630085690c4d350e1928d418a2205f269fc377058530066228c490c9a300269ec0c7020534ee07d82989a7302340604d37811a02ca321c6550d011906320853d0c8534c60738d308a5b0e6c27d84fd078114ae29684cf0a551b9e3c183230dea1b9a69ac77d0dc31d843704d33873615a41e08507092a05c2698c50702e10b0631f863d058212ea697c5110a4907f60c981fd003d34b615381b09a57319c3268c0a9a530e5402883ca9a4f097c19c4d258c92301207fc04301fd348e35d86969a433484476861311cd348630a8617123d1a663b386989a3f1aec3a547778eee1de438c4a7994f209bc5234d1d8c26291a68dc4830ede1c763b0871c964f00e41df46078a96195c30384e28ed70da41c0468b8ed61a2c39c851c8ebf1dbc328868d8d1a1d7a32ec4eb0cb90ea61c983a88ecb00a40188b268e031d943804d1982c2223268bc87505e622aa301c6570c0534561c9854f07da0ea2301c60309c5344e31186689a23103427484249a1f047405bc51302fd02d605a8005016d32261bc8c889a07340c28e4d0d8a060ebc21b4d0b8c3e186c2a54d098c6619ba683c34d0b5a1982682c51f1a070e14680c73d0e7e1bc2335c4e70a31079e284866a820f1954334866b0c02158c2a541018202001c0834087831e00dc2b5828d03ce069a042c08700060212343c04307751a1600086870d0910b6048842d016512ce25984e299ff147c67ec67519f731dc39b46a98ec21aa2248c55f07711236246849109c50996132833899f3140c21d4cf797d2192c5f74cf58086040a679c47309c533c62b6804507791bf639a86fc8d731d9c35c4cef8b0633a2676c0410526040a675c4e3065605d21ebc39d07ad33a61ce83d8990b0e746744713990a1c4a674c59107b1117e22f852499cf14043594ce586ba0e22671c0f901ce007a670c0e301e6007a1c4c5070711337e281849887bb0e741ee41c5832216440e24cd18b82334266ec4fd08be10da350c7590d411c3e3bc870e8ea31d643a846db89fa10da349c6930db5336e32a866a99b31d9c37c4cd78b22070a66ac7510eb21bea669c7370e431de43904cd188c210e2667c6af0e711a3e34787128d871db43614ccd98f21ce2665c7210ef21da2394c73f0e511c9634687249993142c663c35302e53316284843c98e7142c6394cc18a1a3302661c6f90ece1d32660c36102e532fe30a83490cbd32f663b8672997714c431f4cb98d221dca65bc673196b31dc3b44cb398f2329e1a38ca699630e0418b82ac995f02a40b94cad8326065419c4cab870631d433a4ca98caa0d7c2e3866c8d2b1a5436e82ac994f13e430a865e994b324c1c14ca38dda1abe3b686ae9943324c1c04c9f817e05f236ac76d0da932761cf83a109c5326e2358486833f11ac25540ab8156067c1124c9984be325a4b0c3430682258264bc1fb06ae0ce264ac15b09f20592649cc790dd924de17982e9126d32461ac80ed02e1323e4408181113132360b9816f06b2040a645c4f90cbd322608d817a990f15a41df46bb8eca1aea3a1c78307021bce34986f28da31a4c36846838d061d0c2974c858eae1dfa641c675190308cc63fc77f0d9f1d5c36746cd8ef21b3263ec0c7003d31ee239849a98f31db43b54c778ef21dda63ac7770ef21baa639c0ad0d670d740b946918d221aca1c4c0ef02e10e1e1c48315070d31c60ad84ed068206140b24c6f80f60562636c40f0869) (q (ReplayFast.packedGroup 6 0x132c20c84849d7b03bc6b54e9386b23a4a683c4e91c5e341a75dc5bd08693ae607784989d6f04840ab4e3b8ce6383c1748e3a9d6b18cc0cf4eb38e4631e470a4eb18a023242757c0ed1d5b0d840b84eab87023aa663a86729d2313fc7484c818ba2320433b41bf8b1e06fa753c09902d93a962758cbe9d4711ec0664ea184b20ce274fc0350101336e1aa8cda9d3b0d4418283909d37016c0de4e99813a084274bc1f7035a08ba733ce670edd3a561a2819705d609f2749c0ed02d91b462b381a4846708cc36884509c73033c71c4e918cfa336a747c35107213a363198e8b8ebe322a744c6511c1e19ca743c56703453a160d6822c9d0713ec6ff427984b60b5c13c4e818d921a440b44e7f8ad6159c3364e7d842a1b1413e4e7b83ee0842331c5ad09ea198a73cc36119b539de27a8d06885b16e421686029ceb0d841c44e6f867e39bc3768381063a0c6c108827b0d8b1b5c3624e6f8d861b547374e73863609e2738c31b04f539be108832104f539b61c08e6b8dd639a663b8e469ccf1c7424341b9837234fa732c0010dc9398e3198e6186d619ca3bac7751c29397e39484aa9cbb146438587629cb718d43284e5988d618cc24387770ce539261af8e489caf136421d4e558aca0efa38fc69f0ee51a4e349871e836f06dc1614ca18686328432f4df984b618647224d3589e219446fc865e855b18e41568d350ce5394e20684229c8b0d247224e4989fe3922728c5690779393e2fc85249c9b11dc0664e4b8d6a1c7a724c6791c61391e31986729c8b09ec36b8e438ede197a720ccc10a1a088466d4e3f81da0a6271ec473097538ee30b86509c73182414c42ab835a0aaa4eac6330c6a275271bc40d08a138d66cc843a9c67033c14d4e318b7e336a717c7730e161462716c6351c22381232ece050c261dec63c865c9c570b8c31a8e050c263842714c4f1197d389e2888c889c4b18e412d86709c4716341ea4713881a1c4a301c6030c5538862e886749c3f03540b247138cea1c4c2284e1d813205a270dc6350c260dbc3398cb51915386627886130cbd385e20684269c2b184c6454e1381f605c2708c6511c1f1a343be4e0d996a3812705c0cf0a023682704c6390ce5381e63b8e0586de380e31a86729c03096c3714dff8a1e149a6fec34509de02746fdc0dd02d132de27d85268e2b0dbc31a8cb7197d1b4636887149bf31a343b747298e521e026fbc58d07b137d62b581a29be71dc4384842696db2e7c0b08b6c9be301040d04c078ba2301a6f7c50102e537b603083d69bd70dcc17f83909bd30ddc15982429bcf158401b81a49a270fe46894c7d80b231f22aac4810aa9090602d82409bcb00f40d24dd38ada374a0f4c04103d1378e289817c8c0b18141334de1808215ac14981a69bbf00fc1dd4ddd8ada01141e04ddb804e01c26ecc5430a6618aa6ebc02100dd335e063828b0205077e0ef8cd69bab078414681a69ba701141df4dd184561b7a6c8c0431b211cf601f873c9b9f109c38484cc83d307a42b08dcd8516069a2abc2710aad372e0308cee8aaf155c0cd4c9f8ab2327a2d3c40f0b4d372612f82c69b8f16440e04dc58752330c2cc4dc38ad6069a6e0c4cf097936fe2988ce89b7b045c066408380aa052c0414dbb8ac206926dcc4d70a4919c637386709b6f00e41fd80809b6b15b40d24d6f843606923b3c0571add1d5e07683590a1605c236fc57503a606ba21fc6df055910e621c84d3087d01462be80510d761d9c0d7424184821d5a5b0cb610ec136ce1bc82c68b4b0ce410cc219040b16941024db18a3a1a2439c4daf84be0a526d6c4950781081604782049a2b106c68a4dab856a04c26b4c04f1ad136a6019807c9b4f13ec24c4da589fa10d23b0c02b0ec115562aa83aa9b47157c1de4da186a605c26cfc37502ed367613080cc9b37142c0b74d9989b214926cbc3bd077615a424d4d958a2205e26c8c4950ea9349602b83d69a27015c3a34d1188b61f32657c411012d327e20e83a896c3330c3b647798eda153c017874d19b20eaa3b6c54f0b311d8620e8d148eb314040b747578b1607023a4c59107b51d1e2c183da8e7f13b428e42c18b1e0b0239ec39b1b2107b602981ec8e6b0e6c3ac47338c8e3492398c14316c11cbe32a8d128e5b1164688416582b6059238bc50b195d066e0c4819a82cf056c0b3416982b605a20b1c15b02c50e9e1c983a6875b0e4c1d641b3831606ca1e5c395079506be0c581ae8deb0dec64f46b58dea1ad2355c6f50d551a7e39f869e8e171cfc39e46e98e7e1c2a12ec6e904b91a76374869c88e31cd423840018e6a0002384c7570e111b5e3b086d68d131db434443238eda0c8a382c76d0e091b4e3bc86d281171de404546dd8ef21b72297c7490a5d1b963a3852e899b1cc426646d38e5a133234fc73309991a2639784cc88e31c5c23843238dca0c8a12ec6d304b9022e34f808a80031a240004d938b120f526afc5011a5d352e0288d5e85970e74165429f873a0a7a3b2c18f1a9500b6016876483cf19540f3468787361a1a248c39b092108160c98204838306440e041bf832206fa20ac39f082906a60c781a8834f063c0d341a3831e068a0d2c18f034906f60c881bc87770e6c1dd43c187360f022d3c6590b4d19a632a86688ccf195433343db873a0f6a133c19504cd06860c781a08cdb) (ReplayFast.packedGroup 6 0x2b8c56f81cd15b93f3600180c09f473e8c6f34fcb8c161a0a7b0c50b06b23d827e4c601197618927e3c729094d06761ac80f703393f1619f83849a77188c69d4f3f9c260d6428587570e2e323479f8ec89f8718e4704846b021e397a7e0ccb50ce137967de8de505293efe31a8d349f7b0a542b582988a5f0de4162418d8dc6063429741b786f206da790c25f1e413eee1a68e189f730bd469a4205840a0ce27dbc5090b7a19b27dac12f1f293ece1b583849f631ab47d7cc771c430dc47104fad83ee08327d5cc9319153ea61ba817c9f4f140c21a477581ae1dd27c4c513025e05fa579c58d0c7d2bbe7c482c695cf2bbc57381d715e53e9626f84d509313e8e1478eac9f3f13cc7cf42218a1a3304110866c9f4313cc1a08f9f81ae059208fc11f03713e761ba83909f37136405080969f330d3c64a4f9789aa3b22582c3e316093e5612f82c29f2705ec02c817c9f230d5c07b80a702d93e3e03e8da9006a05b27c6c76918ee38227c5cd3902ed0a8e312829684530a8c1144ef58a0e3bd27c4c58f00b607023bac34f192a1ad43ba4f8780a634e2338c3711c8d0a06140833884530db415382290ce13e1602a817e826301540984f83800e04c20dbc12b036d325e1bd8c969f0304240bd4f298a0e3ca27bfc3431efb0dac7bdc3851ef31bac63b8e209eef13d420f86609e83033c7a04f75821e18e41574f738686197a528c64314a1380e3758c7706d6380a703c36b05ba381a7b8cea907053dbe2d48210833b067414a41b5836a3c0a116c0b90459079e2de81e69c0f0e0c70386ea9edb014c02c81509ed704841e784be97ef10845fb4d89899e395a08cc1191b113da602980809e9302b47a44f678dda0e1236ec1131c991b3636e86cd035a0b647ac4f6582b23d8e0a980550101264e23989929ebb13e41a78f5d02c93d3605f8f4c9a6b184c69a4f6181ee0c627afc05b01813d7665c8c8a9eb733547494f5985560c841164cd582fa023479a45b199aa16c27abc0e501ee007a651cca307093d562818f2c9ea70ebc21c4d3b86b234ea7a8c4810ef13d3e2088f349e9b02f400f4f4b8082069278fc503075e3c7c24b4f498a1605d27a3c095011a10da7a2c3af01ea337a7a1c22305393d06304829c9e7f039400f4f3b82e23cec0b94f3d807a36ea79dc03b01653ce60b98171007634da79bc39b073a0ffa773cee7053907fe19c8cad03fe152a79ac17b02fa01640604f33807e0f02798c0150261361e2048d8707fd3cbe190822e9e5b0ebc21a4f2b875e127213fc27f06713ca607d81749e2b141c78a4f2780f61022792c1ff0b4d3c8e64580cf0c121272790c37906713b063638ec09adf00f46b74e1386b2384a785c6f31e153c7e26e84349deb0d5c07d80ad02e93b9e19982248dd30a0411246c98dd21b226d9c25f1b653b261ac81709c83174c2ea854a985b142c61644c78aea3bd220cc4c708312d861f68b60991b00146464c178ad2305a71fc4731d71385e22c8e169c3f060c7734dd18a123b226d5c3591c7d327e1af8e4088e30d1c70f425d80963742014c029193d032e0658daa82bb0e64238408b82ba022a0c6c18d04b93bb61a58eec9c130dbc704431b869e0c6a0d1c56b0345155601785548cc70d343314e138a0e384a761c3751a8134ae69586470c963022141c3530711032614180c89b5b15a46d64db5808a36d2748c3551d21379e2868ec283d707ac6f3474980c61d223b2c0450ec93c761ba8ece9ddb13dc7764f1b8a22149a78cc4f70706328c7764f1782e63b940594f1582e205cc0468ce29e2703e40ba4e39869e13e43578c7902ca38e46454f11836a34fa787c36b0c663aa47854f0d89fa118c2914c178772142c60b4f0b85e60e1a50fca1f09c53c26288867f0a513c1e28e8cfb0ce53c16262836b0c66397c3394f0382360de41614f018686386218dc4f902cd0ac62e381e6855f0ac418d82ae8193032430246df80961b7a6d6c0431b5935d61fe8d749a3f000c67441af9a3e06ba77fceff10f6035c4494eff81ba03644394efd8a9e0ea2111c03d04453bee02286d08447159c11181a49df30fd404046d1843a1b4277bc03b015d37566ea81a70516126a77ac54d03a61662775c1cd179d371e27c834f0cc1352e0318dc6879713e4775421f8d761c046a5821f07953bce4848899013a2302778c09d11713bbe25e83dc92df0aec31f40c3854e25ba024c049026e030a397c50506b61cba0d1c28d03453bb604e81669dd732943304ee98a0e025404684e3065605ca773c4ed1c3d3b96660803b1d593b8e0c2818710e53b86093812d003d0f3623085bd0a1211cc1d783cd092e31b46854edf82b613b43444edd88e6126270bc4e91c2d16ce2dc85b30a953b6e30e86210a953b667028cfb0a393b5e1bc8513025e05ea76ac53d0a6218aa769c379023605da768c513023a05e2393c633078a129c227868f0e4d3b3e289811d02f53b361b885d119053b2e1bc812b02ed3b262de843c9d8f333c28e4ec5999e147a616c1751b2210e21e6c59b079a0ffa60bc5691b220efc18cc0a902e9085626e84d90979083e10a8319041d2c3660b8b0d07ca30ca58fc3ef07da2c7a581cc1b16060fcc6164ec386c219a26f9c4f51be6198a73cc50d1cf13ab62868eac9d830cfc73d4ebf8a1a0d8433485ef0cd93abe2868eae8833))) (q (ReplayFast.packedGroup 6 0x19ec0f350798b060f5283bc4ed09ce227482790490b7a3f5c4499077111e0d1483c867b112e0dac1748743197b38147238cbca0f714846808fe6a0f30f74626507789da413c82482b10cf6225c273889d0b7a3f5c44982e91952182412388911c421df43468651205718cc31a8cbc9def3b5c44a4cbd912a3b5c44f43dd89da139c44e878b0f1e413c82484e508aa0f7422d88990b7a0ebc815843918da13742088d0b093e32a477b43dda09e41242de83dd0a2e115427684e7113a1e2c3c7904f20923f5c449845b11320f341d7859b113e40ac2018439082200cc05782b10cf6225c332c633067a32f47f343dd88aa13b4273889d0f161e3c827904909ca116c44c85bd079a0ebc21c8c6d0cca162468583dd19522efa332c5bd2056137421c8091113e41dc1af8bbf015e0f7401d8583093e19942fd50778b7a3f5c44981e70cf6225c83ac33d0b6b0ba473645a78b6a169a30fc5c30c3e19b2733ce290c32399a839c34702c941c61b88f0684430d7c1104eb98a0e3ae2826c34120992bbe1808aeea0df0d4c7ce46dd81c61b727cbc4fb1e35387e1a38e1e9c4b0dbc7124e3b86d638ea13fc28b1f2e09fa836c36f134541961a0906499fb33f428e506b95fe0fb45895069869a197a826c34b209936360c88d8ca0cf3bb44ca50658926059a130c0e104c1418e2b483c0997332e473b4bff9cee22fa5dfc00d000602ba57bc5910a9510ce2198bbe95eb2bd41f18af697f32fe41f28bfe9dcf3b9c1dd5061a06e40e2682c3411a0940e657f90391625417e29883daa0bb1374269849aa04f409c3c0505b86d6341282cc5211a020e1a82bc015000e02ca82ac789030e1ec2829c50d0cd941461b58cfea09f13ac27688a2a09b0d3c4ce4f2986b23ca2825cd490875412627684e91135411e0c1878ea08b0fc460a50438b7e3f5a820c7bd08ba1eda81fcf5702e140f61d085470a7e18fc261503b8682059a81bd037183a0f9461c503987c62c1a81bc3eb07e2304a81ac4e909ce276a7d9c3431f65098623d8260a06713a427389129e2f1434660808d1e2d40c62af83bea05f333432f502d89da13a427389629dcf01147734f1986963c6276dc35b1db619b2815c509086936f6285843498df0c1c07a8c6e84c309846de502989d613b427489669f2b13ac27489189e6723f40c2889897ef22ac0c2888c83ff0d5c0ff4bdf97ee300a5c8cbaf172207445cc4bc9986231141f58b0a978715941dc4bbf8aca3cca576c32d064a0a72574c341067e0d0c4a6428580ae00dc040427f850a09fa573caed177e2ba40e681d915cd2efe57681db03a22b9a574cae903a62efa576caed178607240ea8ae697872f7c0e58afa95db2f245e181cf15d92fa65f48f95039a07645784f9595d6074c5e04be997a22c4c0e58be89dc73b8c44b818310fd3b9e1ab803f00863b9a02cc05900b63e524efc4eb09d2277a7ffcfff0931409e385851ea04b14f429886248547063c0ca85490a720a8a652cf0106863292155c36d0555408e27584e909ce27aa810c33f0686232a80fc3431a69407617188ee9e6300347984df38b5a0d346f9501b801e000c0824e6d86d639b280cc5470a6e18aa255c4ab197d274612d83228d8b35446f8816c84ef1b1413b49cb8ad6189a4e4c9c913a2272a4e4c615139138fe2838e3ea02f141c0b95015814e03ac0b64fcd800a3f32809c14b02f537ee1a38dfaa0033ab406f90011da537ee2798dfa9e5f06b41708f2f055539f60cb83451cf9404605c8ed29ef33de41c0416f8a1603ac0b74aef822a2bba807c7431c11383e1a182d11c52324c3b54c7f9c1e194a118cc7f04613a3e1818e8ea01b048402981569e930d747a44f138a0e0d740538f129f9f0dbc7e7500b8a26321a4e4c61313913a1e0cb8b8e9beb37d47438666a0130264660500784723b4a802c33d04f5400e3758fc482df02a40b750019dca3d327ffc03f1a6d181e2c686069ffb18cc6354f4f89b23d3a7fdc0d919350c8e0fb8345064508167568ee50205032673c8de706c219541ba8f9d19823ab417e80c90492093c1024ff986e60bf41c842b186be0ac2659c34719653fde31b865093df005400780c093a3185c4f749b393a226cc4dd49d185d20b5c4e84cab86d632aa7fac61909e203647224ff3867a3f9a793c3af1e4d0e161a08384997b32f43754ff19fca32e47144c9585ce124c23846ad821e0ab2136c7690d5a0d1c64a826d19153f9e1b58fe68dc708243714dd187360e7c7ec8dd09fdf037430b827a9fdb160c2a54feb88d612124d9c2dd13653e261bc8f889fd3180476a863e996732cc3768fe785d20e0a788c34f1fcd2bbe1318f108997132c25342ad86de0ab211aced302362bbc7814231846a0c741184f5388c23d4a7f3c6af18f232541398c8a9fcb0d1c27980dd02c91b5e29886268d631ac436b82769fc7014c0604fe1800e003c03e4dc3807a370a7efc3f709753e8e1ad8fa307213e0e7ed8f83016506d618381b49fbb0a6402082969fb7003400180b29fb3006400580ae9faf0d6c31185050cd932f61b58cbc9fab3b4c11c8f029bcb0d640768de51d2512ae26284aa9fa708040518cae86ff0d9c1bf4e338c1238ca7e8c47319bf0ebc66f41b9825606e27e7c6390ced33ce2398503075e125a571c12b024a007a0dac25f03692b7e2818cf295bb) (q (ReplayFast.packedGroup 6 0x175c544402f805e42a453f8a8f0bc606862218a88805f42a4852843d0046196432b818f03d200bc2b081a1083625ec40b85d8834300bc2b081a1019e42a421e8023031e08747d290aa843b033c32c865709aa137c24f8aa912fe120440c85d8805f07a40d0802f019e42a4852843d0046135426f821d0ad6127c111857308063d4455444039a2a330c4b5422395462b0420d8481130108760f48553034200bc854843d0cae195411185730b321de43a6847d0902336468a821c844707a42a981a1005e42a485283c3087a008c5518ac5083625ec1d484030df600dc3a881a5040e35942f18abe83d30684854843d0cae19540f48aa50ace25cc55185730ef211f4240821d8c4a2aa20f4c5e90342033c7d290a9078610f401181e90b2a0ffc4be8481156907a60d080cf1f4a42a485283c3087a008c10e81e9090225f440c83ff1306008c32c8657031e088c2b38a210bb3166c2a5421d804610744c0848115922b342ec8ac0834f08742e441a18046135426f81a71bc2125c0d0496b8ae61db20f4c0231592088c51241a18046069c6f090a9214a0f0c21e865503d22aa40d0896b143a261c2018976930f008c6f08aa90caa25cc4c38aa492d7008c854822312d62a924bfc65512ef25f4309897e92d742a485283c3087a008c32a8d6f04361584201897f12f616b44b541a183d2069c02090a9214a008c4bb8a1d043606846aa80ed016925de0f490a9214a069c4bb8aa5004637845548655130f10844c386131301079601581e492ef008c6f08aa90ace373453889730c9a2a8a4b9c5e7155907a60d381e9083610744bb8972930715840118d6f144525de02080230ac235bc01186d1144525ce20e841b004637844b98977004637841118a7721262af24bbca17144a193451049738046378485483c3087a19546e6828b0ace2b244b990b683d342a4852802303d226024b9d0b3080507a60d380232152429432a898709e2205c21e897b0786196432b84db06620cd426f818f07fe15840f4854b0b0a160416284b912ee184c4c1836f1cb1069e85490a5004628fc4b98fa5034e26040118655130e01b468e49738046106c20e8a43044628420d3d0a9214a28fc4b986570caa18948548a3f078610f401186590cae0cac32a8335031e291c14c90b7034e002c01b854b0806110c2bf8a4492e7008c19584d50caa0cd426f85670ad63ef45218a47093e106c4c089870c3225ca85dc023216542e63268a72952b1124369496f8046138426d84d509be17c454a458f8cae163c4b74a0d941a166285bc97f12fa18644b850b3806e0a2c0a68fe19fc2040a854c5f915752a565588d6f152917a62b585e8a147191c8594a0d941a074c5354dcd8082373284cc6470bd22ad27e5cfcb0ded15ee0e7857a952b108450f45e98046195c32a8de11f4a189221ec3df213242a421e8cf1214510f654a8023087a36d410d85e8887b2a54852802309c213542f88d290879429601184e109aa10dc11184348bd3008c27084d5214a36d421b85e90879429627084d50b8217dc21d4a95a16e42a484c90a5152942de84c90a914060fac54950b59dc622244828181114142a619890a900a6136c7c250b19e7a33c2854c03707be008c0404f3d8046138426a8efb1e7a10ea84cd09121522a0c8588647213242ce0368ab4a163136c1ce818f09aa1964270856d215f181c55b50ad8c96191c536806d151542a684883f107be280c0118284a13719345385091955e3fb60c785610525335e0268a7295ef102467441e1804e34520eec6590cae0e7457b402383ba07840114af38082335a54ec65715e5272e0368a0a8d2f196484d406d8cae1954036456f80ba0302146c6570caa2a743238a9b00db0a344e54023804601b2149c6590cae0e747f6421f882e050601e821b1a6d008e0118a730cae19543268ab50ad618944e582931f4901c632c84e109b613545468a7d073a181a011ca73212242a4011804d8c9a2ad2011c023092a42b2011ca6502820fac02690950ade071c3258a41156e008c038821f0d2d42b62b690ab8cae1954312414182822902566c443159942a60f18a02a14f192c631509194e62a4c26d856d031e0e6c26a865909c2181c84841e588420ea2036c1e5155d0086010806c9bb70fc46ed50a5955e0fac50148498c662122851ca0315260f9454150a195060fb45504ad78976190253dca7b0c962b5a84fd09114e542762928642a13716242eb50998c9629ca84bc5310c79425632c8657031e0e6c2b6854aa127193456450918c962ada824c3552091423e2b4902aa11b0d4c0b6508b851635420d7c575035d2e1656e81d903a62e12844c36b0c9313ac324508789ce147239fc70b0e7d0dfe16e837ea10b14441ba817aa107009c2a983aa9b870a346e1507f98822c6c1f28c26875b0eb43a9507780a601fa79ec21b1b6934a610d8f3c8afb15f46944fb39d523eca813d0271cc1413e27d8496875b1bf41d6466786aa199a824c67d0cd140ae27d8c7a997b13e428c8ccd19151ab612d86ac8c930d0c28e8f070e721d0463c86f31ee619241c143dda09e41242de84ed20fe225c1b5907707ba139c44e904f209213142728fd711260cf41748461113241ec7718cbd0efa1c94346902b0ca2182433683251d9e227c1e284a6a1030e0c6808520a0ff413c824907d86aa) (ReplayFast.packedGroup 6 0x79627c851c83c30d3c3578c791eee0c6a0efc4590f7907763578c791e463e620edc6af18f23e642408c8a835f0e6c1d084fb035e12640d8c609019e3d720d7c39b0742413a0d3c39b1745068e2308f3683430adc159409f8aa21662043c3531e2901be24c8e510935018e01883aa808b13fc824402f8b1a1cd2011c02321522a82015c34f0795008e017806f008a00ac2b6839b0046196427084db09aa063c77d8a9714ee3fb4303806280df0114015909500463bec017806f08862b1a037ca770afe161c031d0a7157900be01584551e7a00bc6ee404580c611540159095216201141fe8fed0afe27f42218a08808b008c0158db504a611542d4865909b61354037823b008901be22a802b004636d412985a9212a01bc2c385fb00e3136c26a909c80df00ac22a8f3d1bba00bc03790950b26178c53d8ac480df00ac22a90b100c60fd450140638b5211540159095004636d426d84d500ca42c4129859b080e1624022d09d0bf500be015856d008a008c26a84df1ba900ae0318455005601940438fed005e1024642406d830e4222017c02f010e3fb4015806500c610f40388a8514ce009c2a9841b0316012c1d486f70dfe1a7403781cf14ea01b456081a3157e06842bc809e8347178c56241a19466111c55f409f950a154c1c9845500ba027c55f85a10d0617f4561858d15ed027e11e869680e300bc015806308aa429421e80230cb2153404f8a5f03a6131c038874b044e1aec0d0841f143235bc0a08531145a09740f441a1810e3fb4015806500c61154852843d004610244bd409f80c600bc015843d03c233643a684c714c900be0d18ab0805700bc0158fed13fa07ac1038a7d0ac2018c22a90a5087a008c0d38d6f152e286c2a9841b03ca1bec3a88d650bbe2a62017c02b152600bc0d0809e8347018c22a8240834317a41ce865909c2136c26a818f15622ad42b38647215d027e017806308aa42940d38abc805f00bc55985e3157500be03180230b4200bc50289fb0a9a15c420d809f13e22d843b086f70df61d442d7844713e606844fb82391a9506864fd83930316074434189f90c16272a04fc06308aa42940a0844713e500be541802f0ad62abc26f84d5092e018c20d83930ae215342d08455214a10f432a8ab5013e0e9c42e8fcb13d5027e2408a41217642e2017caaf006e008c0d2821b0056063c01780370046069410384db073a063c26a865909c2181c2a68063083635943a986fd0ec242645134063810e018c848408780562a4a038c1d3009606ba031c0631542179455940639542018c0d080870ae2027c50181a319b206c404f854d005610f40c78a7303b616643a586bb03be2a2c2b581dd00e215ec52f41df887a009c77e8ab50ad625ba0d8caa100c642e20d1c5710a9a10f43a6859903b629ca031c1a1010e027c2a6843d0046068c3a6874b19b21aec0368063036227ec50581e50aaa27c40ef89f4836301b466c809f0a9a10f401181b104ba297c53481e50aaa285451c81df8436422a0d8c09f0b96336410e85710b42153421e821f0316074c02581b10542077a10fca5f1452079402e8d39142908762a6843d066e0cc411382430dbe297c0f28027142a087c77e41df99b2027c2a6843d214601b454e8a8d15a60e4c841860d0df1068e04f843d21462adc2c78a65098e280a0d0c087013e1534015843d14fa27f40d081a319b21d342638a610b1e0a320d1c43d0046079450d821b1b86354454d828b0aaa28f20d0c0270ae2153421e8a6f03b61db43a6874f19b21a6c0f28efd1436105c0a08a2f008e292c0a18dda810f00ac5498023010d018e01184db09be16446b6806303be0aec777409f8be22ac2043c3f7050900be8568070805742a48528223005628740a08a3108962a9c2f18aac805742a4852802f0342088c13f8aa3010e2aa40d3802b154a15cc1ca843d0046027c6f8828b2135027e2a781e50dfa108455484d50caa137c51f849f0902268442e89eb0b56182c372402b840e0684854822304fe2a8c2a7843d154a00ac55385a10436100a015c223215200ac10d8a1c8057088c8548aa5040e068413f8aa30a9e00bc1e1843d00461964015842103ca1bec11d86a114c6074c4ff821d013e28c2043c54f087a008c32c856b034e35bc5528a1d0842079437d87510346081c6b28aa70476298c0e981d1010d068e2b58023034a068c01b8a7103b627fa043c9ff010e29c213fd0a9044625cc2b08223034242a421e80230cb2195c0c78aa504fe2a9c2bb85a1088a152c2c085851556298c2be8d29143915f60c58553072a079437b87010d0618c42be4445844642a4552827f154e16840d085530ac210f4011800b1b76081c6b78403943a10842d881e484ff088c85485dd1559088e11185df0446178c2018223005e42a485283c30046196411d8ac5088a09fc0a08a1503a608744f8427f80460cdc1988a29141e074410d8a2b1aa209fc05a44038446178c5628659044608ec0d084450ec233643a68402847708ec2c585d6880706842a7857321520f0c21e8023146a08745064241a14a069a111c4431565027e044809e83db17d456541a1a15229fc0d081ed0bbe2a120d3c6590caa159c0d3421d806e014c1ff808083db42a453f802f0046136c1988443088a2a24516824114be07440e98a6d13f600dc80981ec83d3)))) (q (q (ReplayFast.packedGroup 6 0x6610387b706ea0d4c0b1801908c23cec26781a2834b0f7c5c741118c663192009c78f0f32374437c87bc8017095429f80130016070c0e0400b9e3a14fc2a3800b0c7a07b2005cf1d0dfe14fc2a3864504aa002c3c987a900c70b8460540519c0a007667d866a80173c7437f853f0a8e19141ba800b0a6e09540d28111003a004c00c830504ce08f406080512032319c11183551acd0146182847d073a004c1cd8019040e2f5c5f78c3f184a08fc2ac814d00c62c6437b81cb00a108fe29b85470736155211ec027073a31945af844b187d07b617f811b0591070e29f8013200e070a0f0c6a10f1d077e0a584be82c70e6c0ef81631fb20e7c21b84cf00320dd40d1c24d1e69058e0b182b30fa2077c83e839f07360e846de8eb90b52068c3ec87c30cba1ea20d1c3530bde37aa0b1c28503be058c3c482b30fa20e7c1cd9047034636f20b1c28503be0acc3e8839f073607b421b84391a1a139428585090b52100c28e87390d5e31e40f0881302c61fe20f6c285073a004c1cd83ff080216746d441e18cc2371c1a687fa83bf0acc3e881df2082077c29f853703c2167c0f081f1073607b411e8c19073a30d40ef8b0f07ca1eda11ec5eb03c3077c2a28537003a004c0058019047a172412a824d0af21b4405980811b1a2f3c0f08815087a15ca11ec1ed03be0e741cd8c351832313c1f187b683db009c2d481ed047a19ec2fd423d83da077c009800b0bbe095404081e083db077c29f853704aa167a0efc1df073a0e6c1ff85f51899068611f81a083bf0acc0ef87d082230acc3e885450a6e0e741cd8655040e044437e85c90e6a0ffc0f682b30fa2044437e823c8e6b151432a85370b92410440e885b10ae16b455246fd85661f44088820709aa0e6c1cf84350346195442d84eb0b5220741a686610ed231dc710824d1049068e2f581a2822304442fc8027073a28d454f844b159d177e42b881d0b5a216a088c0130032044211ec00b003202cc011839b03be2f3c53f823d1439176e65a8e768baf13c423580d91ccd15de3198e3a8ae72ccc0e68b48804f009c1d3c2b30fa1071e16e8e2c804f172c01383a7038e1ef43d884e906d60fde1d48674874f009c0ef41c78a8a14fc0e3423b87360e840778576838f09342eb4027804e118414240278bc60e9c2ed839b0872105c2a28537073a306c6298c370aa6177c62886fd0ae6009c6e281c7047635bc7758be6804f009c0188b11179e078c6b743a7873e0e6c22a83a70bb63e9c6de87d90b961e3c3e181a71c2a060c38087690f1231dc78e8d090f95088e1fb82228e0306143d846ff8c6a212237ec39d0736306c61b83e318a11bee58f8b028df33b1477646df89da139c40546a1834e1f620f0c39d0736078458683e307d62bf20f0c39d073630440f08c328d3b34041c14697813a2ca2341c4590a3d19662de8e788c6338bc65f460d85ee0e42303c4ed09d2201a2bcc579198117f61bc811b1b9117a61ce8513023a3b5c81e45e589e6176630b8c9a8b630d7c718459982ca1abc37681ea874f14241d3459381ea15aa2c8cfe51c96121a2b6c56d17f22bea2c7c5050b1719ec2c4c5bf19b5161e65f85859f5e1da22bfc63517c115f633d872e8af70d8431345798016006483e867b193e02ca0bac36102e915de283849e85330d4414c456d95ea0fac1f88bf48ad70e6c1d086230a0a127a2b3c6131941158617081ad17c1155624e86270a9f0e6c1d085050931153632a850d1939131e2678c8887ef184c1fb429984be0bdc14c44819c0a2132161c25f05ee0dcc161444588b2341a21ec80310ae027440e440390da069c40543f78c2a20d21efcae503962e521e5cc791c510eae33983a999f614621d3c39f07363aea159c28508ca0acc15dc5f50a550ade1788e6c85670a141ce839b08ca0ffa142c2070f6d097628784ba84830dd46f1421f8a2214042934207840e0e6c120825d050a07c410f42858482081c0f885f918ba09741f1839b050a2d6c2f2844b18410a361bd8ece850b004c12080190496030211ec20b047909fe267817084bb0e741cd8c130482081c0f88c3907da30c42fc8c408483002c00983df0102081a11ec421103d087e10f8c1507c6311210fc3e707c2307210ecd790909081e1cd839d043a081c81b85f320fd0876103821d0be6087a111c86d0c2e20fa10fc39d073640e210ec39d073641fa103c39d0736081c57f8b0707c22c2a103c39d0736081c1f483ef1825081e1ce839b182a0f94618416381ae0e7c1cd8f9f02c60d2c04c8cd1104507a63198bb6834f0e6c5cf81a7043a0f8c0f48207175d08761ce8ba4840f17d42fb8bac83d3069c10385f503d1081e1ce839b040e2e6c1f38ba0840f0f841f68ba683d30e741cd8ba307c22ea20f0c3f11609077665c8eec834f07740d387c283bb151c32d81a70a6e18940d7c6131769069e0d781a70fa1076e1bd817a834f078427c851f034e076c3db839b0e721abc63c831b1b8e02642d484610871069e0d381dd0e721abc63c831b0842371a0eec1e109f2147a0edc1e109f2147c0d3839b0e72076c0ee8860834f07841cd8b9d0bf2069a0f0c7b708aa0e741cd83ff03d207820f5c36b070507a60d787c30a8e196c29b86250c2617d463441e18fa211541cd81e50e721abc63c81dd03c20c6c6458dc7013216a421c861310c1) (q (ReplayFast.packedGroup 6 0x1faa37bc6f70e6a20ca0bac50d02e91b46368882b10820b9c3ef474f88c23cb23a6c63510951a8635086998c2a1a623a5c7d50c2a1e8239ec7dd01ba1f6a398c73115f204fc56d47318e6204f45b4473581aa2022383c4fd1c691c065c28add1726072c5c546ff8a8200442328ce88dfb38a464981c08def035c06c87fc83cf002400b8e4903ce02ca36fc4ff1e1a118c2de8e568da31b4416a82d10fc51b463ee82db10591aee32a8361195916662cc83868d7313ac28e46b78fce218c787884e8d4320f430b886a8d33184c41946458c6a23e2058c00d000602c2312c4fb075e337426e84988b4f0dec6a042038406169a303c45920b517ee1bd85508bd7155c3b545e98c2e39622efce29199a19aa2e4c5851c5116ce7d787368b230d4c2808def0b2205c22d1c17d1f260cda2cccd010a39164e1b5818105e6391c63a80188883110422186890ef619ba2c8d0850a8e3b0a18cc3610a1a03e418c457b89ce1a2c71445799af2121a2b9c3410b3115ae0cb8bd48ab3174467f45579f5e1baa2aac36b03020cf427c8c948aa314446a0800b02f5153e1ad86688a9b0dac783454b89e603742c8402987de00a203ac07900ea007a2a3c08d0076002a2a2c17d064a05ca29fc4ff0a220d840b88def1dca35040bd808d0015011e02e83d68043011c010453788d612a2270c50f1b15137e01f8433078215a433644818b46024420a400b801631f2043c00b010d10f6005903e83ff002c0ff443580163b6a210c00b1ead100e0058ae28233002c08c43df801640021e6c00b1e7d0e9e0058f4c866f002c78a433580163902195c00b1dc10b160058ce08583002c2d9427380160f32138c00b19c507f600581fc8337002c68541078016041a061c00b0a95007e005801e813f33a429d841480ff13ac783851d062a40ba038c46b009b13c4733402d80720eea012c025058a01c4016865709b6137c160909e805b3214012c2c50b2a01c455d8023084200b40fa804d07be299453980251406008c19b84e10656136c26a833509be0fc452b8ab5150615a46c885ed0e7a0a545208ab1044a287c137820b12d10096011859503ea280c01183350656182414b842107d6295c549802504e2155c06186b71aee1aec6b48a48809b0b142ca8071004600b40fa8421157601fc2f785f914e62ac427084d5009a36445508a83086a100a03fc2c50b2a01c4011802d03ea1084139402d858a2aec01184e109b6135426f85ef0bf210f412885370a7e12042a28ceb087600b47798a12805b13542708abb0bf217bc21e824b04a214fc03882c50a6e014c24085450876137c26d8ceb14ca15d412a84210caa0cd42a8809f0e9a1ae4292854700fe0e9c24c8a4f005a3ccc0cd8f0313d227644d589d71c1e27922a3c077216a293a2a2c32b09aa00cc0b88d4889030e84240453f89b60cc40be453784a217e42f784db066242840be84db00720cc429b83a102f514de270832b09aa05c482583a6887b2aec03882c50bf2108421e88ac8843008c29b842114a914de01181d703a2294a240c4db066205ea21ed0a1087a364466b443d80723d8c042427386560cd414a8971087a09ca225c4db09be2a7456b443d8cae135432a84df0c4e18a42b484988843075c0e68a5c858b2aec2fa8aae84e329cc1388ab481870cd419882c514e6299455b81c90185100e20d897a84e7008c2018a5514b209cc51b440394f209c413a8a3a805300a434c8dd680e32aec2fc8abb071e01c21efca0307e62a821d3c4d509be365a1d0c03500aa051c03f439f9946059a1cec473092d08f632a8338847708ec11e8b4708362cfa11ec41f0842305211dcc47169e107460f41c3867a0e720d3c33d20f506260c4855900623992005c3a7047a0e7c11d81a7068213b40e1851d0e6e1d0463b86f3001612040f08e611fce0de408d82cf0c5e372441f400b847a08ec276839f0016147439c86af18e2033c2a7439d88b641ea1c2c51d0e6e0dfe63b8e628477002c11d839f047a070c84488130caa141464e8513101e19942c987fe847708ec00542b386820dfa111c37902360bec6e4400b80160acc3e886df073e070c2f4851d0e6e31dc11e82231cc6203a111c7d10dbe08f41b5839f004f14743a086f30709002e0e182b30bd2002c1cf839d174a070c15987d10bd23abc1118839047a0cf41cf80271766110c83d422383860acc3e88eaf073e08f411186651069088e1cf802709ce11ac5d98a4d089236c2005c00b073e070c29f85370a8e18f43408625177a2eec37f822304be0bec6d5439f847a0e7c1b581c30bd21f2c11d87c30c66391c71d877b0f4a31e47578f010fb10e7e00582b30fa21c043c7439b8e3a1c1a11dce1304750a1631982668477070c29b8547071215ec11d426788d6139c28c873718ee1c84339866f094e0c7c54a423f8c2613c472c41c3874e002c0e187b0840f3c2c3a041c3847e081c3c790890fb215340e185130f95070e84487d906d618cc3328f070f4a139c0e187c2847f002c82a423d80161ec2103c00b0e021ec43c481ed85e60786276851d1a0200620e1c0fb0ad5070619e82e70705058e1b885d119f900661a081ea8017094c005401387523812005c01905661f440e0907d0c0e002c0e1816308aa004a0e0c01900160acc3e881c10387411c3c441c1803207820d1c34b1f3d) (ReplayFast.packedGroup 6 0x73e0e78af903962f1a0e7c1c9039e2baa0eacbc103aa2f7207ec01f01fa040c0509016801300242a34075801201d2270c0090bf510f60048550886b00242d1442180121642017c009005d002e004800a810f0024043429380120a4a201c00908790f7e0048434879b002421043a78012100a08cc00902310e3600483de871700241e6438780120e9a19bc009066d0cd600483348657002419542c580120b12160c009058109ce004827284e30024138419b8012066a083c009020d030e00480c2803f002400f404f809e358a1bfc0f506c71bdc26e8cde8637133c0bd42a388ca14aa144c3711905095e2808d58847b14447cb85f30c59087e2238b2083cf02e476641a596061bec62883f1162106560cb8bda83230bc42b3418f8a0234bc2fc821e82cf143c03e8d5881073c041bf876880fb17e4293401b85ae38b200bc4fb0a2200467278f968013059c00b825504a61e443ca801b00121e840cb87a10a7215240c786270e960bac5e540098036005c12a879102ce06440048011031e0d440ca85f5010601f45734195802e0d447ce801b802e094c3ca82550f2209343ce819107160e341c7801b032e1e8417b87a7035a29ac656401b8d4232b200bc167032a1e74123824b0f22006c3ca87ad0faa06440048011031e005c17883870dda1abc63c8f011cee1efc3dc81a51c261e2c057831b1b8e082c2d48b8f1ea617d43c741a58a7215240c787a10c4e1d2c0cb8b8c80371f543d6801b03ce1f34275836b0349079e3d682f10faa0d0c1b58e6d034a1f1c27884e10f7d06560b387d5032a006c0f387ad06d20d0c11e878505e617aa11ec7d504ae08f427284eb09ea1f343c987b884af0d64151423d8faa1e843a5822785d232820f3c167032a006c3d68369044e1f543c8825718e61ee427a81a58faa0bc4650874b0c26384c3df41958f5a059c7bf87d482cf059c125825504a21e543d6879d03261e9c1bc86bb06f21eb43ce83690022005c79a80c10ba2144476987cd09e60f7467e4193867e0b742f5416782ce1e44004818f002e064c3d6819506be0d6c1b08795015e1e843c582e5032e2e1c5958185013a1f3436f87b8832b195465681930f5a059c3c8837b06f21e743d381ad0f4e15040c8854905e218fc2bf419382ce1e440c88009002e093412983550cf641f4144879d0f2a02bc1c887b90f160dcc04e87a7035a0b845984167832606540b38355071608f20b3c1e70f160b3c3d6834102ce19e427f8e6d1bfe1f1a0b3c7ad03ce1e2c3c88191001200440c787cd02ce061403e87010bea06920f3c0170512330475683611d7e079c147831302cf1f343d685390a92059c0c287990f15059e16787cd0f4a1e2c1ee8341070e1bb437886af0e16059c04c83630f2a3bb43dc85bd0a3e421c68887bf1ea61eca3d2c5390a921e667578e750c563afa3c7c0810e010afe3198c7f1c8d0af615f82bd067109fe13f817a8f13098c751477980060f5a3b0c4eb0c2a1d7c65f474f86c2414a3a6c2ff0c811b361b686cc8def140c3a746df8cf21b7a2f2c0dd0bc91ab616a86ac8a7f1aec29f46d183023e821cec4fb07391ade0a48af28c3f142430f44818aba351a217c42f090116de2db8f248d43008c52d469d85ae3842114c22b04511a661b68f2e8c7b3cc47c1462597863b9a21ec3590879167e1b88c808b1303bc7a4452f8d3a147200dc7ad0f16006c0c287cc89e71d843d642a3860e0a8a25ec2d104b640121b1c193031e0d7c2df8224851319ec83e83550a1a162479d41e78cf2079a143c4ff1a5d020e18282a2803712f4041878b050e1f5400d8799031e167c14482f305ba1f7a144c19106f23ed200dc4f3050e12f4041837d0a72002400d85490c4e03f41b1828920561b4435086f7148e0de465644f3897a020c1be84f30a5e3b5c368452f8faa0a1c25e878b0f321ada279c7d5050e12f4041878b051218f435b836506ce0604297812f0fbd0a2629c80090036152431380fd20561a843c742878d320b3c25e80830f1614e4004801b0a921e94279878b010612f434c87a50f120b3c1b5801909261bb463c874d0c4a0a1c144902b0ef11d36317874d10d604bc80547a583021e2676b87888d3312f43c586990f3306043c247358c121cd234cc2cf0f160dac754801889e7189c07e902b0d321bdc43584f30ae51e4e2318d2e8dff0c9476744bd8106143c2a085491c4e047431f84bf097a134437f8d2e8d6f0d5c35b46998d321bdc7ae478f8dee2daa35bc195031e0a5c0d882948c7b13e40ca818f06ae0a5c3048ca08b3f0dac1a084f90b3d18961b58341032a063c27c87511e8215ca2cfc7511c6615ca297c51102f5020e3c5878f0a92150431e8191032a020c167852e854706540c782a28107020c43785931c4e1fd2041c36b0a92150431e834106fa14e40c88009032a063c27c87930f3232943a8857320ca219c3048615019e026441b829b053a0bec17c832506ae206c16688211e321adc31280830b3e1c023ccc1811c4e1fba3c9c3411cd91e3e3c782dd0f4d1e3e1b5878f1c8e3814423478f86d61e2c1a087428f1318d43ef47798faa38543df476d88ca34ba270c5410a92356c76b863f0dfe1382151c29501ea0a8a3b0c785030e1f323a9c25b1fe91d467d5838289270d042498fa08e7b31e47524735819e40aa37bc6f70e7a))) (q (ReplayFast.packedGroup 6 0x3de28983750482137c0bd87c1024e0e543d18393019e03dc34483870e323ebc3cf43938a260dd47c984df0f820e543d1838b0f7613ac212406d80da061c3d7406d889a0e4c036885287271f241c981871c2620bc76b839f10850e4e84487ae840f014c3e4878d040e14dc3eb421d8c120a62103c7d70d5613043c686fb019e1ebc2118393040e08743e0845b04e61ed2103c393040e0e6c29087410de63fcc3d14393830e1e1a103c2070a32139c3e04207819e1ce438d83930fda061c103439387260e6427384848ddf010c6c88e550e9d108e1b580cf07260e641cb86ef0e0213a428c87370e721b4c38284230b521d3c6d68a808e031fa40c3821d0a42217c3a0839b0de6070441846ef86d6033c22c87e9030e087442f839b10620b9c0e086eb0dde31dc3548e61028a18bc084900a8df73ab43c6421d87260e64273821d210d1aae260878d00a61f24767832506f60e2437d86ab0f3d1bee75687d68d570e4c1cc80cf0f82139c37d8e208d170d0c2f5468987260e6427884848acb10cc3a745378a2609041ba8cc11d5a11ee004817a87371434239862301f6126a09bccd5199101f623d812701ca3672029c78d00fa1f3c02981370a6e1eec22c8ead019e03bc3e09009073514de3eb87150a6e13043dd842588b20e4c1cb85191a0e1ce43cb870506ba3a9c21245378fae03bc07687150f821f2c3d1413780a604dc3eb853709d61b7a29bc07d10e201f43ab883b072a21a4141853689133db40bb442986f60e1c0bb439589e21f2a09bc05308520a0c2858c911d5a033c1ca86df0f6e139c1b78371026d0e5603e8393072a21a441d86170dbe16443ce8488885301f429b805302661ef43c884e70dbd04de422838d104d014e029807d0fe61b7c27487e909d61fdc25187b920fa1f92029c56500a604dc3448800826f014c25187e680a710a409b80530f7a1eba28bc4eb02771a2c65f40538212367c02980870f81014e02e8053072a145c09d8ba48a2f0e545834495892a2e7a214c5650e020e541cc84a90e4a1cec35581870a2e1ebc83e87bb1982026477283610a1a0e541cc84a90e461c141c9839709d210a42d4866d1a662a043d845178e12145c28c470989d61f5a28bc5170dbd1aae09b85650e020e541cc84a90e4a1cec28e84eb0e121f5c3e08361072a0e6425487250e76147427487210eb61cac355871110a2384c4178fb70c12168e31985a28e233ab40678145059e19ec83747098aca0e541cc84a90e4a1cec782851c8e03128c34487e710011a2636f84e909d6201483e88108aff09c46b5456587320e542b2877d0e4a15fa2b2c63300fa19cc1b5837110aa093441445378f7a215226fc35306ea10d2266c3610a1a137c0ba80431b5a0f042b2874e826f04dc260c07d0f9d04de1c984cd1502133423e84a3072a04dc54884c1140214dc5264137899a139c1ca86890a6e14741c98399072a1cdc39c87210e3612a409b84848a6f139c1c98399072a04ec09e87a70a6d1bee3d2877a8d132a441fa8a00899b139c34444c180ae417c260431b86ea0c6c6d0444da10e1ce438d84cc855f06b4157439b87260e641cb839a80fb01f43c68421089908ce0fb82328dbf1a2418f87b68b470bb4328407d889a01f40ad908502121ec427c84e51d8602e4288871f07320e5c697867d08aa1c9c42c407d80fa1f221cdc4ef084a0e6c24244cd87260e6437d444d8dbe1eba03ec50f089a140403e8524889b1b7c3d7850f0fbe1c0438f839307320e541cb87bb0f6a1e3422b87c702b61f5c2d184cd0e221c2422684230ba216b43cf82450f2d19f627f867d0a4d1c0627285270dbe1c0433e880109ee2142380c701102213dc43247df8a1e1f8a36fc6df09fa1fac28787de8fd70dac3db87c88f630e641ca87b08dbf1b7c3dd47e78f7a20323f1c4fd0fbf118c292473598f21abc7cc873519151f761ea83d70a62000c1de47db877a0e723ecc5110f8d1f5625d858d053d1b7e28886df002313ec00847d186ba339c0508171014e13823e3c4ff0f8d1b7e3e886790dbd1f4620b871f07260e546138c410f9b0eec1dc80031b7d1f2e1c983991c52186468d47c78cf2149a36fc7c10dbe1f5a3e1c53308291efe3208bb68f731ef43f847798ef20eea249c18109251c7e232871f0f710ece1d98edc8f7b0dac3db47b9850e1f5a2a5c6170a951ede1cc83950f6718cc7e38e468f430bcc73583828e3f144438f862d0f811c7e6af878d09f2056c3d08399072e1c7c78047ad8dbe1f023d0c4650f5e1e643eb85110f5a18b43d087c08f63168c39184a88f5b1ebc210878c8f53182433085a91e3d1e9e39187a58e3612123d0c4f907260e6470a86131a3514a628885010a511e7639087188f3319f427f8f1a8f2b0bcc00c47918fca214c73a88008f1f028c0548057003d1e2e28085248f0b16a47aa445f89fa117a3a5c41105891c5627a87ba8e0313e427a88048dbf0e4c1cc861309e2346c780468987320e541cb86890dbd1bee30984f109051b7e391857e8917144c71e44898912131424546bb870e05fa350cfd70c463d0a0dbc25f05f206740db801e8bf70db474245a3872e0e643444591898a15fe31984a68aa31dcc38590868a930b7417182d71269151e28883a702f5150619f8380873f13ac38a4209863a08241cf453986c23c5a279c33f20b5) (q (ReplayFast.packedGroup 6 0x28c1d3842884b30bb43b04217977217e45d541e78f52197a0cac1950fb2079a0cac1e70caa0344490819504b209f448181850732227c46c8eaf1d5a3304110837b071a037c302821684fb094c0ca4259832a24840f380d1110e060c0c3889f03ba240a0cac92103ce034416c81951206061444f8eaf11d20ba40f380d1032a240c0c2889f1d5a033c75788e9118e0cfc1b583810dd61bb463b86d51cc218bc12c827b8c123afa12cc33f04fa12f413d819711ee0964459811b06f20c04163419583ce19ec0ca42c984720b22177c25f1fa906560f3837506aa231c1c88deb1d3a0c243a688f711d222cc6fa863503290b660f3892101a2221c0c389030306227c463867b03ce330404c8ead019e0dd41b080c91bce39e41c88fa3116618242d482cf1cfa23a20f3c2d90b16240c1b589230aba2484288834303ce09442fc88b305e20e043768c791e0218b448d42d98b16240c1b589230aba24840f3825111660bbc4438e271f2e23dc48d82d90c210bbe0f3824711b20944459858b12060dac491834305de3de22aec58b1206079c49185650ab9162e12981e79246079c481858b12420dac30588871c4e005c47b891b05ba184627885668c1703440c0818f113d162e48188c701a2061c2758185110e227c1b5858b11d2089e30a822683cf248c463834d049a23640fb81e70842080c44f89150b5a027410886c70ee2371a0f3c8c7049a23640fb860b071e178c30881e704aa22cc12688d911ee190431a82e1035a06f45f0468984be08d2308c2551166093446c888705ea301a305c92104aa093449183750c163a74474839f11ee0bfc6f583270469182e49189211166231c1a680d1110e060c17a889f06a641bc30588e90d8a065c5ec460b9c260bdc48d8fbf11ed06f674d81bd00be367a303c5d100d917f61bd85a702f6044c1c345c98a0237bc0b8803b0a8f0de42a3808d1a8116ae75680091981162e3ab844512291626739867283cf079c769456581a2061c4438185113e339448d85650b9223a22b2cc73122a0dc47c88c911d26133c050811902f2156e05c84e18ba21164389439981a2061c4438185113e39d448d84e718e62454158ce2108b20ea20eec50d0b1506367068e1882770bcc24940d1827624843ec892302762484068889f0842240c1a1850103ba221c0c688c706ba339c0b880a70142138421e88d906f223dc104c2db0aa106360ee888702762484068889f0842240c28884c111b20dec2d386f5017a06320eec13b1242034444f842112060824491418d82762484068889f0a02100c474842112060dac49181c10dfa1bb448d8c790afe39dc48a80a90a8e0632068c92303ba240c06888c70276248434488f71c4e221c2ae80d1118e15544748357069e38842e8877b19560b3c16d8e3904be23da068c13b1242034444382099c4e063634488f681a3014c27c836b069e056c3e285550d121e5417986eb0ea200ac2b98cab0c22182c2d5820901a2173c0c641dd84a6248c463813b1242077448a820389fa118c78441e585e6416209dc1e502760ac448182030732139c274891b122a162477a888711d2091c179833d11b215462e88caa873304ec0f2820305620e62101c1e502760ac448188c7067e0d841b584c111b2154427384e91236245418c83890c3e16f47db88871fae186c17988e9066a0e0c83d82030dd6115422d819b18ee24347308e051eaa18bc47b841104960e9c0dd831386260b222a8c1e502760ac448188c7098223641b5833f0aa2181c48a455183ca04ec15889030aa23ab406f8cc11dca10a405181188aa3221c179852e89830dac19f8f7a856314341ba867b0192162c6d08de71f4622cc6f088c71d0e23a209dc92309d6079409d88c705620e66481855d0df61a5a158c4c102770d3427581e50562246c709813b11d10ac62a88e1883cb079415883dd113e19ec481851d06d60d0439b874118ee1bcc7028e6107061e547f988f70c5e0b3c44385fd11d10796491889f0562145434081e50e6e1ce463b86af18f238147cc8c8b194e23dc067860907310ac62b2855d0dbe248c2b282b1122a11641b886df124615942d88505123616fc158891507ba227c28f87390d5e3f94474855b1a0a240a37dc4590ba2414236fc6df04a61592377cec71dd915962b2890306d6231c44f834b07ba340a355c7410de63fca2b2c5650d5641f44914565918e159444f46ab8d56236412686dfa112240a355c89f1c421cfc3c0469798e62452344c3431c0d159648a80b50d2d157612388d88ab73a447eb89211236421c39c86af1dda130612988c687330a6447443978ad20ee2029c4c100a613b42ad8399072e056c6d8455b80a613040c287af06ea156c2ae8ecf0f9115762ad84c107320e5c0298edf0ef638140c187e11dae1fc22adc053098213b436f448983021e5223dc3750a2611ec120433782de028c2268119091105ae0b580f901ee002419b805d091505fe289832b02fd11de26b847701e60e1c0be45458862133225ac3610dde305c2b28174889b028c054801e884b15742ad874e88471bfc1c443958a0e04b419582710765081e04681511eda00cc00f40f78a2611cc283817902fa15141958331096901b60fb828880a7014c3c684c1040e1f2403687871e3a1ebc767832507121eb2036c7c901ee01b21c9c50718f5) (ReplayFast.packedGroup 6 0x1262094c05500ae38f200ac1290f11001e00a800713de05fa04bc097039e0752061c03920c502ae6e584b8814b354c5704097839e2bc2017c349068e257a005c247005e002c04b83dd02c62342017c247012e2ee401783d304c2002c28a8681195218742849043012e0474061862f097e085405580a487a700bc38885150d02025c821800b07ba3b5c1b5851d0e721d0435786f30f4a33f42e888910da221e2198c5811ae1098604b825100160f7413082f103c21172130c8af0df6229a061c3dd0a9902ae08e8787042a17042308f6b0876126c05540a5995218842e080c307a602ac7e680c1077e029466240ab84c20d5c6878331065e02aa061c5c1018633a42db80030bc21ea224dc0a5018111761ee86b2882723c422e88f2881f0ee42b4862487bf11cc25c8061190d069e28483de805f002c04b802f07ba103c47088970362240423981a70e721abc63c90731c3e033c43f8ca7120e141424d85050825069e34188ff034e09cc48341b183623f92207c097081e1aac00583dd012e14722a8c40d08b2113a207c00b081e0f740178097211223b413988e50df61ec2207c097081e1aac04b9087067a0ba4123855111ad1e9e174874b86d614ba359c8910df6226a207c8e7012e421c39b8c771c421ec20d8c6af0e72421a0d3ccf303623f42017c00b012e0f7401788fd11c2225c22d851f0e721abc63c8fe512023a943a58906805f069c0058097005e116c359402f8f6a0acc22a83dd012e1bb4357903b18e2387c04c80cf08b2116c48488810f4e170421c8cf9023a122c805905d081e00ba3dac45b11310ace22d88e2834f025c0d382b28f5f3b5c43e42b3812e002c3d785210e821bcc1598ed711bd1ec612388cc8f5f0f74449833d05d214bc1b38ef68e9716fc282835f0b6219b43a58413823a091c209474b8bf21d2a3d6c11d0a261f546ab474b9dae1d2a3d4c3bf18d91e9e44c890b1fca238a3d2c901113a0acc47a47a38072010c0a843318662029400f479f9dfe227444280d511cd1e7622c89188a930bcc80e430d861a15245cc474b8a920c345cb45498f3a15243a5479d8a920bcc17489328e9724e417689ae8dcb27844de86131371002e372835d0712002a372c79d012e31cc819851d0e821bcc2a686e50c6a3b5c7f988de8dcb1e74639874b0caa01f481980970a9a18bc1ae8ed90f3e3e241bc812f1b0a3c843728fcd00b607f23cfc8f311ea007412388ce8f3b025c1ae8c730e961e741cd88e10442182447f84e9071221fc176851d1db21cec477868d025e1944317900a8f3b31cc12386e88f2f1164489479188b2220a3c6c901120e38a447047538ea638fa3c3c4d11b810e4e76e8d4507251d4e72889928e9714543408711812e2ee2374c90111fe0074468433386661ba2372c25f05991b362a6907111a10cc6198801e8d7713ac273891e8d6723f47f988e28b8f0dac0e042258b8e32a467682248503008c14046998cea174470289a28cd70dac301c37120d915be1bd86ba8827195428984732016122c30d84e30b1a18fc0cd8f89082615ba29dc09f09c50cc60fe8cae822f048408b40fd81421c4207bc1210976015c0a8400b9dae144c639835d08e6141c7098d311e2603dc21a8ee902e203f4005833100ba138c26184150a8614ec31f41278a260dec0be817b024e0e1a2e2c6350d31156e1cf8894822f045c00f429d85c638b2028c05111f5086e08b80df02a501d600f80751d6d05b622c866a803b116400e8e20825b23fc48384590bbd025e123825304361b34639829d030e21e444184e90ab63b5c43e835d0a2605f40bc80f7065e049c0968885012e007c77280a71f22222c0b6887b0c32033c12d82d11c89156e1b48c730ab6220a0b5c16b02e10a7643f85c50172234476b88ef06da31cc14e45c59dae23bc289817d02f203dc1978901012e0cac7728f91120e10bc47040978142025c26986b2885f0b543a940f79e2603da14ec8d109c223fa113c05d003d086e767832d0d9a1b94768811d08460d7476b851304a2089c185807d1d5e32440768e9309a2028400f805d09863f2410d829c844f3b4408e86cd0b8a3b4476b82511d361b3428a8ecf06ca04742118513044e1a04660900d1a71089e6399033085e18a46908c0f17062fcc15288ef11be089c47d45c580fa03b41038e92885f14346608e791bce10bc2e286028d9b1b341bd8ecf0a2a091485a46cd84a21b3239fc45b1e651cae22d8518846317441188e208bf718d470282e10efa1dfc37086cf05560c842fd46cd9dae094c7718ed101722fdc39581851122225417886351c0a1b343be86eb0dc21dac18b82aa8e573b4405c8ecf06ca3b5c47788d10c6a381417081ad0efa1dfc37086cf1eb1040e007800302051c9e01a8fe08e4719e4594471f86f614fa38ac33d1ef90d8e7a986f706c62efc3a54711814e007a384c4ed09d22592380c37b03f60d74372827f08520e1c08c8f9b02f909fe08980df04fd1bfe01c81588dfb0c9466a46e586ba405236fc44d19910006000860a8d2f13ac28f8ccd1ced1a1607681528caf03ac053908c8c23119431642658cae09920c4c5010fa1014e02981888c17014c372400180a600022c5c0530d0915962e080ad1b1115761ac85c8873317040568f5286130e1c7e942d9815215fa163c629176909f666487171a62))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc2ea860d0ce2097c4d28c97034603a639785ef1fad01fe0be81e511fe147439b8c7706ea0d440b289671c1218cc338807f12b22544304861304be0bdc14c8963052e06e47ee80e90502080400f41658a3a1ce439b8c7718f21abc3198e47062a059406789191916182414c87be83cb05f428e87390d5e079212cc00b00a625940c180d08487043c31c819e81930d84286865506ea41bc0648fa30a723cec660830f1b3e023c6964041800a000c053804081f7097c07d8f291a760be435041a985da23820a2c2010cb9014e029800b032a13a40c38384827f3dbc3a7405385820ad40058275032a014c12188e104ea384c48083590016065415a8633027e19542868cc11e76023c790864111de18f40a2413f801609d40ca863308d60ad445f84e90a2a1a04483875103522ae41a68d350ede1dcc34f813f0e3a1062121c2750016065415a82c109d21ab447783790c66096448386550a1a0d8466085391e7605dc0ba808f0df61c4415e85cb04862342029c4e90a3a1cdc63b80531c262404723846b063e10346d8405391c213a428e873718ee1ce463c875106c2143439d868d0d521c1445f86331a12391c176831f0ca2194c304860f0ae21d3c33485a90b7217b401e805285830ad427482750a2a42d428e87390d5e22fc7768896856b0ad4274800b04ea065416088e1048e384c37442c18c660bb412c89070442182432881751cb90ad60058275032a13a428a90b50a3a1cdc63b8e090e721abc528889711de11c41bc863311c232643664275858209d40ee8cc10a1a0d4c79d808f0a721954005867b06ea367c8378339056a3cc22eac67b177109d6129824d0016065422c82748ba71cdc39c8c7718f2382445e8e7711f509d627482750a3116de31c8e5e88df0b3c1cdc6330ec10dde0678109063509d639c8c790e6e31dc13a8e770ce222e2160c2650582116427485190e6e31dc338824d0e610b06132825309d2147439c86af00a209342db42758ce22372132c00b032907ae22c828483d318cc12c4145821e2e02086ce090ce2253a04dcee51a7a3ab2029c4e9081a116470b85cd1ca61b4c5e7809b08de09d4029810d0289066e32081e880a318cc838400b80a2220c0cd80510c16002c179849b030e1acc0f5833f0f62265c1cd87a51db107ae0c381eb0dd631dc70288f28337182c02887a88017002c1bb85150ab2182c0c38a5109361acc02887a90a1a0d846608f3b20ae0804132865d040a0bcc3db85d50ba60b040cd47b786c2143479d82010a7237a45cc47b1867e0cf44c747a9830e422448c47a589ce268228dc1870a351ace028889b00a2182c0be81ec8c17156402888fe834725744cc81a313b5178619f83411295079644d847111c905f60c1889a80a301443c885130016079476b849b00a20dec0be84f30a721aca279c515049a42d20f2c4e90c1613cc3058ed70936014427485e1125d014622c81e500a11e2619f833d1175014622c800b0f52049c76b851309361e9477281a909d2137c3c48d0700a2247a3d2c18309d21e923d4c4590c1713a476b860b00161ea429b801311dd1ea624d84e90a3e1ce463c824d00261a62305c49b1dae002c274824d0c151e9600988948f13004c45e476b86d63f123a8cbff120d19761bb8d268ab30934005429181720a42120c36d1d2d002e12085590016220c76b85130306226c479853709be246471589128483156400582410cba14dc3a8465d848215640058751093622e446e85131dae137c2d688cf0cba235a3a8c8790e63060c44846b38d66222a120c24100151ace43e86b310ed1c4627482b08df70ea433742df83ee3802157c2df055d1aae1b889d08ab3156446a800b0ab2058c2768f950a6e226a0d1d087199e068a34bc5d108b633fa2acc4590df61564355869711b91bee2ac849b1171090612084e181721382355c4590d561bec73c85f10d562eb237dc49b09d2147c39c86af0ab216de2db88908da33bc444846ab8cf6002a1d9c505076513861b884e08d430d6c350429188b238da052c73101490a0614882808d0b0c14342433386ae0cca0f2c18703c9171e0c385c68d07126c0ca466d86821d420f0c18503c10d7e1af85bf0cd91666179859880171aac0058683030e220a341c6ab0936002c34188d48a5f13b41a0852e8d67383473b419b83361d3a005c17500151aae22c800a8d33274c73b89948c17148439b873918ee1abc305860d9db22732305ce0520ce255a28dc2f32101002e28d860d0016182c34c81e512611a6630686838982230a305c60d0a36002c34184e90c16146c30681e48c1713cc496460389d21bea0aec15d0c15146e47f84e90c1a146c39b8c771dae180a341c60d0ab313a41b885588c4b0cfc3b5460d8c1a061c76b851310f221f4312888282db3c04666816c8c4b0b741b4863509c2388405c877d0f0605e437086f3021232c2306ced70c190fde1b885d107ed180e30186988c1b23bc47f84e90025178631a90268b6f3bb445c41a98352061c47f89071a0e22fa0d4c88b10ee341c441417588b223fa020c3cd02e900f60d48041007a05d2017cae9005e262a2c0c4591135126e129800a8933174445343d386de0f4a23cc5d1119d11766958c5886e70dcc30643d386e2233a0eac1d5097d09862678b26842b14d465d41d588f218fa0e7c039006a) (q (ReplayFast.packedGroup 6 0x3abc1ee8891030a064c1c2819483273abc448818507ba0dac08e854d0a5e3b6431782cf1b66233a0b6c36b06b621e40c3807f1a06139c30788d6804f007446e83432112061c0c288791122324470984cf11ae32240c688ce803b05b401381931c4217443be877f0f061c9436786f303fe0d841c488e7003a08bc4728c73117507fe71087810e160f7444981850a39064e43d82f300fe09bc26088bb0d060a24654416d804e23b41a181ff030a09bc44983d1032a064c45d8c7319ca23940b688e68327009c0fb81930c66237c808859e87a3108c76b88e7031a237a197c637203d07fe01380ada11223b2013c027015a3abc0ff832f06fa126c0ca818507ba18cc2e886fb08b2094444d8bf719520bc4144c6090b6d07fe0568eaf03fe0614306888e83ff0da40ff40ad86fa02b414483d11dc50a26056828907a3410c020807f110600744424289893608940ca40ad86fa02b40c38ee310ee384c0fb88850ba200740c98289110621f405c8ecb071502b61ad80ad09d2139c19986231f6e01fc44140ad86d202b2199c4c111890cbe24d81951d5e08961ee838483ff0f7421f8d0303fb0cfc44740ad9a06166419f8876808314341af86210c3a16c482185bf00820d6c32a80ad1e9209440728333044a17d42fc832f03fa159461681ff07a2101c6be8f848c930d6c307c6231f6d06de28e8e690e6d009e0138359036e126c0ca86490eae0e2405382fb054a0d0c30746498c9242240c38e1318e622140b688828c93222c0c3807f1dea1aec2cc41b786b240840db87571d260e2464884cf19120a9431e8ed10c1e065231ecfcd1a6d0a9648c801d123d06de1be8369054a13ac31e81871c262214309816d1942220c1788d1705ba0e2c646887d001e06da31ec3690c910a9681083691116061c1528d028c1f020c73682dd11e90a9670986ba804f009c15281850c1e223c24d8195030a0df4771834307ba174431982b701061bec5fb889d18de1ed2307c18506fa3b8c306c1f70ba2064c14490111129182e0c98894854b4224013c3dd06d2228c0c28026845f0da40fb828901723b44769822f0c4a065446f82a5054e067a2f6c63904ea3822053c0ed1d263b2405380a1099e04640bc8fe3029d178670488f4887f13b4013426f830e21ea109c34502d209bc109436d84b60db4191843e89571854328875b0eba1c8463c84aa805713e4801802b0dc641922edc327019917568358b0a8b8b010c1de41d3962a315c0e98bea81ff272460740c7818e03fa121c2430e523f3a2c7c34503ee163a131c26301c639322e1ce030f290ad62e882b485830dbc31a85d1058109062e8824088931a74339443b8d561dea18bc3170d2910e62f286930891104621c843b076e104400f428185d20a020d3c5c3034d00f61b0850d1cfe00f22dcc7ad1da116de3198e110ce116466fe80dd0d610ece00f82c50765163e2e88e248aaf155c31245898daa1bb4312423586f208d2078c2fb01e1152e1b5900e88930d1c7f740f184be3792070c0e101e2007a21ac46b0a950a06178897484cb2224140843508423b5c33f8e8304ca24ac49d893d0892386c49f42658842094c05a84350cfe3a0c76b8449111606e4442861304ca3f245aa426584ca21f22b8c5f11d211126287867c886b220c33f844908420654288908504a618446f680b5037210d444044498ae20654210888504a6112484281090b0b18cc0cf8ccb1c3115c63cc888a89ef18cc759819e898b18cc62a4471819e3872224c34f069a249a140c28110fd10d61e28b448833176c72342819112220c1408419086a06546ad85f91d0510d61b583431c8e1dec63c8e7710ee0adc128887488330a044428f010ed231dc04181951dae381443e43c78b5a0f1c73b43c985e20e021e3cec10ee10d7638d85e48653391c3bb8fea861f184c64d42f985d21892160c677056b1dfc367877d0dc2171214bc32904023cea140c7d9111509d6394819e84cb18d45ab425989ee40ea0dcc873013a21da0d1c35d086905f631b876080030f1c1e4800081f70dbc31c81a3098a3c1a03fc07f02fa0964005805300fe03ec0be819509ce03240dc84cd206a0bcc731836b0efa1e0415f87250e1616542c8852107860f9c22a83ff13c506e603f817d001606547878e130192014c4db863305da06e43b1870b02ea14820d1ce09021e16da0bec0fb09d6014c03f9023001627b470981a3138d03ee0be807f01f609660298187019223fa07dc07f02fa03ec1c2826481f7014c0058259032a147439b8c770e42382406489cd01f618cc7238d0913b60c7c2358db10892129a12cc51d0e761a34029800b032a03244db863305da06e613d8650819319ec0ee80c882fb05f4029800b0371079637985c68373061c1c2908913d905f60be80530016065447f807f1c26014c1298255118624644578913069a18cc7dc417d80a605f44728053034707a448c417d801627744f689c5049a3a942c289ac80ff014c005807f030e05f42768709205240b41b581a3208617843d041a3830e19944aa417d80fe061c029800b02fa0e144b2417d80fe05960c381ec80ff014c005807f09ca13b43849029205a25741aa857d0b1e19ec33489551296182431982ed068a194412a875b0eba250c63b86d5032e162203fc05302fa014c12c81e5001601fc32a851d0e6e) (ReplayFast.packedGroup 6 0x17e710833f06d60b443a1405984ea13b427384e906b6016403f892b1c2624f202cc27500b2384c1ee405986b6033413a84e709d613941ee835902e202fc48f840304d200740728f610852017c02c807d0262092409a81a71e96025c458435b84ea139464883dc84eb0eb413a80cd017e002c0ca807f0f223b8c7098285110902fe7718e1304d20074201807d1ec2003c05f8ecb032a10a4084835b10fe23bc7e1890086b7061c1d5888485df25340c2899c80a3014421f427584ea32442678eaf075a09a400e837b1d9e32240ca86410a2a1a047fe427584d2007413083ad04d200741bd8ecf032a18cc320851504ea1a04635427584d2007413083ad05de03345fb8269003a0dec76781950c660d6c06683ad04d200741bd843f06de38243c087830e161bcc28c8455079216f42208649021209d2220c17b0882111a1e4c175030a223c19f83c884eb38243be872504ea067c7db8609038e240221fc8ef030a225213ac43f0a3209d40ba443f8e6e31dc390819f0bc10bbe134824b003909d63cb82751cc5098617d82ee812f0e3c04b42238c6a38243be87250325067630981458ebe41a208fc8bd11f6106447940cd84d2033400e401f86b20c1c00f80231b5d007e183835904be2bbc0a2811f033a007a0ddc03f1ca103866de82611af503361bd8237087e097c08d822305f6047c69f81bb1d9e322476984d7017a03840a780cd085200dc6b0829a88273824209443f86f608dc767843e88e3190426241a78a6214cc0d344038a163234201443f887e0652234c3e91871111e0bb817b1a923622220cd89007e098211bc237177110fe251819a87a32dec2528c30846f09a400e851507a2093412585f5047208dc321843f1b023c8221fc3111722345c5cc43d18bf2178c5d58bb3088e2d621d6c269070f093400e41d583aa12ea0d9c6a5036505fe2a985a1075a16ba03ec37b00fa3d841c38fd302fd0eae2f6887c87530edc24f437386a20dca1c5c59d080d0c6e22d89108533116c1fb406389d206da028c3a91c110076028801d0532233446883751e3a065418282550d12190446788a70c66018a14cc0510636233414c807f10f10a6683e88dd10f20e2c27587310a3a1ce463c86af11223e6464580cf0c120a641d5438b9c260e2c02c88cf1c56235a1d5ced9119d0c6e028801d11a1044629e86d680a3044400e88e104a60144088801d11c23c740ca88bb06e20c6c1ee88930c6619c43bd87810d5e31e43858519075623b483e867b06aa239405a8f9d013a1d345ab43ab9176224c1a583dd1e3a065420c8e191b8e0eac47288e70b5218240ff82b286373c740ca837505060d4c47384e70c6619c43bd877d0e361c940cf8109063605ec6cf80cf099e0c3c79c907d11d9014608883d1087e08a434183dd00a110fe43d8c7300fd0f4608883d104520f740b143d1822200741e888e1019341f406443d182220074470837506a607b40ca887b117623b41b8807f1c8e0d342758cc90a161c5c3bd8da119aa31e408184d907ee198422a87850565040e69e81031f150eae8348c8b12910dfe7e69076849f3e1c6cf422990f6060c449419389da056c23582b504cd0446088801d0326093c1ba8e9d1e3a0654182825504a617bc2f1867b0d1219040de837109da18cc338877b0efe1e0463c86cf0e1608a447d88bd0832385439588f311ea0dfc478422986e2056c2b08499116e22945f88c0d1a9a0d3c114424f832613b40ad824f09360eaa127c19309da056c12783ab832a18cc338877d0f021c94385851902ea1cac47e82b508d211ac7a28900856b1104253424f917e0dc42e88e210efe1b3c7688241817235320c9c19307560dd478e8195060a090412786890ce2223415a889484830eac1ba8f1d032a0c1412a8689021a1dfc367888f112a090444643ab86ea32442678f5a8327225c757875713be0dc40c9849b032a05d4197c6330755064e0768ec9099e322475787571d26277c0ba863d1da2065428c87370e7231dc63c8e090d322732088c193003a044209ac3751f4504461978135022221cc1ba867b1f450cbe0888135051341f403f413590fe044403f864906e20d6c1448195120218cc33884e70efa41c43928eb51f6e04d43048e58851301fc1ad8fb70c1238843be868d1dae23bc137c2e31cb50446088887f0222225c13789071c263b5c4808e2b11dd09be03f850b06e206544838e131d922404067823e82230d44088826f0ab208bc439426f832a21cc13783711116220c20c825310ed09be70981950a163b240678e210ef61c6c35d8885061e222a0f6c22f0ab104461a8807f04de07b41c5822f032a016432085d10bc6044202cc37505ee0164765426f80fe0d440f6906f045e0bdc0ca86411ff907b6129807f06ea38843bd878118f21c2c13784550f6a228c1ee888f069a3864330889d0b5207b2137c3dd0a3108be2858da108f605ca0ffc5030dee0ebc7a984dd08e2127a0c9c01d09da07fc0c984ed02be0dc42e88cfd20fa3b8a0c9c4ed032607fe03f879107ed064e27685d11c421dec3c08c790e16064c445887f069e19841ba85a91c2a221428c845508b622040f6cf53075e098466a419386e213b40c18cfc82db0b74197404189ce340a013c185087d007600e88cd003a009c0c9887902da061c03f81ed067e224402088b88327))) (q (ReplayFast.packedGroup 6 0x13642d48213013210dc68683b7085206c622d88d2833f11544548f270361046622a84a3004e016400e863305660ebc1b181190b76189c6a3853d18d6179c6c3419b88aa0dd428188ed033e046c64482ff09ae136422d819b1221067e0cf88fb1c120b5c3be845b0d1a244472d86090231053e1ee88931146053c65f811b19120bfc3b484d718ee3884071889081e7016401383dd032641f410080f30c6241f428c873718ee19c412688dc81e7140c00e801311da237c65e811b19121824131842909ae03cc1d4420187ba224c0f5c6311145067e47d858f11b9066e686815701c6093a0c9c0590326066c0cf819b044906c622d88f0833f238428b89068337064c02c80270a2a066c0cf88e1120e116c3408f330c6618541b18c6b18d216ec6a3419b87ba016409f88e10c62241a0c9c4a30b7a064c0cd811b06f2110422a82168327009c2de83630e7e064a0cfc059030a41d444941938b7a0f74319851900a21cdc08d83791da61c3c39084410172118479983c50996113a09fc3dd06d60cba071c157039e038a08cc3af0a063cac23b8496821b0b1466f40e38852038c0a94105823219c2068c1850cc9013619e83aa804f0134082810d004e0074462891311ae247c1b8839f08320bbc47a4027804e0134082810d0a723ab40678ed31da2065400e8cc10132190446288d711ea067c06886390cf62b52068c8c501a2235a086c10d020a007402688d7123e04b671081198e7a1dea086c105003a013446288d71c421e0c379907d05f22402068c90101a223d2082c04d004e044c02c8105118a244c222891e820b044c1bd86551d5a14341c6836101be3cec10083390c0a3afa026c0270232043400e8105009a065478e81b0809b11ac00e813f0f3a15dc1a48585009a0ddc0964105804e046429c8ed1032a3b4c75680cf021a0074273810507a6382423c8674821b04641468195021a04c42bb824d025904c602c88bb11ca1114476410d804e0a340ca846b0232139c7568ee5099a0e3408681310e321c6c084814718ee1c8439c84a90a320f0c22a840108250466013819302263c7408c801d0363016428a86290d02185c63441938232009c089801d0a16139c02c819508d6185c2bb81931b42033c0268e5906e223720c9c78d1f82234209fc4e70bbe0fdc46e4119804e044c09f81951e3a3b4405c811911a2181c45f4119804e04fc0ca8ecf06ca3b440b78cc10146046475680df089a044c00e833d00ba403425f82cf0c5e3aaa09fc13f1d5a033c089801d09ce41f40c94105820a1dea0c9c2df11a104fe08985770039044e0b7813102260c2408c413186f610a40bd80df04fe135c2ed410d9d5a033c13d8486820b1c6c2ec40d183ee0cf416885890c4a12f437686090d8604fa04bc3331201009e0688f1d020a009c04b805911ce24041b582e90a5d0346086801d026204140ad8027012e016446b80d1118a088c480410d8262009c0864131832a041427680970709041644e8027812e041401381b1003a0a140f5827502363b4c098862f032a421c6698192850b016478e88e084eb01641ae80d083d70164470416386aa37aa013c10506d6009a082c105012e139c0b18890820b025c14680d1051a025c0cd8105112e139c28e811b1da611ac39b872118ee04c4317866f094e110c133413185fe0b22082c09700b219944494097812e016408288c5113a056c0c2891311ce240478e81950262235c1d6819e8263041444e8185021b09344804105812e40b402c810d03d609d408281eb1e3a065400e828508b204c2142c07d11e509d604b902d021a09340f5c18500b222fc47088ff1bfa1abc39c81750a3104361e4810d112e04d678e8194821b07ac1e48097205a0164142889b020a007413a84a3003a02d43208135021a18cc33d877b16ae2b5436886ab11290a160ba82848793025c44d888f03d6224430583ad89c23b4a0f5c09711360a340f5819487570b442a542df86e217a209ac94b0562251a04bc3dd012e06140ad8059026a231447389011e3a065412688d70447067c082ced305fe046c082419f91ea10ec2f04135812e067c16f8f1d032a11ac126801d01ba013446e846b01ba01347108223026a131c47d435d8446237a16fc18502b601643c688bf11c24134483876901ba013423581951dae0a34477866b05be23420cfc18500b2142483e85bd117e23840cf88d11c42056c3bd81350d5611ac1adc8ef05df3b5c0ca419f86f60a340ca822311de046c0cf4097913a016404b82ef1da60bfc08d824d02090bbe83e8059034d09d6086877b18f238a445141a79126053e2ad88a2820b3f344f7810502a5025e04b81951d9e0c9476b8059112610fc0a7839f1145053e7db801b8c12006a04bc059112611ac04b8c891da6046c26784d9034e228c2ef8e290c32013422a876f019e1c7424183a3086e0234057803308de053a0d3c09706f2046c2de819f88821154142409780a210fc22a8e090c721dec3be8c790e4a1a340cf8109034e0074714827512a6025c4af42758b7a11041928fb70c120b5c7fb41a788aa01641bd84410b5216f40178661114505f616b817c826b03743bd87810d5e1c6c76f870b1bf61214205851901320e8c22a8436826314641ae873881cb0b5c2db40978ef61e0c63c86f31c520bbc4ad82d10c4901f612d82d70871) (q (ReplayFast.packedGroup 6 0x1c2c03180130dd631dc730862f210e0cf41be80f30266381c47a8f89025e092c11c831280c7002c0d1837d00c606520d8c513072a321a05ec0bd1fa5068e0a78517120e068c009800b00fe091c079813300a60d842de8fb7007a187c30d833500633ab423e849517122ec40188bb28347241c005807f06c23edc3048013048e22fc48080d9210e1ce436a8e95049622aa0cfc35304f9053e126801281db03b417d8daf00461972005c00b029e08dc0cf400b8016025c0c9400b8016068c14180c8834709640a7888509ce421c2358633036e1cdc133831f0e420ad20a7c013026f1c04000400b826e053c0f0819510fe002c13981c31101053e09b8207046504de09b81e110fe221419e82e909ce1d2a09bc233012f004c015c2470001004e009802b0236025c009c01d0026068a04bc1370056004c00e8195012e0cf41b585c70de21c2c843807f11ae146c13981b0805700ac0098137033621e209bc01d0cca025e00988d08057004c0f08878802700ac00e80130236025c03f83dd026e16cc28f84551c421dec3578c791c3e1ed410b88a2826f08bc0a740978056004c08d837500fe04cc1b8801d04d2142c0868c7306a6331c0ca8103026e3d3c26d86710ef61e04385851d0a42132427584550636232c7aa832304323a82009c01300560074710877b0f061abc3798e1f0b8e225a009c097005600742d980130d06079428e84eb120e130446541e5803a00ac04b8013032a16cc03f82730a42388422d878303ca23f2009c5b300fe147429084eb02fe241c18d82e707321304009417f80fe0d847db860902c5025e015801d00c61a0c2d99087012d053e451857b1139018e134814f044900ae111801d02fe084c131837107ba21cc2e88e2100560d1c0318cff0ef6220422a8c7903ce093a131c01d02fe088c109826280c70dc4031426390e622147f88435111609660ca907d03d5084e1b8817f0425088e0bf82230e2a0072111c87f06e2084e111800080c707ac031819482ff05fc28b801c82ff084c0bf819502333c7408c417f842605fc0f6824fa0fa222a0bfc21306e205fc000806282ff07740bf421384261a0c1274213803a093c10981ed0467199443f4213842608ca127c00110ee130443f4233920e180c48c421386e20074134850d06be018c304820704263ab2081c3750a160d4c6648da10e2e040a117cfb11c3d088e111868282ff3e540db4031806205fa031c07f00c6220a109c0cf0426089647386651201088e1ee81b6842f0d240f3421389ce421c2358578840f3394000420190fe240421788ee83db31cc00041eb8016126c00041e18d0600020cfc19f10f5068e28b88dc833f145c445419b84a600020c9c23710f506161a2819704b60b4c2c8417787ae37b402e817682fb1034119416385da16da0a7d08709ce185c6bc8ffa827f04740a840bf817e08da09ac503082104c6278830e823f13c46fc401f81da007a08dc133051104661a981ec822b14440d1410d86a608ba079c133046d038e134801c80a7105c029407f826601fa06ec5070725036e7958cdf08ea189a069c197165d03461a68e771c32270a045c0dd00e1014616e89b4805f0454131402b86e21a5a013c33d0f4d000600081350116009c00081950846014402c802f0a260474643862f01a21e740ba836b1cc21dec63b84591186239444d815b030a3c44136802a81a3022c0138001032a144c08e8c870c5e11cc25d83c31da202e4767828d06ca19cc3bf868f08a617442a888d480a3009c000819500a2022e0138001032a3b4404584730a26047425d85030f5a017406083af08c23d1a045c4730a26047425d837b1a1e1eb402e80bd02190146289811d190e11cc25d86550a0a12bc0288f8904c61eb402e809507650146289811d190e11cc25d85050caa12bc2c6863f0a86105404a8ed080030144013800107120c9c36e832501de3af41418e7502620344084811b01160dac08f825b05a20ab2068c20702ed022e47f87511f1a23ba028c02700020e2419386dd1d7a0c94077833680270e6c465400181e6000400984591185004e009815b000203cc013805900a21164472808b0236322417f8ed309ae133c05c80e30c0e2352045c24d02f9014600984ed000203cc02886ef030a05d2028c05911ca23fc0c284c111aa092c45782e503c1004e07985810003000409f84ed00a20e1c3188013119622f433d816280a304fc08c800181e602d4013813f09da0d2c02883870116034404e86330c62146437d87d30e6e1ce400085d281a318c448c408b82b61414126867b06aa336c6f585f102fa02745a54051827e0d2c27680f300b2053c068809d0df213b40c287ab0c66146437d80510e6e1ce4000ced318ee1c3c35787050172391c0b4831d01b6034c20685cd0aa21cb470b8edf0116154c236800081a3034447f413f81e6009c09f8387032640a40f541938946141433d835519b637ac2f88470827f04fc44b417d91e6163c46a414f89da2394470809d030a3b1412c40f380b20f7407988bb111e046483e88cb0c6632fc3b0876905d631dc4528671049222e208cc0591176034445f40f387ba009c281805903260dd483e80f308aa053c0ad819b023218cc0be8cbf0c2a1d843b4876f0ee21dcc1758c770d1a1b1c3488e470ce2193c18e8595033e046c64482630882) (ReplayFast.packedGroup 6 0x276417489c0803f094c00f4031800223ac49288f9023e247200fc01f0057140400e81670329007e123800111d6236c482833d06d20ba47bc401d803a09340158eb1007e0164020801d0062007c0784041807e00ac7588359003a07ec076803100b100fe757802b803a09340158113003900ae020802b0a020074251807f012e022c4c5805106f6169c029863301d639843ac877b0d7a00fc63c8e190eda05dc053823d093a4184304898d0cc626fa053c0d11321014671380511cd9022e01580411cea3ab433c80cf0546022a04bc04111c1022e47288e311ce0dac1d284ef065101fe01581890039014e28885fc8083010483a807f00a60d2430a801d11de01c408984f511fd014e029802a80ff389c0154053803a1c7c483402b800223ac0158041849a0072015d07500150076020842100823ac400e8e27005601fc04580ef00a5022e1a180831cda0b744d8402b803a0104758802b11d901fe0208eb1003a2382038cf8d0cbd018e0008905122e0f1c464405980022492020c00111b6000400e806300b20dc40208375004e1d5c7498c911d3a0c1426780a71f5209542fa8e9b0d7a05045738985083225b2020c01d00c6010402c40319c260004482803112390166000801d00b1018e0008c89099e32444754041808200c40054059804e3abc4924041804e00f60008e13123900c6000816d11f1009e00088ea803b009c00e80310842014c0779075134d007601e8041003900f6251801d0062389c210803d0cb609a43208633004e014c07786290dca273c4cd8ad10b1d009e018801d004e014e28085110eb21bf40b8403d803a00c42108e270cb609a4672803d00830d242da403d8946190431486e50c66319a018c00111b641d400e8001120a0a0c338877b07962472015c5010a2239d46608ee50cf239242948de7085a39e200ec001003a237446d8e750842235c2bb88d0803b41d400e84211c4e23bc4838e751202185c072401d80022494015801d120900ae00083711cea247475680cf0ba218cc30b86770ef61c6c64d84ef20fa245a013c0cf00e1007600085771cea2472009c6790cb1002e48280018002002c009818706fa3b8c00e819503d63b5c28980bf10fa21ec168802710f2049c05e86f501523b946cd857f1116033c08f8884804f002c009818700020df400e819503d602fc43d8ed710fa0b4424d855710ed0076000800b0026061c00e802710f5007600e824700b1009e83a8012803b004c83a801c800300ac00e80130002126c00dd0750329004e00d80270016004c0af84f28037009c0058013030621e400e801b020a0e7c3d78194804f0004123800104a6002c00980010936065400d834f09da057c468801d0116240471080270ef617043578c79191618240ff82991e65009e00984ed02ea0fda00dc0130036002c0c1815f11163b8c126800b02be3b8c1aa818301c6007433d907d04a6095405a888310ee37d443a81b901a5006e00d802b0039006e015800104a6241c000800b002623440af849b032a19c43bd871b0bca2404282835f0c1216dc175825117ed004e009801b004e00c401e800b008208a41228058808309a40208872807b002c01e80e30452010632d81a71dae014a01ec929025a0072018c02700363b8c005402780620934018801b0026009c03f8c73017a0164470803d032a3b5c289812704021bd416c403d804e01fc6398059007a2382018c01b002600c40208119003a014e0f48194808313ac020858710f10106071887a8063007400d801310fe00c401ec1e9002500c60ca8ed7073e23ba013c87f003700041298013112e0004380800118e613ac47f82b111a1004e00988a30026006c83e807f033621ca00dc8970027004c00d8353023206540138137111601fc6398059119623b435688fb0492067c36288b70c5234842b540278232065446e8371003a09a4013888b00fe1ab46398cc90a16028c08188fb0ce2232c6d082710efe174476586cf0481009e0f682830549006e48380138026077483e824d0cf60164000803d00fe07ac6f3887910f621dc0ca860906e20d140fb85b717b22ae4338826b0dcd004e75680cf06c23b940098127032a04dc43f807f18e63edc05f88bf0c12238431982ed068a00562d1875b0eba31dc36a8e710ce5004e1b0801d002606540f58ed71f6e006c4774013803a3ab4067801311de1ab4704887f0ef6000467281ed0e36240481985d88027234400e817f0ba2388443f877f03da3b4c347829111fd002e066814f0016025c009819302ca2382005c0130016224a009c14f012e004c00a84ed0a3a1ce43578e1f0e821bcc43b876b10fd005600583dd004e225a009c2470025002e00a80530062002c07980ac802b0d84005807f1f6e1824020831900a60dac0098247017a00c407981c700c606542898273065615bc15980e70a36005419f898880c7002c78780528083014c1b580130016091c01880f30f12010447340538062002c07988e100a6046c31488e7035e23b2029c031001603cc03f801311c204640cf819501f6237a018c00b0346171c378870b0d72068c00585c70dd631dc009807f017a018c018833d1cc218bc1b58e630a3606540d8831a8063002c03f801303460b9c19e8cab0b96018c0798247007a0d847db85bd0cb604cc029803080c7068c00585c70de2)))) (q (q (ReplayFast.packedGroup 6 0x94c12a85ef06e202fc05181131dae03cc0ca8099083208fc17a80db01a20afc7a785970dee0142089c0a301ba0b0406f40d5819e02b417b83030516037c07180d506de19cc27c834f0ef61abc63c81691b8e0e3c05180df049a094c06e81bd017e06b41058bc481af19fc15140d580b200a601480d504a641f404c80bf01ae09347578305016a050412a80df01ba028c0d680e305c22cc40df8b3c81af02fc83e80db06aa19ec06f802700120d14056814104aa028c0cb818501a2141466d86690b52182413c86d90d8e39ec01d40d580520264089804b801602b41a0804101be0d9c0718eaa805300a402c800b009602b41a08133216a037c16d800b01c60382025c00b01be0d9c16d850d01c63a2473086090f060d7c3798541017d00a60a2805920fa0934129804b01be037405f8009004e0504056825b05aa035412a80290145012e2be8355049a41f406f80db01ba0344004837504a613bc05680b507223a3c05f80d7013a06f405181f7009606b42d48b25051e199a0a2c67b00b104363098e8a820f2f24083810d160d040665b8100828714d484b414181b6027405641379132242c09d88fc825704ac3ed412d9202060444e412b873a010c81541258a92246447f901f1225047e48888f1010e242a08dcd830a4d046631481010f3e34845b541139d5e00aa086c3e71625041e1f98468820b13446dc410397f6300c20e8b3a81ff13c40c840fd86860ada07dc4d31b3103c63c38d5880ff1cd403f405b80b6391a077c46b0f6503861b58f70819739b40ca40c98b260652047c2ed011d02f627f854e810f0b8c043408f8c6612aa043c63506de184c1378d35062e1d6a02dc7291d69012e1a58e81042100ee12680dc80530d140fb819704ee0832004c42100123c7476b8513021a14dc26f800104a6036c02c80d1017e13d406f80e305c60672004c009032a0074210809901be09340048195003a108406e80290ba2384c12180d08053026406f86ad004d00261268421032a007400480c91b3e0dd40bd84cf198e0234060805b0586026401380dd00b218540b14009832a00741a9812b001209547c7400986a60dd40ca801d025600247d484db099e331c6d0803b074e023c19c80cb07223c8415e812501fa108412a85f51aa22b9c0514009832a0074092812b0dbe000421085ab010e002484680fd0d7a029417b80f101c218a458b813d16e9002609580870b56065400e81250dbe00042108353001205cc26a80bd005203ec07783cc80530bdc15c86b705fa33d4070862917da12845ea8b1718462d44624804b039600a207dcd3d01e20384314803501f502f612980090256021c2d58195003a10841a985f906e641bc7fc85f70be21b1439380e10c520ae45f48bd516a2318410580bc81f72c5c0a18c0881e3038416340418016010416e80de808303c404c804100160bc4051825f059e3b4c78181b5017206ac11880dc81e7097c130823481e30bcc00540ef81263c82076c3fd00720efa075c74f06c2169466040e79dae0c32072c7250efa3822000c00104c9038e000864481c300044e440df800223e206ec00111b5036e000891681a700044f240d180022472066c00113cd02fe00088c8817b00044b640ad80022282051c001116902660008888812f00044f4408b980a07345ee407f8dda1222031c501192200aa02ec50f08bd00fe2888d411dd210f2015c02b007d014e22e86090e6634ac62d403f803a065401f805d00c6014c04580011dae26cc03f80968117264c71f848107fa35d40ef80bc80ff07cc1854063803a06547568cc1084a39d40a380631bce01fc0564063884a179c3a7807f0115017600e8195007e3b5c08e815703de0c2a029c5f5007f00740ca803f00a6018c04c814b029a0174283899308e60e2475e8e3f039e0c9c2b48d45077a3a8c3c784be8133018c00e819500ba03bc4c98ebd1c7e06ec0b781511b36028c08b407589e20512031c053007e007c00e819500ba03bc75e8e3f0762037406d809900c60fd40ef406382a2048c185824b0002249403188da80a700740ca807500a6017405ec50701de11cc75e81cf0ea6086c0a9812108990176000805d007e18a44e48c6880a701d402e803f003a065403d80530846025a03ac00100ba00fc00e819502ae056409180ef1366025a02ec681007f3ab401f81491cea330406f8361003a065403a8fb7089a3b5476b85131da201740ea4075803e00740ca85391da100fe03a8e751d5a00740ca80bd1bce39e42b1803f028e022a01fc01f017a379c73c85a91cea3b543048075096a330404c8ead019e19647ed846719d202fc0d2803e817f00042b689d9133e39bc4e040bd9cea01d425a8ead01be007c6608361003a065476b8ed1023a14e42de8fb7089a3fa402e85f901c101d66608ead1cea02f473c843300ea05342f88408817b00740ca8ead01be39d46608075029a02f41e7844d099a17e4204407599823ab406f8ee5003a065403a808d1da102f62038545080902b673c8de706c2143400f801d032a1d1471f8ed51bb2041c32c84bf1fb633a2054c4311bbd029e2ea80a7188a0fbc60e40a787e6411204bc0010c5203fa045ced50c5618041ec84be80ff166c1fc83fd097e38fc6b8863b0c55014e000828113760bac4bc40518002243a020c00111d60ba4482403f8002) (q (ReplayFast.packedGroup 6 0x26003806d0f36229c46a88b909ea16b406d840d069a002476186d1112202e46f9842702b60274381870d1b9e07e438786b50d9617fc228844f02d2083c2e7805108fe03140cc815c80db001c2e88ec30172044c06d806d1185044e0038ec3017217441b886070e26230a04ec5ad09ea044c364809c823f080c00340d781ae001a08dc52b000d045e705888e82270d2c74c40ed85e217aa04ec09d0b5a109a070c00701c2035c071c0e1060a0534003814b0cfe14ac23180ff0226149c3a684d701da369c2b8867f0a5618a4071411381c2001c33f852b060a13fc27d86290226038e2fb867f01c5044e0a580e1000e19fc07f874c820f2ebc5d280bd173d03fe6ff84d10f0e37dc12e40f996de05845a040ef96da2cfa076c039077601be27d806e80d318cc03440eb82c22d32070c0070296365405c851102f60d941bd80e11ed203ac16785111c4e005c3e3876d09ca03b407788b70ace22c2077c0ef01fe17ec47a40ef8bf623ea076c8a711ba03fc46b40eb8296001c6ca85111c4e05ec1bd80b9115623bc2fd88d081c3052c003851102f60dec7e68d9481bf18cc070406980a230fa008c069002103761f8801081b7115c00840d987de004206ac3ed0021019e033801081a70fac00840d187d20042066c3e7002102fe1f28010817b0f8c00840b787c20042059c3f30021026e04d8c3881570dac077403f81f200fa02dc36b00b5029e2af80ec814b02f400340a39a4a41e403540a1990e11cc055409b96fa129462d40998a1e046a04ac23f0262184c27883150e3a390a049c52d1ab1020e17981a880ff0bcc47f407d82b20294000406b814e10240084059883e2f7a011c02319e2374c2158ade80a30f14008404b8a22001a020c45f000d00f623180068077001c27e8792806322c445b8083115500ae6a08006805301ac0084027880e041c008401b86d6007a00ac103166a106c59b400fa0c20042005c3a50021001e00a800b001e001c01d8e1301a2006c02c808305dd006e01d800f000e0de400a800b06d6010412f83590caa3c8400d8609003e3a240ca862f1f1204bc0498dc9059a06847af401b801e00ec00383590caa3c841bc825f04423edc2868655052e03aa007c00f0076001c01e804b00b2037c702877b18f238ac7dd8099014202fa007c04b00b2037c003803b001638143bd8e1318f23c040684007804e005401d800b0056026400380d101b20b9c00780590062175c177400f800e006c00a803b0056196c04d8205198200a4123800f06f23e2a003c01b000e016401d805109ea31cc06d40518036001c02c80270c2a00ec789801500163dcc3b48c771c420dac72380dd024e0652003c6550cb600ec283801b002a002c013802b01320b9c1af80290c120dac00f81951d1218bc2398f130a0e144c1238379025e3e2426184e3000e0254113401f8c663a2200dc0150016009c00d803b003e0144772812680a3016400a800b004e3b5c07980de803f02fc06e80150016009c01d802b01320b9c2ab4015801200ea009c2ed0c660052008c01100a2004c00f8799122242140848195019a0dd42888f931d86421433f824d06e635fa00fc0510a261f8c06a801300021e641ba851302f6042476b811e8027004c12988c08027014400f80131132056c126807f1e3a389c8428f97032a23c4084807d05ae18dc1b689a880ff007c1ba8e9d11c5007e009867f00750066084808e80270024008c8fd0032004c1b580111f650066008801911821304469837b00a214440bd86350c6623c409781948027004c488401980260dac00880511222006400f88810aaa070444c86eb18ee0624059401f803209a4009891106d6004400f8cb31131006605188f105ba0144471807f1d62226400880190dd631dc12380b39c42234a051c05111c601fc758889906ae004c488834306d6004412f82fb1c723d9a03fc8e31102028c009891106d60044028837d0166226403f813681670d5c00989110686004402885c9031223c410488d28147004c4888343002202dc0ca4013802201440698cc11dca151c47880a30c6a2edc0098e491dca330428884ff0caa14e40598d95012212ca069c01100a2034c08980b51de61c8a089ce4900a1034e0288463050e014204bc4ff1a9d00460288511012e389c47887c70021025e64780510fb200444788ed706d60df404b8e13032a00ac723893700a21e0c2e486f306760e02066c881011e238a04bc01111e23b5c04b85111c4e15743f18001032a244448585d711c5025e04b80cd0106034a008c0510a22044c4b08911031a004448541138c6a0b740898e131222407c48540f38c6a0dac079411391c618d41b3891101e7185422440e398d231743238c6a81ab19fc74140b78c660bcc07040ad877a423c1dd40a38c8227545db40a18076195c00f801d1d26065405081170d09012e32d80288077012c056803b00160d040208ed70195012e025803b815a02dc01383470076094c12a80bf0146065c710877b0d8631e47d68ca7028241f402c40b7849a0dd406e83711c421df43bf86e10d9e0354167830505ee0c0c04c80df01c6028c0d682af05563dd40848321032a08b405b40d581ba38843bd8c7901aa0d441ba80ad072219ec12a8059022613e41a7821d0cbd03561a8837501aa0e4406a80cf0cf601641ba824d01ba) (ReplayFast.packedGroup 6 0x316c0698c3e80a301dc028819480df061405e402581021f74012847301d2039c2718149077a1714001806e810312441dc802d077614c468f802680ef036c00c405180a230c201ac0bf006a2bfc05b8b0680bf04ec3ee80a2808340c4053804302b100de2fa85f7023500d605f80d101b2304a019c0e9019604141ff8117042a12e2005c0e902ce00cc005807b00ee0ef41dd80c5012d00ce019800b00f604742fc804c8067002c07d812702ee05d403b801904760944048400b8066002c020803500f203ec09381771da2023411d8018806b00cc00581050b7100ce070900d1da1002e0708081006600dc01a8ed702a6002c5b48bc7027a017c5fe8d6d0b2a2e6459c808b1a31017e02f84b717f9017e60287670be60262005c0e1010200d40a98033027a01e476b80370082017c07480c11ada12dc3b380cf0252030c00580eb19ee07244a082a718b503ae0758bae8017002c09281610c962d4a005c1d7128a002c0b38942818704f407c81d717c603bc0618c2481f304f45d08c2b01f22f941538894825304a40eb8b7716ca0a9c454412996f22d9c15381c91151033e09e8b2d16c633dc06781611711033e5e88bd703a2030e1538940818317dc0708035006604f403c80370082030461c812f16e22f340b081d71119020609b808080bf03a4073813b08e604a40e7817f00be0202020c0e9008204ec0948db68083063c0708bfd014e063c01c8c3900822dc40a38183020a0fec3aa8190808303a40c780a7187200e407080cf1eca010406181918c9a30f20c7c03900ae3be2048c0af016a02440bb40938abe024a037c0e700de001429d418d849622da0c4c47302fd061e0fa824b0389049e2f7811a81ab0b2c09383da817b02f460a8c13019a307205ec0d5186202f462240d5816e035461c4097891611cc0a3806e800f025c00341858576001a0c1c25d000d01be037800682ff369c00341138226001a02ec05d000d05f636d800682ef369400340998132001a056c0ad000d05d612b8006825704ac00341018202001a078c0f1000d05ce2ae800682e31e2c00340938126001a082c105000d03ee07d800682df1db4003416d8546001a0b5c611000d059e3f1800682cb1f1c00341458e6a001a00bc017000d04f63ac80068277356c00341178a5a001a08acd43000d03fe697800681e718b400340e98a1e001a073c4fb000d037e29380068197149400340a58a46001a047c4fd000d01fe29883be80db2ec409e8b1480c701440ca405f828e3f7a026c0ff000d00fe18080e080371c1c00340198032002447f4019800e144403688e500fe065400c8919007e000471388f305a2096c02f82ad0036235201fc06d11ca00fc1bc837b11e6018c46a403f8032246403f8195000e14fc2c9889a803301fc0ca806d11ca001c288804d000200fc47983790031013603f819500da23940038e27009a23ca03fc06d11ca3b5c47982d1011e246401f807f0001023e76b88f300da2394003805f11aa0a3438f800111360604047406d800e14443e3800700da0004758889b0682389c47982dd019601fe146816480db0df4003807f1136157470980a500da23ca052c00700fe226c2ae88f3014a0a7203fc36b00fe246409d80e9122501fe0c0837d0cb601fc48c84f906d60d040038573092619b406789130c1240ac06f8194811f170c0004063807e246402fc00700be3924461403f800e1554217889b0d5a244c280819508e600fc192816b1bdd00fe28081151a8200fc7ff8758803f0bb430a804b003e059c04740138026065400488bf00c6039c43b80f3118a001c14688b91c421dec33c8c791e02232a079c013032a039c43b800708e613ec3b685b881cf002445f82f300c6004c0ca800701ce3b5c45e863501e6231480f811681e73b5c45e8181111e001c70988bb01e6045a099c679000d039e031800701ce045e33c88ca81cf002445f836b05e604cc0038013032a0d0c6528383118a1bb439a888f1c26039a031c013032a001c0318e831189018e00488bf00c6232c8108013032a38643b48c771dae381445e40638026065400384ff1bfd011674180068027004c00488be8027004c45d8045117a001c713855d10ee164c447404585ba051400988bb06fa001c0318e1310ee3f0c46240138026232c00ec7d9000d006e08481da8027185400988bf05d2006a009c007008a004c43b801d111e0d1c08b88cb09f201c471388bc822f1e640034013800e004c3cc88ca80270114003834905da004c7468116808b001c3048615008a232a0b4ce27000d059e1b28f8080fb0a6c061807c801f0e8400740a58c1219e4052416592321a2c46a4163831e001a05fcc15161602fc618415f8b8a123c0a4c53102920034674415d962a034461d4145828a39b20adcd230041054662b8c3b01a62c520a7cb15029b307c06e8c568207036460f40598bea009a00ac10300b200520a4c533076a10520a2c34103f905062808006826f11940034019803205ea098c3d1189504be59f80bd1685049e8128052824b2edc5cc864b175d047e00e8194820f316c05e8c248183041c02186fe811b023409380c08227143c56f40c58a620f6205cc07b01c1027600183be80db18d40924009823e035c129824d04aa00240368371000e3b0c3cc80b91232232c2e880db02f901b6003879911b9))) (q (q (ReplayFast.packedGroup 6 0xb741b382a102c6003480f84931b1d00361a1812d1c0d001e00e8001001621fc4838007027638ac4804007801621fc0ca810f0c6e0034025800b10fe00740b58006801b018c07284ac800f24040438906800b240444285931139000e004800d0266000c0b180070016012c0ed801b02d604240108023002600141888ed700220652002c03b02c604cc0038003009605ac005801b0042008c05a801903b6000408c85ef002a031c002401180560042006c0010235000e005808502c6001c000811b01f600dc013806b004a059c07483d7013a003400182470bde02bc67c4023848e001e004802902c600b4000804b000e225c483834f002e24040118613053a0d6a016c00102c600a400580210096001c01688910d16228a016c02906d6002c010818109260d041c186eb18ee00b471088d6805b00a40c0836b001600841a083830dd631dc376804b0002001c0168195028a388446e402d8b2600a2015c59300b62272014c163001621fc43a887310f20d0407640238c66161404a81391a69004648089070c2618cc03a40059bba01f2000c137007a008c01585f70bf2012c03280df011a039c02581650016000400c802900ca33c420783bb072e1a1c5e18013000a2bb400885ad031a3cd2015c04b02ca058c00585f901be040407386290f3e34845ba402382c604dc00580090bf200b40428d5d03c6092c1bf800b026e00f4025800102ca037c0bc802b022a039c1d0832d052a008a016c5f9163500960358025004d008e04181188037002c007c1670001002e016800f006a006401f84f50066003c018859d026e01ec0358ddd005e035c00d83c30016047c0b48187008e0b3c01140338066003a01fc03100360f0c007802f01ae241c055891f0067039c0b74031801e035c0178031120e002c08f88a306820adc45b4031806600bc007813701ae03f4018804b01e500ce00780d71156003c06b800b023e225c09b804b0c6605a40798033021a240201cc0f3120100d6047816e805f003c099816c8037003c09b807b0715003e00785f7005a002c007801b1c4600f43ee8d250c66316c61280dd163100b600581948037002c0ca816900161904319801b001e00f405380170059006e005819502d219043198080801f003c005811b003601640ca80e3007e052c0f986410071006e00590791a4a002c08d804500d6006c02f8778801f003c01a802f00161d241eb83d520f234946f680030a6209440fa8155077e03d43b2402f8016065401780688073026c09880cd013100be01a8185004e00e400780730082002c0a183bf0c8200bc02281270269010601a8185004e00e41de856900ee300201ac00f0016028c05e81f10069003e020800f00ed010600580450236041407d8133008205f4021804902a605fc02a806f1a260352024ce9f00ae0142021c03500d6055c0308746808301246c88043180203ec08d80450082368c2f38cf88093056401c8f64808b011401b80bd012e03fa022c00b023e022c007c08f01fd002e07481670016003c022802d0d0e04fa022c0450bf204ea023c307030d003e023800f001601242fc808c8093003c2fc800b023a0132023c5f7001f003c0058047009200d46778dcb02ea002c76b80e9020a03c407b815720360c1c6b940498016011c3b3806e808f01ac02780bc801f039c239849700163b5c074800f06620282007c00b01d2003c0b28046801f0624007848a808f062407a80e708e6125c088800b1dae03a41ec8ce900d6003409083df007a112c6a387c3095d00ce17882e111dd002e09b813b00ba0124005815902ae00cc25b804700d6010c83180528067009c20080430125002e09b8105023601e400583c30306048c2fa8032809f0f0c005404980ba04dc09d80b9023a03c40b48047042a01ac3d183c0808f04dc0c2401b8bde006a011cd21004602ac44e891f11ea0d040384023920e3a3444b402185ea345a008c0110042008c0688c4680230044010815d1869008e008802100462c245878b230bba110c5904023804200440118b09161e033458e4023804602cc0688c428047313c0698c34804300442fb8150802300441d18037029d00460088c570042011c008802320f233bc0019031022610ac09d4021808e00f40278020808f00440118021008e30a4024804f82063062024c5f3185d011e3ee80e9009e02b4002800319d2027c29883b9091a04aa011cabd150e157c149402180222c0458e855f0b06008468f83bc8043023c2c1855f140e41e4677829f01d2000c56c83bf022610ac58780a50bba087a008cb150162008403380110166311c02380e915620124011804f82be1a1a024c0b3007a311a023c74917d615d46f687dd008e364c5bf843116ba317c5a7822b01120242011c06d16e500860598595188e00843a481d30e922fac6f68e230fba011c5bf8c6308622d74027815b169d00860598c47156203a40118bd303b20084073847309c610ac0a483bd000a000c04f40218f9a32145f580a9169e03a42518ab1011e10ac27184af0962318c5bf82a9009e1afc36086a70d3601240108b7316ba010c03f829e813b0f5c1ea8531013902c62ca814c814f041c61f40998c6630fa04bc0e7011e377a048c091021606ca048c18b0b161a8c05d408d9636317406e8c26803f241c00f88e0811702c41eb40819632) (ReplayFast.packedGroup 2 0x16025800304aa3b5c1bc817b02120654005801702c6016c002400d80960074000800d02e2228a006c01d000e23ec76b801d00060954483800b0192222a003c0090096002c007804b000e00040068195021e032c0a080e700550036000813b000e0b741b3801d001a247c249816311450036000813b000e)) (q (ReplayFast.packedGroup 1 0x340038003001223bc005887d000206043ba80f311e9000e025801d0006095476b837902f604240ca800d0002002c002887f003e05cc44b84f70071) (ReplayFast.packedGroup 0 0x96001c0008003000a05c444a40058096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22988 : (runProg 6 (evenMask 217) (s22988,get4 s22988 0) p22988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22988 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4147,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R (R Z6001 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u108 108),(R (R Z7705 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z190 u72 72),(R (R Z4741 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1341,(R (R Z6541 u44 44) u108 108),Z1341,Z1341⟩,Z2156,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z508,(R (R Z4852 u8 8) u72 72),Z508,Z508⟩,⟨Z1447,Z6843,Z1447,Z1447⟩,(R u109 Z2359 109),Z3642⟩,⟨⟨Z789,Z5383,Z789,Z789⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7381 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2603 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4346,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1137 88),Z6080,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,(R (R Z7750 u44 44) u108 108),Z1943,Z1943⟩,Z2990⟩,⟨⟨Z281,(R (R Z4763 u8 8) u72 72),Z281,Z281⟩,⟨Z1360,(R (R Z6604 u44 44) u108 108),Z1360,Z1360⟩,(R Z2188 u108 108),Z3375⟩,⟨⟨Z547,(R (R Z4889 u8 8) u72 72),Z547,Z547⟩,⟨(R u29 Z1477 29),Z6874,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3716⟩,⟨⟨Z930,Z5474,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7447 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2682 49),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4470,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R (R Z6208 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u39 Z1978 39),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4803 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z6664,Z1406,Z1406⟩,(R Z2240 u108 108),Z3505⟩,⟨⟨Z579,Z5076,Z579,Z579⟩,⟨(R u29 Z1503 29),Z6995,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2514 113),Z3764⟩,⟨⟨Z985,Z5612,Z985,Z985⟩,⟨Z1763,(R (R Z7494 u44 44) u108 108),Z1763,Z1763⟩,(R u120 Z2776 120),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z6416,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2068 120),(R (R Z7824 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z488,(R (R Z4827 u8 8) u72 72),Z488,Z488⟩,⟨(R u60 Z1422 60),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2325 109),Z3575⟩,⟨⟨Z682,Z5155,Z682,Z682⟩,⟨(R u93 Z1536 93),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R u88 Z1026 88),Z5736,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1819,Z7586,Z1819,Z1819⟩,(R u120 Z2874 120),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z6016,Z1105,Z1105⟩,⟨(R Z1870 u108 108),(R (R Z7715 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946⟩,⟨⟨(R u1 Z195 1),(R (R Z4746 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1346,Z6556,Z1346,Z1346⟩,(R Z2160 u44 44),Z3325⟩,⟨⟨Z512,(R (R Z4859 u8 8) u72 72),Z512,Z512⟩,⟨Z1456,Z6851,Z1456,Z1456⟩,(R u109 Z2363 109),Z3675⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5431,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z7404 u44 44) u80 80) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2613 113),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4403,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z6120,Z1160,Z1160⟩,⟨Z1949,Z7754,Z1949,Z1949⟩,(R Z2995 u124 124)⟩,⟨⟨Z291,(R (R Z4787 u8 8) u72 72),Z291,Z291⟩,⟨Z1380,Z6620,Z1380,Z1380⟩,(R (R Z2211 u44 44) u47 47),Z3434⟩,⟨⟨Z554,Z4907,Z554,Z554⟩,⟨(R u93 Z1486 93),(R (R Z6945 u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2485 u80 80),Z3722⟩,⟨⟨Z934,Z5544,Z934,Z934⟩,⟨Z1735,(R (R Z7460 u64 64) u80 80),Z1735,Z1735⟩,Z2734,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4492,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1232 88),(R (R Z6268 u44 44) u108 108),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 Z1989 39),(R (R Z7800 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4808 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6680,Z1410,Z1410⟩,(R u45 Z2301 45),Z3533⟩,⟨⟨Z594,Z5089,Z594,Z594⟩,⟨(R u29 Z1507 29),Z7010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2519 113),Z3774⟩,⟨⟨Z991,Z5633,Z991,Z991⟩,⟨(R u39 Z1783 39),Z7516,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2785,(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨Z156,Z4655,Z156,Z156⟩,⟨Z1307,Z6440,Z1307,Z1307⟩,⟨Z2083,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2083,Z2083⟩,Z3207⟩,⟨⟨Z495,(R (R Z4832 u8 8) u72 72),Z495,Z495⟩,⟨(R u60 Z1426 60),Z6795,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2331 45),Z3613⟩,⟨⟨Z696,Z5314,Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z7241 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2556 113),Z3873⟩,⟨⟨Z1030,Z5781,Z1030,Z1030⟩,⟨Z1825,(R (R Z7612 u44 44) u108 108),Z1825,Z1825⟩,(R u120 Z2878 120),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4183,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z6036,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1906 109),Z7733,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z4754 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R Z6573 u44 44) u108 108),Z1350,Z1350⟩,Z2179,Z3337⟩,⟨⟨Z536,(R (R Z4866 u8 8) u72 72),Z536,Z536⟩,⟨(R Z1464 u124 124),(R Z6862 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 (R u79 Z2412 79) 109),Z3682⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R (R (R Z7416 u44 44) u80 80) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2617 113),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4435,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1171 u24 24),Z6140,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,(R (R Z7769 u44 44) u108 108),Z1963,Z1963⟩,(R u60 Z3002 60)⟩,⟨⟨(R Z295 u72 72),(R (R Z4792 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1385,(R (R Z6636 u44 44) u108 108),Z1385,Z1385⟩,Z2230,Z3454⟩,⟨⟨Z562,Z4970,Z562,Z562⟩,⟨(R u93 Z1492 93),Z6960,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2506 113),Z3738⟩,⟨⟨Z960,Z5591,Z960,Z960⟩,⟨Z1752,(R (R (R Z7469 u44 44) u80 80) u108 108),Z1752,Z1752⟩,(R Z2757 u56 56),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z6348 u64 64) u80 80),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7807 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z460,(R (R Z4815 u8 8) u72 72),Z460,Z460⟩,⟨Z1414,Z6701,Z1414,Z1414⟩,(R u109 Z2314 109),Z3543⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5106,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z7019 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2526 49),Z3813⟩,⟨⟨Z998,Z5658,Z998,Z998⟩,⟨Z1801,(R (R Z7546 u44 44) u108 108),Z1801,Z1801⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z4703,Z165,Z165⟩,⟨Z1322,Z6504,Z1322,Z1322⟩,Z2107,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z499,(R (R Z4839 u8 8) u72 72),Z499,Z499⟩,⟨(R u60 Z1431 60),(R (R Z6811 u44 44) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2335 45),Z3618⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5342,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7258 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2576 49),Z3877⟩,⟨⟨(R u88 Z1034 88),Z5956,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1834,Z7628,Z1834,Z1834⟩,(R u120 (R u88 Z2882 88) 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4288,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,Z6064,Z1131,Z1131⟩,⟨Z1925,Z7743,Z1925,Z1925⟩,Z2965⟩,⟨⟨Z247,(R (R Z4758 u8 8) u72 72),Z247,Z247⟩,⟨Z1356,Z6588,Z1356,Z1356⟩,(R Z2184 u108 108),Z3352⟩,⟨⟨(R u79 Z543 79),(R (R Z4874 u8 8) u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1470 29),(R (R Z6867 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3707⟩,⟨⟨Z896,Z5455,Z896,Z896⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2651 u56 56),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1180 88),Z6184,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1973,(R (R Z7776 u44 44) u108 108),Z1973,Z1973⟩,(R u63 Z3018 63)⟩,⟨⟨Z300,(R (R Z4799 u8 8) u72 72),Z300,Z300⟩,⟨Z1394,(R (R (R Z6649 u44 44) u64 64) u108 108),Z1394,Z1394⟩,(R Z2236 u108 108),Z3489⟩,⟨⟨Z568,Z4991,Z568,Z568⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6985 u44 44) u108 108),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2510 113),Z3759⟩,⟨⟨Z979,Z5601,Z979,Z979⟩,⟨Z1759,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z1759,Z1759⟩,(R u120 Z2771 120),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4583,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z6392,Z1254,Z1254⟩,⟨(R u39 Z2032 39),(R (R Z7820 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z475,(R (R Z4820 u8 8) u72 72),Z475,Z475⟩,⟨Z1418,Z6743,Z1418,Z1418⟩,(R u109 Z2319 109),Z3568⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5129,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨Z1005,Z5712,Z1005,Z1005⟩,⟨(R Z1814 u103 103),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2867 120),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4737 u8 8) u72 72),Z182,Z182⟩,⟨Z1329,Z6524,Z1329,Z1329⟩,(R u109 Z2121 109),(R u120 Z3304 120)⟩,⟨⟨Z503,(R (R Z4844 u8 8) u72 72),Z503,Z503⟩,⟨Z1441,(R (R Z6832 u44 44) u108 108),Z1441,Z1441⟩,(R u45 Z2339 45),Z3633⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5368,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7281,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2588 49),Z3881⟩,⟨⟨(R u29 Z1051 29),Z5988,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,Z7691,Z1854,Z1854⟩,(R u120 (R u88 Z2886 88) 120),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z7707,Z1867,Z1867⟩,(R u113 Z2927 113)⟩,⟨⟨Z191,(R (R Z4742 u8 8) u72 72),Z191,Z191⟩,⟨Z1343,(R (R Z6544 u44 44) u108 108),Z1343,Z1343⟩,(R Z2157 u44 44),Z3318⟩,⟨⟨Z509,(R (R Z4853 u8 8) u72 72),Z509,Z509⟩,⟨Z1450,(R Z6847 u64 64),Z1450,Z1450⟩,(R u109 Z2360 109),Z3671⟩,⟨⟨Z790,Z5384,Z790,Z790⟩,⟨(R Z1629 u64 64),(R Z7396 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2604 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4364,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z6084,Z1140,Z1140⟩,⟨Z1945,(R (R Z7751 u44 44) u108 108),Z1945,Z1945⟩,Z2991⟩,⟨⟨Z282,(R (R Z4766 u8 8) u72 72),Z282,Z282⟩,⟨Z1362,Z6608,Z1362,Z1362⟩,Z2189,Z3384⟩,⟨⟨Z548,(R (R Z4892 u8 8) u72 72),Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6877 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2482 u108 108),Z3718⟩,⟨⟨Z931,Z5521,Z931,Z931⟩,⟨Z1712,(R (R Z7452 u64 64) u80 80),Z1712,Z1712⟩,(R u113 Z2713 113),(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4471,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z6216,Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z7782,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z4804 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z6668,Z1407,Z1407⟩,Z2241,Z3528⟩,⟨⟨Z582,Z5079,Z582,Z582⟩,⟨(R u29 Z1504 29),(R (R Z7002 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2515 113),Z3765⟩,⟨⟨Z986,Z5618,Z986,Z986⟩,⟨Z1765,Z7495,Z1765,Z1765⟩,Z2777,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z6420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2070 120),(R (R Z7825 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3183 u61 61)⟩,⟨⟨Z489,(R (R Z4828 u8 8) u72 72),Z489,Z489⟩,⟨(R u60 Z1423 60),(R Z6787 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R Z2328 u77 77) 109),Z3589⟩,⟨⟨Z693,Z5158,Z693,Z693⟩,⟨Z1552,(R (R Z7208 u44 44) u108 108),Z1552,Z1552⟩,(R u113 Z2553 113),Z3863⟩,⟨⟨(R u88 Z1027 88),Z5754,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,(R (R Z7590 u44 44) u108 108),Z1821,Z1821⟩,(R u120 (R u88 Z2875 88) 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6020,Z1114,Z1114⟩,⟨Z1871,(R (R Z7716 u44 44) u108 108),Z1871,Z1871⟩,(R u60 Z2947 60)⟩,⟨⟨Z218,(R (R Z4749 u8 8) u72 72),Z218,Z218⟩,⟨Z1347,Z6560,Z1347,Z1347⟩,(R Z2162 u44 44),Z3331⟩,⟨⟨Z515,(R (R Z4861 u8 8) u72 72),Z515,Z515⟩,⟨(R Z1461 u124 124),(R (R Z6856 u44 44) u108 108),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2364 109),Z3677⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5432,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1637 88),(R Z7405 u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2614 113),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z6128,Z1167,Z1167⟩,⟨Z1951,Z7757,Z1951,Z1951⟩,(R Z2996 u124 124)⟩,⟨⟨Z292,(R (R Z4788 u8 8) u72 72),Z292,Z292⟩,⟨Z1382,Z6624,Z1382,Z1382⟩,(R (R Z2212 u44 44) u47 47),Z3439⟩,⟨⟨(R u79 Z555 79),Z4912,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1488 93),Z6948,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2486 u80 80) u108 108),Z3724⟩,⟨⟨Z936,Z5546,Z936,Z936⟩,⟨Z1736,(R (R (R Z7461 u44 44) u80 80) u108 108),Z1736,Z1736⟩,Z2743,(R (R Z4005 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z6316 u80 80),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u39 Z1996 39),(R (R Z7801 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4811 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z6688 u64 64),Z1411,Z1411⟩,(R u45 Z2306 45),Z3534⟩,⟨⟨Z599,Z5093,Z599,Z599⟩,⟨(R u29 Z1508 29),(R Z7015 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2521 113),Z3793⟩,⟨⟨Z992,Z5645,Z992,Z992⟩,⟨Z1789,Z7519,Z1789,Z1789⟩,Z2787,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4666,Z161,Z161⟩,⟨Z1309,(R Z6448 u64 64),Z1309,Z1309⟩,⟨(R u45 Z2084 45),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3208⟩,⟨⟨Z496,(R (R Z4833 u8 8) u72 72),Z496,Z496⟩,⟨(R u60 Z1428 60),(R (R Z6799 u44 44) u108 108),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2332 45),Z3614⟩,⟨⟨Z714,Z5317,Z714,Z714⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7245,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2557 113),Z3874⟩,⟨⟨Z1031,Z5800,Z1031,Z1031⟩,⟨Z1828,(R (R Z7613 u44 44) u108 108),Z1828,Z1828⟩,(R u120 (R u88 Z2879 88) 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1120,Z6048,Z1120,Z1120⟩,⟨(R u109 Z1917 109),(R (R Z7734 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z4755 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R Z6576 u44 44) u108 108),Z1353,Z1353⟩,Z2180,Z3339⟩,⟨⟨(R u79 Z539 79),(R (R Z4869 u8 8) u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1465 u124 124),(R (R Z6863 u44 44) u108 108),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 (R u79 Z2421 79) 109),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5441,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7417 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2626,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4442,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),Z6148,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,Z7770,Z1969,Z1969⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z296 u72 72),(R (R Z4793 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,(R (R Z6640 u44 44) u108 108),Z1388,Z1388⟩,Z2231,Z3456⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨(R u93 Z1493 93),Z6963,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),Z3739⟩,⟨⟨Z962,Z5593,Z962,Z962⟩,⟨Z1753,(R (R (R Z7470 u44 44) u80 80) u108 108),Z1753,Z1753⟩,(R u120 Z2762 120),(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4527,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6352,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z7811 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z465,(R (R Z4816 u8 8) u72 72),Z465,Z465⟩,⟨Z1415,Z6704,Z1415,Z1415⟩,(R u109 Z2315 109),Z3561⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5113,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),(R (R Z7020 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2528 49),Z3816⟩,⟨⟨Z999,Z5661,Z999,Z999⟩,⟨Z1811,(R (R Z7547 u44 44) u108 108),Z1811,Z1811⟩,(R u120 Z2817 120),(R (R Z4041 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4733 u8 8) u72 72),Z175,Z175⟩,⟨Z1323,(R (R Z6508 u44 44) u108 108),Z1323,Z1323⟩,(R u109 Z2110 109),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z500,(R (R Z4840 u8 8) u72 72),Z500,Z500⟩,⟨(R u60 Z1432 60),Z6812,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2336 45),Z3619⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5343,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7273 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2578 49),Z3878⟩,⟨⟨Z1035,Z5960,Z1035,Z1035⟩,⟨Z1837,(R Z7631 u64 64),Z1837,Z1837⟩,(R u120 Z2883 120),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1133 88),Z6068,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,(R Z7747 u64 64),Z1936,Z1936⟩,Z2978⟩,⟨⟨Z257,(R (R Z4759 u8 8) u72 72),Z257,Z257⟩,⟨Z1357,Z6592,Z1357,Z1357⟩,(R Z2185 u108 108),Z3357⟩,⟨⟨(R u79 Z544 79),(R (R Z4883 u8 8) u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1473 29),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2457 u44 44) u47 47),Z3708⟩,⟨⟨Z907,Z5457,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7444 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2660 120),(R (R Z3993 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1181 88),Z6192,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1974,(R (R Z7777 u44 44) u108 108),Z1974,Z1974⟩,Z3041⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4800 u8 8) u72 72),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1395,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1395,Z1395⟩,(R Z2237 u108 108),Z3498⟩,⟨⟨Z570,Z4993,Z570,Z570⟩,⟨Z1500,Z6987,Z1500,Z1500⟩,(R u113 Z2511 113),Z3760⟩,⟨⟨Z980,Z5603,Z980,Z980⟩,⟨Z1760,(R (R Z7487 u64 64) u80 80),Z1760,Z1760⟩,(R u120 Z2772 120),(R (R Z4015 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4584,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z6400 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R (R Z7821 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3158⟩,⟨⟨Z476,(R (R Z4821 u8 8) u72 72),Z476,Z476⟩,⟨Z1419,(R (R Z6757 u44 44) u108 108),Z1419,Z1419⟩,(R u109 Z2320 109),Z3570⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5136,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z7130 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2549 113),Z3858⟩,⟨⟨Z1009,Z5718,Z1009,Z1009⟩,⟨Z1815,(R Z7566 u64 64),Z1815,Z1815⟩,(R u120 (R u88 Z2870 88) 120),Z4050⟩⟩,⟨⟨⟨Z187,(R (R Z4738 u8 8) u72 72),Z187,Z187⟩,⟨Z1330,(R Z6532 u64 64),Z1330,Z1330⟩,(R u109 Z2122 109),(R u120 Z3305 120)⟩,⟨⟨Z504,(R (R Z4847 u8 8) u72 72),Z504,Z504⟩,⟨Z1442,Z6833,Z1442,Z1442⟩,(R u109 Z2356 109),Z3635⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5373,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7370 u44 44) u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2590 49),Z3882⟩,⟨⟨(R u93 Z1070 93),Z5992,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z7692,Z1857,Z1857⟩,(R u120 Z2887 120),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4155,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z6008,Z1091,Z1091⟩,⟨(R Z1868 u108 108),(R (R Z7712 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z192 u72 72),(R (R Z4744 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1344,Z6548,Z1344,Z1344⟩,(R Z2158 u44 44),Z3319⟩,⟨⟨Z510,(R (R Z4854 u8 8) u72 72),Z510,Z510⟩,⟨Z1451,Z6848,Z1451,Z1451⟩,(R u109 Z2361 109),Z3672⟩,⟨⟨Z793,Z5385,Z793,Z793⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7398 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2605 113),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,Z6092,Z1146,Z1146⟩,⟨Z1946,(R (R Z7752 u44 44) u108 108),Z1946,Z1946⟩,(R Z2993 u124 124)⟩,⟨⟨Z283,(R (R Z4784 u8 8) u72 72),Z283,Z283⟩,⟨Z1368,Z6612,Z1368,Z1368⟩,Z2209,Z3385⟩,⟨⟨(R u79 Z550 79),(R (R Z4896 u8 8) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1484 93),Z6904,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2483 u80 80) u108 108),Z3719⟩,⟨⟨Z932,Z5533,Z932,Z932⟩,⟨Z1723,(R (R (R Z7454 u44 44) u80 80) u108 108),Z1723,Z1723⟩,(R u113 Z2714 113),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1229 88),Z6220,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1984 39),(R (R Z7797 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4806 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z6672 u64 64),Z1408,Z1408⟩,(R u45 Z2298 45),Z3530⟩,⟨⟨(R Z588 u44 44),Z5081,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1505 29),(R Z7008 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3767⟩,⟨⟨Z988,Z5619,Z988,Z988⟩,⟨(R u39 Z1770 39),(R Z7500 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2778,(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4615,Z141,Z141⟩,⟨(R u93 Z1293 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2073 120),(R (R Z7828 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3197⟩,⟨⟨Z491,(R (R Z4829 u8 8) u72 72),Z491,Z491⟩,⟨Z1424,(R (R Z6792 u64 64) u80 80),Z1424,Z1424⟩,Z2329,Z3591⟩,⟨⟨Z694,Z5159,Z694,Z694⟩,⟨Z1553,(R (R Z7220 u44 44) u108 108),Z1553,Z1553⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨(R u88 Z1028 88),Z5769,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,Z7591,Z1822,Z1822⟩,(R u120 (R u88 Z2876 88) 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),(R Z6028 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7728,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4752 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z6564,Z1348,Z1348⟩,Z2170,Z3333⟩,⟨⟨Z521,(R (R Z4862 u8 8) u72 72),Z521,Z521⟩,⟨(R Z1462 u124 124),Z6857,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2365 109),Z3679⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5433,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1643 88),(R Z7408 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2615 113),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4426,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),Z6132,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1954,(R Z7758 u64 64),Z1954,Z1954⟩,(R Z2998 u124 124)⟩,⟨⟨Z293,(R (R Z4789 u8 8) u72 72),Z293,Z293⟩,⟨Z1383,(R Z6628 u64 64),Z1383,Z1383⟩,(R (R Z2214 u44 44) u47 47),Z3451⟩,⟨⟨(R u79 Z556 79),Z4952,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1489 93),(R (R Z6952 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2487 u80 80) u108 108),Z3733⟩,⟨⟨Z941,Z5553,Z941,Z941⟩,⟨Z1737,(R (R Z7467 u64 64) u80 80),Z1737,Z1737⟩,Z2754,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z7802 u44 44) u64 64) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z455 u77 77),(R (R Z4813 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,Z6692,Z1412,Z1412⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3536⟩,⟨⟨Z605,Z5100,Z605,Z605⟩,⟨(R u29 Z1509 29),(R (R Z7016 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2523 49),Z3794⟩,⟨⟨Z993,Z5654,Z993,Z993⟩,⟨Z1799,(R (R Z7532 u44 44) u108 108),Z1799,Z1799⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4668,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1317,Z6496,Z1317,Z1317⟩,(R u45 Z2095 45),Z3209⟩,⟨⟨Z497,(R (R Z4836 u8 8) u72 72),Z497,Z497⟩,⟨(R u60 Z1429 60),Z6800,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2333 45),Z3615⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5322,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z7250 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨(R u88 Z1032 88),Z5805,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1830,(R (R Z7615 u44 44) u108 108),Z1830,Z1830⟩,(R u120 Z2880 120),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4276,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),Z6052,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z7741 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z4756 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z6580,Z1354,Z1354⟩,Z2182,Z3341⟩,⟨⟨Z541,(R (R Z4870 u8 8) u72 72),Z541,Z541⟩,⟨(R u29 Z1468 29),(R (R Z6864 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2435,Z3688⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5443,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7422 u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2628,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4444,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),(R Z6168 u64 64),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1971,Z7771,Z1971,Z1971⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R Z297 u72 72),(R (R Z4794 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1389,(R (R Z6644 u44 44) u108 108),Z1389,Z1389⟩,Z2232,Z3458⟩,⟨⟨Z566,Z4980,Z566,Z566⟩,⟨(R u93 Z1495 93),Z6982,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2508 113),Z3756⟩,⟨⟨Z967,Z5596,Z967,Z967⟩,⟨Z1755,(R (R (R Z7471 u44 44) u80 80) u108 108),Z1755,Z1755⟩,Z2768,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4535,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6360,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2030,(R Z7817 u64 64),Z2030,Z2030⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z471,(R (R Z4817 u8 8) u72 72),Z471,Z471⟩,⟨Z1416,(R Z6709 u64 64),Z1416,Z1416⟩,(R u109 Z2316 109),Z3564⟩,⟨⟨(R Z615 u108 108),Z5118,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1530 93),(R Z7035 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2530 49),Z3823⟩,⟨⟨Z1003,Z5666,Z1003,Z1003⟩,⟨(R Z1812 u103 103),(R (R Z7549 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2820 120),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4735 u8 8) u72 72),Z176,Z176⟩,⟨Z1327,Z6512,Z1327,Z1327⟩,(R u109 Z2115 109),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z501,(R (R Z4842 u8 8) u72 72),Z501,Z501⟩,⟨(R u60 Z1433 60),Z6829,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2337 45),Z3620⟩,⟨⟨(R Z722 u77 77),Z5347,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z7275 u44 44) u108 108),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨Z1039,Z5964,Z1039,Z1039⟩,⟨Z1848,Z7688,Z1848,Z1848⟩,(R u120 (R u88 Z2884 88) 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1134 88),Z6072,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1937,(R (R Z7748 u44 44) u108 108),Z1937,Z1937⟩,Z2979⟩,⟨⟨Z267,(R (R Z4761 u8 8) u72 72),Z267,Z267⟩,⟨Z1358,Z6596,Z1358,Z1358⟩,(R Z2186 u108 108),Z3359⟩,⟨⟨(R u79 Z545 79),(R (R Z4884 u8 8) u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1474 29),Z6869,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3710⟩,⟨⟨Z923,Z5462,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7445 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2673 120),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1184 88),Z6200,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1975,(R (R Z7779 u44 44) u108 108),Z1975,Z1975⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4801 u8 8) u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,Z6656,Z1400,Z1400⟩,(R Z2238 u108 108),Z3501⟩,⟨⟨Z576,Z5022,Z576,Z576⟩,⟨(R u29 Z1501 29),Z6990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3762⟩,⟨⟨Z983,Z5606,Z983,Z983⟩,⟨Z1761,(R (R Z7488 u64 64) u80 80),Z1761,Z1761⟩,(R u120 Z2774 120),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z6408,Z1278,Z1278⟩,⟨Z2041,(R (R (R Z7822 u44 44) u64 64) u108 108),Z2041,Z2041⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z478,(R (R Z4824 u8 8) u72 72),Z478,Z478⟩,⟨(R u60 Z1420 60),(R Z6779 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2322 109),Z3572⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5139,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z7153 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2550 113),Z3859⟩,⟨⟨(R u88 Z1016 88),Z5719,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1817 u103 103),(R (R Z7581 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2871 120),Z4070⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4739 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1333,Z6536,Z1333,Z1333⟩,Z2136,Z3306⟩,⟨⟨Z506,(R (R Z4849 u8 8) u72 72),Z506,Z506⟩,⟨Z1444,Z6840,Z1444,Z1444⟩,(R u109 Z2357 109),Z3639⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5375,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1606,(R (R Z7377 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2591 49),Z3883⟩,⟨⟨(R u93 Z1076 93),Z5996,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R (R Z7698 u44 44) u108 108),Z1860,Z1860⟩,(R u49 Z2895 49),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨(R Z1869 u108 108),(R (R Z7714 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z193 u72 72),(R (R Z4745 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1345,Z6552,Z1345,Z1345⟩,(R Z2159 u44 44),Z3320⟩,⟨⟨Z511,(R (R Z4857 u8 8) u72 72),Z511,Z511⟩,⟨Z1453,(R (R Z6849 u44 44) u108 108),Z1453,Z1453⟩,(R u109 Z2362 109),Z3674⟩,⟨⟨Z796,Z5388,Z796,Z796⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7400 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2612 113),(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z6096,Z1148,Z1148⟩,⟨Z1948,(R (R (R Z7753 u44 44) u64 64) u108 108),Z1948,Z1948⟩,(R Z2994 u124 124)⟩,⟨⟨Z290,(R (R Z4785 u8 8) u72 72),Z290,Z290⟩,⟨Z1369,Z6616,Z1369,Z1369⟩,(R (R Z2210 u44 44) u47 47),Z3427⟩,⟨⟨(R u79 Z551 79),Z4906,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1485 93),Z6907,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2484 u80 80) u108 108),Z3721⟩,⟨⟨Z933,Z5535,Z933,Z933⟩,⟨Z1733,(R Z7455 u80 80),Z1733,Z1733⟩,Z2731,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4490,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6224,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z1987 39),(R (R Z7798 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4807 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6676,Z1409,Z1409⟩,(R u45 Z2299 45),Z3531⟩,⟨⟨Z593,Z5088,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z7009 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2518 113),Z3773⟩,⟨⟨Z989,Z5623,Z989,Z989⟩,⟨(R u39 Z1782 39),(R (R Z7515 u44 44) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2780,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨Z150,Z4650,Z150,Z150⟩,⟨Z1304,Z6428,Z1304,Z1304⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7830 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3206⟩,⟨⟨Z492,(R (R Z4831 u8 8) u72 72),Z492,Z492⟩,⟨Z1425,Z6793,Z1425,Z1425⟩,(R u45 Z2330 45),Z3596⟩,⟨⟨Z695,Z5163,Z695,Z695⟩,⟨(R u29 Z1554 29),Z7221,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨Z1029,Z5774,Z1029,Z1029⟩,⟨Z1824,(R Z7611 u64 64),Z1824,Z1824⟩,(R u120 Z2877 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),Z6032,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1905 109),(R Z7731 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4753 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R Z6568 u64 64),Z1349,Z1349⟩,Z2171,Z3335⟩,⟨⟨Z522,(R (R Z4863 u8 8) u72 72),Z522,Z522⟩,⟨(R Z1463 u124 124),Z6858,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2409 109),Z3680⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1650 88),(R (R Z7410 u64 64) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2616 113),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),Z6136,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,(R Z7762 u64 64),Z1960,Z1960⟩,Z2999⟩,⟨⟨(R Z294 u72 72),(R (R Z4790 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,(R (R Z6632 u44 44) u108 108),Z1384,Z1384⟩,Z2229,Z3452⟩,⟨⟨(R u79 Z557 79),Z4954,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1490 93),(R Z6958 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨Z959,Z5587,Z959,Z959⟩,⟨Z1749,(R (R (R Z7468 u44 44) u80 80) u108 108),Z1749,Z1749⟩,(R Z2755 u56 56),(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4518,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1238 88),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z7803,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z459,(R (R Z4814 u8 8) u72 72),Z459,Z459⟩,⟨Z1413,(R Z6700 u64 64),Z1413,Z1413⟩,(R u109 Z2313 109),Z3540⟩,⟨⟨(R Z612 u80 80),Z5103,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z7017 u44 44) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2525 49),Z3799⟩,⟨⟨Z997,Z5656,Z997,Z997⟩,⟨Z1800,(R (R Z7539 u44 44) u108 108),Z1800,Z1800⟩,(R u63 (R u39 Z2804 39) 63),(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4686,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1321,Z6500,Z1321,Z1321⟩,(R u45 Z2096 45),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z498,(R (R Z4838 u8 8) u72 72),Z498,Z498⟩,⟨Z1430,Z6807,Z1430,Z1430⟩,(R u45 Z2334 45),Z3616⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5340,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7251,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2575,Z3876⟩,⟨⟨(R u88 Z1033 88),Z5845,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1831,(R (R Z7616 u44 44) u108 108),Z1831,Z1831⟩,(R u120 (R u88 Z2881 88) 120),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4280,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1124 88),Z6060,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1924,Z7742,Z1924,Z1924⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z244 u77 77),(R (R Z4757 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1355,Z6584,Z1355,Z1355⟩,(R Z2183 u108 108),Z3351⟩,⟨⟨Z542,(R (R Z4871 u8 8) u72 72),Z542,Z542⟩,⟨(R u29 Z1469 29),(R (R Z6866 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2450,Z3704⟩,⟨⟨Z894,Z5445,Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7436 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 Z2648 60),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1177 88),Z6180,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1972,(R Z7775 u64 64),Z1972,Z1972⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z299 u72 72),(R (R Z4797 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1391,(R (R Z6648 u44 44) u108 108),Z1391,Z1391⟩,Z2235,Z3488⟩,⟨⟨Z567,Z4981,Z567,Z567⟩,⟨(R u93 Z1497 93),Z6984,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2509 113),Z3758⟩,⟨⟨Z970,Z5599,Z970,Z970⟩,⟨Z1756,(R (R (R Z7472 u44 44) u80 80) u108 108),Z1756,Z1756⟩,Z2770,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4556,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z6376 u44 44) u108 108),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z2031 39),(R (R Z7818 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z472,(R (R Z4819 u8 8) u72 72),Z472,Z472⟩,⟨(R u60 Z1417 60),(R Z6712 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2318 109),Z3566⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5127,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z7036 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2531 49),Z3830⟩,⟨⟨Z1004,Z5667,Z1004,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z7550 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4736 u8 8) u72 72),Z181,Z181⟩,⟨Z1328,Z6516,Z1328,Z1328⟩,(R u109 Z2116 109),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z502,(R (R Z4843 u8 8) u72 72),Z502,Z502⟩,⟨Z1440,Z6830,Z1440,Z1440⟩,(R u45 Z2338 45),Z3632⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5354,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7276 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2587 49),Z3880⟩,⟨⟨(R u29 Z1044 29),Z5980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z7689,Z1851,Z1851⟩,(R u120 (R u88 Z2885 88) 120),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4336,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1135 88),(R (R Z6076 u44 44) u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1940,(R (R Z7749 u44 44) u108 108),Z1940,Z1940⟩,Z2989⟩,⟨⟨(R Z270 u8 8),(R (R Z4762 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1359,(R Z6600 u64 64),Z1359,Z1359⟩,Z2187,Z3361⟩,⟨⟨Z546,(R (R Z4887 u8 8) u72 72),Z546,Z546⟩,⟨(R u29 Z1475 29),(R Z6873 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2459 u47 47) u64 64),Z3715⟩,⟨⟨Z926,Z5468,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2678 u124 124),(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,Z6204,Z1186,Z1186⟩,⟨Z1976,(R (R Z7780 u44 44) u108 108),Z1976,Z1976⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4802 u8 8) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z6660,Z1403,Z1403⟩,(R Z2239 u108 108),Z3503⟩,⟨⟨Z577,Z5027,Z577,Z577⟩,⟨(R u29 Z1502 29),(R (R Z6994 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨Z984,Z5608,Z984,Z984⟩,⟨Z1762,Z7490,Z1762,Z1762⟩,(R u120 Z2775 120),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z6412,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R (R Z7823 u44 44) u108 108),Z2067,Z2067⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4826 u8 8) u72 72),Z486,Z486⟩,⟨Z1421,(R Z6780 u80 80),Z1421,Z1421⟩,(R u109 Z2323 109),Z3574⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z7156 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2551 113),Z3860⟩,⟨⟨Z1017,Z5723,Z1017,Z1017⟩,⟨Z1818,Z7582,Z1818,Z1818⟩,(R u120 (R u88 Z2873 88) 120),Z4074⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4740 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1335,Z6540,Z1335,Z1335⟩,Z2146,(R u120 Z3310 120)⟩,⟨⟨Z507,(R (R Z4850 u8 8) u72 72),Z507,Z507⟩,⟨Z1445,(R (R Z6841 u44 44) u108 108),Z1445,Z1445⟩,(R u109 Z2358 109),Z3641⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5380,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1627 u24 24),(R (R Z7378 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2602 113),Z3884⟩,⟨⟨(R u93 Z1077 93),Z6000,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),Z7699,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2901 49),Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22988 ok22988)
